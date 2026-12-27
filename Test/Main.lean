import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw <| IO.userError s!"FAILED: {label}"
  IO.println s!"[PASS] {label}"

private def testExec : IO Unit := do
  let r ← execTimed #["/bin/echo", "hello"]
  check "exec basic echo" (r.exitCode == 0 && !r.timedOut && r.wallNs > 0 && r.stdout.trimAscii.toString == "hello")

  -- Token-safe {input} expansion
  let argv := expandArgv "./bin --file {input} --ok" "path with spaces.json"
  check "expandArgv preserves spaces in {input}" (argv == #["./bin", "--file", "path with spaces.json", "--ok"])

  -- Lossy UTF-8 / NUL sanitization
  let rBin ← execTimed #["/usr/bin/printf", "ok\\000\\377end"]
  check "exec sanitizes NUL and invalid UTF-8" (rBin.exitCode == 0 && rBin.stdout.startsWith "ok" && rBin.stdout.endsWith "end")

  -- Timeout kills process group promptly
  let rTo ← execTimed #["/bin/sleep", "5"] "" 120
  check "exec timeout killpg" (rTo.timedOut && rTo.exitCode < 0 && rTo.wallNs < 2000000000)

  -- Detached grandchild holding stdout open does not hang
  let rGc ← execTimed #["/bin/sh", "-c", "(/bin/sleep 3) & echo done"] "" 2000
  check "exec does not hang on grandchild holding stdout" (rGc.exitCode == 0 && !rGc.timedOut && rGc.wallNs < 1500000000)

  -- Relative cwd + relative executable (`./run.sh` inside `sub`)
  let tmp := "/tmp/mel_test_rel_cwd"
  let sub := s!"{tmp}/sub"
  IO.FS.createDirAll ⟨sub⟩
  let script := s!"{sub}/run.sh"
  IO.FS.writeFile ⟨script⟩ "#!/bin/sh\necho rel_ok\n"
  let _ ← execTimed #["/bin/chmod", "+x", script]
  let rRel ← execTimed #["./run.sh"] sub 5000
  let _ ← execTimed #["/bin/rm", "-rf", tmp]
  check "exec relative executable in cwd" (rRel.exitCode == 0 && rRel.spawnErrno == 0 && rRel.stdout.trimAscii.toString == "rel_ok")

private def testConfig : IO Unit := do
  let sample :=
    "owned_prefixes = [\"app::\"]\n" ++
    "[objectives]\nrope_percent = 1.5\nblocks = 16\n" ++
    "[[benchmarks]]\nid = \"main\"\ncommand = \"./run {input}\"\nscales = [\"100\", \"200\", \"400\"]\n"
  match ← parseTomlString sample with
  | .ok cfg =>
    check "Lake.Toml parses config, objectives, and benchmarks"
      (cfg.ownedPrefixes == ["app::"] && cfg.ropeBps == 150 && cfg.blocks == 16 && cfg.benchmarks.length == 1)
  | .error e => throw <| IO.userError s!"config parse failed: {e}"
  match ← parseTomlString "invalid = [1, 2" with
  | .error _ => check "Lake.Toml rejects invalid TOML" true
  | .ok _    => throw <| IO.userError "expected TOML parse error"

/-- Exact closed-form upper-tail CDF for Student-t with `df = 3`:
    `P(T_3 >= t) = 0.5 - ((t/√3)/(1 + t²/3) + atan(t/√3)) / π`. -/
private def exactDf3UpperPVal (t : Float) : Float :=
  let pi := 3.14159265358979323846
  let x := t / Float.sqrt 3.0
  0.5 - (x / (1.0 + x * x) + Float.atan x) / pi

private def testStats : IO Unit := do
  let alpha := mkRat 1 20
  let k : PosNat := ⟨3, by decide⟩
  let sched := kimDeMetsSchedule alpha k [8, 16, 24, 32] 32
  check "Kim-DeMets exact Rat sum == alpha/K" (sumRat sched == alpha / 3)

  -- Verify bisected tCritFloat against exact closed-form Student-t (df=3) down to alpha=1e-7
  for a in [0.05, 0.00078125, 1.0e-5, 1.0e-7] do
    let tc := tCritFloat a 3
    let exactP := exactDf3UpperPVal tc
    check s!"tCritFloat({a}, df=3) conservative & accurate (tc={tc})"
      (exactP <= a && exactP >= a * 0.999)

  -- Trending series has high autocorrelation -> dfEffOpt returns none (no upward clamp)
  check "dfEffOpt returns none on high-autocorrelation n=8 series"
    (dfEffOpt [1, 2, 3, 4, 5, 6, 7, 8] == none)
  check "guardedRejectLower rejects alpha <= 0"
    (!guardedRejectLower (List.replicate 16 (-10 : Rat)) 0)

  -- Sequential compareSamples verdicts
  let b32 := List.replicate 32 100000000
  let f32 := List.replicate 32 90000000
  let s32 := List.replicate 32 110000000
  let mod32 := List.replicate 32 98000000
  check "10% speedup -> DOMINANT_WIN" ((compareSamples b32 f32 100 200 300 32).verdict == .dominantWin)
  let regEarly := compareSamples b32 s32 100 200 300 32
  check "10% slowdown early-stops REGRESSION at Look 1 (8 blocks) even when minWin=32"
    (regEarly.verdict == .regression && regEarly.blocksUsed == 8)
  check "identical -> EQUIVALENT" ((compareSamples b32 b32 100 200 300 32).verdict == .equivalent)
  check "2% win below 3% floor -> PROVISIONAL_WIN" ((compareSamples b32 mod32 100 200 300 32).verdict == .provisionalWin)
  check "16-block run with minWin=16 certifies DOMINANT_WIN"
    ((compareSamples (b32.take 16) (f32.take 16) 100 200 0 16).verdict == .dominantWin)

  -- Large skewed effects stay monotone
  let fastSkew := List.replicate 31 50000000 ++ [55000000]
  let slowSkew := List.replicate 31 150000000 ++ [145000000]
  check "50% skewed speedup -> DOMINANT_WIN" ((compareSamples b32 fastSkew 100 200 300 32).verdict == .dominantWin)
  check "50% skewed regression -> REGRESSION" ((compareSamples b32 slowSkew 100 200 300 32).verdict == .regression)

private def testProfile : IO Unit := do
  let folded := "main;app::parse;libc::malloc 60\nmain;app::parse;libc::memcpy 20\nmain;runtime_gc 20\n"
  let irScoped := importFoldedStacks folded 1000000 (makeOwnershipFn ["app::"])
  let attrScoped := computeOwnedAttribution irScoped
  check "owned attribution conserves total (100ms, 20ms external)" (attrScoped.totalCost == 100000000 && attrScoped.externalCost == 20000000)
  let ir := importFoldedStacks folded 1000000 defaultSymbolIsOwned
  let attr := computeOwnedAttribution ir
  check "defaultSymbolIsOwned rolls libc::malloc & memcpy onto app::parse (80ms)" (
    match attr.ownedCosts[0]? with
    | some (sid, c) => (ir.symbols[sid]?.map Symbol.name == some "app::parse") && c == 80000000
    | none => false)

  check "on-CPU Amdahl ceiling for 80% is 5x" (amdahlCeilingRat 100 80 == some 5)
  check "wall-time Amdahl ceiling for 80% of 30%-CPU app is <= 1.32x" (
    match wallTimeAmdahlCeilingRat 1000 300 100 80 with | some r => r <= mkRat 132 100 | none => false)
  check "wall-time Amdahl returns unavailable on parallel multi-thread (cpu > wall)"
    (wallTimeAmdahlCeiling 1000 3000 100 33 == .unavailable "parallel workload")
  check "on-CPU Amdahl returns unbounded at 100% share"
    (amdahlCeiling 100 100 == .unbounded)
  match ← loadProfileFile "/tmp/mel_does_not_exist_999.folded" with
  | .error _ => check "loadProfileFile returns error on missing file (no uncaught exception)" true
  | .ok _    => throw <| IO.userError "expected missing file error"
  let gzTmp := "/tmp/mel_test_profile.folded"
  IO.FS.writeFile ⟨gzTmp⟩ folded
  let _ ← execTimed #["gzip", "-f", gzTmp]
  match ← loadProfileFile s!"{gzTmp}.gz" defaultSymbolIsOwned with
  | .ok gzIr =>
    let _ ← execTimed #["/bin/rm", "-f", s!"{gzTmp}.gz"]
    check "loadProfileFile decompresses .gz profiles" ((computeOwnedAttribution gzIr).totalCost == 100000000)
  | .error e =>
    let _ ← execTimed #["/bin/rm", "-f", s!"{gzTmp}.gz"]
    throw <| IO.userError s!"gzip profile failed: {e}"

  -- Firefox Profiler JSON with `;` in symbol name & SourceLoc
  let ff := "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"main\",\"app::hot;v2\",\"malloc\",\"src/hot.rs\"],\"funcTable\":{\"name\":[0,1,2],\"fileName\":[null,3,null],\"lineNumber\":[null,42,null]},\"frameTable\":{\"func\":[0,1,2],\"line\":[null,42,null]},\"stackTable\":{\"frame\":[0,1,2],\"prefix\":[null,0,1]},\"samples\":{\"stack\":[2,1],\"weight\":[30,5]}}]}"
  match importFirefoxProfilerJson ff defaultSymbolIsOwned with
  | .ok ffIr =>
    let ffAttr := computeOwnedAttribution ffIr
    let hasLoc := ffIr.symbols.any fun s => s.name == "app::hot;v2" && s.file == some "src/hot.rs" && s.line == some 42
    check "Firefox JSON preserves ';' and SourceLoc and rolls malloc up" (hasLoc && ffAttr.totalCost == 35000000 && ffAttr.externalCost == 0)
  | .error e => throw <| IO.userError s!"Firefox JSON failed: {e}"

  -- McKenney diff conservation
  let irB := importFoldedStacks "main;app::parse;libc::malloc 30\nmain;runtime_gc 20\n" 1000000 defaultSymbolIsOwned
  let (diffs, totDelta) := diffOwnedProfiles ir irB
  let sumD := diffs.foldl (fun a e => a + e.delta) 0
  check "McKenney owned profile diff conserves total delta (-50ms)" (totDelta == -50000000 && sumD == totDelta)

private def testScaling : IO Unit := do
  let lin : List (Nat × Rat) := [(100, 1000), (200, 2000), (400, 4000), (600, 6000)]
  let linShifted := lin.map fun (n, t) => (n, t + 500000000)
  check "linear classification & exact +500M offset invariance"
    ((classifyScaling lin).cls == .linear && classifyScaling lin == classifyScaling linShifted)
  let flat3 : List (Nat × Rat) := [(100, 1000), (200, 999), (400, 1005)]
  check "3-point noisy flat curve is not quadratic" (
    match (classifyScaling flat3).cls with | .superlinear _ | .mixedQuadratic _ => false | _ => true)
  let quad : List (Nat × Rat) := [(10, 100100), (40, 101600), (160, 125600), (320, 202400)]
  check "quadratic + constant offset detected" (
    match (classifyScaling quad).cls with | .superlinear _ | .mixedQuadratic _ => true | _ => false)

def main : IO Unit := do
  testExec
  testConfig
  testStats
  testProfile
  testScaling
  IO.println "\nALL TESTS PASSED!"
