import Cli
import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Git

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling Melpomene.Git

private def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

private def fmtFixed2 (hundredths : Nat) : String :=
  s!"{hundredths / 100}.{pad2 (hundredths % 100)}"

private def fmtMs (ns : Nat) : String :=
  s!"{fmtFixed2 (ns / 10000)} ms"

private def fmtSignedMs (ns : Int) : String :=
  let sign := if ns < 0 then "-" else "+"
  s!"{sign}{fmtMs ns.natAbs}"

private def fmtCountShort (n : Nat) : String :=
  if n >= 1000000000 then s!"{fmtFixed2 (n / 10000000)}B"
  else if n >= 1000000 then s!"{fmtFixed2 (n / 10000)}M"
  else if n >= 1000 then s!"{fmtFixed2 (n / 10)}K"
  else toString n

private def fmtBps (bps : Int) : String :=
  let sign := if bps < 0 then "-" else "+"
  s!"{sign}{fmtFixed2 bps.natAbs}%"

private def fmtCeil : AmdahlCeiling → String
  | .bound r => s!"<= {fmtFixed2 (r * 100).ceil.toNat}x"
  | .unbounded => "unbounded (100%)"
  | .unavailable reason => s!"n/a ({reason})"

private def jsonFloat (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr jn => Json.num jn
  | .inl _  => Json.null

private def ceilToJson : AmdahlCeiling → Json
  | .bound r       => jsonFloat (ratToFloat r)
  | .unbounded     => Json.str "unbounded"
  | .unavailable _ => Json.null

private inductive OutputFormat where
  | text | json
  deriving BEq, Inhabited

instance : ParseableType OutputFormat where
  name := "text|json"
  parse?
    | "text" => some .text
    | "json" => some .json
    | _      => none

instance : ParseableType ProfilerOpt where
  name := "auto|samply|perf|xctrace|python|none"
  parse?
    | "auto"    => some .auto
    | "samply"  => some .samply
    | "perf"    => some .perf
    | "xctrace" => some .xctrace
    | "python"  => some .python
    | "none"    => some .none
    | _         => Option.none

/-- Decimal percentage string (e.g. `"0.5"`, `"1.5"`, `"3"`) parsed to basis points (`50`, `150`, `300`). -/
private structure PercentBps where
  bps : Nat
  deriving BEq, Inhabited

private def parsePercentToBps (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then none
  else match t.splitOn "." with
    | [whole] => whole.toNat?.map (· * 100)
    | [whole, frac] =>
      match whole.toNat? with
      | none => none
      | some w =>
        if frac.isEmpty || !frac.all Char.isDigit then none
        else
          let padded := (frac ++ "00").take 2
          padded.toString.toNat?.map (fun f => w * 100 + f)
    | _ => none

instance : ParseableType PercentBps where
  name := "Percent"
  parse? s := (parsePercentToBps s).map PercentBps.mk

private def isJsonMode (p : Parsed) : Bool :=
  p.hasFlag "json" || (p.flag? "format" |>.map (·.as! OutputFormat == .json) |>.getD false)

private def cfgAnchorFor (p : Parsed) : String :=
  match p.flag? "config" |>.map (·.as! String) with
  | some cp => (System.FilePath.mk cp).parent.map (·.toString) |>.getD "."
  | none    => "."

private def loadCfgFor (p : Parsed) : IO (Except String Config) :=
  loadConfig (p.flag? "config" |>.map (·.as! String)) (cfgAnchorFor p)

private def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

private def meanNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else xs.foldl (· + ·) 0 / xs.size

private def fmtSymLoc (sym? : Option Symbol) (sid : Nat) : String :=
  match sym? with
  | none => s!"sym_{sid}"
  | some s =>
    match s.file, s.line with
    | some f, some l => s!"{s.name} ({f}:{l})"
    | some f, none   => s!"{s.name} ({f})"
    | none, _        => s.name

private def fmtHotPath (ir : ProfileIR) (frames : Array Nat) (ownerSid? : Option Nat) : String :=
  let names := frames.map fun fid => (ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}"
  if names.size <= 6 then
    String.intercalate " -> " names.toList
  else
    let anchor? := ownerSid?.bind fun osid => Id.run do
      let mut last : Option Nat := none
      for i in [0:frames.size] do
        if frames[i]! == osid then last := some i
      return last
    let (lo, hi) := match anchor? with
      | some idx =>
        let lo0 := if idx >= 2 then idx - 2 else 0
        let hi  := min names.size (lo0 + 6)
        let lo  := if hi >= 6 then hi - 6 else 0
        (lo, hi)
      | none => (names.size - 6, names.size)
    let core := (names.extract lo hi).toList
    let withPre := if lo > 0 then "..." :: core else core
    let withPost := if hi < names.size then withPre ++ ["..."] else withPre
    String.intercalate " -> " withPost

private def groupTopHotPaths (ir : ProfileIR) (maxPerOwner : Nat := 3) :
    Std.HashMap Nat (Array HotCallPath) × Array HotCallPath := Id.run do
  let mut byOwner : Std.HashMap Nat (Array HotCallPath) := {}
  let mut extPaths : Array HotCallPath := #[]
  for hp in computeHotCallPaths ir do
    match hp.ownerSid with
    | some sid =>
      let cur := byOwner.getD sid #[]
      if cur.size < maxPerOwner then
        byOwner := byOwner.insert sid (cur.push hp)
    | none =>
      if extPaths.size < maxPerOwner then
        extPaths := extPaths.push hp
  return (byOwner, extPaths)

private def hotPathToJson (ir : ProfileIR) (totCost : Nat) (hp : HotCallPath) : Json :=
  let frameNames := hp.frames.map fun fid => Json.str ((ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}")
  let shareBps := if totCost == 0 then 0 else (hp.costNs * 10000) / totCost
  Json.mkObj [("cost_ns", toJson hp.costNs), ("share_bps", toJson shareBps), ("frames", Json.arr frameNames)]

private def hasValidExe (argv : Array String) : Bool :=
  !argv.isEmpty && !argv[0]!.isEmpty

private def cfgLabelFor (p : Parsed) : String :=
  (p.flag? "config" |>.map (·.as! String)).getD "melpomene.toml"

private def parseOwnedPrefixes (p : Parsed) (cfg : Config) : List String :=
  match p.flag? "owned-prefix" |>.map (·.as! String) with
  | some s => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  | none   => cfg.ownedPrefixes

private def formatTargetTag (benchId? runtime? : Option String) (isJit : Bool := false) : String :=
  let base? := match benchId?, runtime? with
    | some b, some rt => some s!"{b}@{rt}"
    | some b, none    => some b
    | none, some rt   => some rt
    | none, none      => none
  match base?, isJit with
  | some s, true  => s!" [{s}, jit]"
  | some s, false => s!" [{s}]"
  | none, true    => " [jit]"
  | none, false   => ""

private def makePairTags (verb : String) (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) (isJit : Bool := false) : String × String × String :=
  match gitMeta? with
  | none =>
    let tag := formatTargetTag none runtime? isJit
    (s!"{verb}{tag}", "baseline", "candidate")
  | some (pair, benchId?) =>
    let bTag := formatTargetTag benchId? runtime? isJit
    (s!"{verb} {pair.baseLabel} vs {pair.candLabel}{bTag}",
     s!"baseline ({pair.baseLabel})",
     s!"candidate ({pair.candLabel})")

private def findBenchmark (cfg : Config) (cfgLabel bid : String) : Except String BenchmarkSpec :=
  match cfg.benchmarks.find? (·.id == bid) with
  | some b => .ok b
  | none =>
    let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
    .error s!"benchmark '{bid}' not found in {cfgLabel} (available: {if avail.isEmpty then "none" else avail})"

private def parseBlockParams (p : Parsed) (cfg : Config) : Except String (Nat × Nat) := do
  let blocks := (p.flag? "blocks" |>.map (·.as! Nat)).getD cfg.blocks
  let uMax := max 4 blocks
  let minWin := (p.flag? "min-win-blocks" |>.map (·.as! Nat)).getD (min uMax 32)
  if minWin > uMax then
    throw s!"--min-win-blocks ({minWin}) cannot exceed --blocks ({uMax})"
  return (uMax, minWin)

private def parseExplicitCmdPair (p : Parsed) (hasCompareFlags : Bool := false) :
    Except String (Option (Array String × Array String)) := do
  let cmdB? := p.flag? "cmd-base" |>.map (·.as! String)
  let cmdC? := p.flag? "cmd-cand" |>.map (·.as! String)
  if cmdB?.isNone && cmdC?.isNone then return none
  let allMode := hasCompareFlags && p.hasFlag "all"
  let noVerify := hasCompareFlags && p.hasFlag "no-verify"
  let hasGitFlags :=
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" || p.hasFlag "runtime" ||
    p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "no-build" ||
    p.hasFlag "no-share-caches" || allMode || noVerify
  if hasGitFlags then
    let flagList := if hasCompareFlags then "--base, --cand, --bench, --runtime, --all, --cmd, --input, --no-build, --no-share-caches, --no-verify"
                    else "--base, --cand, --bench, --runtime, --cmd, --input, --no-build, --no-share-caches"
    throw s!"--cmd-base/--cmd-cand cannot be combined with git-ref flags ({flagList})"
  let (some cmdB, some cmdC) := (cmdB?, cmdC?)
    | throw "--cmd-base and --cmd-cand must be provided together"
  let argvB := splitArgv cmdB
  let argvC := splitArgv cmdC
  if !hasValidExe argvB || !hasValidExe argvC then
    throw "--cmd-base and --cmd-cand must be non-empty commands"
  return some (argvB, argvC)

private def parseRuntimeFlag (p : Parsed) : Option String :=
  p.flag? "runtime" |>.map fun f => (f.as! String).trimAscii.toString

/-- Resolve a PEP 405 virtualenv entrypoint path (`<venv>/bin/python`) under `anchorDir` to an
    absolute path while preserving the symlink leaf so Python still discovers `pyvenv.cfg`. -/
private def resolveLocalVenvPath? (relExe anchorDir : String) : IO (Option String) := do
  let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
  let cand := base / relExe
  if !(← isExecutable cand.toString) then return none
  let some binDir := cand.parent | return none
  let some leaf := cand.fileName | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvRoot := binReal.parent | return none
  if !(← (venvRoot / "pyvenv.cfg").pathExists) then return none
  return some (binReal / leaf).toString

/-- Resolve a runtime identifier or `[runtimes]` alias (e.g. `"pypy"`, `"cpython3.15"`, or
    `".nox/bench-pypy/bin/python"`) to an executable. Bare names are verified in `PATH` and
    absolute paths via `isExecutable` up front; relative paths containing `'/'` are preserved
    so each worktree executes its own binary/venv (falling back to live PEP 405 venvs per
    worktree only when `shareCaches` is enabled and the worktree has no local executable). -/
def resolveRuntimeExe (rt : String) (aliases : List (String × String) := []) :
    IO (Except String String) := do
  let trimmed := rt.trimAscii.toString
  if trimmed.isEmpty then return .error "runtime cannot be empty"
  let target := (aliases.find? (·.1 == trimmed) |>.map Prod.snd).getD trimmed
  if target.contains '/' then
    if target.startsWith "/" then
      if !(← isExecutable target) then
        if target == trimmed then
          return .error s!"runtime '{trimmed}' is not an executable file"
        else
          return .error s!"runtime '{trimmed}' ('{target}') is not an executable file"
    return .ok target
  if let some bin ← findInPath target then return .ok bin
  if target.startsWith "cpython" then
    let suffix := (target.drop 7).toString
    let candidates := if suffix.isEmpty then ["python3", "python"] else ["python" ++ suffix]
    for cand in candidates do
      if let some bin ← findInPath cand then return .ok bin
    let tried := String.intercalate "' or '" candidates
    return .error s!"runtime '{trimmed}' (resolved as '{tried}') not found in PATH"
  if target == trimmed then return .error s!"runtime '{trimmed}' not found in PATH"
  return .error s!"runtime '{trimmed}' (aliased to '{target}') not found in PATH"

/-- Inspect a PEP 405 `pyvenv.cfg` file for JIT vs non-JIT implementation.
    `implementation` is authoritative (e.g. `CPython` -> `some false`, `PyPy` -> `some true`),
    preventing false positives from unrelated user/directory names in `home`. -/
private def pyvenvCfgJit? (cfgPath : System.FilePath) : IO (Option Bool) := do
  if !(← cfgPath.pathExists) then return none
  let text ← try IO.FS.readFile cfgPath catch _ => return none
  let mut impl? : Option String := none
  let mut baseExe? : Option String := none
  let mut home? : Option String := none
  for line in text.splitOn "\n" do
    match line.splitOn "=" with
    | k :: v :: vRest =>
      let key := k.trimAscii.toString.toLower
      let val := (String.intercalate "=" (v :: vRest)).trimAscii.toString
      if key == "implementation" then impl? := some val
      else if key == "base-executable" || key == "executable" then
        if baseExe?.isNone then baseExe? := some val
      else if key == "home" then home? := some val
    | _ => pure ()
  if let some impl := impl? then
    return some (runtimeLooksLikeJit impl)
  if let some be := baseExe? then
    if runtimeLooksLikeJit be then return some true
  if let some h := home? then
    -- Check only the trailing path components of `home` (e.g. `.../pypy-3.12/bin`), not ancestor user dirs.
    let hp : System.FilePath := ⟨h⟩
    let segs : List (Option String) := [
      hp.fileName,
      hp.parent.bind (·.fileName),
      (hp.parent.bind (·.parent)).bind (·.fileName)
    ]
    if segs.any fun s? => (s?.map runtimeLooksLikeJit).getD false then
      return some true
  return none

private def exePyvenvJit? (exePath : System.FilePath) : IO (Option Bool) := do
  let some binDir := exePath.parent | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvRoot := binReal.parent | return none
  pyvenvCfgJit? (venvRoot / "pyvenv.cfg")

/-- Classify whether a runtime target is a JIT runtime, honoring explicit `jit = true/false`,
    then inspecting the resolved executable (resolving bare names via `PATH`, canonical parent
    `pyvenv.cfg`, and symlink target `realPath`), falling back to `rtLabel?` for opaque wrappers. -/
def detectRuntimeIsJit (explicitJit? : Option Bool) (rtLabel? rtExe? : Option String)
    (anchorDir : String := ".") : IO Bool := do
  if let some j := explicitJit? then return j
  if let some exe := rtExe? then
    if runtimeLooksLikeJit exe then return true
    let exePath? : Option System.FilePath ←
      if exe.startsWith "/" then pure (some ⟨exe⟩)
      else if exe.contains '/' then
        let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
        pure (some (base / exe))
      else
        pure ((← findInPath exe).map System.FilePath.mk)
    if let some exePath := exePath? then
      if let some v := ← exePyvenvJit? exePath then return v
      let realExe? ← try pure (some (← IO.FS.realPath exePath)) catch _ => pure none
      if let some realExe := realExe? then
        if runtimeLooksLikeJit realExe.toString then return true
        if let some v := ← exePyvenvJit? realExe then return v
  if let some lbl := rtLabel? then
    if runtimeLooksLikeJit lbl then return true
  return false

/-- Validate `{runtime}` placeholder presence before resolving the runtime executable so
    misplaced `--runtime` flags report a placeholder error rather than a `PATH` lookup error. -/
private def resolveRuntimeInTokens (rawTokens : Array String) (runtimeName? : Option String)
    (explicitRuntime : Bool) (aliases : List (String × String) := [])
    (label : String := "benchmark") :
    IO (Except String (Array String × Option String × Option String)) := do
  let hasRuntime := rawTokens.any (·.contains "{runtime}")
  if hasRuntime then
    match runtimeName? with
    | none =>
      return .error s!"{label} command contains '\{runtime}' but neither --runtime nor runtimes is set"
    | some rt =>
      let trimmed := rt.trimAscii.toString
      match ← resolveRuntimeExe trimmed aliases with
      | .error e => return .error e
      | .ok exe  => return .ok (rawTokens.map (·.replace "{runtime}" exe), some trimmed, some exe)
  else
    if explicitRuntime then
      return .error s!"--runtime was specified but {label} command does not contain '\{runtime}'"
    return .ok (rawTokens, none, none)

private def resolveTemplateArgvIO (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) :
    IO (Except String (Array String × Option String × Option String)) := do
  let rawTokens := splitArgv cmdTemplate
  let (rtTokens, resolvedRt?, resolvedExe?) ←
    match ← resolveRuntimeInTokens rawTokens runtimeName? explicitRuntime aliases with
    | .ok x    => pure x
    | .error e => return .error e
  let hasPlaceholder := rtTokens.any (·.contains "{input}")
  let argv ←
    if hasPlaceholder then
      let val? := inputFlag?.orElse fun _ => if allowLastScale then scales.getLast? else none
      match val? with
      | some v => pure (rtTokens.map (·.replace "{input}" v))
      | none =>
        if allowLastScale then
          return .error "benchmark command contains '{input}' but neither --input nor scales is set"
        else
          return .error "--cmd contains '{input}' but --input was not set"
    else
      if inputFlag?.isSome then
        return .error "--input was specified but benchmark command does not contain '{input}'"
      pure rtTokens
  if !hasValidExe argv then
    return .error "benchmark command must be non-empty"
  return .ok (argv, resolvedRt?, resolvedExe?)

private def runDoctor (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let osRes ← execTimed #["uname", "-s"]
  let archRes ← execTimed #["uname", "-m"]
  let os := osRes.stdout.trimAscii.toString
  let arch := archRes.stdout.trimAscii.toString
  let tools := ["samply", "perf", "xctrace", "cargo", "python3", "git"]
  let mut found : Array String := #[]
  for t in tools do
    if (← findInPath t).isSome then found := found.push t
  let mut times : Array Nat := #[]
  for _ in [0:7] do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0x9e3779b97f4a7c15
    for i in [0:150000] do acc := (acc ^^^ UInt64.ofNat i) * 0xbf58476d1ce4e5b9
    if acc == 0 then IO.eprint ""
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  let sorted := times.qsort (· < ·)
  let med := sorted[sorted.size / 2]!
  let q1 := sorted[sorted.size / 4]!
  let q3 := sorted[(sorted.size * 3) / 4]!
  let iqrBps := if med == 0 then 0 else ((q3 - q1) * 10000) / med
  if jsonMode then
    IO.println <| (Json.mkObj [
      ("command", "doctor"), ("os", os), ("arch", arch),
      ("tools", toJson found), ("noise_median_ns", med), ("noise_iqr_bps", iqrBps)
    ]).pretty
  else
    IO.println s!"Melpomene Doctor ({os} {arch})"
    IO.println s!"  Tools: {String.intercalate ", " found.toList}"
    IO.println s!"  Compute noise floor: median {fmtMs med}, IQR {fmtFixed2 iqrBps}%"
  return 0

private def chooseProfileReps (wallNs : Nat) (singleShot : Bool) (profilerOpt : ProfilerOpt)
    (isPy : Bool) : Nat :=
  if singleShot || wallNs == 0 || wallNs >= 400000000 then 1
  else if profilerOpt == .python || (profilerOpt == .auto && isPy) then
    min 5 (max 1 (800000000 / wallNs))
  else if wallNs < 150000000 then 3
  else if wallNs < 300000000 then 2
  else 1

private def resolveCwdReal? : IO (Option String) := do
  try pure (some (← IO.FS.realPath (← IO.currentDir)).toString)
  catch _ => pure none

private def runDiagnose (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let profilePath? := p.flag? "profile" |>.map (·.as! String)
  let symsPath? := p.flag? "syms" |>.map (·.as! String)
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profilerOpt := profilerFlag?.getD .auto
  if symsPath?.isSome && profilePath?.isNone then
    IO.eprintln "error: --syms requires --profile <file>"
    return 1
  if profilePath?.isSome && profilerFlag?.isSome then
    IO.eprintln "error: --profiler cannot be combined with --profile"
    return 1
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let repsFlag? := p.flag? "reps" |>.map (·.as! Nat)
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  if repsFlag? == some 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  -- Only fall back to `melpomene.toml` default benchmark when not inspecting an offline `--profile`.
  let diagAnchor := cfgAnchorFor p
  let resolveDiagVenv (a : Array String) : IO (Array String) := do
    if !hasValidExe a || !a[0]!.contains '/' || a[0]!.startsWith "/" then return a
    if ← isExecutable a[0]! then return a
    match ← resolveLocalVenvPath? a[0]! diagAnchor with
    | some absExe => return a.set! 0 absExe
    | none        => return a
  let (cmdArgv, diagBenchId?, diagRuntime?, diagEnv) ← match cmdFlag? with
    | some c =>
      match ← resolveTemplateArgvIO c [] inputFlag? false runtimeFlag? runtimeFlag?.isSome cfg.runtimeAliases with
      | .ok (a, rt?, _) => pure (← resolveDiagVenv a, none, rt?, cfg.env.toArray)
      | .error e        => IO.eprintln s!"error: {e}"; return 1
    | none =>
      let benchOpt? ← match benchFlag? with
        | some bid =>
          match findBenchmark cfg (cfgLabelFor p) bid with
          | .ok b    => pure (some b)
          | .error e => IO.eprintln s!"error: {e}"; return 1
        | none => pure (if profilePath?.isNone then cfg.benchmarks.head? else none)
      match benchOpt? with
      | none =>
        if inputFlag?.isSome then
          IO.eprintln "error: --input requires --cmd or a benchmark with '{input}'"
          return 1
        if runtimeFlag?.isSome then
          IO.eprintln "error: --runtime requires --cmd or a benchmark with '{runtime}'"
          return 1
        pure (#[], none, none, cfg.env.toArray)
      | some b =>
        let chosenRt? := runtimeFlag?.orElse fun _ => b.runtimes.head?
        match ← resolveTemplateArgvIO b.command b.scales inputFlag? true chosenRt? runtimeFlag?.isSome cfg.runtimeAliases with
        | .ok (a, rt?, _) => pure (← resolveDiagVenv a, some b.id, rt?, (cfg.env ++ b.env).toArray)
        | .error e        => IO.eprintln s!"error: {e}"; return 1
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg) (← resolveCwdReal?).toList
  if !hasValidExe cmdArgv && profilePath?.isNone then
    IO.eprintln s!"error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in {cfgLabelFor p}"
    return 1
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  let mut steadyWallNs? : Option Nat := none
  let mut startupWallNs? : Option Nat := none
  let mut medExec? : Option ExecResult := none
  if !cmdArgv.isEmpty then
    match repsFlag? with
    | some 1 =>
      let res ← execTimed cmdArgv "" 120000 diagEnv #[] (timingPipe := true)
      if !res.succeeded then
        IO.eprintln s!"error: command failed {res.errSummary}"
        return 1
      medExec? := some res
    | some n =>
      let mut runs : Array ExecResult := Array.mkEmpty n
      let mut expectedSteady? : Option Bool := none
      for i in [0:n] do
        let res ← execTimed cmdArgv "" 120000 diagEnv #[] (timingPipe := true)
        if !res.succeeded then
          IO.eprintln s!"error: command failed on rep {i + 1}/{n} {res.errSummary}"
          return 1
        match expectedSteady? with
        | none => expectedSteady? := some res.steadyWallNs.isSome
        | some exp =>
          if res.steadyWallNs.isSome != exp then
            IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
            return 1
        runs := runs.push res
      let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
      medExec? := sorted[sorted.size / 2]?
    | none =>
      -- Warm up once to absorb cold-cache and macOS Gatekeeper stalls, then decide extra reps
      -- from the first post-warmup measurement (`r0`) rather than the cold warmup duration.
      let warm ← execTimed cmdArgv "" 120000 diagEnv #[] (timingPipe := true)
      if !warm.succeeded then
        IO.eprintln s!"error: command failed during warmup {warm.errSummary}"
        return 1
      let expectedSteady := warm.steadyWallNs.isSome
      let r0 ← execTimed cmdArgv "" 120000 diagEnv #[] (timingPipe := true)
      if !r0.succeeded then
        IO.eprintln s!"error: command failed on rep 1 {r0.errSummary}"
        return 1
      if r0.steadyWallNs.isSome != expectedSteady then
        IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
        return 1
      let mut runs : Array ExecResult := #[r0]
      if r0.wallNs <= 2000000000 then
        for i in [1:3] do
          let res ← execTimed cmdArgv "" 120000 diagEnv #[] (timingPipe := true)
          if !res.succeeded then
            IO.eprintln s!"error: command failed on rep {i + 1}/3 {res.errSummary}"
            return 1
          if res.steadyWallNs.isSome != expectedSteady then
            IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
            return 1
          runs := runs.push res
      let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
      medExec? := some ((sorted[sorted.size / 2]?).getD r0)
  if let some med := medExec? then
    bd := WallTimeBreakdown.fromExec med
    peakMem := med.peakMemBytes
    steadyWallNs? := med.steadyWallNs
    startupWallNs? := med.startupWallNs
  let mut prof? : Option ProfileIR := none
  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut profileSteadyScoped : Bool := false
  match profilePath? with
  | some fp =>
    match ← loadProfileFile fp isOwned symsPath? with
    | .ok ir   => prof? := some ir; profilerUsed := "file"
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | none =>
    if !cmdArgv.isEmpty && profilerOpt != .none then
      let profReps := chooseProfileReps bd.wallNs (repsFlag? == some 1) profilerOpt (isPythonCommand cmdArgv)
      match ← captureLiveProfileMulti cmdArgv isOwned profilerOpt profReps 120000 "" diagEnv none steadyWallNs?.isSome with
      | .captured backend ir note? _ steadyScoped =>
        prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
        let steadyNote? :=
          if steadyWallNs?.isSome then
            if steadyScoped then
              some "live profile scoped to steady-state [READY, DONE]"
            else
              some "live profile captures whole-process execution (startup/teardown included)"
          else none
        let notes := [note?, steadyNote?].filterMap id
        if !notes.isEmpty then profileNote? := some (String.intercalate "; " notes)
      | .unavailable reason          => profileNote? := some reason
      | .failed err                  => IO.eprintln s!"error: {err}"; return 1
  let cpuTotal := bd.userNs + bd.sysNs
  let wallCeilFor (totalCost cost : Nat) : AmdahlCeiling :=
    if profileSteadyScoped then .unavailable "steady-state profile (whole-process rusage)"
    else wallTimeAmdahlCeiling bd.wallNs cpuTotal totalCost cost
  let attr? := prof?.map fun ir =>
    let attr := computeOwnedAttribution ir
    let (pathsByOwner, extPaths) := groupTopHotPaths ir 3
    (ir, attr, pathsByOwner, extPaths)
  if jsonMode then
    let mut targetsJson : Array Json := #[]
    let mut extPathsJson : Array Json := #[]
    let mut extCost : Nat := 0
    let mut totCost : Nat := 0
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      extCost := attr.externalCost; totCost := attr.totalCost
      extPathsJson := extPaths.map (hotPathToJson ir attr.totalCost)
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let sym? := ir.symbols[sid]?
        let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallCeilFor attr.totalCost cost
        let shareBps := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
        let hps := (pathsByOwner.getD sid #[]).map (hotPathToJson ir attr.totalCost)
        let mut fields : List (String × Json) := [
          ("symbol", nm), ("attributed_ns", cost), ("share_bps", shareBps),
          ("on_cpu_amdahl", ceilToJson onCpu), ("wall_amdahl", ceilToJson wallC),
          ("hot_paths", Json.arr hps)
        ]
        if let some f := sym?.bind Symbol.file then fields := fields ++ [("file", Json.str f)]
        if let some l := sym?.bind Symbol.line then fields := fields ++ [("line", toJson l)]
        targetsJson := targetsJson.push (Json.mkObj fields)
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("profiler", profilerUsed),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem),
      ("owned_targets", Json.arr targetsJson), ("external_ns", extCost), ("total_profile_ns", totCost)
    ]
    if let some sNs := steadyWallNs? then
      fields := fields ++ [("timing_mode", Json.str "steady_state"), ("steady_wall_ns", toJson sNs)]
    if let some stNs := startupWallNs? then fields := fields ++ [("startup_wall_ns", toJson stNs)]
    if let some med := medExec? then
      if let some inst := med.instructions then fields := fields ++ [("instructions", toJson inst)]
      if let some cyc := med.cycles then fields := fields ++ [("cycles", toJson cyc)]
      if let some ipc := med.ipcX100 then
        fields := fields ++ [("ipc", Json.num ⟨(ipc : Int), 2⟩)]
      if let some pBps := med.pCoreShareBps then
        fields := fields ++ [("p_core_share_bps", toJson pBps)]
        if pBps < 9000 then
          fields := fields ++ [("p_core_warning", Json.str s!"P-core share {fmtFixed2 pBps}% (macOS may have scheduled run on E-cores)")]
    if let some bid := diagBenchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := diagRuntime? then fields := fields ++ [("runtime", Json.str rt)]
    if !extPathsJson.isEmpty then fields := fields ++ [("external_hot_paths", Json.arr extPathsJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    IO.println <| (Json.mkObj fields).pretty
  else
    IO.println s!"Melpomene Diagnose{formatTargetTag diagBenchId? diagRuntime?}"
    if bd.wallNs > 0 then
      IO.println s!"  Wall: {fmtMs bd.wallNs} (user {fmtMs bd.userNs}, sys {fmtMs bd.sysNs}, off-CPU >= {fmtMs bd.offCpuWaitNs}) | Peak RSS: {peakMem / 1024} KiB"
    if let some sNs := steadyWallNs? then
      let stPart := match startupWallNs? with | some st => s!" (startup {fmtMs st})" | none => ""
      IO.println s!"  Steady-state: {fmtMs sNs}{stPart}"
    if let some med := medExec? then
      match med.instructions, med.cycles, med.ipcX100 with
      | some inst, some cyc, some ipc =>
        let pPart := match med.pCoreShareBps with
          | some pBps =>
            let warn := if pBps < 9000 then " [E-core scheduling detected]" else ""
            s!" | P-core {fmtFixed2 pBps}%{warn}"
          | none => ""
        IO.println s!"  CPU: IPC {fmtFixed2 ipc}{pPart} ({fmtCountShort inst} inst, {fmtCountShort cyc} cyc)"
      | _, _, _ => pure ()
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      let srcTag := if profilerUsed == "file" then "" else s!" [{profilerUsed}]"
      IO.println s!"  Top Owned Hotspots{srcTag} (external={if attr.totalCost == 0 then 0 else (attr.externalCost * 100) / attr.totalCost}%):"
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallCeilFor attr.totalCost cost
        let pct := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
        IO.println s!"    {fmtSymLoc ir.symbols[sid]? sid}: {fmtFixed2 pct}% (wall {fmtCeil wallC}, on-CPU {fmtCeil onCpu})"
        for hp in (pathsByOwner.getD sid #[]).extract 0 2 do
          let pPct := if attr.totalCost == 0 then 0 else (hp.costNs * 10000) / attr.totalCost
          IO.println s!"      path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames (some sid)}"
      if attr.ownedCosts.isEmpty && !extPaths.isEmpty then
        IO.println "  Top External Call Paths (check owned_prefixes if unexpected):"
        for hp in extPaths.extract 0 3 do
          let pPct := if attr.totalCost == 0 then 0 else (hp.costNs * 10000) / attr.totalCost
          IO.println s!"    path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames none}"
  return 0

/-- Resolve `(config, projectAnchorDir, configLabel, buildAtRepoRoot)` for git-ref comparison:
    - With `--config <p>`: anchor to `<p>`'s parent dir when inside a git repo, else CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo, fall back to
      `<repoRoot>/melpomene.toml` anchored to `repoRoot`, or detect language/build at `repoRoot`
      while keeping command execution in CWD (`buildAtRepoRoot = true`). -/
private def loadCompareConfig (cfgOpt : Option String) : IO (Except String (Config × String × String × Bool)) := do
  let wrap (anchor label : String) (atRoot : Bool) (res : Except String Config) :=
    res.map fun cfg => (cfg, anchor, label, atRoot)
  match cfgOpt with
  | some p =>
    let parentDir := (System.FilePath.mk p).parent.map (·.toString) |>.getD "."
    let anchorDir ← match ← resolveRepo parentDir with | .ok _ => pure parentDir | .error _ => pure "."
    return wrap anchorDir p false (← loadConfig (some p) anchorDir)
  | none =>
    if ← System.FilePath.pathExists ⟨"melpomene.toml"⟩ then
      return wrap "." "melpomene.toml" false (← loadConfig none ".")
    match ← resolveRepo "." with
    | .error _ => return wrap "." "melpomene.toml" false (← loadConfig none ".")
    | .ok (repoRoot, _) =>
      let rootCfg := System.FilePath.mk repoRoot / "melpomene.toml"
      if ← rootCfg.pathExists then
        return wrap repoRoot rootCfg.toString false (← loadConfig (some rootCfg.toString) repoRoot)
      match ← loadConfig none "." with
      | .error e => return .error e
      | .ok localCfg =>
        if localCfg.language != "unknown" then return .ok (localCfg, ".", "melpomene.toml", false)
        else return wrap "." "melpomene.toml" true (← loadConfig none repoRoot)

private def makeGitJsonFields (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) : List (String × Json) :=
  let base := match gitMeta? with
    | none => []
    | some (pair, benchId?) =>
      [("base_ref", Json.str pair.baseRef), ("cand_ref", Json.str pair.candRef)] ++
      (match pair.baseSha? with | some s => [("base_sha", Json.str s)] | none => []) ++
      (match pair.candSha? with | some s => [("cand_sha", Json.str s)] | none => []) ++
      (match benchId? with | some b => [("benchmark_id", Json.str b)] | none => [])
  base ++ (match runtime? with | some rt => [("runtime", Json.str rt)] | none => [])

private def checkStdoutParity (resB resC : ExecResult) : Except String Unit :=
  if !resB.stdoutTruncated && !resC.stdoutTruncated && resB.stdoutBytes == resC.stdoutBytes then
    .ok ()
  else if resB.stdoutTruncated || resC.stdoutTruncated then
    .error "stdout truncated (>4 MiB)"
  else
    .error "stdout differs between baseline and candidate"

private def checkTimingModeParity (expected? : Option Bool) (resB resC : ExecResult) :
    Except String Bool :=
  let bSteady := resB.steadyWallNs.isSome
  let cSteady := resC.steadyWallNs.isSome
  if bSteady != cSteady then
    .error "timing protocol mismatch: baseline and candidate must both emit READY or neither"
  else match expected? with
    | some exp =>
      if bSteady != exp then
        .error "timing protocol mismatch: READY signal was inconsistent across runs"
      else .ok bSteady
    | none => .ok bSteady

/-- Run baseline and candidate in randomized order, short-circuiting on failure. -/
private def runRandomizedPair (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (baseTag candTag : String) (phase : String := "")
    (envB : Array (String × String) := #[]) (envC : Array (String × String) := #[]) :
    IO (Except String (ExecResult × ExecResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let c ← execTimed argvC cwdC 120000 envC #[] (timingPipe := true)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    let b ← execTimed argvB cwdB 120000 envB #[] (timingPipe := true)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    return .ok (b, c)
  else
    let b ← execTimed argvB cwdB 120000 envB #[] (timingPipe := true)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    let c ← execTimed argvC cwdC 120000 envC #[] (timingPipe := true)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    return .ok (b, c)

private def isKnownPythonTool (argv : Array String) : Bool :=
  match argv[0]? with
  | none => false
  | some exe =>
    let base := ((System.FilePath.mk exe).fileName.getD exe).toLower
    base == "pytest" || base == "pyright" || base == "mypy" || base == "virtue" ||
    base == "tox" || base == "nox" || base == "ruff" || base == "flake8" ||
    base == "coverage" || base == "trial" || base == "hypothesis"

private def isVenvEntrypointIn (argv : Array String) (cwdDir : String) : IO Bool := do
  match argv[0]? with
  | none => return false
  | some exe =>
    if exe.startsWith ".venv/bin/" || exe.contains "/.venv/bin/" ||
       exe.startsWith "venv/bin/" || exe.contains "/venv/bin/" then
      return true
    if exe.contains '/' then
      let exePath : System.FilePath :=
        if exe.startsWith "/" then ⟨exe⟩ else System.FilePath.mk cwdDir / exe
      if let some venvRoot := exePath.parent.bind (·.parent) then
        if ← (venvRoot / "pyvenv.cfg").pathExists then return true
    return false

private def dirHasPythonManifest (dir : String) : IO Bool := do
  let p : System.FilePath := ⟨dir⟩
  for mf in ["pyproject.toml", "uv.lock", "requirements.txt", "setup.py", "setup.cfg",
             "poetry.lock", "pdm.lock", "Pipfile.lock", ".python-version"] do
    if ← (p / mf).pathExists then return true
  return false

/-- True when `argv` or the repo worktree needs `PYTHONPATH` worktree isolation to prevent
    editable installs in a shared `.venv` from importing the live working tree instead of `rootDir`. -/
private def needsPythonWorktreeEnv (cfg : Config) (argv : Array String)
    (rootDir cwdDir : String) : IO Bool := do
  if cfg.language == "python" || isPythonCommand argv || isKnownPythonTool argv then return true
  if ← isVenvEntrypointIn argv cwdDir then return true
  if ← dirHasPythonManifest rootDir then return true
  if cwdDir != rootDir then return ← dirHasPythonManifest cwdDir
  return false

private def lastEnvVal? (env : Array (String × String)) (key : String) : Option String :=
  env.foldl (fun acc (k, v) => if k == key then some v else acc) none

private def mergeWorktreePyEnv (userEnv : Array (String × String)) (wtRoot wtCwd : String) :
    IO (Array (String × String)) := do
  let pyEnv ← pythonWorktreeEnv wtRoot wtCwd (lastEnvVal? userEnv "PYTHONPATH")
  return userEnv ++ pyEnv

private def resolvePairEnvs (cfg : Config) (argvB argvC : Array String)
    (gitMeta? : Option (GitRefPair × Option String))
    (extraEnv : Array (String × String) := #[]) :
    IO (Array (String × String) × Array (String × String)) := do
  let userEnv := cfg.env.toArray ++ extraEnv
  match gitMeta? with
  | none => return (userEnv, userEnv)
  | some (pair, _) =>
    let needB ← needsPythonWorktreeEnv cfg argvB pair.baseRoot pair.baseCwd
    let needC ← needsPythonWorktreeEnv cfg argvC pair.candRoot pair.candCwd
    if needB || needC then
      return (← mergeWorktreePyEnv userEnv pair.baseRoot pair.baseCwd,
              ← mergeWorktreePyEnv userEnv pair.candRoot pair.candCwd)
    return (userEnv, userEnv)

/-- Per-worktree PEP 405 virtualenv fallback for relative paths like `.nox/.../bin/python` or
    `.nox/.../bin/pytest`. Only runs when `shareCaches` is enabled and the worktree does not
    already contain the executable (after `build_cmd` and `.venv` sharing). Leaves `.venv/...`
    alone when a Python manifest exists so `linkPythonVenvIfCompatible` remains authoritative. -/
private def resolveWorktreeVenvArgv (argv : Array String) (wtCwd anchorDir : String)
    (shareCaches : Bool) : IO (Array String) := do
  if !shareCaches || !hasValidExe argv then return argv
  let exe := argv[0]!
  if !exe.contains '/' || exe.startsWith "/" then return argv
  let wtExe := (System.FilePath.mk wtCwd / exe).toString
  if ← isExecutable wtExe then return argv
  let stripped := if exe.startsWith "./" then (exe.drop 2).toString else exe
  if stripped.startsWith ".venv/" && (← dirHasPythonManifest anchorDir) then
    return argv
  match ← resolveLocalVenvPath? exe anchorDir with
  | some absExe => return argv.set! 0 absExe
  | none        => return argv

private def buildGitPair (buildArgv? : Option (Array String)) (pair : GitRefPair) (buildAtRoot : Bool)
    (env : Array (String × String) := #[]) :
    IO (Except String Unit) := do
  if let some bArgv := buildArgv? then
    let baseBuildCwd := if buildAtRoot then pair.baseRoot else pair.baseCwd
    let candBuildCwd := if buildAtRoot then pair.candRoot else pair.candCwd
    let bRes ← execTimed bArgv baseBuildCwd 300000 env
    if !bRes.succeeded then
      return .error s!"baseline ({pair.baseLabel}) build failed {bRes.errSummary}"
    if candBuildCwd != baseBuildCwd then
      let cRes ← execTimed bArgv candBuildCwd 300000 env
      if !cRes.succeeded then
        return .error s!"candidate ({pair.candLabel}) build failed {cRes.errSummary}"
  return .ok ()

private def resolveBuildArgv (cfg : Config) (noBuild : Bool) : Except String (Option (Array String)) := do
  if noBuild then return none
  match cfg.buildCmd with
  | none => return none
  | some bCmd =>
    let bArgv := splitArgv bCmd
    if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
    return some bArgv

private structure CompareCell where
  benchId?    : Option String
  runtime?    : Option String
  runtimeExe? : Option String
  argv        : Array String
  isJit       : Bool
  env         : Array (String × String) := #[]

private structure ResolvedVerifyGate where
  name      : String
  runtime?  : Option String
  command   : String
  argv      : Array String
  timeoutMs : Nat
  env       : Array (String × String) := #[]

private structure VerifyOutcome where
  name     : String
  runtime? : Option String
  command  : String
  passed   : Bool
  wallNs   : Nat
  error?   : Option String

private def verifyOutcomeToJson (v : VerifyOutcome) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str v.name), ("command", Json.str v.command),
    ("passed", Json.bool v.passed), ("wall_ns", toJson v.wallNs)
  ]
  Json.mkObj (base ++
    (match v.runtime? with | some rt => [("runtime", Json.str rt)] | none => []) ++
    (match v.error? with | some e => [("error", Json.str e)] | none => []))

private def checkVerifyExePreflight (gateName : String) (argv : Array String) : IO (Except String Unit) := do
  if !hasValidExe argv then
    return .error s!"verify gate '{gateName}': command must be non-empty"
  let exe := argv[0]!
  if !exe.contains '/' then
    if (← findInPath exe).isNone then
      return .error s!"verify gate '{gateName}': executable '{exe}' not found in PATH"
  else if exe.startsWith "/" then
    if !(← isExecutable exe) then
      return .error s!"verify gate '{gateName}': executable '{exe}' is not an executable file"
  return .ok ()

/-- Expand and pre-validate `[[verify]]` gates before creating git worktrees. Gates containing
    `{runtime}` expand once per distinct active runtime across `cells`. -/
private def expandVerifyGates (cfg : Config) (cells : Array CompareCell) :
    IO (Except String (Array ResolvedVerifyGate)) := do
  let mut activeRts : Array (String × String) := #[]
  for cell in cells do
    if let (some rt, some exe) := (cell.runtime?, cell.runtimeExe?) then
      if !activeRts.any (·.1 == rt) then
        activeRts := activeRts.push (rt, exe)
  let mut gates : Array ResolvedVerifyGate := Array.mkEmpty cfg.verify.length
  for v in cfg.verify do
    let vName := v.name.getD v.command
    let timeoutMs := (v.timeoutSeconds.getD 300) * 1000
    let vEnv := v.env.toArray
    let rawToks := splitArgv v.command
    if rawToks.any (·.contains "{runtime}") then
      if activeRts.isEmpty then
        return .error s!"[[verify]] entry '{vName}' contains '\{runtime}' but no active runtime is configured for this comparison"
      for (rt, exe) in activeRts do
        let expandedCmd := v.command.replace "{runtime}" rt
        let gName := match v.name with | some n => s!"{n}@{rt}" | none => expandedCmd
        let argv := rawToks.map (·.replace "{runtime}" exe)
        if let .error e := ← checkVerifyExePreflight gName argv then return .error e
        gates := gates.push {
          name := gName, runtime? := some rt,
          command := expandedCmd, argv, timeoutMs, env := vEnv
        }
    else
      if let .error e := ← checkVerifyExePreflight vName rawToks then return .error e
      gates := gates.push {
        name := vName, runtime? := none, command := v.command, argv := rawToks, timeoutMs, env := vEnv
      }
  return .ok gates

/-- Execute pre-expanded `[[verify]]` gates against the candidate working directory, preserving
    Python worktree isolation (`PYTHONPATH`) when needed. Returns all gate outcomes and the name
    of the first failing gate (if any). -/
private def runVerifyGates (cfg : Config) (gates : Array ResolvedVerifyGate) (pair : GitRefPair)
    (anchorDir : String) (shareCaches : Bool) :
    IO (Array VerifyOutcome × Option String) := do
  let mut outcomes : Array VerifyOutcome := Array.mkEmpty gates.size
  let mut firstFailed? : Option String := none
  for g in gates do
    let argv ← resolveWorktreeVenvArgv g.argv pair.candCwd anchorDir shareCaches
    let userEnv := cfg.env.toArray ++ g.env
    let needPy ← needsPythonWorktreeEnv cfg argv pair.candRoot pair.candCwd
    let env ←
      if needPy then mergeWorktreePyEnv userEnv pair.candRoot pair.candCwd
      else pure userEnv
    let res ← execTimed argv pair.candCwd g.timeoutMs env
    let err? := if res.succeeded then none else some res.errSummary
    outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, command := g.command,
                                passed := res.succeeded, wallNs := res.wallNs, error? := err? }
    if !res.succeeded && firstFailed?.isNone then
      firstFailed? := some g.name
  return (outcomes, firstFailed?)

private def printVerifyOutcomes (outcomes : Array VerifyOutcome) : IO Unit := do
  for v in outcomes do
    if v.passed then
      IO.println s!"  Verify [{v.name}]: PASS ({fmtMs v.wallNs})"
    else
      let eStr := v.error?.getD "failed"
      IO.println s!"  Verify [{v.name}]: FAIL ({fmtMs v.wallNs}) {eStr}"

private def expandBenchmarkCells (cfg : Config) (b : BenchmarkSpec)
    (inputFlag? runtimeFlag? : Option String) (anchorDir : String := ".") :
    IO (Except String (Array CompareCell)) := do
  let rtList : List (Option String) :=
    match runtimeFlag? with
    | some rt => [some rt]
    | none    => if b.runtimes.isEmpty then [none] else b.runtimes.map some
  let mut cells : Array CompareCell := Array.mkEmpty rtList.length
  for rt? in rtList do
    match ← resolveTemplateArgvIO b.command b.scales inputFlag? true rt? runtimeFlag?.isSome cfg.runtimeAliases with
    | .ok (argv, resolvedRt?, resolvedExe?) =>
      let isJit ← detectRuntimeIsJit b.jit resolvedRt? (resolvedExe?.orElse fun _ => argv[0]?) anchorDir
      cells := cells.push {
        benchId? := some b.id, runtime? := resolvedRt?, runtimeExe? := resolvedExe?,
        argv, isJit, env := b.env.toArray
      }
    | .error e =>
      let label := match rt? with | some rt => s!"{b.id}@{rt}" | none => b.id
      return .error s!"benchmark '{label}': {e}"
  return .ok cells

private def pCoreSkewWarning? (basePCore? candPCore? : Option Nat) : Option String :=
  match basePCore?, candPCore? with
  | some bp, some cp =>
    let diff := if bp >= cp then bp - cp else cp - bp
    if bp < 9000 || cp < 9000 || diff >= 500 then
      some s!"P-core share {fmtFixed2 bp}% -> {fmtFixed2 cp}% (macOS may have scheduled runs on E-cores)"
    else none
  | some bp, none =>
    if bp < 9000 then some s!"baseline P-core share {fmtFixed2 bp}% (macOS may have scheduled runs on E-cores)"
    else none
  | none, some cp =>
    if cp < 9000 then some s!"candidate P-core share {fmtFixed2 cp}% (macOS may have scheduled runs on E-cores)"
    else none
  | none, none => none

private def pCoreJsonFields (basePCore? candPCore? : Option Nat) (pCoreWarn? : Option String) :
    List (String × Json) :=
  (match basePCore? with | some bp => [("base_p_core_share_bps", toJson bp)] | none => []) ++
  (match candPCore? with | some cp => [("cand_p_core_share_bps", toJson cp)] | none => []) ++
  (match pCoreWarn? with | some w => [("p_core_warning", Json.str w)] | none => [])

private structure CompareOutcome where
  verdict          : Verdict
  blocksUsed       : Nat
  looksEvaluated   : Nat
  speedupBps       : Int
  baseMeanNs       : Nat := 0
  candMeanNs       : Nat := 0
  speedupCi?       : Option (Int × Int) := none
  basePeakMemBytes : Nat
  candPeakMemBytes : Nat
  memDeltaBps      : Int
  steadyState      : Bool := false
  baseStartupNs    : Nat := 0
  candStartupNs    : Nat := 0
  pCoreWarning?    : Option String := none
  reason?          : Option String
  headerPrefix     : String
  jsonFields       : List (String × Json)

private def CompareOutcome.jsonObj (o : CompareOutcome) : Json :=
  Json.mkObj o.jsonFields

private def printCompareOutcome (o : CompareOutcome) : IO Unit := do
  match o.verdict with
  | .parityMismatch =>
    let r := o.reason?.getD "stdout differs between baseline and candidate"
    IO.println s!"{o.headerPrefix} — Verdict: PARITY_MISMATCH ({r})"
  | _ =>
    let vLabel := match o.reason? with | some r => s!"{o.verdict.name} ({r})" | none => o.verdict.name
    let ciPart := match o.speedupCi? with
      | some (lo, hi) => s!", 95% CI [{fmtBps lo}, {fmtBps hi}]"
      | none          => ""
    let timingTag := if o.steadyState then s!" (steady-state; startup {fmtMs o.baseStartupNs} -> {fmtMs o.candStartupNs})" else ""
    IO.println s!"{o.headerPrefix} ({o.blocksUsed} blocks, {o.looksEvaluated} looks) — Verdict: {vLabel}"
    IO.println s!"  Wall: {fmtMs o.baseMeanNs} -> {fmtMs o.candMeanNs} ({fmtBps o.speedupBps}{ciPart}){timingTag} | Peak RSS: {o.basePeakMemBytes / 1024} KiB -> {o.candPeakMemBytes / 1024} KiB ({fmtBps o.memDeltaBps})"
    if let some w := o.pCoreWarning? then
      IO.println s!"  Warning: {w}"

private def resolveSingleGitTarget (p : Parsed) (cfg : Config) (cfgLabel subcmd : String)
    (anchorDir : String := ".") :
    IO (Except String CompareCell) := do
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  match p.flag? "cmd" |>.map (·.as! String) with
  | some c =>
    match ← resolveTemplateArgvIO c [] inputFlag? false runtimeFlag? runtimeFlag?.isSome cfg.runtimeAliases with
    | .error e => return .error e
    | .ok (argv, resolvedRt?, resolvedExe?) =>
      let isJit ← detectRuntimeIsJit none resolvedRt? (resolvedExe?.orElse fun _ => argv[0]?) anchorDir
      return .ok {
        benchId? := none, runtime? := resolvedRt?, runtimeExe? := resolvedExe?,
        argv, isJit
      }
  | none =>
    let b? ← match p.flag? "bench" |>.map (·.as! String) with
      | some bid =>
        match findBenchmark cfg cfgLabel bid with
        | .ok b    => pure (some b)
        | .error e => return .error e
      | none => pure cfg.benchmarks.head?
    match b? with
    | none => return .error s!"{subcmd} requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
    | some b =>
      let chosenRt? := runtimeFlag?.orElse fun _ => b.runtimes.head?
      match ← resolveTemplateArgvIO b.command b.scales inputFlag? true chosenRt? runtimeFlag?.isSome cfg.runtimeAliases with
      | .error e => return .error e
      | .ok (argv, resolvedRt?, resolvedExe?) =>
        let isJit ← detectRuntimeIsJit b.jit resolvedRt? (resolvedExe?.orElse fun _ => argv[0]?) anchorDir
        return .ok {
          benchId? := some b.id, runtime? := resolvedRt?, runtimeExe? := resolvedExe?,
          argv, isJit, env := b.env.toArray
        }

private def runPairedCompare (cfg : Config) (p : Parsed) (uMax0 minWin0 : Nat)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (batchK : PosNat := PosNat.one)
    (runtime? : Option String := none) (isJit : Bool := false)
    (extraEnv : Array (String × String) := #[]) :
    IO (Except String CompareOutcome) := do
  let (uMax, minWin) := effectiveBlockParams uMax0 minWin0 isJit
  let ropeBps := (p.flag? "rope" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.ropeBps
  let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
  let gitJsonFields := makeGitJsonFields gitMeta? runtime?
  let jitJsonFields : List (String × Json) :=
    (if isJit then [("jit", Json.bool true), ("min_win_blocks", toJson minWin)] else []) ++
    (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else [])
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" gitMeta? runtime? isJit

  let mkParityOutcome (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jitJsonFields
    { verdict := .parityMismatch, blocksUsed, looksEvaluated := 0, speedupBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, headerPrefix, jsonFields := fields }

  let plans := (buildLookPlan uMax minWin (batchK := batchK)).toArray
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastEv : LookEval := default
  let mut baseNs : Array Nat := Array.mkEmpty uMax
  let mut candNs : Array Nat := Array.mkEmpty uMax
  let mut baseMems : Array Nat := Array.mkEmpty uMax
  let mut candMems : Array Nat := Array.mkEmpty uMax
  let mut baseStartups : Array Nat := Array.mkEmpty uMax
  let mut candStartups : Array Nat := Array.mkEmpty uMax
  let mut basePCores : Array Nat := Array.mkEmpty uMax
  let mut candPCores : Array Nat := Array.mkEmpty uMax

  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv
  -- Discard randomized warmup pair(s) so OS page cache, .pyc bytecode cache, Gatekeeper, and CPU
  -- boost state stabilize symmetrically. Cross-invocation JIT variance is guarded by `minWin >= 32`;
  -- extra process-level warmup pairs run only on fast (< 500 ms) full-process JIT workloads.
  let (warmB0, warmC0) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB0 warmC0 then
    return .ok (mkParityOutcome reason 0)
  let useSteady ← match checkTimingModeParity none warmB0 warmC0 with
    | .ok s         => pure s
    | .error reason => return .ok (mkParityOutcome reason 0)
  if isJit && !useSteady && max warmB0.wallNs warmC0.wallNs < 500000000 then
    for _ in [0:2] do
      let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC with
        | .ok pair => pure pair
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmB warmC then
        return .ok (mkParityOutcome reason 0)
      if let .error reason := checkTimingModeParity (some useSteady) warmB warmC then
        return .ok (mkParityOutcome reason 0)

  for _ in [0:uMax] do
    let (resB, resC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity resB resC then
      return .ok (mkParityOutcome reason (baseNs.size + 1))
    if let .error reason := checkTimingModeParity (some useSteady) resB resC then
      return .ok (mkParityOutcome reason (baseNs.size + 1))
    baseNs := baseNs.push resB.effectiveWallNs
    candNs := candNs.push resC.effectiveWallNs
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes
    if useSteady then
      baseStartups := baseStartups.push (resB.startupWallNs.getD 0)
      candStartups := candStartups.push (resC.startupWallNs.getD 0)
    if let some bp := resB.pCoreShareBps then basePCores := basePCores.push bp
    if let some cp := resC.pCoreShareBps then candPCores := candPCores.push cp

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if baseNs.size >= plan.u then
        let ev := evalLook baseNs.toList candNs.toList plan ropeBps cfg.regBps
        lastEv := ev
        lookIdx := lookIdx + 1
        if let some v := earlyStopVerdict ev minWin floorBps then
          earlyDec? := some {
            verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := lookIdx,
            speedupBps := ev.speedupBps, rhoCorr := ev.rhoCorr,
            dfEff := ev.dfEff, driftBlocked := ev.driftBlocked
          }
          break

  let dec0 := match earlyDec? with
    | some d => d
    | none   => finalizeDecision lastEv lookIdx minWin
  let baseMeanNs := meanNat baseNs
  let candMeanNs := meanNat candNs
  let speedupCi? :=
    if dec0.driftBlocked || dec0.dfEff.isNone then none
    else speedupCi95Bps baseNs.toList candNs.toList
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let medBStart := medianNat baseStartups
  let medCStart := medianNat candStartups
  let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
  let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
  let pCoreWarn? := pCoreSkewWarning? basePCore? candPCore?
  let memDeltaBps : Int :=
    if medBMem == 0 then 0 else (((mkRat medCMem medBMem) - 1) * 10000).floor
  let verdict :=
    if (dec0.verdict == .dominantWin || dec0.verdict == .provisionalWin || dec0.verdict == .equivalent) &&
       memDeltaBps > (cfg.maxMemRegBps : Int) then .memRegression memDeltaBps
    else dec0.verdict
  let reasonOpt : Option String := match verdict with
    | .inconclusive r  => some r
    | .memRegression d => some s!"peak RSS increased by {fmtBps d}"
    | _                => none
  let steadyJsonFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", Json.str "steady_state"),
       ("base_startup_ns", toJson medBStart), ("cand_startup_ns", toJson medCStart)]
    else []
  let pCoreFields := pCoreJsonFields basePCore? candPCore? pCoreWarn?
  let ciJsonFields : List (String × Json) := match speedupCi? with
    | some (lo, hi) => [("speedup_ci_low_bps", toJson lo), ("speedup_ci_high_bps", toJson hi)]
    | none          => []
  let baseFields : List (String × Json) := [
    ("command", "compare"), ("verdict", verdict.name),
    ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
    ("base_mean_ns", baseMeanNs), ("cand_mean_ns", candMeanNs),
    ("speedup_bps", dec0.speedupBps), ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
    ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
    ("drift_blocked", dec0.driftBlocked),
    ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps)
  ]
  let fields := baseFields ++ ciJsonFields ++ pCoreFields ++ gitJsonFields ++ jitJsonFields ++ steadyJsonFields ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    speedupBps := dec0.speedupBps, baseMeanNs, candMeanNs, speedupCi?,
    basePeakMemBytes := medBMem, candPeakMemBytes := medCMem,
    memDeltaBps, steadyState := useSteady, baseStartupNs := medBStart, candStartupNs := medCStart,
    pCoreWarning? := pCoreWarn?, reason? := reasonOpt, headerPrefix, jsonFields := fields
  }

private def runCompare (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let allMode := p.hasFlag "all"
  match parseExplicitCmdPair p (hasCompareFlags := true) with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB, argvC)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let (uMax, minWin) ← match parseBlockParams p cfg with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let isJitB ← detectRuntimeIsJit none none argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none argvC[0]? "."
    match ← runPairedCompare cfg p uMax minWin argvB "" argvC "" none (isJit := isJitB || isJitC) with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o =>
      if jsonMode then IO.println o.jsonObj.pretty else printCompareOutcome o
      return o.verdict.exitCode
  | .ok none => pure ()

  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let (uMax, minWin) ← match parseBlockParams p cfg with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if allMode && (p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "runtime") then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, --input, or --runtime"
    return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let runVerify := !p.hasFlag "no-verify" && !cfg.verify.isEmpty
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  -- Expand all benchmark × runtime cells and `[[verify]]` gates up front so config or missing-tool
  -- errors fail closed before git worktree creation.
  let (isSuite, cells) : Bool × Array CompareCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
        return 1
      let mut allCells : Array CompareCell := #[]
      for b in cfg.benchmarks do
        match ← expandBenchmarkCells cfg b none none anchorDir with
        | .ok cs   => allCells := allCells ++ cs
        | .error e => IO.eprintln s!"error: {e}"; return 1
      pure (true, allCells)
    else
      match p.flag? "cmd" |>.map (·.as! String) with
      | some _ =>
        match ← resolveSingleGitTarget p cfg cfgLabel "compare" anchorDir with
        | .ok c    => pure (false, #[c])
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        let b ← match p.flag? "bench" |>.map (·.as! String) with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok x    => pure x
            | .error e => IO.eprintln s!"error: {e}"; return 1
          | none =>
            match cfg.benchmarks.head? with
            | some x => pure x
            | none =>
              IO.eprintln s!"error: compare requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
              return 1
        let inputFlag? := p.flag? "input" |>.map (·.as! String)
        let runtimeFlag? := parseRuntimeFlag p
        match ← expandBenchmarkCells cfg b inputFlag? runtimeFlag? anchorDir with
        | .ok cs   => pure (cs.size > 1, cs)
        | .error e => IO.eprintln s!"error: {e}"; return 1

  let verifyGates ←
    if runVerify then
      match ← expandVerifyGates cfg cells with
      | .ok gs   => pure gs
      | .error e => IO.eprintln s!"error: {e}"; return 1
    else pure #[]

  match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray then
      return .error e
    if isSuite then
      let batchK : PosNat := ⟨max 1 cells.size, by omega⟩
      let mut outcomes : Array CompareOutcome := Array.mkEmpty cells.size
      for cell in cells do
        let argvB ← resolveWorktreeVenvArgv cell.argv pair.baseCwd anchorDir shareCaches
        let argvC ← resolveWorktreeVenvArgv cell.argv pair.candCwd anchorDir shareCaches
        match ← runPairedCompare cfg p uMax minWin argvB pair.baseCwd argvC pair.candCwd
            (some (pair, cell.benchId?)) batchK cell.runtime? cell.isJit cell.env with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := match cell.benchId?, cell.runtime? with
            | some b, some rt => s!"{b}@{rt}" | some b, none => b | _, _ => "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let perfVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
      -- Skip `[[verify]]` when performance/parity already failed (exitCode != 0) to avoid spending
      -- test time on already-rejected candidates.
      let (verifyOutcomes, failedGate?) ←
        if runVerify && perfVerdict.exitCode == 0 then runVerifyGates cfg verifyGates pair anchorDir shareCaches
        else pure (#[], none)
      let suiteVerdict := applyVerifyGate perfVerdict failedGate?
      let suiteReason? : Option String := match suiteVerdict with
        | .inconclusive r  => some r
        | .memRegression b => some s!"max peak RSS increased by {fmtBps b}"
        | .parityMismatch  => some "one or more benchmarks failed parity"
        | .verifyFailed g  => some s!"verification gate '{g}' failed"
        | _                => none
      if jsonMode then
        let extra : List (String × Json) :=
          (if suiteVerdict != perfVerdict then [("perf_verdict", Json.str perfVerdict.name)] else []) ++
          (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else []) ++
          (match suiteVerdict with | .memRegression b => [("mem_delta_bps", toJson b)] | _ => []) ++
          (match suiteReason? with | some r => [("reason", Json.str r)] | none => []) ++
          (if !verifyOutcomes.isEmpty then [("verify", Json.arr (verifyOutcomes.map verifyOutcomeToJson))] else [])
        let fields := [
          ("command", Json.str "compare"), ("suite", Json.bool true),
          ("verdict", Json.str suiteVerdict.name),
          ("benchmarks", Json.arr (outcomes.map CompareOutcome.jsonObj))
        ] ++ makeGitJsonFields (some (pair, none)) ++ extra
        IO.println <| (Json.mkObj fields).pretty
      else
        for o in outcomes do printCompareOutcome o
        printVerifyOutcomes verifyOutcomes
        let reasonStr := match suiteReason? with | some r => s!" ({r})" | none => ""
        let cellWord := if outcomes.size == 1 then "cell" else "cells"
        IO.println s!"Suite Verdict ({outcomes.size} {cellWord}): {suiteVerdict.name}{reasonStr}"
      return .ok suiteVerdict.exitCode
    else
      let some cell := cells[0]? | return .error "no benchmark cell to compare"
      let argvB ← resolveWorktreeVenvArgv cell.argv pair.baseCwd anchorDir shareCaches
      let argvC ← resolveWorktreeVenvArgv cell.argv pair.candCwd anchorDir shareCaches
      match ← runPairedCompare cfg p uMax minWin argvB pair.baseCwd argvC pair.candCwd
          (some (pair, cell.benchId?)) PosNat.one cell.runtime? cell.isJit cell.env with
      | .error e => return .error e
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then runVerifyGates cfg verifyGates pair anchorDir shareCaches
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        if jsonMode then
          let body := o.jsonFields.filter fun (k, _) => k != "command" && k != "verdict" && k != "reason"
          let updatedFields :=
            [("command", Json.str "compare"), ("verdict", Json.str finalVerdict.name)] ++
            (if finalVerdict != o.verdict then [("perf_verdict", Json.str o.verdict.name)] else []) ++
            body ++
            (match finalReason? with | some r => [("reason", Json.str r)] | none => []) ++
            (if !verifyOutcomes.isEmpty then [("verify", Json.arr (verifyOutcomes.map verifyOutcomeToJson))] else [])
          IO.println <| (Json.mkObj updatedFields).pretty
        else
          printCompareOutcome { o with verdict := finalVerdict, reason? := finalReason? }
          printVerifyOutcomes verifyOutcomes
        return .ok finalVerdict.exitCode
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def fmtMcKenneySym (e : McKenneyEntry) : String :=
  match e.file with | some f => s!"{e.symbol} ({f})" | none => e.symbol

private def mcKenneyEntryToJson (e : McKenneyEntry) : Json :=
  let base : List (String × Json) := [
    ("symbol", e.symbol), ("cost_a", e.costA), ("cost_b", e.costB), ("delta", e.delta)
  ]
  Json.mkObj (match e.file with | some f => base ++ [("file", Json.str f)] | none => base)

private def runPairedProbe (cfg : Config) (p : Parsed) (reps : Nat) (profilerOpt : ProfilerOpt)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (runtime? : Option String := none)
    (extraEnv : Array (String × String) := #[]) :
    IO (Except String UInt32) := do
  let jsonMode := isJsonMode p
  let gitJsonFields := makeGitJsonFields gitMeta? runtime?
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta? runtime?
  let ownedPrefixes := parseOwnedPrefixes p cfg
  let cwdReal? ← resolveCwdReal?
  let baseRoots := match gitMeta? with
    | some (pair, _) => [pair.baseCwd, pair.baseRoot]
    | none           => cwdReal?.toList
  let candRoots := match gitMeta? with
    | some (pair, _) => [pair.candCwd, pair.candRoot]
    | none           => cwdReal?.toList
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots
  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv

  let emitParityMismatch (reason : String) : IO UInt32 := do
    if jsonMode then
      let fields := [("command", Json.str "probe"), ("verdict", Json.str Verdict.parityMismatch.name),
                     ("reason", Json.str reason)] ++ gitJsonFields
      IO.println <| (Json.mkObj fields).pretty
    else
      IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})"
    return Verdict.parityMismatch.exitCode

  let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB warmC then
    return .ok (← emitParityMismatch reason)
  let useSteady ← match checkTimingModeParity none warmB warmC with
    | .ok s         => pure s
    | .error reason => return .ok (← emitParityMismatch reason)

  let mut baseWalls : Array Nat := Array.mkEmpty reps
  let mut candWalls : Array Nat := Array.mkEmpty reps
  let mut baseFullWalls : Array Nat := Array.mkEmpty reps
  let mut candFullWalls : Array Nat := Array.mkEmpty reps
  let mut baseStartups : Array Nat := Array.mkEmpty reps
  let mut candStartups : Array Nat := Array.mkEmpty reps
  let mut basePCores : Array Nat := Array.mkEmpty reps
  let mut candPCores : Array Nat := Array.mkEmpty reps
  let mut baseMems : Array Nat := Array.mkEmpty reps
  let mut candMems : Array Nat := Array.mkEmpty reps
  for _ in [0:reps] do
    let (resB, resC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity resB resC then
      return .ok (← emitParityMismatch reason)
    if let .error reason := checkTimingModeParity (some useSteady) resB resC then
      return .ok (← emitParityMismatch reason)
    baseWalls := baseWalls.push resB.effectiveWallNs
    candWalls := candWalls.push resC.effectiveWallNs
    baseFullWalls := baseFullWalls.push resB.wallNs
    candFullWalls := candFullWalls.push resC.wallNs
    if useSteady then
      baseStartups := baseStartups.push (resB.startupWallNs.getD 0)
      candStartups := candStartups.push (resC.startupWallNs.getD 0)
    if let some bp := resB.pCoreShareBps then basePCores := basePCores.push bp
    if let some cp := resC.pCoreShareBps then candPCores := candPCores.push cp
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes

  let medBWall := medianNat baseWalls
  let medCWall := medianNat candWalls
  let medBFull := medianNat baseFullWalls
  let medCFull := medianNat candFullWalls
  let medBStart := medianNat baseStartups
  let medCStart := medianNat candStartups
  let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
  let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
  let pCoreWarn? := pCoreSkewWarning? basePCore? candPCore?
  let speedupBps : Int :=
    if medBWall == 0 then 0 else ((1 - mkRat medCWall medBWall) * 10000).floor
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let memDeltaBps : Int :=
    if medBMem == 0 then 0 else (((mkRat medCMem medBMem) - 1) * 10000).floor

  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut diffs? : Option (Array McKenneyEntry × Int) := none
  if profilerOpt != .none then
    let profReps := chooseProfileReps (max medBFull medCFull) (reps == 1) profilerOpt
      (isPythonCommand argvB || isPythonCommand argvC)
    match ← captureLiveProfileMulti argvB isOwnedB profilerOpt profReps 120000 cwdB envB none useSteady with
    | .unavailable reason => profileNote? := some reason
    | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
    | .captured pB irB nB pyLock? scopedB =>
      -- Lock candidate capture to the same backend `pB`, Python sub-backend `pyLock?`, and `profReps`.
      -- In `auto` mode, degrade candidate capture failures to a note rather than discarding timings.
      match ← captureLiveProfileMulti argvC isOwnedC pB profReps 120000 cwdC envC pyLock? useSteady with
      | .unavailable reason => profileNote? := some s!"{candTag} profile unavailable: {reason}"
      | .failed err =>
        if profilerOpt == .auto then
          profileNote? := some s!"{candTag} profile capture skipped ({pB.asStr}): {err}"
        else
          return .error s!"{candTag} profile capture failed: {err}"
      | .captured _ irC nC _ scopedC =>
        profilerUsed := pB.asStr
        let steadyNote? :=
          if useSteady then
            if scopedB && scopedC then
              some "live profile scoped to steady-state [READY, DONE]"
            else if scopedB != scopedC then
              some "live profile steady-state scoping differed between baseline and candidate"
            else
              some "live profile captures whole-process execution (startup/teardown included)"
          else none
        let notes := [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·), steadyNote?].filterMap id
        if !notes.isEmpty then profileNote? := some (String.intercalate "; " notes)
        let rootB? := gitMeta?.map (·.1.baseRoot) <|> (if cwdB.isEmpty then none else some cwdB)
        let rootC? := gitMeta?.map (·.1.candRoot) <|> (if cwdC.isEmpty then none else some cwdC)
        diffs? := some (diffOwnedProfiles irB irC rootB? rootC?)

  if jsonMode then
    let coreFields : List (String × Json) := [
      ("command", "probe"), ("reps", reps),
      ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall), ("speedup_bps", speedupBps),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("profiler", profilerUsed)
    ]
    let steadyFields : List (String × Json) :=
      if useSteady then
        [("timing_mode", "steady_state"),
         ("base_startup_ns", medBStart), ("cand_startup_ns", medCStart),
         ("base_full_wall_ns", medBFull), ("cand_full_wall_ns", medCFull)]
      else []
    let mut fields : List (String × Json) :=
      coreFields ++ steadyFields ++ pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    if let some (diffs, totDelta) := diffs? then
      let arr := diffs.map mcKenneyEntryToJson
      fields := fields ++ [("total_delta_ns", toJson totDelta), ("diffs", Json.arr arr)]
    IO.println <| (Json.mkObj fields).pretty
  else
    let timingTag := if useSteady then s!" (steady-state; startup {fmtMs medBStart} -> {fmtMs medCStart})" else ""
    IO.println s!"{headerPrefix} ({reps} reps)"
    IO.println s!"  Wall: {fmtMs medBWall} -> {fmtMs medCWall} ({fmtBps speedupBps}){timingTag} | Peak RSS: {medBMem / 1024} KiB -> {medCMem / 1024} KiB ({fmtBps memDeltaBps})"
    if let some w := pCoreWarn? then
      IO.println s!"  Warning: {w}"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (diffs, totDelta) := diffs? then
      IO.println s!"  Owned-Code McKenney Diff [{profilerUsed}] (total delta = {fmtSignedMs totDelta}):"
      for e in diffs.extract 0 15 do
        IO.println s!"    {fmtMcKenneySym e}: {fmtSignedMs e.delta} ({fmtMs e.costA} -> {fmtMs e.costB})"
  return .ok 0

private def runProbe (p : Parsed) : IO UInt32 := do
  let reps := (p.flag? "reps" |>.map (·.as! Nat)).getD 3
  if reps == 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  let profilerOpt := (p.flag? "profiler" |>.map (·.as! ProfilerOpt)).getD .auto
  match parseExplicitCmdPair p with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB, argvC)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    match ← runPairedProbe cfg p reps profilerOpt argvB "" argvC "" none with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let cell ← match ← resolveSingleGitTarget p cfg cfgLabel "probe" anchorDir with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray then
      return .error e
    let argvB ← resolveWorktreeVenvArgv cell.argv pair.baseCwd anchorDir shareCaches
    let argvC ← resolveWorktreeVenvArgv cell.argv pair.candCwd anchorDir shareCaches
    runPairedProbe cfg p reps profilerOpt argvB pair.baseCwd argvC pair.candCwd
      (some (pair, cell.benchId?)) cell.runtime? cell.env
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def runDiffProfiles (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg) (← resolveCwdReal?).toList
  let pA := (p.positionalArg! "profileA").as! String
  let pB := (p.positionalArg! "profileB").as! String
  let irA ← match ← loadProfileFile pA isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
  let irB ← match ← loadProfileFile pB isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
  let (diffs, totDelta) := diffOwnedProfiles irA irB
  if jsonMode then
    let arr := diffs.map mcKenneyEntryToJson
    IO.println <| (Json.mkObj [("command", "diff-profiles"), ("total_delta", totDelta), ("diffs", Json.arr arr)]).pretty
  else
    IO.println s!"Owned-Code McKenney Profile Diff (total delta = {totDelta} ns):"
    for e in diffs.extract 0 15 do
      IO.println s!"  {fmtMcKenneySym e}: {e.delta} ns ({e.costA} -> {e.costB})"
  return 0

private def runScale (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  let scaleAnchor := cfgAnchorFor p
  let (benchId?, cmd, defaultScales, defaultRts, scaleEnv) ← match cmdFlag? with
    | some c => pure (none, c, ([] : List String), ([] : List String), cfg.env.toArray)
    | none =>
      match benchFlag? with
      | some bid =>
        match findBenchmark cfg (cfgLabelFor p) bid with
        | .ok b    => pure (some b.id, b.command, b.scales, b.runtimes, (cfg.env ++ b.env).toArray)
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        match cfg.benchmarks.head? with
        | some b => pure (some b.id, b.command, b.scales, b.runtimes, (cfg.env ++ b.env).toArray)
        | none   => pure (none, "", ([] : List String), ([] : List String), cfg.env.toArray)
  let scales : List String := match p.flag? "scales" |>.map (·.as! String) with
    | some (s : String) => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    | none              => defaultScales
  let rawToks0 := splitArgv cmd
  if !hasValidExe rawToks0 then
    IO.eprintln "error: scale requires --cmd <template with {input}> (or --bench) and --scales n1,n2,n3,... (at least 3)"
    return 1
  let chosenRt? := runtimeFlag?.orElse fun _ => defaultRts.head?
  let (rawToks1, resolvedRt?, _) ← match ← resolveRuntimeInTokens rawToks0 chosenRt? runtimeFlag?.isSome
      cfg.runtimeAliases "scale" with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let rawToks ←
    if hasValidExe rawToks1 && rawToks1[0]!.contains '/' && !rawToks1[0]!.startsWith "/" &&
       !(← isExecutable rawToks1[0]!) then
      match ← resolveLocalVenvPath? rawToks1[0]! scaleAnchor with
      | some absExe => pure (rawToks1.set! 0 absExe)
      | none        => pure rawToks1
    else pure rawToks1
  if !hasValidExe rawToks || !rawToks.any (·.contains "{input}") || scales.length < 3 then
    IO.eprintln "error: scale requires --cmd <template with {input}> (or --bench) and --scales n1,n2,n3,... (at least 3)"
    return 1
  let mut parsedScales : Array (Nat × String) := Array.mkEmpty scales.length
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    parsedScales := parsedScales.push (n, s)
  -- Discard one warmup run at the first scale so freshly built binaries start warm.
  let mut expectedSteady? : Option Bool := none
  if let some (n0, s0) := parsedScales[0]? then
    let warmRes ← execTimed (rawToks.map (·.replace "{input}" s0)) "" 120000 scaleEnv #[] (timingPipe := true)
    if !warmRes.succeeded then
      IO.eprintln s!"error: scale command failed during warmup at N={n0} {warmRes.errSummary}"
      return 1
    expectedSteady? := some warmRes.steadyWallNs.isSome
  let mut pts : Array (Nat × Rat) := Array.mkEmpty parsedScales.size
  let mut obsJson : Array Json := Array.mkEmpty parsedScales.size
  for (n, s) in parsedScales do
    let argv := rawToks.map (·.replace "{input}" s)
    let mut reps : Array Nat := Array.mkEmpty 3
    for _ in [0:3] do
      let res ← execTimed argv "" 120000 scaleEnv #[] (timingPipe := true)
      if !res.succeeded then
        IO.eprintln s!"error: scale command failed at N={n} {res.errSummary}"
        return 1
      let curSteady := res.steadyWallNs.isSome
      match expectedSteady? with
      | some exp =>
        if curSteady != exp then
          IO.eprintln s!"error: scale timing protocol mismatch at N={n}: READY signal was inconsistent across runs"
          return 1
      | none => expectedSteady? := some curSteady
      reps := reps.push res.effectiveWallNs
    let med := medianNat reps
    pts := pts.push (n, (med : Rat))
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let useSteady := expectedSteady? == some true
  let diag := classifyScaling pts.toList
  if jsonMode then
    let mut fields : List (String × Json) := [
      ("command", "scale"), ("classification", diag.cls.toString),
      ("quad_share_bps", diag.quadShareBps), ("observations", Json.arr obsJson)
    ]
    if useSteady then fields := fields ++ [("timing_mode", Json.str "steady_state")]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := resolvedRt? then fields := fields ++ [("runtime", Json.str rt)]
    IO.println <| (Json.mkObj fields).pretty
  else
    let stTag := if useSteady then " (steady-state)" else ""
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt?}{stTag}: {diag.cls.toString}"
    for (n, t) in pts do IO.println s!"  N={n}: {fmtMs t.floor.toNat}"
  return 0

private def doctorCmd : Cmd := `[Cli|
  doctor VIA runDoctor;
  "Inspect system environment, installed profilers, and compute noise floor."
  FLAGS:
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
]

private def diagnoseCmd : Cmd := `[Cli|
  diagnose VIA runDiagnose;
  "Measure wall-time breakdown and attribute hotspots to owned code with Amdahl ceilings."
  FLAGS:
    cmd : String;            "Command to execute and profile."
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;        "Runtime executable or alias to substitute for {runtime}."
    input : String;          "Value to substitute for {input} in benchmark command."
    reps : Nat;              "Timing repetitions (default: warmup + 3; pass 1 for single-shot)."
    profile : String;        "Offline profile file (.folded, .json, .json.gz, or perf script)."
    syms : String;           "Explicit .syms.json sidecar for a Firefox Profiler JSON profile."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, python, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def compareCmd : Cmd := `[Cli|
  compare VIA runCompare;
  "Compare baseline vs candidate (defaults to git HEAD vs WORKTREE via melpomene.toml, or explicit --cmd-base/--cmd-cand)."
  FLAGS:
    base : String;               "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;               "Candidate git ref (default: WORKTREE)."
    bench : String;              "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;            "Single runtime executable or alias to compare (overrides runtimes matrix)."
    all;                         "Compare every [[benchmarks]] x runtimes cell from melpomene.toml."
    cmd : String;                "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;              "Value to substitute for {input} in benchmark command."
    "no-build";                  "Skip build_cmd in git-ref comparison mode."
    "no-share-caches";           "Disable sharing/cloning .lake/packages and .venv into temp worktrees."
    "no-verify";                 "Skip [[verify]] post-compare gates."
    "cmd-base" : String;         "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;         "Explicit candidate command (bypasses git-ref mode)."
    blocks : Nat;                "Maximum number of paired blocks."
    "min-win-blocks" : Nat;      "Minimum blocks before certifying a win."
    rope : PercentBps;           "Region of practical equivalence (percent, e.g. 1.0)."
    "layout-floor" : PercentBps; "Minimum speedup floor for DOMINANT_WIN (percent)."
    format : OutputFormat;       "Output format (text or json)."
    json;                        "Shorthand for --format json."
    config : String;             "Path to melpomene.toml."
]

private def probeCmd : Cmd := `[Cli|
  probe VIA runProbe;
  "Fast timing + live owned-code McKenney profile diff (HEAD vs WORKTREE or explicit commands)."
  FLAGS:
    base : String;           "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;           "Candidate git ref (default: WORKTREE)."
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;        "Runtime executable or alias to substitute for {runtime}."
    cmd : String;            "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;          "Value to substitute for {input} in benchmark command."
    "no-build";              "Skip build_cmd in git-ref mode."
    "no-share-caches";       "Disable sharing/cloning .lake/packages and .venv into temp worktrees."
    "cmd-base" : String;     "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;     "Explicit candidate command (bypasses git-ref mode)."
    reps : Nat;              "Paired timing repetitions after warmup (default: 3)."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, python, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def diffProfilesCmd : Cmd := `[Cli|
  "diff-profiles" VIA runDiffProfiles;
  "Compute exact owned-code McKenney delta between two profiles."
  FLAGS:
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
  ARGS:
    profileA : String; "Baseline profile path."
    profileB : String; "Candidate profile path."
]

private def scaleCmd : Cmd := `[Cli|
  scale VIA runScale;
  "Classify empirical runtime scaling across input sizes (offset-invariant)."
  FLAGS:
    cmd : String;          "Command template containing {input}."
    bench : String;        "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;      "Runtime executable or alias to substitute for {runtime}."
    scales : String;       "Comma-separated natural-number input sizes (at least 3)."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
]

private def runRoot (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 0

private def shortVersionFlag : Extension := {
  extend := fun cmd =>
    cmd.update (flags := cmd.flags.map fun f =>
      if f.longName == "version" then { f with shortName? := some "V" } else f)
}

def melCmd : Cmd := `[Cli|
  mel VIA runRoot; ["0.1.0"]
  "Formally grounded performance advisor & verification CLI."
  SUBCOMMANDS:
    doctorCmd;
    diagnoseCmd;
    probeCmd;
    compareCmd;
    diffProfilesCmd;
    scaleCmd
  EXTENSIONS:
    shortVersionFlag;
    helpSubCommand
]

def runCli (args : List String) : IO UInt32 :=
  melCmd.validate args

end Melpomene.Cli
