import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling

private def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

private def fmtMs (ns : Nat) : String :=
  let ms100 := ns / 10000
  s!"{ms100 / 100}.{pad2 (ms100 % 100)} ms"

private def fmtBps (bps : Int) : String :=
  let sign := if bps < 0 then "-" else "+"
  let a := bps.natAbs
  s!"{sign}{a / 100}.{pad2 (a % 100)}%"

private def fmtCeil : AmdahlCeiling → String
  | .bound r =>
    let x100 := (r * 100).ceil.toNat
    s!"<= {x100 / 100}.{pad2 (x100 % 100)}x"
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

/-- Parse decimal percentage string (e.g. `"0.5"`, `"1.5"`, `"3"`) to basis points (`50`, `150`, `300`). -/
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

private def hasFlag (args : List String) (flag : String) : Bool :=
  args.any (· == flag)

private def getOpt (args : List String) (flag : String) : Option String :=
  let pfx := flag ++ "="
  let rec go : List String → Option String
    | [] => none
    | a :: b :: rest =>
      if a == flag then some b
      else if a.startsWith pfx then some (a.drop pfx.length).toString
      else go (b :: rest)
    | [a] => if a.startsWith pfx then some (a.drop pfx.length).toString else none
  go args

private def posArgs (args : List String) : List String :=
  let valFlags := ["--cmd", "--cmd-base", "--cmd-cand", "--profile", "--scales", "--blocks",
                   "--min-win-blocks", "--rope", "--layout-floor", "--format", "--config", "--owned-prefix"]
  let rec go : List String → List String
    | [] => []
    | a :: b :: rest =>
      if valFlags.contains a then go rest
      else if a.startsWith "--" then go (b :: rest)
      else a :: go (b :: rest)
    | [a] => if a.startsWith "--" then [] else [a]
  go args

private def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

private def runDoctor (jsonMode : Bool) : IO UInt32 := do
  let osRes ← execTimed #["uname", "-s"]
  let archRes ← execTimed #["uname", "-m"]
  let os := osRes.stdout.trimAscii.toString
  let arch := archRes.stdout.trimAscii.toString
  let tools := ["samply", "perf", "xctrace", "cargo", "python3", "git"]
  let mut found : Array String := #[]
  for t in tools do
    if (← findInPath t).isSome then found := found.push t
  -- Pure compute calibration probe (7 reps, reports median & IQR%)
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
    IO.println s!"  Compute noise floor: median {fmtMs med}, IQR {iqrBps / 100}.{pad2 (iqrBps % 100)}%"
  return 0

private def runDiagnose (cfg : Config) (rest : List String) (jsonMode : Bool) : IO UInt32 := do
  let cmd := (getOpt rest "--cmd").orElse (fun _ => cfg.benchmarks.head?.map (·.command)) |>.getD ""
  let profilePath? := getOpt rest "--profile"
  let ownedPrefixes := match getOpt rest "--owned-prefix" with
    | some p => p.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    | none   => cfg.ownedPrefixes
  let isOwned := makeOwnershipFn ownedPrefixes
  if cmd.isEmpty && profilePath?.isNone then
    IO.eprintln "error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in melpomene.toml"
    return 1
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  if !cmd.isEmpty then
    let res ← execTimed (expandArgv cmd)
    if res.spawnErrno != 0 || res.timedOut || res.exitCode != 0 then
      IO.eprintln s!"error: command failed (exit={res.exitCode}, errno={res.spawnErrno}, timedOut={res.timedOut}): {res.stderr}"
      return 1
    bd := WallTimeBreakdown.fromExec res
    peakMem := res.peakMemBytes
  let prof? ← match profilePath? with
    | none => pure none
    | some p =>
      match ← loadProfileFile p isOwned with
      | .ok ir => pure (some ir)
      | .error e => IO.eprintln s!"error: {e}"; return 1
  let cpuTotal := bd.userNs + bd.sysNs
  let mut targetsJson : Array Json := #[]
  let mut extCost : Nat := 0
  let mut totCost : Nat := 0
  if let some ir := prof? then
    let attr := computeOwnedAttribution ir
    extCost := attr.externalCost; totCost := attr.totalCost
    for (sid, cost) in attr.ownedCosts.extract 0 10 do
      let nm := (ir.symbols[sid]?.map Symbol.name).getD s!"sym_{sid}"
      let onCpu := amdahlCeiling attr.totalCost cost
      let wallC := wallTimeAmdahlCeiling bd.wallNs cpuTotal attr.totalCost cost
      let shareBps := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
      targetsJson := targetsJson.push <| Json.mkObj [
        ("symbol", nm), ("attributed_ns", cost), ("share_bps", shareBps),
        ("on_cpu_amdahl", ceilToJson onCpu), ("wall_amdahl", ceilToJson wallC)
      ]
  if jsonMode then
    IO.println <| (Json.mkObj [
      ("command", "diagnose"),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem),
      ("owned_targets", Json.arr targetsJson), ("external_ns", extCost), ("total_profile_ns", totCost)
    ]).pretty
  else
    IO.println "Melpomene Diagnose"
    if bd.wallNs > 0 then
      IO.println s!"  Wall: {fmtMs bd.wallNs} (user {fmtMs bd.userNs}, sys {fmtMs bd.sysNs}, off-CPU >= {fmtMs bd.offCpuWaitNs}) | Peak RSS: {peakMem / 1024} KiB"
    if let some ir := prof? then
      let attr := computeOwnedAttribution ir
      IO.println s!"  Top Owned Hotspots (external={if attr.totalCost == 0 then 0 else (attr.externalCost * 100) / attr.totalCost}%):"
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let nm := (ir.symbols[sid]?.map Symbol.name).getD s!"sym_{sid}"
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallTimeAmdahlCeiling bd.wallNs cpuTotal attr.totalCost cost
        let pct := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
        IO.println s!"    {nm}: {pct / 100}.{pad2 (pct % 100)}% (wall {fmtCeil wallC}, on-CPU {fmtCeil onCpu})"
  return 0

private def runCompare (cfg : Config) (rest : List String) (jsonMode : Bool) : IO UInt32 := do
  let cmdB := (getOpt rest "--cmd-base").getD ""
  let cmdC := (getOpt rest "--cmd-cand").getD ""
  if cmdB.isEmpty || cmdC.isEmpty then
    IO.eprintln "error: compare requires --cmd-base <cmd> and --cmd-cand <cmd>"
    return 1
  let argvB := expandArgv cmdB
  let argvC := expandArgv cmdC
  let blocks ← match getOpt rest "--blocks" with
    | none   => pure cfg.blocks
    | some s => match s.toNat? with | some n => pure n | none => IO.eprintln s!"error: invalid --blocks '{s}'"; return 1
  let uMax := max 4 blocks
  let minWin ← match getOpt rest "--min-win-blocks" with
    | none   => pure (min uMax 32)
    | some s => match s.toNat? with | some n => pure n | none => IO.eprintln s!"error: invalid --min-win-blocks '{s}'"; return 1
  let ropeBps ← match getOpt rest "--rope" with
    | none   => pure cfg.ropeBps
    | some s => match parsePercentToBps s with | some b => pure b | none => IO.eprintln s!"error: invalid --rope '{s}'"; return 1
  let floorBps ← match getOpt rest "--layout-floor" with
    | none   => pure cfg.layoutFloorBps
    | some s => match parsePercentToBps s with | some b => pure b | none => IO.eprintln s!"error: invalid --layout-floor '{s}'"; return 1

  let plans := (buildLookPlan uMax minWin).toArray
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastEv : LookEval := {
    blocksUsed := 0, speedupBps := 0, rhoCorr := 0, dfEff := none,
    driftBlocked := false, speedCert := false, regCert := false, equivCert := false
  }
  let mut rng : UInt64 ← IO.monoNanosNow >>= fun t => pure (UInt64.ofNat t ^^^ 0x9e3779b97f4a7c15)
  let mut baseNs : List Nat := []
  let mut candNs : List Nat := []
  let mut baseMems : Array Nat := #[]
  let mut candMems : Array Nat := #[]

  for _ in [0:uMax] do
    rng := rng * 6364136223846793005 + 1442695040888963407
    let flip := (rng >>> 63) == 1
    let (resB, resC) ←
      if flip then do let c ← execTimed argvC; let b ← execTimed argvB; pure (b, c)
      else do let b ← execTimed argvB; let c ← execTimed argvC; pure (b, c)
    if resB.spawnErrno != 0 || resB.timedOut || resB.exitCode != 0 then
      IO.eprintln s!"error: baseline command failed (exit={resB.exitCode}, errno={resB.spawnErrno}, timedOut={resB.timedOut})"
      return 1
    if resC.spawnErrno != 0 || resC.timedOut || resC.exitCode != 0 then
      IO.eprintln s!"error: candidate command failed (exit={resC.exitCode}, errno={resC.spawnErrno}, timedOut={resC.timedOut})"
      return 1
    if resB.stdoutTruncated || resC.stdoutTruncated || resB.stdout != resC.stdout then
      let reason :=
        if resB.stdoutTruncated || resC.stdoutTruncated then "stdout truncated (>4 MiB)"
        else "stdout differs between baseline and candidate"
      if jsonMode then
        IO.println <| (Json.mkObj [("command", "compare"), ("verdict", Verdict.parityMismatch.name), ("reason", reason)]).pretty
      else
        IO.println s!"Compare — Verdict: PARITY_MISMATCH ({reason})"
      return Verdict.parityMismatch.exitCode
    baseNs := baseNs ++ [resB.wallNs]
    candNs := candNs ++ [resC.wallNs]
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if baseNs.length >= plan.u then
        let ev := evalLook baseNs candNs plan ropeBps cfg.regBps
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
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let memDeltaBps : Int :=
    if medBMem == 0 then 0 else (((mkRat medCMem medBMem) - 1) * 10000).floor
  let verdict :=
    if (dec0.verdict == .dominantWin || dec0.verdict == .provisionalWin || dec0.verdict == .equivalent) &&
       memDeltaBps > (cfg.maxMemRegBps : Int) then .memRegression memDeltaBps
    else dec0.verdict
  let reasonOpt : Option String := match verdict with
    | .inconclusive r  => some r
    | .memRegression _ => some s!"peak RSS increased by {fmtBps memDeltaBps}"
    | _                => none

  if jsonMode then
    let baseFields : List (String × Json) := [
      ("command", "compare"), ("verdict", verdict.name),
      ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
      ("speedup_bps", dec0.speedupBps), ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
      ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
      ("drift_blocked", dec0.driftBlocked),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps)
    ]
    let fields := match reasonOpt with
      | some r => baseFields ++ [("reason", Json.str r)]
      | none   => baseFields
    IO.println <| (Json.mkObj fields).pretty
  else
    let vLabel := match reasonOpt with | some r => s!"{verdict.name} ({r})" | none => verdict.name
    IO.println s!"Compare ({dec0.blocksUsed} blocks, {dec0.looksEvaluated} looks) — Verdict: {vLabel}"
    IO.println s!"  Speedup: {fmtBps dec0.speedupBps} | Peak RSS: {medBMem / 1024} KiB -> {medCMem / 1024} KiB ({fmtBps memDeltaBps})"
  return verdict.exitCode

private def runDiffProfiles (cfg : Config) (rest : List String) (jsonMode : Bool) : IO UInt32 := do
  let ownedPrefixes := match getOpt rest "--owned-prefix" with
    | some p => p.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    | none   => cfg.ownedPrefixes
  let isOwned := makeOwnershipFn ownedPrefixes
  match posArgs rest with
  | [pA, pB] =>
    let irA ← match ← loadProfileFile pA isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let irB ← match ← loadProfileFile pB isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let (diffs, totDelta) := diffOwnedProfiles irA irB
    if jsonMode then
      let arr := diffs.map fun e => Json.mkObj [("symbol", e.symbol), ("cost_a", e.costA), ("cost_b", e.costB), ("delta", e.delta)]
      IO.println <| (Json.mkObj [("command", "diff-profiles"), ("total_delta", totDelta), ("diffs", Json.arr arr)]).pretty
    else
      IO.println s!"Owned-Code McKenney Profile Diff (total delta = {totDelta} ns):"
      for e in diffs.extract 0 15 do
        IO.println s!"  {e.symbol}: {e.delta} ns ({e.costA} -> {e.costB})"
    return 0
  | _ =>
    IO.eprintln "usage: mel diff-profiles <profileA> <profileB> [--owned-prefix P] [--format json]"
    return 1

private def runScale (cfg : Config) (rest : List String) (jsonMode : Bool) : IO UInt32 := do
  let cmd := (getOpt rest "--cmd").orElse (fun _ => cfg.benchmarks.head?.map (·.command)) |>.getD ""
  let scalesStr := (getOpt rest "--scales").orElse
    (fun _ => cfg.benchmarks.head?.map (fun b => String.intercalate "," b.scales)) |>.getD ""
  let scales := scalesStr.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  if cmd.isEmpty || scales.length < 3 then
    IO.eprintln "error: scale requires --cmd <template with {input}> and --scales n1,n2,n3,... (at least 3)"
    return 1
  let mut pts : List (Nat × Rat) := []
  let mut obsJson : Array Json := #[]
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    let argv := expandArgv cmd s
    let mut reps : Array Nat := #[]
    for _ in [0:3] do
      let res ← execTimed argv
      if res.spawnErrno != 0 || res.timedOut || res.exitCode != 0 then
        IO.eprintln s!"error: scale command failed at N={n} (exit={res.exitCode})"
        return 1
      reps := reps.push res.wallNs
    let med := medianNat reps
    pts := pts ++ [(n, (med : Rat))]
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let diag := classifyScaling pts
  if jsonMode then
    IO.println <| (Json.mkObj [
      ("command", "scale"), ("classification", diag.cls.toString),
      ("quad_share_bps", diag.quadShareBps), ("observations", Json.arr obsJson)
    ]).pretty
  else
    IO.println s!"Scaling Diagnosis: {diag.cls.toString}"
    for (n, t) in pts do IO.println s!"  N={n}: {fmtMs t.floor.toNat}"
  return 0

def usage : String :=
  "mel 0.1.0 — Formally grounded performance advisor & verification CLI\n\n" ++
  "USAGE:\n" ++
  "  mel doctor [--format json]\n" ++
  "  mel diagnose [--cmd <cmd>] [--profile <file>] [--owned-prefix P] [--format json]\n" ++
  "  mel compare --cmd-base <cmd> --cmd-cand <cmd> [--blocks N] [--min-win-blocks N] [--format json]\n" ++
  "  mel diff-profiles <profileA> <profileB> [--owned-prefix P] [--format json]\n" ++
  "  mel scale --cmd '<cmd> {input}' --scales n1,n2,n3,... [--format json]\n"

def runCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] => IO.print usage; return 0
  | ["--version"] | ["-V"] => IO.println "mel 0.1.0"; return 0
  | cmd :: rest =>
    let jsonMode := getOpt rest "--format" == some "json" || hasFlag rest "--json"
    let cfg ← match ← loadConfig (getOpt rest "--config") with
      | .ok c => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    match cmd with
    | "doctor"        => runDoctor jsonMode
    | "diagnose"      => runDiagnose cfg rest jsonMode
    | "compare"       => runCompare cfg rest jsonMode
    | "diff-profiles" => runDiffProfiles cfg rest jsonMode
    | "scale"         => runScale cfg rest jsonMode
    | other           => IO.eprintln s!"unknown command '{other}'\n\n{usage}"; return 1

end Melpomene.Cli
