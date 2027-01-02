import Cli
import Lean.Data.Json
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Runtime
import Melpomene.Cli.Common

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git
open Melpomene.Suite Melpomene.Format Melpomene.Runtime

private structure ProbeOutcome where
  parityMismatch   : Bool := false
  isSuite          : Bool := false
  metric           : CompareMetric := .wall
  benchGroup?      : Option String := none
  cellLabel        : String := ""
  headerPrefix     : String
  baseWallNs       : Nat := 0
  candWallNs       : Nat := 0
  baseMetricMedian : Nat := 0
  candMetricMedian : Nat := 0
  deltaBps         : Int := 0
  factor           : Float := 0.0
  baseUser?        : Option Nat := none
  candUser?        : Option Nat := none
  baseInst?        : Option Nat := none
  candInst?        : Option Nat := none
  baseCyc?         : Option Nat := none
  candCyc?         : Option Nat := none
  baseMinFaults?   : Option Nat := none
  candMinFaults?   : Option Nat := none
  basePeakMemBytes : Nat := 0
  candPeakMemBytes : Nat := 0
  memDeltaBps      : Int := 0
  jsonFields       : List (String × Json)
  renderText       : IO Unit

private def ProbeOutcome.jsonObj (o : ProbeOutcome) : Json :=
  Json.mkObj o.jsonFields

private def ProbeOutcome.exitCode (o : ProbeOutcome) : UInt32 :=
  if o.parityMismatch then Verdict.parityMismatch.exitCode else 0

private def emitSingleProbeOutcome (o : ProbeOutcome) (jsonMode : Bool) : IO UInt32 := do
  if jsonMode then
    IO.println o.jsonObj.pretty
  else
    o.renderText
  return o.exitCode

private def probeOutcomeToSummaryRow (o : ProbeOutcome) : MultiCellSummaryRow :=
  let lbl := if o.cellLabel.isEmpty then o.headerPrefix else o.cellLabel
  let basePrim :=
    if o.isSuite then 0
    else if o.metric == .wall then o.baseWallNs
    else o.baseMetricMedian
  let candPrim :=
    if o.isSuite then 0
    else if o.metric == .wall then o.candWallNs
    else o.candMetricMedian
  { label := lbl
    group := o.benchGroup?.getD (deriveBenchGroup lbl)
    metric := o.metric
    isSuite := o.isSuite
    verdict? := if o.parityMismatch then some Verdict.parityMismatch.name else none
    parityMismatch := o.parityMismatch
    basePrimary := basePrim
    candPrimary := candPrim
    deltaBps := o.deltaBps
    factor := o.factor
    baseWallNs := o.baseWallNs
    candWallNs := o.candWallNs
    baseUserNs? := o.baseUser?
    candUserNs? := o.candUser?
    baseInst? := o.baseInst?
    candInst? := o.candInst?
    baseCyc? := o.baseCyc?
    candCyc? := o.candCyc?
    baseMinFaults? := o.baseMinFaults?
    candMinFaults? := o.candMinFaults?
    basePeakMem := o.basePeakMemBytes
    candPeakMem := o.candPeakMemBytes
    memDeltaBps := o.memDeltaBps }

private def emitMultiCellProbeOutcomes (outcomes : Array ProbeOutcome)
    (gitOrRtFields : List (String × Json)) (multiProfileNote? : Option String)
    (jsonMode : Bool) : IO UInt32 := do
  let anyMismatch := outcomes.any (·.parityMismatch)
  let summaryRows := outcomes.map probeOutcomeToSummaryRow
  if jsonMode then
    let verdictStr := if anyMismatch then Verdict.parityMismatch.name else "OK"
    let noteFields : List (String × Json) := match multiProfileNote? with
      | some note => [("profile_note", Json.str note)]
      | none      => []
    let fields := [
      ("command", Json.str "probe"), ("suite", Json.bool true),
      ("verdict", Json.str verdictStr),
      ("benchmarks", Json.arr (outcomes.map ProbeOutcome.jsonObj))
    ] ++ gitOrRtFields ++ multiCellRollupJsonFields summaryRows ++ noteFields
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      o.renderText
    if let some note := multiProfileNote? then
      IO.println ""
      IO.println s!"Note: {note}"
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellTable summaryRows (isProbe := true)
    if anyMismatch then
      IO.println ""
      IO.println s!"Probe Verdict ({outcomes.size} {plural outcomes.size "cell" "cells"}): {Verdict.parityMismatch.name}"
  return if anyMismatch then Verdict.parityMismatch.exitCode else 0

/-- Capture paired live profiles on baseline and candidate with a locked backend/sub-backend,
    retrying both sides symmetrically under the sub-backend's portable fallback (e.g.
    `python/tachyon -> python/itimer`, `jvm/asprof -> jvm/jfr`) when allowed and the primary
    sub-backend succeeds on baseline but is unavailable on candidate, and computing the normalized
    owned-code McKenney diff. Also returns the effective locked `(ProfilerOpt, Option ProfilerSubBackend)`
    so per-case probe loops keep all cases on the exact same backend/sub-backend. -/
def capturePairedProbeProfilesWithLock
    (profilerOpt : ProfilerOpt) (profReps timeoutMs minStackBytes : Nat)
    (baseTag candTag : String)
    (argvB : Array String) (cwdB : String) (envB : Array (String × String)) (unsetB : Array String)
    (isOwnedB : String → Option String → Bool)
    (argvC : Array String) (cwdC : String) (envC : Array (String × String)) (unsetC : Array String)
    (isOwnedC : String → Option String → Bool)
    (timingScope isSuite : Bool)
    (rootB? rootC? : Option String) (extraRootsB extraRootsC : List String := [])
    (stdinFileB? : Option String := none) (stdinFileC? : Option String := none)
    (event : ProfileEvent := .cpu)
    (subLock? : Option ProfilerSubBackend := none)
    (failOnUnavail? : Option Bool := none) :
    IO (Except String (String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend))) := do
  if profilerOpt == .none then return .ok ("none", none, none, none)
  let mkDiff (pUsed : ProfilerOpt) (irB irC : ProfileIR) (nB nC : Option String) (scopedB scopedC : Bool)
      (lock? : Option (ProfilerOpt × Option ProfilerSubBackend)) :
      String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend) :=
    let steadyNote? :=
      if isSuite then
        if scopedB && scopedC then some "live profile scoped to suite window [READY, DONE]"
        else if scopedB != scopedC then some "live profile steady-state scoping differed between baseline and candidate"
        else some "live profile captures whole-process suite execution"
      else if timingScope then
        if scopedB && scopedC then some "live profile scoped to steady-state [READY, DONE]"
        else if scopedB != scopedC then some "live profile steady-state scoping differed between baseline and candidate"
        else some "live profile captures whole-process execution (startup/teardown included)"
      else none
    let noteOut? := joinNotes? [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·), steadyNote?]
    (pUsed.asStr, noteOut?, some (diffOwnedProfiles irB irC rootB? rootC? extraRootsB extraRootsC), lock?)
  let effFailOnUnavail := failOnUnavail?.getD (profilerOpt != .auto)
  let degradeOrFail (msg : String) :
      Except String (String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend)) :=
    if !effFailOnUnavail then .ok ("none", some msg, none, none)
    else .error msg
  let bothPy := isPythonCommand argvB && isPythonCommand argvC
  let bothJava := isJavaCommand argvB && isJavaCommand argvC
  let allowLangAuto := profilerOpt != .auto || bothPy || bothJava
  let capB (opt : ProfilerOpt) (lock? : Option ProfilerSubBackend) :=
    captureLiveProfileMulti argvB isOwnedB opt profReps timeoutMs cwdB envB lock? timingScope unsetB
      (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes)
      (stdinFile? := stdinFileB?) (allowLangAuto := allowLangAuto) (failOnUnavailable := effFailOnUnavail)
      (event := event)
  let capC (opt : ProfilerOpt) (lock? : Option ProfilerSubBackend) :=
    captureLiveProfileMulti argvC isOwnedC opt profReps timeoutMs cwdC envC lock? timingScope unsetC
      (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes)
      (stdinFile? := stdinFileC?) (allowLangAuto := allowLangAuto) (failOnUnavailable := effFailOnUnavail)
      (event := event)
  match ← capB profilerOpt subLock? with
  | .unavailable reason => return degradeOrFail reason
  | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
  | .captured pB irB nB subB? scopedB =>
    let effSub? := subLock? <|> subB?
    let allowFallback := subLock?.isNone && (profilerOpt == .auto || profilerOpt == .python || profilerOpt == .jvm)
    let candOpt := profilerOpt.lockAfterCapture pB effSub?
    match ← capC candOpt effSub? with
    | .captured _ irC nC _ scopedC =>
      return .ok (mkDiff pB irB irC nB nC scopedB scopedC (some (candOpt, effSub?)))
    | .failed err =>
      return .error s!"{candTag} profile capture failed: {err}"
    | .unavailable reason =>
      let fb? :=
        if allowFallback then
          (effSub?.bind ProfilerSubBackend.fallback?).filter fun fb =>
            (fb.lockOpt != .python || isPythonCommand argvC) &&
            (fb.lockOpt != .jvm || isJavaCommand argvC) &&
            !(fb == .jvmJfr && event == .wall)
        else none
      match fb? with
      | some fb =>
        match ← capB fb.profilerOpt (some fb) with
        | .captured pB2 irB2 nB2 _ scopedB2 =>
          match ← capC fb.profilerOpt (some fb) with
          | .captured _ irC2 nC2 _ scopedC2 =>
            return .ok (mkDiff pB2 irB2 irC2 nB2 nC2 scopedB2 scopedC2 (some (fb.profilerOpt, some fb)))
          | .unavailable r2 =>
            return degradeOrFail s!"{candTag} profile unavailable after {fb.asStr} fallback: {r2}"
          | .failed e2 =>
            return .error s!"{candTag} profile capture failed ({fb.asStr}): {e2}"
        | .unavailable r1 =>
          return degradeOrFail s!"{baseTag} profile unavailable after {fb.asStr} fallback: {r1}"
        | .failed e1 =>
          return .error s!"{baseTag} profile capture failed ({fb.asStr}): {e1}"
      | none =>
        return degradeOrFail s!"{candTag} profile unavailable: {reason}"

/-- Capture paired live profiles on baseline and candidate with a locked backend/sub-backend,
    retrying both sides symmetrically under the sub-backend's portable fallback when allowed,
    and computing the normalized owned-code McKenney diff. -/
def capturePairedProbeProfiles
    (profilerOpt : ProfilerOpt) (profReps timeoutMs minStackBytes : Nat)
    (baseTag candTag : String)
    (argvB : Array String) (cwdB : String) (envB : Array (String × String)) (unsetB : Array String)
    (isOwnedB : String → Option String → Bool)
    (argvC : Array String) (cwdC : String) (envC : Array (String × String)) (unsetC : Array String)
    (isOwnedC : String → Option String → Bool)
    (timingScope isSuite : Bool)
    (rootB? rootC? : Option String) (extraRootsB extraRootsC : List String := [])
    (stdinFileB? : Option String := none) (stdinFileC? : Option String := none)
    (event : ProfileEvent := .cpu) :
    IO (Except String (String × Option String × Option (Array McKenneyEntry × Int))) := do
  match ← capturePairedProbeProfilesWithLock profilerOpt profReps timeoutMs minStackBytes
      baseTag candTag argvB cwdB envB unsetB isOwnedB argvC cwdC envC unsetC isOwnedC
      timingScope isSuite rootB? rootC? extraRootsB extraRootsC stdinFileB? stdinFileC? event with
  | .ok (p, n, d, _) => return .ok (p, n, d)
  | .error e         => return .error e

private structure ProbeCaseProfileSummary where
  caseId        : String
  basePerIterNs : Nat
  candPerIterNs : Nat
  deltaBps      : Int
  factor        : Float
  profilerUsed  : String
  note?         : Option String := none
  diffs?        : Option (Array McKenneyEntry × Int) := none

/-- Rank paired suite cases for `probe --profile-cases N`: largest `|deltaBps|` first, breaking
    ties by slower `max basePerIterNs candPerIterNs` descending, then lexicographically by `id`. -/
def rankProbeCasesForProfiling (cases : Array SuiteCaseReport) : Array SuiteCaseReport :=
  cases.qsort fun a b =>
    let da := a.deltaBps.natAbs
    let db := b.deltaBps.natAbs
    if da != db then da > db
    else
      let ma := max a.basePerIterNs a.candPerIterNs
      let mb := max b.basePerIterNs b.candPerIterNs
      if ma != mb then ma > mb
      else a.id < b.id

/-- Execution and profiling options for paired `probe` runs (plain and suite). -/
private structure PairedProbeOpts where
  reps                : Nat := 3
  profilerOpt         : ProfilerOpt := .auto
  isJitB              : Bool := false
  isJitC              : Bool := false
  explicitJitB?       : Option Bool := none
  explicitJitC?       : Option Bool := none
  filter?             : Option String := none
  timeoutMs           : Nat := 120000
  minStackBytes       : Nat := 0
  metric              : CompareMetric := .wall
  noWarmup            : Bool := false
  harnessFrom?        : Option HarnessFrom := none
  seedEnvKeys?        : Option (Array String) := none
  benchOwnedPrefixes? : Option (List String) := none

private def runPairedProbe (cfg : Config) (p : Parsed) (ep : PairedEndpoints)
    (opts : PairedProbeOpts) : IO (Except String ProbeOutcome) := do
  let isJit := opts.isJitB || opts.isJitC
  let metric := opts.metric
  let reps := opts.reps
  let gitJsonFields := makeGitJsonFields ep.gitMeta? ep.runtime? ep.runtimePair? ep.extras? ep.sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" ep.gitMeta? ep.runtime? isJit ep.runtimePair? ep.extras? ep.sideOv
  let cellLabel := (formatCellLabel (ep.gitMeta?.bind Prod.snd <|> ep.runtimePair?.bind RuntimePairMeta.benchId?) ep.runtime? ep.extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg opts.benchOwnedPrefixes?
  let cwdReal? ← resolveCwdReal?
  let cwdBReal? ← resolveOptRealDir ep.cwdB
  let cwdCReal? ← resolveOptRealDir ep.cwdC
  let baseRoots := match ep.gitMeta? with
    | some (pair, _) => [pair.baseCwd, pair.baseRoot]
    | none           => cwdBReal?.toList ++ cwdReal?.toList
  let candRoots := match ep.gitMeta? with
    | some (pair, _) => [pair.candCwd, pair.candRoot]
    | none           => cwdCReal?.toList ++ cwdReal?.toList
  let pe ← resolvePairEnvs cfg ep.argvB ep.argvC ep.gitMeta? ep.envB ep.envC? ep.rtExeB? ep.rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let (uvSitesB, uvOwnedB) ← uvVenvOwnershipInfo ep.argvB ep.rtExeB? envB
  let (uvSitesC, uvOwnedC) ← uvVenvOwnershipInfo ep.argvC ep.rtExeC? envC
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots uvSitesB uvOwnedB
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots uvSitesC uvOwnedC

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("metric", Json.str metric.asStr),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := false, metric, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let mut expectedSteady? : Option Bool := none
  if !opts.noWarmup then
    let (warmB, warmC) ← match ← runRandomizedPair ep.argvB ep.cwdB ep.argvC ep.cwdC baseTag candTag " during warmup" envB envC opts.timeoutMs opts.minStackBytes unsetB unsetC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity warmB warmC then
      return .ok (mkParityOutcome reason)
    let ws ← match checkTimingModeParity none warmB warmC with
      | .ok s         => pure s
      | .error reason => return .ok (mkParityOutcome reason)
    if (extractMetricSample metric warmB).isNone || (extractMetricSample metric warmC).isNone then
      return .error (metricUnavailableError metric)
    expectedSteady? := some ws

  let mut basePrimary : Array Nat := Array.emptyWithCapacity reps
  let mut candPrimary : Array Nat := Array.emptyWithCapacity reps
  let mut baseWalls : Array Nat := Array.emptyWithCapacity reps
  let mut candWalls : Array Nat := Array.emptyWithCapacity reps
  let mut baseFullWalls : Array Nat := Array.emptyWithCapacity reps
  let mut candFullWalls : Array Nat := Array.emptyWithCapacity reps
  let mut tel : PairTelemetryAcc := PairTelemetryAcc.emptyWithCapacity reps
  for _ in 0...<reps do
    let (resB, resC) ← match ← runRandomizedPair ep.argvB ep.cwdB ep.argvC ep.cwdC baseTag candTag "" envB envC opts.timeoutMs opts.minStackBytes unsetB unsetC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity resB resC then
      return .ok (mkParityOutcome reason)
    let curSteady ← match checkTimingModeParity expectedSteady? resB resC with
      | .ok s         => pure s
      | .error reason => return .ok (mkParityOutcome reason)
    expectedSteady? := some curSteady
    let (some bPrim, some cPrim) := (extractMetricSample metric resB, extractMetricSample metric resC)
      | return .error (metricUnavailableError metric)
    basePrimary := basePrimary.push bPrim
    candPrimary := candPrimary.push cPrim
    baseWalls := baseWalls.push resB.effectiveWallNs
    candWalls := candWalls.push resC.effectiveWallNs
    baseFullWalls := baseFullWalls.push resB.wallNs
    candFullWalls := candFullWalls.push resC.wallNs
    tel := tel.push resB resC curSteady

  let useSteady := expectedSteady? == some true
  let medBWall := medianNat baseWalls
  let medCWall := medianNat candWalls
  let medBFull := medianNat baseFullWalls
  let medCFull := medianNat candFullWalls
  let medBMetric := medianNat basePrimary
  let medCMetric := medianNat candPrimary
  let ts := tel.summarize (useMeanForCpu := false)
  let deltaBps : Int := relDeltaBps medBMetric medCMetric
  let factor : Float := speedupRatio medBMetric medCMetric
  let pmuGapWarn? := taskScopedPmuWarning? metric ts.baseUser? ts.candUser? ts.baseCyc? ts.candCyc?

  let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
  let profReps := chooseProfileReps (max medBFull medCFull) (reps == 1) opts.profilerOpt
    (isPythonCommand ep.argvB || isPythonCommand ep.argvC)
  let (profilerUsed, profileNote?, diffs?) ← match ← capturePairedProbeProfiles
      opts.profilerOpt profReps opts.timeoutMs opts.minStackBytes baseTag candTag
      ep.argvB ep.cwdB envB unsetB isOwnedB ep.argvC ep.cwdC envC unsetC isOwnedC
      useSteady (isSuite := false)
      (ep.gitMeta?.map (·.1.baseRoot) <|> cwdBReal?) (ep.gitMeta?.map (·.1.candRoot) <|> cwdCReal?)
      uvSitesB uvSitesC
      (event := profileEvent) with
    | .ok x    => pure x
    | .error e => return .error e

  let coreFieldsBase : List (String × Json) := [
    ("command", "probe"), ("reps", reps), ("metric", Json.str metric.asStr),
    ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
    ("delta_bps", deltaBps), ("factor", jsonFloat factor),
    ("base_peak_mem_bytes", ts.basePeakMem), ("cand_peak_mem_bytes", ts.candPeakMem), ("mem_delta_bps", ts.memDeltaBps),
    ("profiler", profilerUsed)
  ]
  let metricFields : List (String × Json) :=
    if metric != .wall then
      [("base_metric_median", toJson medBMetric), ("cand_metric_median", toJson medCMetric)] ++
      (if useSteady then [("metric_scope", Json.str "whole_process")] else [])
    else []
  let pmuWarnFields : List (String × Json) := match pmuGapWarn? with
    | some w => [("pmu_warning", Json.str w)]
    | none   => []
  let warmupFields : List (String × Json) :=
    if opts.noWarmup then [("warmup", Json.bool false)] else []
  let coreFields : List (String × Json) :=
    coreFieldsBase ++ metricFields ++ warmupFields ++ profileEventJsonFields profileEvent (profilerUsed != "none")
  let steadyFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", "steady_state"),
       ("base_startup_ns", ts.baseStartupNs), ("cand_startup_ns", ts.candStartupNs),
       ("base_full_wall_ns", medBFull), ("cand_full_wall_ns", medCFull)]
    else []
  let mut fields : List (String × Json) :=
    coreFields ++ steadyFields ++ ts.jsonFields ++ pmuWarnFields ++ pCoreJsonFields ts.basePCore? ts.candPCore? ts.pCoreWarning? ++ gitJsonFields
  if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
  if let some (diffs, totDelta) := diffs? then
    fields := fields ++ mcKenneyDiffJsonFields diffs totDelta profileEvent
  let renderText : IO Unit := do
    let warmTag := if opts.noWarmup then ", no warmup" else ""
    IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"}{warmTag})"
    let userSysLine? := fmtPairUserSysLine? ts.baseUser? ts.candUser? ts.baseSys? ts.candSys?
    let lblW := if metric != .wall then 24 else if useSteady then 22 else if userSysLine?.isSome then 19 else 14
    if metric == .wall then
      let metricLbl := padRight (if useSteady then "Steady-state (median):" else "Time (median):") lblW
      IO.println s!"  {metricLbl} {fmtDurationNs medBWall} -> {fmtDurationNs medCWall} ({fmtTimeDeltaWithFactor medBWall deltaBps factor})"
    else
      let testedLbl := padRight s!"{metric.displayName} (median):" lblW
      IO.println s!"  {testedLbl} {fmtMetricVal metric medBMetric} -> {fmtMetricVal metric medCMetric} ({fmtMetricDeltaWithFactor metric medBMetric deltaBps factor})"
      let wallLbl := padRight (if useSteady then "Steady-state (median):" else "Time (median):") lblW
      let wallDelta := relDeltaBps medBWall medCWall
      let wallFac := speedupRatio medBWall medCWall
      IO.println s!"  {wallLbl} {fmtDurationNs medBWall} -> {fmtDurationNs medCWall} ({fmtTimeDeltaWithFactor medBWall wallDelta wallFac})"
    if useSteady then
      IO.println s!"  {padRight "Startup (median):" lblW} {fmtDurationNs ts.baseStartupNs} -> {fmtDurationNs ts.candStartupNs}"
    IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes ts.basePeakMem} -> {fmtBytes ts.candPeakMem} ({fmtPeakRssDelta ts.basePeakMem ts.memDeltaBps})"
    if let some usLine := userSysLine? then
      IO.println s!"  {padRight "User/Sys (median):" lblW} {usLine}"
    if let some cpuLine := fmtPairCpuLine? ts.baseInst? ts.candInst? ts.baseCyc? ts.candCyc? ts.baseIpcX100? ts.candIpcX100? then
      IO.println s!"  {padRight "CPU (median):" lblW} {cpuLine}"
    if let some osLine := fmtPairRusageLine? ts.baseMinFaults? ts.candMinFaults? ts.baseMajFaults? ts.candMajFaults? ts.baseVolCtx? ts.candVolCtx? ts.baseInvolCtx? ts.candInvolCtx? then
      IO.println s!"  {padRight "OS (median):" lblW} {osLine}"
    if useSteady && metric != .wall then
      IO.println s!"  Note: primary metric '{metric.asStr}' measures whole-process execution (not scoped to READY..DONE)"
    if let some w := ts.pCoreWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := ts.involCtxWarn? then
      IO.println s!"  Warning: {w}"
    if let some w := pmuGapWarn? then
      IO.println s!"  Warning: {w}"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (diffs, totDelta) := diffs? then
      let evTag := fmtProfilerTag profilerUsed profileEvent
      printMcKenneyDiff s!"Owned-Code McKenney Diff{evTag}" diffs totDelta (event := profileEvent)
  return .ok {
    parityMismatch := false, isSuite := false, metric, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix,
    baseWallNs := medBWall, candWallNs := medCWall,
    baseMetricMedian := medBMetric, candMetricMedian := medCMetric,
    deltaBps, factor,
    baseUser? := ts.baseUser?, candUser? := ts.candUser?,
    baseInst? := ts.baseInst?, candInst? := ts.candInst?,
    baseCyc? := ts.baseCyc?, candCyc? := ts.candCyc?,
    baseMinFaults? := ts.baseMinFaults?, candMinFaults? := ts.candMinFaults?,
    basePeakMemBytes := ts.basePeakMem, candPeakMemBytes := ts.candPeakMem, memDeltaBps := ts.memDeltaBps,
    jsonFields := fields, renderText
  }

private def runPairedSuiteProbe (cfg : Config) (p : Parsed) (ep : PairedEndpoints)
    (opts : PairedProbeOpts) : IO (Except String ProbeOutcome) := do
  let isJit := opts.isJitB || opts.isJitC
  let reps := opts.reps
  let gitJsonFields := makeGitJsonFields ep.gitMeta? ep.runtime? ep.runtimePair? ep.extras? ep.sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" ep.gitMeta? ep.runtime? isJit ep.runtimePair? ep.extras? ep.sideOv
  let cellLabel := (formatCellLabel (ep.gitMeta?.bind Prod.snd <|> ep.runtimePair?.bind RuntimePairMeta.benchId?) ep.runtime? ep.extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg opts.benchOwnedPrefixes?
  let cwdReal? ← resolveCwdReal?
  let cwdBReal? ← resolveOptRealDir ep.cwdB
  let cwdCReal? ← resolveOptRealDir ep.cwdC
  let baseRoots := match ep.gitMeta? with
    | some (pair, _) =>
      [pair.baseCwd, pair.baseRoot] ++
      (if opts.harnessFrom? == some .cand then [pair.candCwd, pair.candRoot] else [])
    | none           => cwdBReal?.toList ++ cwdReal?.toList
  let candRoots := match ep.gitMeta? with
    | some (pair, _) =>
      [pair.candCwd, pair.candRoot] ++
      (if opts.harnessFrom? == some .base then [pair.baseCwd, pair.baseRoot] else [])
    | none           => cwdCReal?.toList ++ cwdReal?.toList
  let pe ← resolvePairEnvs cfg ep.argvB ep.argvC ep.gitMeta? ep.envB ep.envC? ep.rtExeB? ep.rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let (uvSitesB, uvOwnedB) ← uvVenvOwnershipInfo ep.argvB ep.rtExeB? envB
  let (uvSitesC, uvOwnedC) ← uvVenvOwnershipInfo ep.argvC ep.rtExeC? envC
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots uvSitesB uvOwnedB
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots uvSitesC uvOwnedC

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := true, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let allowSkipInt := ep.runtimePair?.isSome
  IO.FS.withTempDir fun tmpDir => do
    let w ← match ← runPairedSuiteWave ep.argvB ep.cwdB envB baseTag ep.argvC ep.cwdC envC candTag
        opts.filter? opts.timeoutMs opts.isJitB none (some reps) (fun _ _ => pure ()) opts.isJitC allowSkipInt opts.minStackBytes
        opts.explicitJitB? opts.explicitJitC? opts.seedEnvKeys? opts.seedEnvKeys? unsetB unsetC with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn)
      | .ok (.ok w)      => pure w
    let cal := w.cal
    let baseAct0 := cal.singleRoundActive
    let bWaveAct := w.baseSuite.cases.filter (·.isActive)
    let cWaveAct := w.candSuite.cases.filter (·.isActive)
    let lastBaseDiag := bWaveAct.map (·.diagnostics?)
    let lastCandDiag := cWaveAct.map (·.diagnostics?)
    let skipped0 := w.baseSuite.cases.filter (!·.isActive)
    let baseCaseNs := w.baseRoundNs
    let candCaseNs := w.candRoundNs
    let medBWall := w.baseWall / max 1 reps
    let medCWall := w.candWall / max 1 reps
    let medBMem := w.baseMem
    let medCMem := w.candMem
    let basePCore? := w.basePCore
    let candPCore? := w.candPCore
    let probeBaseCaseDeltas := w.baseCasePCoreDeltas
    let probeCandCaseDeltas := w.candCasePCoreDeltas

    let m := baseAct0.size
    let mut caseReports : Array SuiteCaseReport := Array.emptyWithCapacity m
    let mut ratioItems : Array (String × Nat × Nat) := Array.emptyWithCapacity m
    for i in 0...<m do
      let metaCase := baseAct0[i]!
      let bArr := baseCaseNs[i]!
      let cArr := candCaseNs[i]!
      let medB := medianNat bArr
      let medC := medianNat cArr
      let iters := max 1 metaCase.iters
      let dBps : Int := relDeltaBps medB medC
      let fac := speedupRatio medB medC
      ratioItems := ratioItems.push (metaCase.group, medB, medC)
      caseReports := caseReports.push {
        id := metaCase.id, group := metaCase.group, iters,
        parity? := metaCase.parity, extraInfo? := metaCase.extraInfo,
        baseDiagnostics? := lastBaseDiag[i]?.join, candDiagnostics? := lastCandDiag[i]?.join,
        basePerIterNs := medB / iters, candPerIterNs := medC / iters,
        baseMedianPerIterNs? := some (medB / iters), candMedianPerIterNs? := some (medC / iters),
        baseIqrPerIterNs? := some (iqrNat bArr / iters), candIqrPerIterNs? := some (iqrNat cArr / iters),
        baseMinPerIterNs? := some (minNat bArr / iters), candMinPerIterNs? := some (minNat cArr / iters),
        deltaBps := dBps, factor := fac
      }
    let rollup := computeSuiteRatioRollup ratioItems
    let overallGeo? := rollup.overallGeo
    let groups := rollup.groups
    let skippedTriples := skipped0.map fun s => (s.id, s.group, s.skipped.getD "skipped")
    let suiteSummary : SuiteSummaryDisplay := {
      activeCount := m, geoCount := rollup.geoCount, skippedCases := skippedTriples,
      overallGeoFactor := overallGeo?, minFactor := rollup.minFac?, maxFactor := rollup.maxFac?,
      groups, cases := caseReports
    }
    let memDeltaBps : Int := relDeltaBps medBMem medCMem
    let (probeSkewedCases, probeLowCasePCore?) :=
      summarizeProbeCasePCore (baseAct0.map (·.id)) probeBaseCaseDeltas probeCandCaseDeltas
    let pCoreWarn? := formatSuiteCasePCoreWarning? basePCore? candPCore? probeSkewedCases probeLowCasePCore?

    let extraRootsB := (match ep.gitMeta?, opts.harnessFrom? with
      | some (pair, _), some .cand => [pair.candRoot]
      | _, _                       => []) ++ uvSitesB
    let extraRootsC := (match ep.gitMeta?, opts.harnessFrom? with
      | some (pair, _), some .base => [pair.baseRoot]
      | _, _                       => []) ++ uvSitesC
    let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
    let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
    let mut profilerUsed : String := "none"
    let mut profileNote? : Option String := none
    let mut diffs? : Option (Array McKenneyEntry × Int) := none
    let mut caseProfiles : Array ProbeCaseProfileSummary := #[]
    if opts.profilerOpt != .none then
      let timingScope := cal.hasTimingFdB && cal.hasTimingFdC
      let (pEnvB, pUnsetB) ← buildWorkerEnv envB cal.seed (effectiveSeedEnvKeys ep.argvB opts.seedEnvKeys?) opts.filter? cal.effIsJitB "bench" (keepTimingFd := timingScope) unsetB
      let (pEnvC, pUnsetC) ← buildWorkerEnv envC cal.seed (effectiveSeedEnvKeys ep.argvC opts.seedEnvKeys?) opts.filter? cal.effIsJitC "bench" (keepTimingFd := timingScope) unsetC
      let rootB? := ep.gitMeta?.map (·.1.baseRoot) <|> cwdBReal?
      let rootC? := ep.gitMeta?.map (·.1.candRoot) <|> cwdCReal?
      match profileCasesN? with
      | some topN =>
        let ranked := rankProbeCasesForProfiling caseReports
        let targets := ranked.extract 0 topN
        let baseProfMap : Std.HashMap String SuiteProfileCase :=
          cal.profileCasesB.foldl (fun mp c => mp.insert c.id c) {}
        let candProfMap : Std.HashMap String SuiteProfileCase :=
          cal.profileCasesC.foldl (fun mp c => mp.insert c.id c) {}
        let mut lockedOpt := opts.profilerOpt
        let mut lockedSub? : Option ProfilerSubBackend := none
        let mut firstCaptured := false
        for ti in 0...<targets.size do
          let some cr := targets[ti]? | continue
          if let (some pcB, some pcC) := (baseProfMap.get? cr.id, candProfMap.get? cr.id) then
            let caseCycleNs := #[max pcB.estCycleNs pcC.estCycleNs]
            let caseAllCold := pcB.cold || pcC.cold
            let replayPathB ← writeProfileReplayFile tmpDir s!"probe_replay_case_{ti}_b.jsonl"
              #[pcB] opts.filter? cal.effIsJitB cal.hasGcB cal.seed (some caseCycleNs) (some caseAllCold)
            let replayPathC ← writeProfileReplayFile tmpDir s!"probe_replay_case_{ti}_c.jsonl"
              #[pcC] opts.filter? cal.effIsJitC cal.hasGcC cal.seed (some caseCycleNs) (some caseAllCold)
            match ← capturePairedProbeProfilesWithLock
                lockedOpt 1 opts.timeoutMs opts.minStackBytes baseTag candTag
                ep.argvB ep.cwdB pEnvB pUnsetB isOwnedB ep.argvC ep.cwdC pEnvC pUnsetC isOwnedC
                (timingScope := timingScope) (isSuite := true)
                rootB? rootC? extraRootsB extraRootsC
                (stdinFileB? := some replayPathB) (stdinFileC? := some replayPathC)
                (event := profileEvent) (subLock? := lockedSub?)
                (failOnUnavail? := some (!firstCaptured && opts.profilerOpt != .auto)) with
            | .error e => return .error e
            | .ok (pUsed, cNote?, cDiffs?, lock?) =>
              if cDiffs?.isNone && !firstCaptured then
                profileNote? := cNote?
                break
              if !firstCaptured then
                firstCaptured := true
                profilerUsed := pUsed
                if let some (lOpt, lSub?) := lock? then
                  lockedOpt := lOpt
                  lockedSub? := lSub?
              caseProfiles := caseProfiles.push {
                caseId := cr.id,
                basePerIterNs := cr.basePerIterNs,
                candPerIterNs := cr.candPerIterNs,
                deltaBps := cr.deltaBps,
                factor := cr.factor,
                profilerUsed := pUsed,
                note? := cNote?,
                diffs? := cDiffs?
              }
      | none =>
        let allCold := cal.profileCasesB.all (·.cold) && cal.profileCasesC.all (·.cold)
        let replayPathB ← writeProfileReplayFile tmpDir "probe_replay_b.jsonl" cal.profileCasesB opts.filter? cal.effIsJitB cal.hasGcB cal.seed (some cal.maxCaseCycleNs) (some allCold)
        let replayPathC ← writeProfileReplayFile tmpDir "probe_replay_c.jsonl" cal.profileCasesC opts.filter? cal.effIsJitC cal.hasGcC cal.seed (some cal.maxCaseCycleNs) (some allCold)
        match ← capturePairedProbeProfiles
            opts.profilerOpt 1 opts.timeoutMs opts.minStackBytes baseTag candTag
            ep.argvB ep.cwdB pEnvB pUnsetB isOwnedB ep.argvC ep.cwdC pEnvC pUnsetC isOwnedC
            (timingScope := timingScope) (isSuite := true)
            rootB? rootC? extraRootsB extraRootsC
            (stdinFileB? := some replayPathB) (stdinFileC? := some replayPathC)
            (event := profileEvent) with
        | .ok (pUsed, note?, ds?) =>
          profilerUsed := pUsed; profileNote? := note?; diffs? := ds?
        | .error e => return .error e

    let singleDelta? : Option Int :=
      if m == 1 && caseReports.size == 1 then some caseReports[0]!.deltaBps else none
    let overallDelta : Int := match singleDelta?, overallGeo? with
      | some d, _       => d
      | none, some gm   => factorToDeltaBps gm
      | none, none      => 0
    let geoFields : List (String × Json) := match overallGeo? with
      | some gm => [("overall_geo_mean_factor", jsonFloat gm),
                    ("overall_geo_mean_delta_bps", toJson overallDelta)]
      | none    => []
    let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
    let coreFieldsBase : List (String × Json) := [
      ("command", "probe"), ("suite_mode", Json.bool true), ("reps", reps),
      ("active_cases", toJson m),
      ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
      ("delta_bps", toJson overallDelta), ("factor", jsonFloat (overallGeo?.getD 0.0)),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("profiler", profilerUsed),
      ("groups", Json.arr (groups.map suiteGroupToJson)),
      ("cases", Json.arr (caseReports.map (suiteCaseReportToJson · false)))
    ]
    let coreFields : List (String × Json) :=
      coreFieldsBase ++ profileEventJsonFields profileEvent (profilerUsed != "none")
    let mut fields : List (String × Json) :=
      coreFields ++ geoFields ++ pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields
    if !skippedJson.isEmpty then fields := fields ++ [("skipped", Json.arr skippedJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    if !caseProfiles.isEmpty then
      let cpArr := caseProfiles.map fun cp =>
        let baseF : List (String × Json) := [
          ("id", Json.str cp.caseId),
          ("base_ns_per_iter", toJson cp.basePerIterNs),
          ("cand_ns_per_iter", toJson cp.candPerIterNs),
          ("delta_bps", toJson cp.deltaBps),
          ("factor", jsonFloat cp.factor),
          ("profiler", Json.str cp.profilerUsed)
        ]
        let evF := profileEventJsonFields profileEvent (cp.profilerUsed != "none")
        let diffF : List (String × Json) := match cp.diffs? with
          | some (cDiffs, cTotDelta) => mcKenneyDiffJsonFields cDiffs cTotDelta profileEvent
          | none                     => []
        let noteF : List (String × Json) := match cp.note? with
          | some cn => [("profile_note", Json.str cn)]
          | none    => []
        Json.mkObj (baseF ++ evF ++ diffF ++ noteF)
      fields := fields ++ [("profile_mode", Json.str "per_case"), ("case_profiles", Json.arr cpArr)]
    else if let some (diffs, totDelta) := diffs? then
      fields := fields ++ mcKenneyDiffJsonFields diffs totDelta profileEvent
    let verbose := p.hasFlag "verbose"
    let renderText : IO Unit := do
      IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"}, suite: {m} {plural m "case" "cases"})"
      printSuiteSummary suiteSummary none (showCerts := false) (verbose := verbose)
      IO.println s!"  Peak RSS: {fmtBytes medBMem} -> {fmtBytes medCMem} ({fmtPeakRssDelta medBMem memDeltaBps})"
      if let some w := pCoreWarn? then IO.println s!"  Warning: {w}"
      if let some note := profileNote? then IO.println s!"  Note: {note}"
      if !caseProfiles.isEmpty then
        let evTag := if profileEvent == .cpu then "" else s!", {profileEvent.asStr}"
        IO.println s!"  Per-Case McKenney Diffs (top {caseProfiles.size} largest |Δ|{evTag}):"
        for cp in caseProfiles do
          IO.println s!"    [{cp.caseId}] ({fmtDurationNs cp.basePerIterNs} -> {fmtDurationNs cp.candPerIterNs}, {fmtTimeDeltaWithFactor cp.basePerIterNs cp.deltaBps cp.factor}):"
          if let some cn := cp.note? then
            IO.println s!"      Note: {cn}"
          if let some (cDiffs, cTotDelta) := cp.diffs? then
            let cEvTag := fmtProfilerTag cp.profilerUsed profileEvent
            printMcKenneyDiff s!"Owned-Code McKenney Diff{cEvTag}" cDiffs cTotDelta (indent := "      ") (event := profileEvent)
      else if let some (diffs, totDelta) := diffs? then
        let evTag := fmtProfilerTag profilerUsed profileEvent
        printMcKenneyDiff s!"Owned-Code McKenney Diff{evTag}" diffs totDelta (event := profileEvent)
    return .ok {
      parityMismatch := false, isSuite := true, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix,
      baseWallNs := medBWall, candWallNs := medCWall,
      deltaBps := overallDelta, factor := overallGeo?.getD 0.0,
      basePeakMemBytes := medBMem, candPeakMemBytes := medCMem, memDeltaBps,
      jsonFields := fields, renderText
    }

private def runPairedProbeDispatch (isSuite : Bool) (cfg : Config) (p : Parsed)
    (ep : PairedEndpoints) (opts : PairedProbeOpts) : IO (Except String ProbeOutcome) :=
  if isSuite then runPairedSuiteProbe cfg p ep opts
  else runPairedProbe cfg p ep opts

private def multiCellProfileDisabledNote : String :=
  "live profiling skipped in multi-cell probe (pass --profiler auto|samply|perf|xctrace|python|jvm|jfr|asprof to enable, or probe a single cell)"

private def validateMultiCellProbeProfileFlags (p : Parsed) (isMultiCell : Bool)
    (explicitProfiler? : Option ProfilerOpt) (profileCasesN? : Option Nat) : Except String Unit := do
  if isMultiCell && p.hasFlag "profile-event" && explicitProfiler?.isNone then
    throw "--profile-event in multi-cell probe requires --profiler <backend> (other than 'none')"
  if isMultiCell && profileCasesN?.isSome && explicitProfiler?.isNone then
    throw "--profile-cases in multi-cell probe requires --profiler <backend> (other than 'none')"

def runProbe (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let suiteArgs := pre.suitePassArgs
  match parseOfflineProfilePair p pre with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (pA, pB)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
    let (isOwned, normRoot?, normExtras) ← resolveLocalOwnership p cfg ""
    let irA ← match ← loadProfileFile pA isOwned (event := profileEvent) with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let irB ← match ← loadProfileFile pB isOwned (event := profileEvent) with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let (diffs, totDelta) := diffOwnedProfiles irA irB normRoot? normRoot? normExtras normExtras
    if jsonMode then
      let fs : List (String × Json) :=
        [("command", Json.str "probe"), ("profiler", Json.str "file")] ++
        mcKenneyDiffJsonFields diffs totDelta profileEvent ++
        profileEventJsonFields profileEvent
      IO.println <| (Json.mkObj fs).pretty
    else
      let evTag := fmtProfilerTag "file" profileEvent
      printMcKenneyDiff s!"Owned-Code McKenney Profile Diff{evTag}" diffs totDelta (indent := "") (event := profileEvent)
    return 0
  | .ok none => pure ()

  let reps := (p.flag? "reps" |>.map (·.as! Nat)).getD 3
  if reps == 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  if let .error e := validateCommonGitBuildFlags p then
    IO.eprintln s!"error: {e}"; return 1
  let (hasSideOv, sideOv, baseArgsToks, candArgsToks) ← match parseSideOverrides p pre with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let explicitProfiler? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if p.hasFlag "profile-event" && explicitProfiler? == some .none then
    IO.eprintln "error: --profile-event cannot be combined with --profiler none"
    return 1
  if profileCasesN?.isSome && explicitProfiler? == some .none then
    IO.eprintln "error: --profile-cases cannot be combined with --profiler none"
    return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliMetric? := p.flag? "metric" |>.map (·.as! CompareMetric)
  let noWarmup := p.hasFlag "no-warmup"
  let allMode := p.hasFlag "all"
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  if p.hasFlag "profile-event" && listMode then
    IO.eprintln "error: --profile-event cannot be combined with --list"
    return 1
  if profileCasesN?.isSome && listMode then
    IO.eprintln "error: --profile-cases cannot be combined with --list"
    return 1
  if cliMetric?.isSome && listMode then
    IO.eprintln "error: --metric cannot be combined with --list"
    return 1
  if noWarmup && listMode then
    IO.eprintln "error: --no-warmup cannot be combined with --list"
    return 1
  let harnessFrom? := p.flag? "harness-from" |>.map (·.as! HarnessFrom)
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match parseExplicitCmdPair p pre with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cp ← match ← prepareCmdPairTarget p argvB0Raw argvC0Raw suiteFlag filter? suiteArgs cliStackMb? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listCmdBaseSuite "probe" cp filter? jsonMode
    if profileCasesN?.isSome && !cp.isSuite then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if noWarmup && cp.isSuite then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    let effMetric := cp.cfg.effectiveMetric none cliMetric? (isSuite := cp.isSuite)
    if let .error e := validateSuiteMetricWall cp.isSuite effMetric then
      IO.eprintln s!"error: {e}"; return 1
    let isJitB ← detectRuntimeIsJit none none cp.argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none cp.argvC[0]? "."
    let ep := PairedEndpoints.fromCmdPair cp
    let opts : PairedProbeOpts := {
      reps, profilerOpt := explicitProfiler?.getD .auto,
      isJitB, isJitC, filter?,
      timeoutMs := if cp.isSuite then 300000 else 120000,
      minStackBytes := cp.effStackBytes, metric := effMetric, noWarmup
    }
    match ← runPairedProbeDispatch cp.isSuite cp.cfg p ep opts with
    | .ok o    => return ← emitSingleProbeOutcome o jsonMode
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  -- Non-git runtime/extras/args/env A/B probe
  match parseRuntimePairFlags p hasSideOv sideOv baseArgsToks candArgsToks with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (_, _, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "probe" allMode suiteFlag filter? suiteArgs cliStackMb? cliMetric? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listRuntimePairSuites "probe" pairs jsonMode
    if let .error e := validateMultiCellProbeProfileFlags p isMultiCell explicitProfiler? profileCasesN? then
      IO.eprintln s!"error: {e}"; return 1
    if profileCasesN?.isSome && pairs.any (!·.isSuite) then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if profileCasesN?.isSome && activePairs.any (!·.isSuite) then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if noWarmup && activePairs.any (·.isSuite) then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    for rp in activePairs do
      if let .error e := validateSuiteMetricWall rp.isSuite rp.metric then
        IO.eprintln s!"error: {e}"; return 1
    maybeWarnIdenticalRuntimePair activePairs
    let runPairCell (rp : ResolvedRuntimePair) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let ep := PairedEndpoints.fromRuntimePair rp
      let opts : PairedProbeOpts := {
        reps, profilerOpt := effProfiler,
        isJitB := rp.isJitB, isJitC := rp.isJitC,
        explicitJitB? := rp.explicitJitB?, explicitJitC? := rp.explicitJitC?,
        filter? := rp.filter?, timeoutMs := rp.timeoutMs,
        minStackBytes := rp.minStackBytes, metric := rp.metric, noWarmup,
        seedEnvKeys? := rp.seedEnv?, benchOwnedPrefixes? := rp.ownedPrefixes?
      }
      runPairedProbeDispatch rp.isSuite rp.cfg p ep opts
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then some multiCellProfileDisabledNote
        else none
      let res : Except String (Array ProbeOutcome) ← withCaffeinate do
        let mut outcomes : Array ProbeOutcome := Array.emptyWithCapacity activePairs.size
        for rp in activePairs do
          match ← runPairCell rp effProfiler with
          | .ok o    => outcomes := outcomes.push o
          | .error e =>
            let lbl := rp.benchId?.getD "benchmark"
            return .error s!"benchmark '{lbl}': {e}"
        return .ok outcomes
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok outcomes =>
        let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
        return ← emitMultiCellProbeOutcomes outcomes (makeGitJsonFields none none topRtPair) multiProfileNote? jsonMode
    else
      let some rp := activePairs[0]? | do IO.eprintln "error: no benchmark cell to probe"; return 1
      let effProfiler := explicitProfiler?.getD .auto
      match ← runPairCell rp effProfiler with
      | .ok o    => return ← emitSingleProbeOutcome o jsonMode
      | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  let gs ← match ← prepareGitRunSetup p
      (fun lbl => s!"probe requires --cmd-base/--cmd-cand, --profile-base/--profile-cand, --cmd <cmd>, or a [[benchmarks]] entry in {lbl}")
      allMode suiteFlag jsonMode filter? suiteArgs harnessFrom? cliStackMb? cliMetric? with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cfg := gs.cfg
  let anchorDir := gs.anchorDir
  let cfgLabel := gs.cfgLabel
  let buildAtRoot := gs.buildAtRoot
  let baseRef := gs.baseRef
  let candRef := gs.candRef
  let shareCaches := gs.shareCaches
  let warmWorktrees := gs.warmWorktrees
  let forceBuild := gs.forceBuild
  let isMultiCell := gs.isMultiCell
  let cells := gs.cells

  if listMode then
    return ← listSuiteCellsInRef "probe" cfg anchorDir shareCaches (p.hasFlag "no-build") buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? cells jsonMode cliStackMb? warmWorktrees
      forceBuild baseArgsToks candArgsToks sideOv

  if let .error e := validateMultiCellProbeProfileFlags p isMultiCell explicitProfiler? profileCasesN? then
    IO.eprintln s!"error: {e}"; return 1
  if profileCasesN?.isSome && cells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if !(allMode && filter?.isSome) then
    if noWarmup && cells.any (·.isSuite) then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    for cell in cells do
      if let .error e := validateSuiteMetricWall cell.isSuite cell.metric then
        IO.eprintln s!"error: {e}"; return 1

  let buildTasks ← match resolveBuildTasks cfg cells (p.hasFlag "no-build") buildAtRoot cliStackMb? with
    | .ok ts   => pure ts
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let effSharePaths := cfg.effectiveSharePaths (cells.toList.map (·.sharePaths))

  let runGitProbe := withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
      (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
    if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells baseArgsToks candArgsToks sideOv with
      | .ok cs   => pure cs
      | .error e => return .error e
    if profileCasesN?.isSome && activeCells.any (!·.isSuite) then
      return .error "--profile-cases requires a suite benchmark (suite = true or --suite)"
    if noWarmup && activeCells.any (·.isSuite) then
      return .error "--no-warmup is only supported for non-suite benchmarks"
    for cell in activeCells do
      if let .error e := validateSuiteMetricWall cell.isSuite cell.metric then
        return .error e
    let runCell (cell : CompareCell) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
        | .ok x    => pure x
        | .error e => return .error e
      let ep := PairedEndpoints.fromGitCell pair cell m sideOv
      let defTimeoutSec := if cell.isSuite then 300 else 120
      let opts : PairedProbeOpts := {
        reps, profilerOpt := effProfiler,
        isJitB := m.isJitB, isJitC := m.isJitC,
        explicitJitB? := cell.explicitJit?, explicitJitC? := cell.explicitJit?,
        filter? := cell.filter?,
        timeoutMs := (cell.timeoutSeconds.getD defTimeoutSec) * 1000,
        minStackBytes := cell.minStackBytes, metric := cell.metric, noWarmup,
        harnessFrom?, seedEnvKeys? := cell.seedEnv?,
        benchOwnedPrefixes? := cell.ownedPrefixes?
      }
      runPairedProbeDispatch cell.isSuite cfg p ep opts
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then some multiCellProfileDisabledNote
        else none
      let mut outcomes : Array ProbeOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runCell cell effProfiler with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let rc ← emitMultiCellProbeOutcomes outcomes (makeGitJsonFields (some (pair, none)) none none none sideOv) multiProfileNote? jsonMode
      return .ok rc
    else
      let some cell := activeCells[0]? | return .error "no benchmark cell to probe"
      let effProfiler := explicitProfiler?.getD .auto
      match ← runCell cell effProfiler with
      | .error e => return .error e
      | .ok o    => return .ok (← emitSingleProbeOutcome o jsonMode)
  match ← (if isMultiCell then withCaffeinate runGitProbe else runGitProbe) with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

def mkProbeCmd (pre : CliPreparse) : Cmd :=
  let run := runProbe pre
  `[Cli|
    probe VIA run;
    "Fast timing + live or offline owned-code McKenney profile diff (git refs, runtime/extras A/B, commands, or --profile-base/--profile-cand)."
    FLAGS:
      base : String;           "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
      cand : String;           "Candidate git ref (default: WORKTREE)."
      bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
      runtime : String;        "Runtime executable or alias to substitute for {runtime}."
      extra : String;          "Optional project extra for uv runtimes (repeatable or comma-separated)."
      "all-extras";            "Install all optional project extras for uv runtimes."
      "no-extras";             "Install no optional project extras (clears [uv] default extras)."
      "base-runtime" : String; "Baseline runtime alias/exe for non-git runtime-vs-runtime probe."
      "cand-runtime" : String; "Candidate runtime alias/exe for non-git runtime-vs-runtime probe."
      "base-extra" : String;   "Baseline optional extra for local A/B probe (repeatable or comma-separated)."
      "base-all-extras";       "Install all optional extras on baseline in local A/B probe."
      "base-no-extras";        "Install no optional extras on baseline in local A/B probe."
      "cand-extra" : String;   "Candidate optional extra for local A/B probe (repeatable or comma-separated)."
      "cand-all-extras";       "Install all optional extras on candidate in local A/B probe."
      "cand-no-extras";        "Install no optional extras on candidate in local A/B probe."
      "base-args" : String;    "Extra CLI arguments appended to baseline command (repeatable; local A/B unless --base/--cand is set)."
      "cand-args" : String;    "Extra CLI arguments appended to candidate command (repeatable; local A/B unless --base/--cand is set)."
      "base-env" : String;     "Baseline environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
      "cand-env" : String;     "Candidate environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
      all;                     "Probe every default [[benchmarks]] x matrix cell from melpomene.toml."
      suite;                   "Treat command as a multi-case suite speaking Worker Protocol v1."
      k, filter : String;      "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
      list;                    "List matched suite cases and exit without running benchmarks."
      "harness-from" : HarnessFrom; "Bind {harness_root} from 'base' or 'cand' across both refs."
      cmd : String;            "Benchmark command to run in both git refs (overrides melpomene.toml)."
      input : String;          "Value to substitute for {input} in benchmark command."
      "no-build";              "Skip build_cmd in git-ref mode."
      "force-build";           "Force running build_cmd even when warm worktree build stamps match."
      "no-share-caches";       "Disable sharing/cloning .lake/packages, .venv, and share_paths into worktrees."
      "warm-worktrees";        "Persist and reuse git worktree slots in .melpomene/worktrees/ for faster incremental builds."
      "no-warm-worktrees";     "Disable warm reusable worktrees even if warm_worktrees = true in melpomene.toml."
      "cmd-base" : String;     "Explicit baseline command (bypasses git-ref mode)."
      "cmd-cand" : String;     "Explicit candidate command (bypasses git-ref mode)."
      "profile-base" : String; "Offline baseline profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
      "profile-cand" : String; "Offline candidate profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
      reps : Nat;                  "Paired timing repetitions after warmup (default: 3)."
      "no-warmup";                 "Skip the unmeasured warmup pair before timing reps (non-suite benchmarks)."
      metric : CompareMetric;      "Primary comparison metric for non-suite benchmarks (wall, instructions, cycles, user, or minor-faults)."
      "min-stack-mb" : Nat;        "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
      profiler : ProfilerOpt;      "Live capture backend (auto, samply, perf, xctrace, python, jvm, jfr, asprof, or none)."
      "profile-event" : ProfileEvent; "Profiling channel (cpu, wall, lock, or alloc; default: cpu)."
      "profile-cases" : Nat;       "Profile the top N largest-|Δ| suite cases individually (paired McKenney diffs)."
      "owned-prefix" : String;     "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
      v, verbose;              "Print all suite cases and skip reasons without truncation."
      format : OutputFormat;   "Output format (text or json)."
      json;                    "Shorthand for --format json."
      config : String;         "Path to melpomene.toml."
  ]

end Melpomene.Cli
