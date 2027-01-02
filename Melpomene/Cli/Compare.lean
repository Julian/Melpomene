import Cli
import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime
import Melpomene.Cli.Common

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Git
open Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime

private structure CompareOutcome where
  verdict           : Verdict
  metric            : CompareMetric := .wall
  blocksUsed        : Nat
  looksEvaluated    : Nat
  deltaBps          : Int
  factor            : Float := 0.0
  layoutFloorBps    : Nat := 0
  baseMeanNs        : Nat := 0
  candMeanNs        : Nat := 0
  baseMetricMean    : Nat := 0
  candMetricMean    : Nat := 0
  baseMetricSum     : Nat := 0
  candMetricSum     : Nat := 0
  candMedianWallNs? : Option Nat := none
  candMinWallNs?    : Option Nat := none
  candIqrWallNs?    : Option Nat := none
  baseUserMeanNs?   : Option Nat := none
  candUserMeanNs?   : Option Nat := none
  baseSysMeanNs?    : Option Nat := none
  candSysMeanNs?    : Option Nat := none
  baseInstMean?     : Option Nat := none
  candInstMean?     : Option Nat := none
  baseCycMean?      : Option Nat := none
  candCycMean?      : Option Nat := none
  baseIpcX100?      : Option Nat := none
  candIpcX100?      : Option Nat := none
  baseMinFaults?    : Option Nat := none
  candMinFaults?    : Option Nat := none
  baseMajFaults?    : Option Nat := none
  candMajFaults?    : Option Nat := none
  baseVolCtx?       : Option Nat := none
  candVolCtx?       : Option Nat := none
  baseInvolCtx?     : Option Nat := none
  candInvolCtx?     : Option Nat := none
  candPCoreBps?     : Option Nat := none
  candMinCasePCore? : Option (String × Nat) := none
  driftBlocked      : Bool := false
  insufficientDf    : Bool := false
  deltaCi?          : Option (Int × Int) := none
  basePeakMemBytes  : Nat
  candPeakMemBytes  : Nat
  memDeltaBps       : Int
  steadyState       : Bool := false
  baseStartupNs     : Nat := 0
  candStartupNs     : Nat := 0
  pCoreWarning?     : Option String := none
  involCtxWarning?  : Option String := none
  pmuGapWarning?    : Option String := none
  jitBlocksNote?    : Option String := none
  suiteSummary?     : Option SuiteSummaryDisplay := none
  reason?           : Option String
  benchGroup?       : Option String := none
  cellLabel         : String := ""
  headerPrefix      : String
  jsonFields        : List (String × Json)

private def saveCompareCandidateBaseline (anchor name : String) (overwrite : Bool)
    (o : CompareOutcome) (finalVerdict : Verdict) (finalReason? : Option String)
    (benchId? runtime? runtimeSpec? filter? : Option String) (suiteArgs : Array String)
    (gitSha? : Option String) (gitDirty? : Option Bool)
    (input? : Option String := none) (cmd? : Option String := none)
    (extras? : Option (Array String) := none) (allExtras? : Option Bool := none)
    (extraArgs : Array String := #[]) (extraEnv : Array (String × String) := #[]) : IO (Except String SaveOutcome) := do
  let refuse? : Option String :=
    match finalVerdict with
    | .parityMismatch | .verifyFailed _ =>
      some s!"verdict was {finalVerdict.name}"
    | .inconclusive r =>
      if r == "differential_drift" || r == "insufficient_df_eff" || r == "e_core_skew" then
        some s!"verdict was INCONCLUSIVE ({fmtVerdictReason r})"
      else none
    | _ => none
  let refuse? := refuse? <|>
    (if o.driftBlocked then some "measurement exhibited differential drift"
     else if o.insufficientDf then some "measurement had insufficient effective degrees of freedom"
     else none)
  let refuse? := refuse? <|>
    (o.candPCoreBps?.bind fun cp =>
      if cp < 9000 then
        some s!"candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)"
      else none)
  let refuse? := refuse? <|>
    (o.candMinCasePCore?.map fun (cid, cp) =>
      s!"case '{cid}' candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)")
  if let some why := refuse? then
    IO.eprintln s!"warning: baseline '{name}' not saved because {why}"
    return .ok (.refused name why)
  let (osStr, archStr) ← captureHostMeta
  let epochS ← currentEpochSeconds
  let timingMode? := some (if o.steadyState then "steady_state" else "wall")
  let snap : SavedBaseline := match o.suiteSummary? with
    | some ss =>
      let cases := ss.cases.map fun c =>
        let singleIt := c.singleRoundIters?.getD c.iters
        { id := c.id, group := c.group, iters := singleIt,
          perIterNs := c.candPerIterNs,
          medianPerIterNs? := c.candMedianPerIterNs?,
          minPerIterNs? := c.candMinPerIterNs?,
          iqrPerIterNs? := c.candIqrPerIterNs?,
          parity? := c.parity?, extraInfo? := c.extraInfo?,
          diagnostics? := c.candDiagnostics? }
      let approxWall := cases.foldl (fun acc c => acc + c.perIterNs * c.iters) 0
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := true, filter? := filter?, suiteArgs := suiteArgs,
        extraArgs := extraArgs, extraEnv := extraEnv,
        verdict? := some finalVerdict.name, verdictReason? := finalReason?,
        wallNs := approxWall, peakMemBytes := o.candPeakMemBytes,
        pCoreShareBps? := o.candPCoreBps?, cases, skippedCases := ss.skippedCases }
    | none =>
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := false, suiteArgs := suiteArgs,
        extraArgs := extraArgs, extraEnv := extraEnv,
        verdict? := some finalVerdict.name, verdictReason? := finalReason?,
        metric? := if o.metric == .wall then none else some o.metric.asStr,
        wallNs := o.candMeanNs,
        medianWallNs? := o.candMedianWallNs?, minWallNs? := o.candMinWallNs?, iqrWallNs? := o.candIqrWallNs?,
        userNs? := o.candUserMeanNs?, sysNs? := o.candSysMeanNs?,
        peakMemBytes := o.candPeakMemBytes,
        instructions? := o.candInstMean?, cycles? := o.candCycMean?,
        pCoreShareBps? := o.candPCoreBps?, ipcX100? := o.candIpcX100?,
        minorFaults? := o.candMinFaults?, majorFaults? := o.candMajFaults?,
        volCtxSwitches? := o.candVolCtx?, involCtxSwitches? := o.candInvolCtx? }
  match ← saveBaseline anchor snap overwrite with
  | .ok dst  => return .ok (.saved name dst.toString)
  | .error e => return .error e

private def CompareOutcome.jsonObj (o : CompareOutcome) : Json :=
  Json.mkObj o.jsonFields

private def printCompareOutcome (o : CompareOutcome) (verbose : Bool := false) : IO Unit := do
  match o.verdict with
  | .parityMismatch =>
    let r := o.reason?.getD "stdout differs between baseline and candidate"
    IO.println s!"{o.headerPrefix} — Verdict: PARITY_MISMATCH ({r})"
  | _ =>
    let vLabel := match o.reason? with
      | some r => s!"{o.verdict.name} ({fmtVerdictReason r o.layoutFloorBps})"
      | none   => o.verdict.name
    IO.println s!"{o.headerPrefix} ({o.blocksUsed} {plural o.blocksUsed "block" "blocks"}, {o.looksEvaluated} {plural o.looksEvaluated "look" "looks"}) — Verdict: {vLabel}"
    match o.suiteSummary? with
    | some ss =>
      printSuiteSummary ss o.deltaCi? (showCerts := true) (verbose := verbose)
      IO.println s!"  Peak RSS: {fmtBytes o.basePeakMemBytes} -> {fmtBytes o.candPeakMemBytes} ({fmtPeakRssDelta o.basePeakMemBytes o.memDeltaBps})"
    | none =>
      let ciPart := match o.deltaCi? with
        | some (lo, hi) => s!"; 95% CI [{fmtDeltaBps lo}, {fmtDeltaBps hi}]"
        | none          => ""
      let userSysLine? := fmtPairUserSysLine? o.baseUserMeanNs? o.candUserMeanNs? o.baseSysMeanNs? o.candSysMeanNs?
      let lblW := if o.metric != .wall then 22 else if o.steadyState then 20 else if userSysLine?.isSome then 17 else 12
      if o.metric == .wall then
        let metricLbl := padRight (if o.steadyState then "Steady-state (mean):" else "Time (mean):") lblW
        IO.println s!"  {metricLbl} {fmtDurationNs o.baseMeanNs} -> {fmtDurationNs o.candMeanNs} ({fmtTimeDeltaWithFactor o.baseMeanNs o.deltaBps o.factor}{ciPart})"
      else
        let testedLbl := padRight s!"{o.metric.displayName} (mean):" lblW
        let baseRef := if o.baseMetricMean > 0 then o.baseMetricMean else o.baseMetricSum
        IO.println s!"  {testedLbl} {fmtMetricVal o.metric o.baseMetricMean} -> {fmtMetricVal o.metric o.candMetricMean} ({fmtMetricDeltaWithFactor o.metric baseRef o.deltaBps o.factor}{ciPart})"
        let wallLbl := padRight (if o.steadyState then "Steady-state (mean):" else "Time (mean):") lblW
        let wallDelta := relDeltaBps o.baseMeanNs o.candMeanNs
        let wallFac := speedupRatio o.baseMeanNs o.candMeanNs
        IO.println s!"  {wallLbl} {fmtDurationNs o.baseMeanNs} -> {fmtDurationNs o.candMeanNs} ({fmtTimeDeltaWithFactor o.baseMeanNs wallDelta wallFac})"
      if o.steadyState then
        IO.println s!"  {padRight "Startup (median):" lblW} {fmtDurationNs o.baseStartupNs} -> {fmtDurationNs o.candStartupNs}"
      IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes o.basePeakMemBytes} -> {fmtBytes o.candPeakMemBytes} ({fmtPeakRssDelta o.basePeakMemBytes o.memDeltaBps})"
      if let some usLine := userSysLine? then
        IO.println s!"  {padRight "User/Sys (mean):" lblW} {usLine}"
      if let some cpuLine := fmtPairCpuLine? o.baseInstMean? o.candInstMean? o.baseCycMean? o.candCycMean? o.baseIpcX100? o.candIpcX100? then
        IO.println s!"  {padRight "CPU (mean):" lblW} {cpuLine}"
      if let some osLine := fmtPairRusageLine? o.baseMinFaults? o.candMinFaults? o.baseMajFaults? o.candMajFaults? o.baseVolCtx? o.candVolCtx? o.baseInvolCtx? o.candInvolCtx? then
        IO.println s!"  {padRight "OS (median):" lblW} {osLine}"
      if o.steadyState && o.metric != .wall then
        IO.println s!"  Note: primary metric '{o.metric.asStr}' measures whole-process execution (not scoped to READY..DONE)"
    if let some note := o.jitBlocksNote? then
      IO.println s!"  Note: {note}"
    if let some w := o.pCoreWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := o.involCtxWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := o.pmuGapWarning? then
      IO.println s!"  Warning: {w}"

private def emitSingleCompareResult (o : CompareOutcome) (finalVerdict : Verdict)
    (finalReason? : Option String) (verifyOutcomes : Array VerifyOutcome)
    (saveOut? : Option SaveOutcome) (jsonMode verbose : Bool) : IO Unit := do
  if jsonMode then
    let body := o.jsonFields.filter fun (k, _) => k != "command" && k != "verdict" && k != "reason"
    let updatedFields :=
      [("command", Json.str "compare"), ("verdict", Json.str finalVerdict.name)] ++
      (if finalVerdict != o.verdict then [("perf_verdict", Json.str o.verdict.name)] else []) ++
      body ++
      (match finalReason? with | some r => [("reason", Json.str r)] | none => []) ++
      (if !verifyOutcomes.isEmpty then [("verify", Json.arr (verifyOutcomes.map verifyOutcomeToJson))] else []) ++
      saveOutcomeJsonFields saveOut?
    IO.println <| (Json.mkObj updatedFields).pretty
  else
    printCompareOutcome { o with verdict := finalVerdict, reason? := finalReason? } verbose
    printVerifyOutcomes verifyOutcomes
    if let some (.saved sn dst) := saveOut? then
      IO.println s!"  Saved baseline '{sn}' -> {dst}"

private def compareOutcomeToSummaryRow (o : CompareOutcome) : MultiCellSummaryRow :=
  let lbl := if o.cellLabel.isEmpty then o.headerPrefix else o.cellLabel
  let basePrim :=
    if o.metric == .wall then o.baseMeanNs
    else if o.baseMetricMean > 0 then o.baseMetricMean
    else o.baseMetricSum
  let candPrim :=
    if o.metric == .wall then o.candMeanNs
    else if o.candMetricMean > 0 then o.candMetricMean
    else o.candMetricSum
  { label := lbl
    group := o.benchGroup?.getD (deriveBenchGroup lbl)
    metric := o.metric
    isSuite := o.suiteSummary?.isSome
    verdict? := some o.verdict.name
    parityMismatch := o.verdict == .parityMismatch
    basePrimary := basePrim
    candPrimary := candPrim
    deltaBps := o.deltaBps
    factor := o.factor
    baseWallNs := o.baseMeanNs
    candWallNs := o.candMeanNs
    baseUserNs? := o.baseUserMeanNs?
    candUserNs? := o.candUserMeanNs?
    baseInst? := o.baseInstMean?
    candInst? := o.candInstMean?
    baseCyc? := o.baseCycMean?
    candCyc? := o.candCycMean?
    baseMinFaults? := o.baseMinFaults?
    candMinFaults? := o.candMinFaults?
    basePeakMem := o.basePeakMemBytes
    candPeakMem := o.candPeakMemBytes
    memDeltaBps := o.memDeltaBps }

/-- Resolve effective `(uMax, minWin, jitBlocksNote?, jitJsonFields)` shared by plain and suite
    `compare` runs (including dynamic Wave-0 JIT upgrades). -/
private def resolveJitComparePlan (uMax0 minWin0 : Nat) (isJit uMaxExplicit minWinExplicit : Bool)
    (batchK : PosNat) : Nat × Nat × Option String × List (String × Json) :=
  let (uMax, minWin) := effectiveBlockParamsWithOverrides uMax0 minWin0 isJit uMaxExplicit minWinExplicit
  let note? : Option String :=
    if isJit && minWin < 32 then
      some s!"JIT benchmark using {uMax} blocks / min-win {minWin} (< 32 default JIT floor)"
    else none
  let fields : List (String × Json) :=
    (if isJit then [("jit", Json.bool true), ("min_win_blocks", toJson minWin)] else []) ++
    (match note? with | some note => [("jit_blocks_note", Json.str note)] | none => []) ++
    (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else [])
  (uMax, minWin, note?, fields)

/-- Execution and statistical options for paired `compare` runs (plain and suite). -/
private structure PairedCompareOpts where
  uMax0          : Nat
  minWin0        : Nat
  uMaxExplicit   : Bool := false
  minWinExplicit : Bool := false
  batchK         : PosNat := PosNat.one
  isJitB         : Bool := false
  isJitC         : Bool := false
  explicitJitB?  : Option Bool := none
  explicitJitC?  : Option Bool := none
  filter?        : Option String := none
  timeoutMs      : Nat := 120000
  minStackBytes  : Nat := 0
  metric         : CompareMetric := .wall
  seedEnvKeys?   : Option (Array String) := none
  cellObj        : CellObjectives := {}

private def runPairedCompare (cfg : Config) (p : Parsed) (ep : PairedEndpoints)
    (opts : PairedCompareOpts) : IO (Except String CompareOutcome) := do
  let isJit := opts.isJitB || opts.isJitC
  let metric := opts.metric
  let (uMax, minWin, jitBlocksNote?, jitJsonFields) :=
    resolveJitComparePlan opts.uMax0 opts.minWin0 isJit opts.uMaxExplicit opts.minWinExplicit opts.batchK
  let cliObj := parseCliObjectives p
  let ropeBps := (cliObj.ropeBps? <|> opts.cellObj.ropeBps?).getD cfg.ropeBps
  let regBps := (cliObj.regBps? <|> opts.cellObj.regBps?).getD cfg.regBps
  let floorBps := (cliObj.layoutFloorBps? <|> opts.cellObj.layoutFloorBps?).getD cfg.layoutFloorBps
  let maxMemBps := (cliObj.maxMemRegBps? <|> opts.cellObj.maxMemRegBps?).getD cfg.maxMemRegBps
  let memFloorBytes := (cliObj.memFloorBytes? <|> opts.cellObj.memFloorBytes?).getD cfg.memFloorBytes
  let gitJsonFields := makeGitJsonFields ep.gitMeta? ep.runtime? ep.runtimePair? ep.extras? ep.sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" ep.gitMeta? ep.runtime? isJit ep.runtimePair? ep.extras? ep.sideOv
  let cellLabel := (formatCellLabel (ep.gitMeta?.bind Prod.snd <|> ep.runtimePair?.bind RuntimePairMeta.benchId?) ep.runtime? ep.extras?).getD headerPrefix

  let mkParityOutcome (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("metric", Json.str metric.asStr),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jitJsonFields
    { verdict := .parityMismatch, metric, blocksUsed, looksEvaluated := 0, deltaBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix, jsonFields := fields }

  let progress ← ProgressReporter.create (isJsonMode p) headerPrefix
  try
  let plans := (buildLookPlan uMax minWin (batchK := opts.batchK)).toArray
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastEv : LookEval := default
  let mut basePrimary : Array Nat := Array.emptyWithCapacity uMax
  let mut candPrimary : Array Nat := Array.emptyWithCapacity uMax
  let mut baseNs : Array Nat := Array.emptyWithCapacity uMax
  let mut candNs : Array Nat := Array.emptyWithCapacity uMax
  let mut tel : PairTelemetryAcc := PairTelemetryAcc.emptyWithCapacity uMax

  let pe ← resolvePairEnvs cfg ep.argvB ep.argvC ep.gitMeta? ep.envB ep.envC? ep.rtExeB? ep.rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let (warmB0, warmC0) ← match ← runRandomizedPair ep.argvB ep.cwdB ep.argvC ep.cwdC baseTag candTag " during warmup" envB envC opts.timeoutMs opts.minStackBytes unsetB unsetC with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB0 warmC0 then
    return .ok (mkParityOutcome reason 0)
  let useSteady ← match checkTimingModeParity none warmB0 warmC0 with
    | .ok s         => pure s
    | .error reason => return .ok (mkParityOutcome reason 0)
  if (extractMetricSample metric warmB0).isNone || (extractMetricSample metric warmC0).isNone then
    return .error (metricUnavailableError metric)
  if isJit && !useSteady && max warmB0.wallNs warmC0.wallNs < 500000000 then
    for _ in 0...<2 do
      let (warmB, warmC) ← match ← runRandomizedPair ep.argvB ep.cwdB ep.argvC ep.cwdC baseTag candTag " during warmup" envB envC opts.timeoutMs opts.minStackBytes unsetB unsetC with
        | .ok pair => pure pair
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmB warmC then
        return .ok (mkParityOutcome reason 0)
      if let .error reason := checkTimingModeParity (some useSteady) warmB warmC then
        return .ok (mkParityOutcome reason 0)

  let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
  for blk in 0...<uMax do
    let runOneBlock : IO (Except String (Except String (ExecResult × ExecResult))) := do
      match ← runRandomizedPair ep.argvB ep.cwdB ep.argvC ep.cwdC baseTag candTag "" envB envC opts.timeoutMs opts.minStackBytes unsetB unsetC with
      | .error e => return .error e
      | .ok (resB, resC) =>
        if let .error reason := checkStdoutParity resB resC then
          return .ok (.error reason)
        if let .error reason := checkTimingModeParity (some useSteady) resB resC then
          return .ok (.error reason)
        return .ok (.ok (resB, resC))
    let mut pairRes ← match ← runOneBlock with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn (baseNs.size + 1))
      | .ok (.ok pr)     => pure pr
    if metric.isECoreSensitive && eCoreRetriesLeft > 0 && isECoreDip pairRes.1.pCoreShareBps pairRes.2.pCoreShareBps then
      eCoreRetriesLeft := eCoreRetriesLeft - 1
      progress.note s!"block {blk + 1}/{uMax} (retrying E-core dip)..."
      match ← runOneBlock with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn (baseNs.size + 1))
      | .ok (.ok pr2)    =>
        if isBetterPCorePair pairRes.1.pCoreShareBps pairRes.2.pCoreShareBps pr2.1.pCoreShareBps pr2.2.pCoreShareBps then
          pairRes := pr2
    let (resB, resC) := pairRes
    let (some bPrim, some cPrim) := (extractMetricSample metric resB, extractMetricSample metric resC)
      | return .error (metricUnavailableError metric)
    basePrimary := basePrimary.push bPrim
    candPrimary := candPrimary.push cPrim
    baseNs := baseNs.push resB.effectiveWallNs
    candNs := candNs.push resC.effectiveWallNs
    tel := tel.push resB resC useSteady
    progress.block (blk + 1) uMax

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if basePrimary.size >= plan.u then
        let ev := evalLook basePrimary.toList candPrimary.toList plan ropeBps regBps
        lastEv := ev
        lookIdx := lookIdx + 1
        let (curBasePCore?, curCandPCore?) := tel.curPCores
        if !metric.isECoreSensitive || !hasPersistentECoreSkew curBasePCore? curCandPCore? then
          if let some v := earlyStopVerdict ev minWin floorBps then
            earlyDec? := some {
              verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := lookIdx,
              deltaBps := ev.deltaBps, rhoCorr := ev.rhoCorr,
              dfEff := ev.dfEff, driftBlocked := ev.driftBlocked
            }
            break

  let dec0 := match earlyDec? with
    | some d => d
    | none   => finalizeDecision lastEv lookIdx minWin floorBps
  let basePrimSum : Nat := basePrimary.foldl (· + ·) 0
  let candPrimSum : Nat := candPrimary.foldl (· + ·) 0
  let baseMeanNs := meanNat baseNs
  let candMeanNs := meanNat candNs
  let baseMetricMean := meanNat basePrimary
  let candMetricMean := meanNat candPrimary
  let factor : Float := speedupRatio basePrimSum candPrimSum
  let deltaCi? :=
    if dec0.driftBlocked || dec0.dfEff.isNone then none
    else deltaCi95Bps basePrimary.toList candPrimary.toList
  let ts := tel.summarize (useMeanForCpu := true)
  let pmuGapWarn? := taskScopedPmuWarning? metric ts.baseUser? ts.candUser? ts.baseCyc? ts.candCyc?
  let eCoreChecked := applyECoreGateForMetric metric dec0.verdict ts.basePCore? ts.candPCore?
  let verdict := applyMemoryGate eCoreChecked ts.basePeakMem ts.candPeakMem maxMemBps memFloorBytes
  let reasonOpt : Option String := verdictReason? verdict
  let steadyJsonFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", Json.str "steady_state"),
       ("base_startup_ns", toJson ts.baseStartupNs), ("cand_startup_ns", toJson ts.candStartupNs)]
    else []
  let pCoreFields := pCoreJsonFields ts.basePCore? ts.candPCore? ts.pCoreWarning?
  let pmuWarnFields : List (String × Json) := match pmuGapWarn? with
    | some w => [("pmu_warning", Json.str w)]
    | none   => []
  let metricJsonFields : List (String × Json) :=
    [("metric", Json.str metric.asStr)] ++
    (if metric != .wall then
       [("base_metric_mean", toJson baseMetricMean), ("cand_metric_mean", toJson candMetricMean)] ++
       (if useSteady then [("metric_scope", Json.str "whole_process")] else [])
     else [])
  let ciJsonFields : List (String × Json) := match deltaCi? with
    | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
    | none          => []
  let baseFields : List (String × Json) := [
    ("command", "compare"), ("verdict", verdict.name),
    ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
    ("base_mean_ns", baseMeanNs), ("cand_mean_ns", candMeanNs),
    ("delta_bps", dec0.deltaBps), ("factor", jsonFloat factor),
    ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
    ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
    ("drift_blocked", dec0.driftBlocked),
    ("base_peak_mem_bytes", ts.basePeakMem), ("cand_peak_mem_bytes", ts.candPeakMem), ("mem_delta_bps", ts.memDeltaBps)
  ]
  let fields := baseFields ++ metricJsonFields ++ ciJsonFields ++ ts.jsonFields ++ pmuWarnFields ++ pCoreFields ++ gitJsonFields ++ jitJsonFields ++ steadyJsonFields ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, metric, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    deltaBps := dec0.deltaBps, factor, layoutFloorBps := floorBps, baseMeanNs, candMeanNs,
    baseMetricMean, candMetricMean, baseMetricSum := basePrimSum, candMetricSum := candPrimSum,
    candMedianWallNs? := some (medianNat candNs), candMinWallNs? := some (minNat candNs),
    candIqrWallNs? := some (iqrNat candNs),
    baseUserMeanNs? := ts.baseUser?, candUserMeanNs? := ts.candUser?,
    baseSysMeanNs? := ts.baseSys?, candSysMeanNs? := ts.candSys?,
    baseInstMean? := ts.baseInst?, candInstMean? := ts.candInst?,
    baseCycMean? := ts.baseCyc?, candCycMean? := ts.candCyc?,
    baseIpcX100? := ts.baseIpcX100?, candIpcX100? := ts.candIpcX100?,
    baseMinFaults? := ts.baseMinFaults?, candMinFaults? := ts.candMinFaults?,
    baseMajFaults? := ts.baseMajFaults?, candMajFaults? := ts.candMajFaults?,
    baseVolCtx? := ts.baseVolCtx?, candVolCtx? := ts.candVolCtx?,
    baseInvolCtx? := ts.baseInvolCtx?, candInvolCtx? := ts.candInvolCtx?,
    candPCoreBps? := ts.candPCore?,
    driftBlocked := dec0.driftBlocked, insufficientDf := dec0.dfEff.isNone,
    deltaCi?,
    basePeakMemBytes := ts.basePeakMem, candPeakMemBytes := ts.candPeakMem,
    memDeltaBps := ts.memDeltaBps, steadyState := useSteady,
    baseStartupNs := ts.baseStartupNs, candStartupNs := ts.candStartupNs,
    pCoreWarning? := ts.pCoreWarning?, involCtxWarning? := ts.involCtxWarn?,
    pmuGapWarning? := pmuGapWarn?, jitBlocksNote?,
    reason? := reasonOpt, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix, jsonFields := fields
  }
  finally
    progress.finish

/-- Paired A/B comparison for a multi-case suite (`suite = true` / `--suite`). Each paired block runs
    as an independent fresh `(base, cand)` Worker Protocol v1 wave with shared random `MEL_SUITE_SEED`,
    concurrent per-case warmup, optional pre-measurement `gc`, and randomized interleaved hot rounds. -/
private structure SuiteWaveSample where
  baseActive          : Array SuiteCaseSample
  candActive          : Array SuiteCaseSample
  baseMem             : Nat
  candMem             : Nat
  basePCore?          : Option Nat
  candPCore?          : Option Nat
  baseCasePCoreDeltas : Array (Option (Nat × Nat))
  candCasePCoreDeltas : Array (Option (Nat × Nat))

private def runPairedSuiteCompare (cfg : Config) (p : Parsed) (ep : PairedEndpoints)
    (opts : PairedCompareOpts) : IO (Except String CompareOutcome) := do
  let isJit0 := opts.isJitB || opts.isJitC
  let cliObj := parseCliObjectives p
  let ropeBps := (cliObj.ropeBps? <|> opts.cellObj.ropeBps?).getD cfg.ropeBps
  let regBps := (cliObj.regBps? <|> opts.cellObj.regBps?).getD cfg.regBps
  let floorBps := (cliObj.layoutFloorBps? <|> opts.cellObj.layoutFloorBps?).getD cfg.layoutFloorBps
  let maxMemBps := (cliObj.maxMemRegBps? <|> opts.cellObj.maxMemRegBps?).getD cfg.maxMemRegBps
  let memFloorBytes := (cliObj.memFloorBytes? <|> opts.cellObj.memFloorBytes?).getD cfg.memFloorBytes
  let gitJsonFields := makeGitJsonFields ep.gitMeta? ep.runtime? ep.runtimePair? ep.extras? ep.sideOv
  let (hp0, bt0, ct0) := makePairTags "Compare" ep.gitMeta? ep.runtime? isJit0 ep.runtimePair? ep.extras? ep.sideOv
  let cellLabel := (formatCellLabel (ep.gitMeta?.bind Prod.snd <|> ep.runtimePair?.bind RuntimePairMeta.benchId?) ep.runtime? ep.extras?).getD hp0

  let mkParityOutcome (hdr : String) (jFields : List (String × Json)) (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jFields
    { verdict := .parityMismatch, blocksUsed, looksEvaluated := 0, deltaBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix := hdr, jsonFields := fields }

  let allowSkipInt := ep.runtimePair?.isSome
  let progress ← ProgressReporter.create (isJsonMode p) hp0
  try
  let pe ← resolvePairEnvs cfg ep.argvB ep.argvC ep.gitMeta? ep.envB ep.envC? ep.rtExeB? ep.rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let mut effIsJitB := opts.isJitB
  let mut effIsJitC := opts.isJitC
  let mut isJit := isJit0
  let (uInit, mwInit, noteInit, jFieldsInit) :=
    resolveJitComparePlan opts.uMax0 opts.minWin0 isJit opts.uMaxExplicit opts.minWinExplicit opts.batchK
  let mut uMax := uInit
  let mut minWin := mwInit
  let mut jitBlocksNote? := noteInit
  let mut jitJsonFields := jFieldsInit
  let mut headerPrefix := hp0
  let mut baseTag := bt0
  let mut candTag := ct0
  progress.note "calibrating..."
  let calSubProg (done tot : Nat) : IO Unit :=
    if tot >= 10 then progress.note s!"calibrating (case {done}/{tot})" else pure ()
  let cal ← match ← calibratePairedSuiteWave ep.argvB ep.cwdB envB baseTag ep.argvC ep.cwdC envC candTag
      opts.filter? opts.timeoutMs effIsJitB calSubProg effIsJitC allowSkipInt opts.minStackBytes
      opts.explicitJitB? opts.explicitJitC? opts.seedEnvKeys? opts.seedEnvKeys? unsetB unsetC with
    | .error e         => return .error e
    | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn 0)
    | .ok (.ok cal)    => pure cal
  let waveCal? : Option SuiteWaveCal := some cal
  let warmSuiteB : SuiteRunResult := cal.template
  let baseAct0 : Array SuiteCaseSample := cal.template.cases.filter (·.isActive)
  let skipped0 : Array SuiteCaseSample := cal.skipped
  let weightBaseNs : Array Nat := cal.weightBaseNs
  effIsJitB := cal.effIsJitB
  effIsJitC := cal.effIsJitC
  let newIsJit := effIsJitB || effIsJitC
  if newIsJit != isJit then
    isJit := newIsJit
    let (u2, mw2, note2, jFields2) :=
      resolveJitComparePlan opts.uMax0 opts.minWin0 isJit opts.uMaxExplicit opts.minWinExplicit opts.batchK
    uMax := u2; minWin := mw2; jitBlocksNote? := note2; jitJsonFields := jFields2
    let (hp2, bt2, ct2) := makePairTags "Compare" ep.gitMeta? ep.runtime? isJit ep.runtimePair? ep.extras? ep.sideOv
    headerPrefix := hp2; baseTag := bt2; candTag := ct2
    progress.setLabel hp2

  let m := baseAct0.size
  let weights := suiteCaseWeights weightBaseNs
  let (aggPlans, casePlans) : Array LookPlan × Array LookPlan :=
    if m <= 1 then
      let ps := (buildLookPlan uMax minWin (batchK := opts.batchK)).toArray
      (ps, ps)
    else
      let (aPs, cPs) := buildSuiteLookPlan uMax minWin (batchK := opts.batchK)
      (aPs.toArray, cPs.toArray)

  let mut baseCaseNs : Array (Array Nat) := Array.replicate m (Array.emptyWithCapacity uMax)
  let mut candCaseNs : Array (Array Nat) := Array.replicate m (Array.emptyWithCapacity uMax)
  let mut lastBaseDiag : Array (Option DiagnosticsEntries) := baseAct0.map (·.diagnostics?)
  let mut lastCandDiag : Array (Option DiagnosticsEntries) := Array.replicate m none
  let mut baseCaseCyc : Array Nat := Array.replicate m 0
  let mut baseCasePCyc : Array Nat := Array.replicate m 0
  let mut candCaseCyc : Array Nat := Array.replicate m 0
  let mut candCasePCyc : Array Nat := Array.replicate m 0
  let mut aggBaseNs : Array Nat := Array.emptyWithCapacity uMax
  let mut aggCandNs : Array Nat := Array.emptyWithCapacity uMax
  let mut baseMems : Array Nat := Array.emptyWithCapacity uMax
  let mut candMems : Array Nat := Array.emptyWithCapacity uMax
  let mut basePCores : Array Nat := Array.emptyWithCapacity uMax
  let mut candPCores : Array Nat := Array.emptyWithCapacity uMax
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastAggEv : LookEval := default
  let mut lastCaseEvals : Array SuiteCaseEval := #[]

  let findSkewedCases (bCycArr bPCycArr cCycArr cPCycArr : Array Nat) : Array (String × Nat × Nat) := Id.run do
    let mut out : Array (String × Nat × Nat) := #[]
    for i in 0...<m do
      let bC := bCycArr[i]!; let cC := cCycArr[i]!
      if bC >= 20000000 && cC >= 20000000 then
        let bp := min 10000 ((bPCycArr[i]! * 10000) / bC)
        let cp := min 10000 ((cPCycArr[i]! * 10000) / cC)
        if hasPersistentECoreSkew (some bp) (some cp) then
          out := out.push (baseAct0[i]!.id, bp, cp)
    return out

  progress.resetBlockClock
  let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
  for blk in 0...<uMax do
    let runOneWave : IO (Except String (Except String SuiteWaveSample)) := do
      let subProg (done tot : Nat) : IO Unit :=
        if tot >= 10 then progress.note s!"block {blk + 1}/{uMax} (case {done}/{tot})" else pure ()
      match ← runPairedSuiteWave ep.argvB ep.cwdB envB baseTag ep.argvC ep.cwdC envC candTag
          opts.filter? opts.timeoutMs effIsJitB waveCal? none subProg effIsJitC allowSkipInt opts.minStackBytes
          opts.explicitJitB? opts.explicitJitC? opts.seedEnvKeys? opts.seedEnvKeys? unsetB unsetC with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (.error rsn)
      | .ok (.ok w)      =>
        match checkSuitePairParity w.baseSuite w.candSuite (some warmSuiteB) allowSkipInt with
        | .error rsn          => return .ok (.error rsn)
        | .ok (bAct, cAct, _) =>
          return .ok (.ok {
            baseActive := bAct, candActive := cAct,
            baseMem := w.baseMem, candMem := w.candMem,
            basePCore? := w.basePCore, candPCore? := w.candPCore,
            baseCasePCoreDeltas := w.baseCasePCoreDeltas, candCasePCoreDeltas := w.candCasePCoreDeltas
          })
    let mut wave ← match ← runOneWave with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn (blk + 1))
      | .ok (.ok w)      => pure w
    let wavePCoreActive := wave.basePCore?.any (· > 500) || wave.candPCore?.any (· > 500)
    let dips1 := waveCaseDipCount wave.baseCasePCoreDeltas wave.candCasePCoreDeltas wavePCoreActive
    if eCoreRetriesLeft > 0 && (isECoreDip wave.basePCore? wave.candPCore? || dips1 > 0) then
      eCoreRetriesLeft := eCoreRetriesLeft - 1
      progress.note s!"block {blk + 1}/{uMax} (retrying E-core dip)..."
      match ← runOneWave with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn (blk + 1))
      | .ok (.ok w2)     =>
        if shouldAcceptRetryWave wave.basePCore? wave.candPCore? wave.baseCasePCoreDeltas wave.candCasePCoreDeltas
            w2.basePCore? w2.candPCore? w2.baseCasePCoreDeltas w2.candCasePCoreDeltas then
          wave := w2
    let bAct := wave.baseActive
    let cAct := wave.candActive
    let bMem := wave.baseMem
    let cMem := wave.candMem
    let bPCore := wave.basePCore?
    let cPCore := wave.candPCore?
    let bCaseDeltas := wave.baseCasePCoreDeltas
    let cCaseDeltas := wave.candCasePCoreDeltas
    let bRow := bAct.map (·.totalNs)
    let cRow := cAct.map (·.totalNs)
    for i in 0...<m do
      baseCaseNs := baseCaseNs.modify i (·.push bRow[i]!)
      candCaseNs := candCaseNs.modify i (·.push cRow[i]!)
      lastBaseDiag := lastBaseDiag.set! i bAct[i]!.diagnostics?
      lastCandDiag := lastCandDiag.set! i cAct[i]!.diagnostics?
      if let some (dC, dP) := bCaseDeltas[i]?.join then
        baseCaseCyc := baseCaseCyc.modify i (· + dC)
        baseCasePCyc := baseCasePCyc.modify i (· + dP)
      if let some (dC, dP) := cCaseDeltas[i]?.join then
        candCaseCyc := candCaseCyc.modify i (· + dC)
        candCasePCyc := candCasePCyc.modify i (· + dP)
    let (bAgg, cAgg) := if m == 1 then (bRow[0]!, cRow[0]!) else normalizeSuiteBlock bRow cRow weights
    aggBaseNs := aggBaseNs.push bAgg
    aggCandNs := aggCandNs.push cAgg
    baseMems := baseMems.push bMem
    candMems := candMems.push cMem
    if let some bp := bPCore then basePCores := basePCores.push bp
    if let some cp := cPCore then candPCores := candPCores.push cp
    progress.block (blk + 1) uMax

    if lookIdx < aggPlans.size then
      let aPlan := aggPlans[lookIdx]!
      if aggBaseNs.size >= aPlan.u then
        let aggEv := evalLook aggBaseNs.toList aggCandNs.toList aPlan ropeBps regBps
        lastAggEv := aggEv
        let curBasePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
        let curCandPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
        let skewedNow :=
          hasPersistentECoreSkew curBasePCore? curCandPCore? ||
          !(findSkewedCases baseCaseCyc baseCasePCyc candCaseCyc candCasePCyc).isEmpty
        if m == 1 then
          lookIdx := lookIdx + 1
          if !skewedNow then
            if let some v := earlyStopVerdict aggEv minWin floorBps then
              earlyDec? := some {
                verdict := v, blocksUsed := aggEv.blocksUsed, looksEvaluated := lookIdx,
                deltaBps := aggEv.deltaBps, rhoCorr := aggEv.rhoCorr,
                dfEff := aggEv.dfEff, driftBlocked := aggEv.driftBlocked
              }
              break
        else
          let cPlan := casePlans[lookIdx]!
          let cEvals := evalSuiteCasesHolm (baseCaseNs.map Array.toList) (candCaseNs.map Array.toList)
            cPlan ropeBps regBps
          lastCaseEvals := cEvals
          lookIdx := lookIdx + 1
          if !skewedNow then
            if let some v := suiteEarlyStopVerdict aggEv cEvals minWin regBps floorBps then
              earlyDec? := some {
                verdict := v, blocksUsed := aggEv.blocksUsed, looksEvaluated := lookIdx,
                deltaBps := aggEv.deltaBps, rhoCorr := aggEv.rhoCorr,
                dfEff := aggEv.dfEff, driftBlocked := suiteHasDrift aggEv cEvals
              }
              break

  let dec0 := match earlyDec? with
    | some d => d
    | none   =>
      if m == 1 then finalizeDecision lastAggEv lookIdx minWin floorBps
      else finalizeSuiteDecision lastAggEv lastCaseEvals lookIdx minWin ropeBps floorBps
  let aggCi? :=
    if lastAggEv.driftBlocked || lastAggEv.dfEff.isNone then none
    else deltaCi95Bps aggBaseNs.toList aggCandNs.toList
  let aggBaseSum : Nat := aggBaseNs.foldl (· + ·) 0
  let aggCandSum : Nat := aggCandNs.foldl (· + ·) 0
  let aggFactor? : Option Float :=
    let f := speedupRatio aggBaseSum aggCandSum
    if f > 0.0 then some f else none

  let mut caseReports : Array SuiteCaseReport := Array.emptyWithCapacity m
  let mut ratioItems : Array (String × Nat × Nat) := Array.emptyWithCapacity m
  for i in 0...<m do
    let metaCase := baseAct0[i]!
    let bArr := baseCaseNs[i]!
    let cArr := candCaseNs[i]!
    let bSum : Nat := bArr.foldl (· + ·) 0
    let cSum : Nat := cArr.foldl (· + ·) 0
    let iters := max 1 metaCase.iters
    let denom := max 1 (bArr.size * iters)
    let bPerIter := bSum / denom
    let cPerIter := cSum / denom
    let bMedPerIter := medianNat bArr / iters
    let cMedPerIter := medianNat cArr / iters
    let bIqrPerIter := iqrNat bArr / iters
    let cIqrPerIter := iqrNat cArr / iters
    let bMinPerIter := minNat bArr / iters
    let cMinPerIter := minNat cArr / iters
    let fac := speedupRatio bSum cSum
    ratioItems := ratioItems.push (metaCase.group, bSum, cSum)
    let (dBps, rhoCorr?, dfEff?, winCert, regCert, regWarn, cDrift) :=
      if m == 1 then
        (dec0.deltaBps, some (ratToFloat dec0.rhoCorr), dec0.dfEff,
         dec0.verdict == .dominantWin || dec0.verdict == .provisionalWin,
         dec0.verdict == .regression, false, dec0.driftBlocked)
      else
        let ce := lastCaseEvals[i]!
        (ce.deltaBps, some (ratToFloat ce.rhoCorr), ce.dfEff,
         ce.winCert, ce.regCert, ce.regWarn, ce.driftBlocked)
    let cCi? := if cDrift || dfEff?.isNone then none else deltaCi95Bps bArr.toList cArr.toList
    let singleIters? := waveCal?.bind fun wc => wc.singleRoundActive[i]?.map (·.iters)
    caseReports := caseReports.push {
      id := metaCase.id, group := metaCase.group, iters, singleRoundIters? := singleIters?,
      parity? := metaCase.parity, extraInfo? := metaCase.extraInfo,
      baseDiagnostics? := lastBaseDiag[i]!, candDiagnostics? := lastCandDiag[i]!,
      basePerIterNs := bPerIter, candPerIterNs := cPerIter,
      baseMedianPerIterNs? := some bMedPerIter, candMedianPerIterNs? := some cMedPerIter,
      baseIqrPerIterNs? := some bIqrPerIter, candIqrPerIterNs? := some cIqrPerIter,
      baseMinPerIterNs? := some bMinPerIter, candMinPerIterNs? := some cMinPerIter,
      deltaBps := dBps, factor := fac, ci95? := cCi?,
      rhoCorr? := rhoCorr?, dfEff? := dfEff?,
      winCert, regCert, regWarn, driftBlocked := cDrift
    }

  let rollup := computeSuiteRatioRollup ratioItems
  let overallGeo? := rollup.overallGeo
  let groups := rollup.groups
  let minFac? := rollup.minFac?
  let maxFac? := rollup.maxFac?
  let skippedTriples := skipped0.map fun s => (s.id, s.group, s.skipped.getD "skipped")
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
  let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
  let skewedCases := findSkewedCases baseCaseCyc baseCasePCyc candCaseCyc candCasePCyc
  let candCaseDeltas : Array (Option (Nat × Nat)) :=
    (Array.range m).map fun i => some (candCaseCyc[i]!, candCasePCyc[i]!)
  let candMinCasePCore? : Option (String × Nat) :=
    findWorstLowPCoreCase (baseAct0.map (·.id)) candCaseDeltas 2000000
  let pCoreWarn? := formatSuiteCasePCoreWarning? basePCore? candPCore? skewedCases
    (candMinCasePCore?.map fun (cid, cp) => (cid, cp, "candidate"))
  let memDeltaBps : Int := relDeltaBps medBMem medCMem
  let hasCleanCaseReg : Bool :=
    m >= 2 && (List.range m).any fun i =>
      match lastCaseEvals[i]? with
      | some ce =>
        if !ce.regCert then false
        else
          let bC := baseCaseCyc[i]!; let cC := candCaseCyc[i]!
          if bC >= 20000000 && cC >= 20000000 then
            let bp := min 10000 ((baseCasePCyc[i]! * 10000) / bC)
            let cp := min 10000 ((candCasePCyc[i]! * 10000) / cC)
            !hasCandDisadvantagedECoreSkew (some bp) (some cp)
          else !hasCandDisadvantagedECoreSkew basePCore? candPCore?
      | none => false
  let verdict0 :=
    if dec0.verdict == .regression && hasCleanCaseReg then .regression
    else applyECoreGate dec0.verdict basePCore? candPCore?
  let eCoreVerdict :=
    if verdict0 == .regression && hasCleanCaseReg then .regression
    else skewedCases.foldl (fun acc (_, scB, scC) => applyECoreGate acc (some scB) (some scC)) verdict0
  let verdict := applyMemoryGate eCoreVerdict medBMem medCMem maxMemBps memFloorBytes
  let suiteUntest? := if m == 1 then none else suiteUntestableReason? lastAggEv lastCaseEvals
  let suiteDriftFlag := dec0.driftBlocked || suiteUntest? == some "differential_drift"
  let suiteInsuffDf := (if m == 1 then dec0.dfEff.isNone else suiteUntest? == some "insufficient_df_eff")
  let earlyWinStop := m >= 2 && earlyDec?.isSome && dec0.verdict == .dominantWin && dec0.blocksUsed < uMax
  let aggBaseMeanNs := if aggBaseSum > 0 then max 1 (meanNat aggBaseNs) else 0
  let aggCandMeanNs := if aggCandSum > 0 then max 1 (meanNat aggCandNs) else 0
  let suiteSummary : SuiteSummaryDisplay := {
    activeCount := m, geoCount := rollup.geoCount, skippedCases := skippedTriples,
    overallGeoFactor := overallGeo?, minFactor := minFac?, maxFactor := maxFac?,
    groups, cases := caseReports, aggBaseNs := aggBaseMeanNs,
    aggDeltaBps? := some dec0.deltaBps, aggFactor?, earlyWinStop
  }
  let reasonOpt : Option String := verdictReason? verdict
  let ciJsonFields : List (String × Json) := match aggCi? with
    | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
    | none          => []
  let geoJsonFields : List (String × Json) := match overallGeo? with
    | some gm =>
      let geoDelta := if m == 1 then dec0.deltaBps else factorToDeltaBps gm
      [("overall_geo_mean_factor", jsonFloat gm),
       ("overall_geo_mean_delta_bps", toJson geoDelta)]
    | none    => []
  let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
  let baseFields : List (String × Json) := [
    ("command", "compare"), ("suite_mode", Json.bool true), ("verdict", verdict.name),
    ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
    ("early_win_stop", Json.bool earlyWinStop),
    ("active_cases", toJson m), ("delta_bps", dec0.deltaBps),
    ("factor", jsonFloat (aggFactor?.getD 0.0)),
    ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
    ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
    ("drift_blocked", dec0.driftBlocked),
    ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
    ("groups", Json.arr (groups.map suiteGroupToJson)),
    ("cases", Json.arr (caseReports.map (suiteCaseReportToJson · true)))
  ]
  let fields := baseFields ++ geoJsonFields ++ ciJsonFields ++
    pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields ++ jitJsonFields ++
    (if !skippedJson.isEmpty then [("skipped", Json.arr skippedJson)] else []) ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    deltaBps := dec0.deltaBps, factor := aggFactor?.getD 0.0, layoutFloorBps := floorBps,
    baseMeanNs := aggBaseMeanNs, candMeanNs := aggCandMeanNs, deltaCi? := aggCi?,
    candPCoreBps? := candPCore?, candMinCasePCore?,
    driftBlocked := suiteDriftFlag, insufficientDf := suiteInsuffDf,
    basePeakMemBytes := medBMem, candPeakMemBytes := medCMem,
    memDeltaBps, pCoreWarning? := pCoreWarn?, jitBlocksNote?, suiteSummary? := some suiteSummary,
    reason? := reasonOpt, benchGroup? := ep.benchGroup?, cellLabel, headerPrefix, jsonFields := fields
  }
  finally
    progress.finish

private def runPairedCompareDispatch (isSuite : Bool) (cfg : Config) (p : Parsed)
    (ep : PairedEndpoints) (opts : PairedCompareOpts) : IO (Except String CompareOutcome) :=
  if isSuite then runPairedSuiteCompare cfg p ep opts
  else runPairedCompare cfg p ep opts

private def validateCompareCellConfig (p : Parsed) (cfg : Config) (blocks? : Option Nat)
    (isSuite : Bool) (metric : CompareMetric) (lbl? : Option String) : Except String Unit := do
  let _ ← resolveBlockParams p cfg blocks? lbl?
  validateSuiteMetricWall isSuite metric (some (lbl?.getD "suite"))

private structure SmokeCellTask where
  headerPrefix          : String
  baseTag               : String
  candTag               : String
  extraJson             : List (String × Json)
  argvB                 : Array String
  cwdB                  : String
  envB                  : Array (String × String)
  unsetB                : Array String := #[]
  argvC                 : Array String
  cwdC                  : String
  envC                  : Array (String × String)
  unsetC                : Array String := #[]
  filter?               : Option String
  timeoutMs             : Nat
  allowSkipIntersection : Bool
  minStackBytes         : Nat
  seedEnvKeysB?         : Option (Array String) := none
  seedEnvKeysC?         : Option (Array String) := none

private def runSmokeCellItems (items : Array α) (prepare : α → IO (Except String SmokeCellTask))
    (topExtraJson : List (String × Json)) (jsonMode : Bool) : IO (Except String UInt32) := do
  if items.isEmpty then return .error "no benchmark cell to smoke-check"
  let runOne (item : α) : IO (Except String (SmokeCellTask × Except String (Array SuiteCaseSample × Array SuiteCaseSample))) := do
    let t ← match ← prepare item with | .ok x => pure x | .error e => return .error e
    match ← runSuiteSmokePaired t.argvB t.cwdB t.envB t.baseTag t.argvC t.cwdC t.envC t.candTag
        t.filter? t.timeoutMs t.allowSkipIntersection t.minStackBytes t.seedEnvKeysB? t.seedEnvKeysC?
        t.unsetB t.unsetC with
    | .error e => return .error e
    | .ok res  => return .ok (t, res)
  match items.toList with
  | [] => return .error "no benchmark cell to smoke-check"
  | [first] =>
    let (t, res) ← match ← runOne first with | .ok x => pure x | .error e => return .error e
    return .ok (← printSmokePairedResult jsonMode t.headerPrefix t.extraJson res)
  | _ =>
  let mut cellObjs : Array Json := Array.emptyWithCapacity items.size
  let mut anyMismatch := false
  for item in items do
    let (t, res) ← match ← runOne item with | .ok x => pure x | .error e => return .error e
    match res with
    | .ok (active, skipped) =>
      if jsonMode then
        cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str "PARITY_OK"),
          ("active_cases", toJson active.size), ("skipped_cases", toJson skipped.size)] ++ t.extraJson))
      else
        IO.println s!"{t.headerPrefix} (smoke) — Verdict: PARITY_OK ({active.size} active, {skipped.size} skipped)"
    | .error rsn =>
      anyMismatch := true
      if jsonMode then
        cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str Verdict.parityMismatch.name),
          ("reason", Json.str rsn)] ++ t.extraJson))
      else
        IO.println s!"{t.headerPrefix} (smoke) — Verdict: PARITY_MISMATCH ({rsn})"
  let vStr := if anyMismatch then Verdict.parityMismatch.name else "PARITY_OK"
  if jsonMode then
    let fields := [("command", Json.str "compare"), ("smoke", Json.bool true), ("suite", Json.bool true),
                   ("verdict", Json.str vStr), ("benchmarks", Json.arr cellObjs)] ++ topExtraJson
    IO.println <| (Json.mkObj fields).pretty
  return .ok (if anyMismatch then Verdict.parityMismatch.exitCode else 0)

private def sharedOutcomeFloorBps (outcomes : Array CompareOutcome) (fallback : Nat) : Nat :=
  match outcomes[0]? with
  | none => fallback
  | some first =>
    if outcomes.all (·.layoutFloorBps == first.layoutFloorBps) then first.layoutFloorBps else 0

private def emitMultiCellCompareOutcomes (outcomes : Array CompareOutcome)
    (perfVerdict suiteVerdict : Verdict) (verifyOutcomes : Array VerifyOutcome)
    (batchK : PosNat) (floorBps : Nat) (gitOrRtFields : List (String × Json))
    (jsonMode verbose : Bool) : IO UInt32 := do
  let suiteReason? : Option String := verdictReason? suiteVerdict (multiCell := true)
  let summaryRows := outcomes.map compareOutcomeToSummaryRow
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
    ] ++ gitOrRtFields ++ multiCellRollupJsonFields summaryRows ++ extra
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      printCompareOutcome o verbose
    if !verifyOutcomes.isEmpty then
      IO.println ""
      IO.println "Verification:"
      printVerifyOutcomes verifyOutcomes
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellTable summaryRows (isProbe := false)
    IO.println ""
    let reasonStr := match suiteReason? with | some r => s!" ({fmtVerdictReason r floorBps})" | none => ""
    IO.println s!"Suite Verdict ({outcomes.size} {plural outcomes.size "cell" "cells"}): {suiteVerdict.name}{reasonStr}"
  return suiteVerdict.exitCode

def runCompare (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let verbose := p.hasFlag "verbose"
  let allMode := p.hasFlag "all"
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  let smokeMode := p.hasFlag "smoke"
  let suiteArgs := pre.suitePassArgs
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if let .error e := validateCliBlockFlags p then
    IO.eprintln s!"error: {e}"; return 1
  let cliMetric? := p.flag? "metric" |>.map (·.as! CompareMetric)
  let (saveName?, saveOverwrite) ← match parseSaveFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let harnessFrom? := p.flag? "harness-from" |>.map (·.as! HarnessFrom)
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "verify" && p.hasFlag "no-verify" then
    IO.eprintln "error: --verify and --no-verify cannot be combined"
    return 1
  if let .error e := validateCommonGitBuildFlags p then
    IO.eprintln s!"error: {e}"; return 1
  let (hasSideOv, sideOv, baseArgsToks, candArgsToks) ← match parseSideOverrides p pre with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if listMode && (smokeMode || saveName?.isSome) then
    IO.eprintln "error: --list cannot be combined with --smoke or --save"
    return 1
  if smokeMode && saveName?.isSome then
    IO.eprintln "error: --smoke cannot be combined with --save"
    return 1
  if allMode && saveName?.isSome then
    IO.eprintln "error: --save cannot be combined with --all (specify --bench / --runtime to save a single baseline)"
    return 1
  if allMode && smokeMode then
    IO.eprintln "error: --smoke cannot be combined with --all (specify a single suite benchmark)"
    return 1
  match parseExplicitCmdPair p pre (hasCompareFlags := true) with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cp ← match ← prepareCmdPairTarget p argvB0Raw argvC0Raw suiteFlag filter? suiteArgs cliStackMb? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let anchorDir ← cfgAnchorForIO p
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listCmdBaseSuite "compare" cp filter? jsonMode
    if smokeMode then
      if !cp.isSuite then
        IO.eprintln "error: --smoke requires a suite command (--suite)"
        return 1
      match ← runSuiteSmokePaired cp.argvB "" cp.envB "baseline" cp.argvC "" cp.envC "candidate" filter? 300000 false cp.effStackBytes none none cp.unsetB cp.unsetC with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok res  => return ← printSmokePairedResult jsonMode "Compare" [] res
    let bp ← match resolveBlockParams p cp.cfg with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let isJitB ← detectRuntimeIsJit none none cp.argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none cp.argvC[0]? "."
    let effMetric := cp.cfg.effectiveMetric none cliMetric? (isSuite := cp.isSuite)
    if let .error e := validateSuiteMetricWall cp.isSuite effMetric then
      IO.eprintln s!"error: {e}"; return 1
    let ep := PairedEndpoints.fromCmdPair cp
    let opts : PairedCompareOpts := {
      uMax0 := bp.uMax, minWin0 := bp.minWin,
      uMaxExplicit := bp.uMaxExplicit, minWinExplicit := bp.minWinExplicit,
      isJitB, isJitC, filter?,
      timeoutMs := if cp.isSuite then 300000 else 120000,
      minStackBytes := cp.effStackBytes, metric := effMetric
    }
    let res ← withCaffeinate <| runPairedCompareDispatch cp.isSuite cp.cfg p ep opts
    match res with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o =>
      let saveOut? ← match saveName? with
        | none => pure none
        | some sn =>
          let (gitSha?, gitDirty?) ← captureGitSnapshotMeta anchorDir
          let candCmd? := p.flag? "cmd-cand" |>.map (·.as! String)
          match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o o.verdict o.reason?
              none none none (if cp.isSuite then filter? else none) suiteArgs gitSha? gitDirty? none candCmd? with
          | .ok so   => pure (some so)
          | .error e => IO.eprintln s!"error: {e}"; return 1
      emitSingleCompareResult o o.verdict o.reason? #[] saveOut? jsonMode verbose
      return o.verdict.exitCode
  | .ok none => pure ()

  -- Non-git runtime/extras/args/env A/B comparison
  match parseRuntimePairFlags p hasSideOv sideOv baseArgsToks candArgsToks with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (cfg, anchorDir, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "compare" allMode suiteFlag filter? suiteArgs cliStackMb? cliMetric? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if isMultiCell && saveName?.isSome then
      IO.eprintln "error: --save requires a single benchmark cell (pass --bench / --input / --extra / -k to select one cell)"
      return 1
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    if !listMode && !smokeMode && !(allMode && filter?.isSome) then
      for rp in pairs do
        if let .error e := validateCompareCellConfig p rp.cfg rp.blocks? rp.isSuite rp.metric rp.benchId? then
          IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listRuntimePairSuites "compare" pairs jsonMode
    if smokeMode then
      if pairs.any (fun rp => !rp.isSuite) then
        IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
        return 1
      let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
      let prepPair (rp : ResolvedRuntimePair) : IO (Except String SmokeCellTask) := do
        let rtPair : Option RuntimePairMeta := some rp.toMeta
        let (hdr, tagB, tagC) := makePairTags "Compare" none none (rp.isJitB || rp.isJitC) rtPair
        return .ok {
          headerPrefix := hdr, baseTag := tagB, candTag := tagC,
          extraJson := makeGitJsonFields none none rtPair,
          argvB := rp.argvB, cwdB := rp.cwd, envB := rp.envB, unsetB := rp.unsetB,
          argvC := rp.argvC, cwdC := rp.cwd, envC := rp.envC, unsetC := rp.unsetC,
          filter? := rp.filter?, timeoutMs := rp.timeoutMs,
          allowSkipIntersection := true, minStackBytes := rp.minStackBytes,
          seedEnvKeysB? := rp.seedEnv?,
          seedEnvKeysC? := rp.seedEnv?
        }
      match ← runSmokeCellItems pairs prepPair (makeGitJsonFields none none topRtPair) jsonMode with
      | .ok rc   => return rc
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    for rp in activePairs do
      if let .error e := validateCompareCellConfig p rp.cfg rp.blocks? rp.isSuite rp.metric rp.benchId? then
        IO.eprintln s!"error: {e}"; return 1
    let runVerify := p.hasFlag "verify" && !cfg.verify.isEmpty
    let verifyGates ←
      if runVerify then
        let candCells : Array CompareCell := activePairs.map fun rp => {
          benchId? := rp.benchId?, benchGroup? := rp.benchGroup?, runtime? := rp.candRt?, extras? := rp.candExtras?,
          runtimeExe? := rp.candExe?, runtimeArgs := rp.candRuntimeArgs, runtimeEnv := rp.candRuntimeEnv,
          uvSpec? := rp.candUvSpec?, argv := rp.argvC,
          isJit := rp.isJitC, explicitJit? := rp.explicitJitC?, suite := rp.suite, seedEnv? := rp.seedEnv?, timeoutSeconds := none, env := rp.envC
        }
        match ← expandVerifyGates cfg candCells anchorDir true cliStackMb? with
        | .ok gs   => pure gs
        | .error e => IO.eprintln s!"error: {e}"; return 1
      else pure #[]
    maybeWarnIdenticalRuntimePair activePairs
    let runPairCell (rp : ResolvedRuntimePair) (batchK : PosNat) : IO (Except String CompareOutcome) := do
      let bp ← match resolveBlockParams p rp.cfg rp.blocks? rp.benchId? with
        | .ok x    => pure x
        | .error e => return .error e
      let ep := PairedEndpoints.fromRuntimePair rp
      let opts : PairedCompareOpts := {
        uMax0 := bp.uMax, minWin0 := bp.minWin,
        uMaxExplicit := bp.uMaxExplicit, minWinExplicit := bp.minWinExplicit,
        batchK, isJitB := rp.isJitB, isJitC := rp.isJitC,
        explicitJitB? := rp.explicitJitB?, explicitJitC? := rp.explicitJitC?,
        filter? := rp.filter?, timeoutMs := rp.timeoutMs,
        minStackBytes := rp.minStackBytes, metric := rp.metric,
        seedEnvKeys? := rp.seedEnv?, cellObj := rp.objectives
      }
      runPairedCompareDispatch rp.isSuite rp.cfg p ep opts
    if isMultiCell then
      let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
      let batchK : PosNat := ⟨max 1 activePairs.size, by omega⟩
      let res : Except String (Array CompareOutcome) ← withCaffeinate do
        let mut outcomes : Array CompareOutcome := Array.emptyWithCapacity activePairs.size
        for rp in activePairs do
          match ← runPairCell rp batchK with
          | .ok o    => outcomes := outcomes.push o
          | .error e =>
            let lbl := rp.benchId?.getD "benchmark"
            return .error s!"benchmark '{lbl}': {e}"
        return .ok outcomes
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok outcomes =>
        let perfVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
        let verifyCwd := if anchorDir != "." then anchorDir else ""
        let (verifyOutcomes, failedGate?) ←
          if runVerify && perfVerdict.exitCode == 0 then
            runVerifyGatesLocal cfg verifyGates verifyCwd anchorDir
          else pure (#[], none)
        let suiteVerdict := applyVerifyGate perfVerdict failedGate?
        let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
        return ← emitMultiCellCompareOutcomes outcomes perfVerdict suiteVerdict verifyOutcomes
          batchK (sharedOutcomeFloorBps outcomes floorBps) (makeGitJsonFields none none topRtPair) jsonMode verbose
    else
      let some rp := activePairs[0]? | do IO.eprintln "error: no benchmark cell to compare"; return 1
      let res ← withCaffeinate <| runPairCell rp PosNat.one
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then
            runVerifyGatesLocal rp.cfg verifyGates rp.cwd rp.anchorDir
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        let saveOut? ← match saveName? with
          | none => pure none
          | some sn =>
            let (gitSha?, gitDirty?) ← captureGitSnapshotMeta rp.anchorDir
            let inputMeta? := rp.input? <|> (p.flag? "input" |>.map (·.as! String))
            let cmdMeta? := if rp.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (candSavedEx?, candSavedAllEx?) := savedExtrasFields rp.candUvSpec? rp.candExtras?
            let savedSuiteArgs := if rp.isSuite then suiteArgs ++ rp.candArgsToks else suiteArgs
            let savedExtraArgs := if rp.isSuite then #[] else rp.candArgsToks
            match ← saveCompareCandidateBaseline rp.anchorDir sn saveOverwrite o finalVerdict finalReason?
                rp.benchId? rp.candRt? rp.candRuntimeSpec? rp.filter? savedSuiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? candSavedEx? candSavedAllEx? savedExtraArgs rp.sideOv.candEnv with
            | .ok so   => pure (some so)
            | .error e => IO.eprintln s!"error: {e}"; return 1
        emitSingleCompareResult o finalVerdict finalReason? verifyOutcomes saveOut? jsonMode verbose
        return finalVerdict.exitCode
  | .ok none => pure ()

  let gs ← match ← prepareGitRunSetup p
      (fun lbl => s!"compare requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {lbl}")
      allMode suiteFlag jsonMode filter? suiteArgs harnessFrom? cliStackMb? cliMetric?
      (saveCheck? := saveName?.map (·, saveOverwrite)) with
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
  let runVerify := !p.hasFlag "no-verify" && !cfg.verify.isEmpty

  if isMultiCell && saveName?.isSome then
    IO.eprintln "error: --save requires a single benchmark × runtime cell (pass --runtime <rt> / --extra ... / --no-extras / --input / -k)"
    return 1

  if !listMode && !smokeMode && !(allMode && filter?.isSome) then
    for cell in cells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := validateCompareCellConfig p cfg cell.blocks? cell.isSuite cell.metric lbl? then
        IO.eprintln s!"error: {e}"; return 1

  if listMode then
    return ← listSuiteCellsInRef "compare" cfg anchorDir shareCaches (p.hasFlag "no-build") buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? cells jsonMode cliStackMb? warmWorktrees
      forceBuild baseArgsToks candArgsToks sideOv

  let buildTasks ← match resolveBuildTasks cfg cells (p.hasFlag "no-build") buildAtRoot cliStackMb? with
    | .ok ts   => pure ts
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let effSharePaths := cfg.effectiveSharePaths (cells.toList.map (·.sharePaths))

  if smokeMode then
    if cells.any (fun c => !c.isSuite) then
      IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
      return 1
    match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
        (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
      if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
        return .error e
      let prepGitCell (cell : CompareCell) : IO (Except String SmokeCellTask) := do
        let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
          | .ok x    => pure x
          | .error e => return .error e
        let pe ← resolvePairEnvs cfg m.argvB m.argvC (some (pair, cell.benchId?)) m.envB (some m.envC) (m.newExeB? <|> cell.runtimeExe?) (m.newExeC? <|> cell.runtimeExe?)
        let (hdr, tagB, tagC) := makePairTags "Compare" (some (pair, cell.benchId?)) cell.runtime? (m.isJitB || m.isJitC) none cell.extras? sideOv
        return .ok {
          headerPrefix := hdr, baseTag := tagB, candTag := tagC,
          extraJson := makeGitJsonFields (some (pair, cell.benchId?)) cell.runtime? none cell.extras? sideOv,
          argvB := m.argvB, cwdB := pair.baseCwd, envB := pe.envB, unsetB := pe.unsetB,
          argvC := m.argvC, cwdC := pair.candCwd, envC := pe.envC, unsetC := pe.unsetC,
          filter? := cell.filter?, timeoutMs := (cell.timeoutSeconds.getD 300) * 1000,
          allowSkipIntersection := false, minStackBytes := cell.minStackBytes,
          seedEnvKeysB? := cell.seedEnv?,
          seedEnvKeysC? := cell.seedEnv?
        }
      runSmokeCellItems cells prepGitCell (makeGitJsonFields (some (pair, none)) none none none sideOv) jsonMode
    with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let deferVerifyUntilNarrowed := allMode && filter?.isSome && cells.any (·.isSuite)
  let verifyGatesPre ←
    if runVerify && !deferVerifyUntilNarrowed then
      match ← expandVerifyGates cfg cells anchorDir (buildTasks.isEmpty && candRef == worktreeRef) cliStackMb? with
      | .ok gs   => pure gs
      | .error e => IO.eprintln s!"error: {e}"; return 1
    else pure #[]

  match ← withCaffeinate <| withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
      (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
    if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells baseArgsToks candArgsToks sideOv with
      | .ok cs   => pure cs
      | .error e => return .error e
    for cell in activeCells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := validateCompareCellConfig p cfg cell.blocks? cell.isSuite cell.metric lbl? then
        return .error e
    let verifyGates ←
      if runVerify && deferVerifyUntilNarrowed then
        match ← expandVerifyGates cfg activeCells anchorDir (buildTasks.isEmpty && candRef == worktreeRef) cliStackMb? with
        | .ok gs   => pure gs
        | .error e => return .error e
      else pure verifyGatesPre
    let activeBenchIds : Array String := activeCells.filterMap (·.benchGroup?)
    let uvCandExesRef ← IO.mkRef (#[] : Array ((String × Option MatrixExtrasOpt) × String))
    let runCell (cell : CompareCell) (batchK : PosNat) : IO (Except String CompareOutcome) := do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      let bp ← match resolveBlockParams p cfg cell.blocks? lbl? with
        | .ok x    => pure x
        | .error e => return .error e
      let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
        | .ok x    => pure x
        | .error e => return .error e
      if cell.uvSpec?.isSome then
        if let (some rt, some newExe) := (cell.runtime?, m.newExeC?) then
          let k := (rt, uvEffectiveExtras? cell.uvSpec?)
          uvCandExesRef.modify fun arr =>
            if arr.any (·.1 == k) then arr else arr.push (k, newExe)
      let ep := PairedEndpoints.fromGitCell pair cell m sideOv
      let defTimeoutSec := if cell.isSuite then 300 else 120
      let opts : PairedCompareOpts := {
        uMax0 := bp.uMax, minWin0 := bp.minWin,
        uMaxExplicit := bp.uMaxExplicit, minWinExplicit := bp.minWinExplicit,
        batchK, isJitB := m.isJitB, isJitC := m.isJitC,
        explicitJitB? := cell.explicitJit?, explicitJitC? := cell.explicitJit?,
        filter? := cell.filter?,
        timeoutMs := (cell.timeoutSeconds.getD defTimeoutSec) * 1000,
        minStackBytes := cell.minStackBytes, metric := cell.metric,
        seedEnvKeys? := cell.seedEnv?, cellObj := cell.objectives
      }
      runPairedCompareDispatch cell.isSuite cfg p ep opts
    let resolveActiveVerifyGates : IO (Except String (Array ResolvedVerifyGate)) := do
      let kept := verifyGates.filter fun g =>
        let benchOk := g.benchmarks.isEmpty || g.benchmarks.any (activeBenchIds.contains ·)
        let rtOk := match g.runtime? with
          | none    => true
          | some rt =>
            activeCells.any fun c =>
              c.runtime? == some rt && uvEffectiveExtras? c.uvSpec? == g.effExtras? &&
              (g.benchmarks.isEmpty || match c.benchGroup? with | some bid => g.benchmarks.contains bid | none => false)
        benchOk && rtOk
      let mut knownExes ← uvCandExesRef.get
      let mut out : Array ResolvedVerifyGate := Array.emptyWithCapacity kept.size
      for g in kept do
        if g.uvSpec?.isSome then
          let gk? := g.runtime?.map fun rt => (rt, g.effExtras?)
          let knownExe? := gk?.bind fun gk => knownExes.find? (·.1 == gk) |>.map Prod.snd
          match ← materializeWorktreeUvVerifyGate g knownExe? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot pair.candSha? pair.candSubmoduleStamps with
          | .error e => return .error e
          | .ok (g', newExe?) =>
            if let (some gk, some newExe) := (gk?, newExe?) then
              if !knownExes.any (·.1 == gk) then
                knownExes := knownExes.push (gk, newExe)
            out := out.push g'
        else
          out := out.push g
      return .ok out
    if isMultiCell then
      let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
      let batchK : PosNat := ⟨max 1 activeCells.size, by omega⟩
      let mut outcomes : Array CompareOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runCell cell batchK with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let perfVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
      let (verifyOutcomes, failedGate?) ←
        if runVerify && perfVerdict.exitCode == 0 then
          match ← resolveActiveVerifyGates with
          | .error e => return .error e
          | .ok gs   => runVerifyGates cfg gs pair anchorDir shareCaches
        else pure (#[], none)
      let suiteVerdict := applyVerifyGate perfVerdict failedGate?
      let rc ← emitMultiCellCompareOutcomes outcomes perfVerdict suiteVerdict verifyOutcomes
        batchK (sharedOutcomeFloorBps outcomes floorBps) (makeGitJsonFields (some (pair, none)) none none none sideOv) jsonMode verbose
      return .ok rc
    else
      let some cell := activeCells[0]? | return .error "no benchmark cell to compare"
      match ← runCell cell PosNat.one with
      | .error e => return .error e
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then
            match ← resolveActiveVerifyGates with
            | .error e => return .error e
            | .ok gs   => runVerifyGates cfg gs pair anchorDir shareCaches
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        let saveOut? ← match saveName? with
          | none => pure none
          | some sn =>
            let (gitSha?, gitDirty?) ←
              if candRef == worktreeRef then captureGitSnapshotMeta anchorDir
              else pure (pair.candSha?, some false)
            let inputMeta? := cell.input? <|> (p.flag? "input" |>.map (·.as! String))
            let cmdMeta? := if cell.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (cellSavedEx?, cellSavedAllEx?) := savedExtrasFields cell.uvSpec? cell.extras?
            let savedSuiteArgs := if cell.isSuite then suiteArgs ++ candArgsToks else suiteArgs
            let savedExtraArgs := if cell.isSuite then #[] else candArgsToks
            match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o finalVerdict finalReason?
                cell.benchId? cell.runtime? (cell.uvSpec?.map UvRuntimeSpec.summary) cell.filter? savedSuiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? cellSavedEx? cellSavedAllEx? savedExtraArgs sideOv.candEnv with
            | .ok so   => pure (some so)
            | .error e => return .error e
        emitSingleCompareResult o finalVerdict finalReason? verifyOutcomes saveOut? jsonMode verbose
        return .ok finalVerdict.exitCode
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

def mkCompareCmd (pre : CliPreparse) : Cmd :=
  let run := runCompare pre
  `[Cli|
    compare VIA run;
    "Compare baseline vs candidate (git refs, local runtime/extras A/B, or --cmd-base/--cmd-cand)."
    FLAGS:
      base : String;               "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
      cand : String;               "Candidate git ref (default: WORKTREE)."
      bench : String;              "Benchmark id from melpomene.toml (default: first entry)."
      runtime : String;            "Single runtime executable or alias to compare (overrides runtimes matrix)."
      extra : String;              "Optional project extra for uv runtimes (repeatable or comma-separated)."
      "all-extras";                "Install all optional project extras for uv runtimes."
      "no-extras";                 "Install no optional project extras (clears [uv] default extras)."
      "base-runtime" : String;     "Baseline runtime alias/exe for non-git runtime-vs-runtime comparison."
      "cand-runtime" : String;     "Candidate runtime alias/exe for non-git runtime-vs-runtime comparison."
      "base-extra" : String;       "Baseline optional extra for local A/B comparison (repeatable or comma-separated)."
      "base-all-extras";           "Install all optional extras on baseline in local A/B comparison."
      "base-no-extras";            "Install no optional extras on baseline in local A/B comparison."
      "cand-extra" : String;       "Candidate optional extra for local A/B comparison (repeatable or comma-separated)."
      "cand-all-extras";           "Install all optional extras on candidate in local A/B comparison."
      "cand-no-extras";            "Install no optional extras on candidate in local A/B comparison."
      "base-args" : String;        "Extra CLI arguments appended to baseline command (repeatable; local A/B unless --base/--cand is set)."
      "cand-args" : String;        "Extra CLI arguments appended to candidate command (repeatable; local A/B unless --base/--cand is set)."
      "base-env" : String;         "Baseline environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
      "cand-env" : String;         "Candidate environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
      all;                         "Compare every default [[benchmarks]] x matrix cell from melpomene.toml."
      suite;                       "Treat command as a multi-case suite speaking Worker Protocol v1."
      k, filter : String;          "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
      list;                        "List matched suite cases and exit without running benchmarks."
      smoke;                       "Run matched suite cases once on both sides and check parity without timing."
      save : String;               "Save candidate timings as a named baseline in .melpomene/baselines/<name>.json."
      overwrite;                   "Replace an existing saved baseline when combined with --save."
      "harness-from" : HarnessFrom; "Bind {harness_root} from 'base' or 'cand' across both refs."
      cmd : String;                "Benchmark command to run in both git refs (overrides melpomene.toml)."
      input : String;              "Value to substitute for {input} in benchmark command."
      "no-build";                  "Skip build_cmd in git-ref comparison mode."
      "force-build";               "Force running build_cmd even when warm worktree build stamps match."
      "no-share-caches";           "Disable sharing/cloning .lake/packages, .venv, and share_paths into worktrees."
      "warm-worktrees";            "Persist and reuse git worktree slots in .melpomene/worktrees/ for faster incremental builds."
      "no-warm-worktrees";         "Disable warm reusable worktrees even if warm_worktrees = true in melpomene.toml."
      verify;                      "Run [[verify]] gates even in local A/B mode."
      "no-verify";                 "Skip [[verify]] post-compare gates."
      "cmd-base" : String;         "Explicit baseline command (bypasses git-ref mode)."
      "cmd-cand" : String;         "Explicit candidate command (bypasses git-ref mode)."
      blocks : Nat;                "Maximum number of paired blocks."
      "min-win-blocks" : Nat;      "Minimum blocks before certifying a win."
      metric : CompareMetric;      "Primary comparison metric for non-suite benchmarks (wall, instructions, cycles, user, or minor-faults)."
      "min-stack-mb" : Nat;        "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
      rope : PercentBps;           "Region of practical equivalence (percent, e.g. 1.0)."
      "max-regression" : PercentBps; "Maximum tolerated slowdown before certifying REGRESSION (percent, e.g. 2.0)."
      "layout-floor" : PercentBps; "Minimum speedup floor for DOMINANT_WIN (percent)."
      "max-memory-regression" : PercentBps; "Maximum tolerated peak-RSS increase before MEMORY_REGRESSION (percent, e.g. 25.0)."
      "memory-floor-mb" : MbBytes; "Minimum absolute peak-RSS increase in MiB required before MEMORY_REGRESSION triggers."
      v, verbose;                  "Print full per-case suite table with medians, rho, and df."
      format : OutputFormat;       "Output format (text or json)."
      json;                        "Shorthand for --format json."
      config : String;             "Path to melpomene.toml."
  ]

end Melpomene.Cli
