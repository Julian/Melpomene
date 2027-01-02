import Cli
import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime
import Melpomene.Cli.Common

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling
open Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime

private structure DiagnoseOutcome where
  jsonObj    : Json
  summaryRow : DiagnoseSummaryRow
  renderText : IO Unit

private def buildDiagnoseOutcome (diagBenchId? diagRuntime? : Option String)
    (bd : WallTimeBreakdown) (peakMem : Nat) (medExec? : Option ExecResult)
    (steadyWallNs? startupWallNs? : Option Nat) (prof? : Option ProfileIR)
    (profilerUsed : String) (profileNote? : Option String) (profileSteadyScoped : Bool)
    (suiteCases? : Option (Array (String × String × Nat × Nat × Nat × Option DiagnosticsEntries) × Array SuiteCaseSample) := none)
    (verbose : Bool := false) (saveOutcome? : Option SaveOutcome := none)
    (diagExtras? : Option MatrixExtrasOpt := none)
    (minCasePCore? : Option (String × Nat) := none)
    (profileEvent : ProfileEvent := .cpu)
    (caseProfiles : Array CaseProfileSummary := #[]) :
    DiagnoseOutcome :=
  let wallCeilFor := wallAmdahlForEvent profileEvent bd profileSteadyScoped steadyWallNs?
  let attr? := prof?.map fun ir =>
    let attr := computeOwnedAttribution ir
    let (pathsByOwner, extPaths) := groupTopHotPaths ir 3
    (ir, attr, pathsByOwner, extPaths)
  let jsonObj : Json := Id.run do
    let mut targetsJson : Array Json := #[]
    let mut extPathsJson : Array Json := #[]
    let mut extCost : Nat := 0
    let mut totCost : Nat := 0
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      extCost := attr.externalCost; totCost := attr.totalCost
      extPathsJson := extPaths.map (hotPathToJson ir attr.totalCost · profileEvent)
      targetsJson := profileTargetsToJson ir attr pathsByOwner profileEvent wallCeilFor 10
    let extKey := profileEvent.costKey "external"
    let totKey := profileEvent.costKey "total_profile"
    let baseFields : List (String × Json) := [
      ("command", "diagnose"), ("profiler", profilerUsed),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem)
    ]
    let topProfFields : List (String × Json) :=
      if !caseProfiles.isEmpty then
        [("profile_mode", Json.str "per_case")]
      else
        [("owned_targets", Json.arr targetsJson), (extKey, toJson extCost), (totKey, toJson totCost)]
    let mut fields : List (String × Json) :=
      baseFields ++ topProfFields ++ profileEventJsonFields profileEvent (profilerUsed != "none")
    if !caseProfiles.isEmpty then
      let cpArr := caseProfiles.map fun cp =>
        let baseF : List (String × Json) := [
          ("id", Json.str cp.caseId),
          ("ns_per_iter", toJson cp.perIterNs),
          ("profiler", Json.str cp.profilerUsed),
          ("steady_scoped", Json.bool cp.steadyScoped)
        ]
        let evF := profileEventJsonFields profileEvent (cp.profilerUsed != "none")
        let bodyF : List (String × Json) := match cp.ir? with
          | some cir =>
            let cattr := computeOwnedAttribution cir
            let (cPaths, cExtPaths) := groupTopHotPaths cir 3
            let cTargets := profileTargetsToJson cir cattr cPaths profileEvent
              (fun _ _ => .unavailable "per-case suite profile") 10
            let cExtJson := cExtPaths.map (hotPathToJson cir cattr.totalCost · profileEvent)
            [("owned_targets", Json.arr cTargets),
             (extKey, toJson cattr.externalCost),
             (totKey, toJson cattr.totalCost)] ++
            (if !cExtJson.isEmpty then [("external_hot_paths", Json.arr cExtJson)] else [])
          | none =>
            [("owned_targets", Json.arr #[]), (extKey, toJson (0 : Nat)), (totKey, toJson (0 : Nat))]
        let noteF : List (String × Json) := match cp.note? with
          | some cn => [("profile_note", Json.str cn)]
          | none    => []
        Json.mkObj (baseF ++ evF ++ bodyF ++ noteF)
      fields := fields ++ [("case_profiles", Json.arr cpArr)]
    if let some (sortedCases, skippedCases) := suiteCases? then
      let casesJson := sortedCases.map fun (cid, grp, iters, medTot, perIter, diag?) =>
        let diagField : List (String × Json) := match diag? with
          | some d => [("diagnostics", diagnosticsToJson d)]
          | none   => []
        Json.mkObj ([("id", Json.str cid), ("group", Json.str grp), ("iters", toJson iters),
                     ("median_total_ns", toJson medTot), ("ns_per_iter", toJson perIter)] ++ diagField)
      let skippedJson := skippedCases.map fun s =>
        suiteSkippedToJson s.id s.group (s.skipped.getD "skipped")
      fields := fields ++ [
        ("suite_mode", Json.bool true), ("active_cases", toJson sortedCases.size),
        ("cases", Json.arr casesJson)
      ] ++ (if !skippedJson.isEmpty then [("skipped", Json.arr skippedJson)] else [])
    if let some sNs := steadyWallNs? then
      fields := fields ++ [("timing_mode", Json.str "steady_state"), ("steady_wall_ns", toJson sNs)]
    if let some stNs := startupWallNs? then fields := fields ++ [("startup_wall_ns", toJson stNs)]
    let aggPCore? := medExec?.bind (·.pCoreShareBps)
    let diagPCoreWarn? : Option String :=
      (aggPCore?.bind fun pBps =>
        if pBps < 9000 then
          some s!"P-core share {fmtFixed2 pBps}% (macOS may have scheduled run on E-cores)"
        else none) <|>
      (minCasePCore?.map fun (cid, cp) =>
        s!"case '{cid}' P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)")
    if let some med := medExec? then
      if let some inst := med.usage.instructions then fields := fields ++ [("instructions", toJson inst)]
      if let some cyc := med.usage.cycles then fields := fields ++ [("cycles", toJson cyc)]
      if let some ipc := med.ipcX100 then fields := fields ++ [("ipc", Json.num ⟨(ipc : Int), 2⟩)]
      if let some pBps := med.pCoreShareBps then
        fields := fields ++ [("p_core_share_bps", toJson pBps)]
      if let some v := med.usage.minorFaults then fields := fields ++ [("minor_faults", toJson v)]
      if let some v := med.usage.majorFaults then fields := fields ++ [("major_faults", toJson v)]
      if let some v := med.usage.volCtxSwitches then fields := fields ++ [("vol_ctx_switches", toJson v)]
      if let some v := med.usage.involCtxSwitches then fields := fields ++ [("invol_ctx_switches", toJson v)]
    if let some w := diagPCoreWarn? then
      fields := fields ++ [("p_core_warning", Json.str w)]
    if let some bid := diagBenchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := diagRuntime? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" diagExtras?
    if !extPathsJson.isEmpty then fields := fields ++ [("external_hot_paths", Json.arr extPathsJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    fields := fields ++ saveOutcomeJsonFields saveOutcome?
    return Json.mkObj fields
  let renderText : IO Unit := do
    let suiteTag := match suiteCases? with
      | some (cs, _) => s!" (suite: {cs.size} {plural cs.size "case" "cases"})"
      | none         => ""
    IO.println s!"Melpomene Diagnose{formatTargetTag diagBenchId? diagRuntime? false diagExtras?}{suiteTag}"
    let lblW := if steadyWallNs?.isSome then 13 else 9
    if bd.wallNs > 0 then
      IO.println s!"  {padRight "Wall:" lblW} {fmtDurationNs bd.wallNs} (user {fmtDurationNs bd.userNs}, sys {fmtDurationNs bd.sysNs}, off-CPU >= {fmtDurationNs bd.offCpuWaitNs})"
    if let some sNs := steadyWallNs? then
      let stPart := match startupWallNs? with | some st => s!" (startup {fmtDurationNs st})" | none => ""
      IO.println s!"  {padRight "Steady-state:" lblW} {fmtDurationNs sNs}{stPart}"
    if bd.wallNs > 0 || peakMem > 0 then
      let rStr := if peakMem > 0 then fmtBytes peakMem else "n/a"
      IO.println s!"  {padRight "Peak RSS:" lblW} {rStr}"
    if let some med := medExec? then
      match med.usage.instructions, med.usage.cycles, med.ipcX100 with
      | some inst, some cyc, some ipc =>
        let pPart := match med.pCoreShareBps with
          | some pBps =>
            let warn := if pBps < 9000 then " [E-core scheduling detected]" else ""
            s!" | P-core {fmtFixed2 pBps}%{warn}"
          | none => ""
        IO.println s!"  {padRight "CPU:" lblW} IPC {fmtFixed2 ipc}{pPart} ({fmtCountShort inst} inst, {fmtCountShort cyc} cyc)"
      | _, _, _ =>
        let instPart := match med.usage.instructions with | some n => s!"{fmtCountShort n} inst" | none => ""
        let cycPart := match med.usage.cycles with | some n => s!"{fmtCountShort n} cyc" | none => ""
        let pPart := match med.pCoreShareBps with
          | some pBps =>
            let warn := if pBps < 9000 then " [E-core scheduling detected]" else ""
            s!"P-core {fmtFixed2 pBps}%{warn}"
          | none => ""
        let cpuParts := [pPart, instPart, cycPart].filter (!·.isEmpty)
        if !cpuParts.isEmpty then
          IO.println s!"  {padRight "CPU:" lblW} {String.intercalate " | " cpuParts}"
      if let some osLine := fmtSingleRusageLine? med.usage.minorFaults med.usage.majorFaults med.usage.volCtxSwitches med.usage.involCtxSwitches then
        IO.println s!"  {padRight "OS:" lblW} {osLine}"
    if let some (cid, cp) := minCasePCore? then
      IO.println s!"  Warning: case '{cid}' P-core share {fmtFixed2 cp}% [E-core scheduling detected]"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      printProfileHotspotsText "  " ir attr pathsByOwner extPaths profilerUsed profileEvent
        profileSteadyScoped bd steadyWallNs? 10 2
    if !caseProfiles.isEmpty then
      let evTag := if profileEvent == .cpu then "" else s!", {profileEvent.asStr}"
      IO.println s!"  Per-Case Profiles (top {caseProfiles.size} slowest{evTag}):"
      for cp in caseProfiles do
        let scopeLbl := if cp.steadyScoped then "steady-scoped [READY, DONE]" else "whole-process"
        IO.println s!"    [{cp.caseId}] ({fmtDurationNs cp.perIterNs}/iter, {scopeLbl}):"
        if let some cn := cp.note? then
          IO.println s!"      Note: {cn}"
        if let some cir := cp.ir? then
          let cattr := computeOwnedAttribution cir
          let (cPaths, cExtPaths) := groupTopHotPaths cir 3
          printProfileHotspotsText "      " cir cattr cPaths cExtPaths cp.profilerUsed profileEvent
            cp.steadyScoped { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 } none 5 1
    if let some (sortedCases, skippedCases) := suiteCases? then
      IO.println s!"  Suite Cases ({sortedCases.size} active, slowest per-iter first):"
      if sortedCases.isEmpty then
        IO.println "    (none)"
      else
        let shownCases := if verbose then sortedCases else sortedCases.extract 0 15
        let showDiagInline := verbose || sortedCases.size <= 5
        for (cid, _, iters, _, perIter, diag?) in shownCases do
          IO.println s!"    {cid}: {fmtDurationNs perIter}/iter (iters={iters})"
          if showDiagInline then
            if let some d := diag? then
              IO.println s!"      diag: {fmtDiagnosticsInline d verbose}"
        if !verbose && sortedCases.size > 15 then
          IO.println s!"    ... and {sortedCases.size - 15} more"
      printSkippedCases (skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped")) verbose
    if let some (.saved sn dst) := saveOutcome? then
      IO.println s!"  Saved baseline '{sn}' -> {dst}"
  let cellLbl := (formatCellLabel diagBenchId? diagRuntime? diagExtras?).getD "diagnose"
  let summaryRow : DiagnoseSummaryRow := {
    label := cellLbl
    wallNs := steadyWallNs?.getD bd.wallNs
    steadyState := steadyWallNs?.isSome
    userNs? := medExec?.map (·.usage.userNs)
    inst? := medExec?.bind (·.usage.instructions)
    cyc? := medExec?.bind (·.usage.cycles)
    ipcX100? := medExec?.bind (·.ipcX100)
    minFaults? := medExec?.bind (·.usage.minorFaults)
    peakMem
  }
  { jsonObj, summaryRow, renderText }

private def emitSingleDiagnoseOutcome (o : DiagnoseOutcome) (jsonMode : Bool) : IO Unit := do
  if jsonMode then IO.println o.jsonObj.pretty else o.renderText

private def emitMultiCellDiagnoseOutcomes (outcomes : Array DiagnoseOutcome) (jsonMode : Bool) : IO Unit := do
  if jsonMode then
    let fields : List (String × Json) := [
      ("command", Json.str "diagnose"),
      ("suite", Json.bool true),
      ("benchmarks", Json.arr (outcomes.map DiagnoseOutcome.jsonObj))
    ]
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      o.renderText
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellDiagnoseTable (outcomes.map DiagnoseOutcome.summaryRow)

private def isScalingAlert : ScalingClass → Bool
  | .mixedQuadratic _ | .superlinear _ | .exponential => true
  | _ => false

private inductive SuiteScaleCell where
  | active (n medTot iters : Nat)
  | skipped (n : Nat) (reason : String)
  | absent (n : Nat)
  deriving Inhabited

private structure SuiteScaleCaseSummary where
  id    : String
  group : String
  diag  : ScalingDiagnosis
  cells : Array SuiteScaleCell

private structure ScaleProfileEndpoint where
  n        : Nat
  argv     : Array String
  env      : Array (String × String)
  unset    : Array String := #[]
  stdin?   : Option String := none
  reps     : Nat := 1

private structure ScaleProfileConfig where
  profilerOpt?   : Option ProfilerOpt := none
  event          : ProfileEvent := .cpu
  isOwned        : String → Option String → Bool := defaultSymbolIsOwned
  profileCasesN? : Option Nat := none
  root?          : Option String := none
  extraRoots     : List String := []

/-- Capture paired profiles at `epMin` (`N_min`) and `epMax` (`N_max`) with locked backend/sub-backend
    and compute emergent/growing owned & external hotspots in a single pass. Guards against comparing
    mismatched `[READY, DONE]` vs whole-process scopes across endpoints. -/
private def captureScalePairProfile
    (profilerOpt : ProfilerOpt) (event : ProfileEvent)
    (timeoutMs minStackBytes : Nat)
    (epMin epMax : ScaleProfileEndpoint)
    (cwd : String) (isOwned : String → Option String → Bool) (timingScope : Bool)
    (targetId? : Option String := none) (root? : Option String := none)
    (extraRoots : List String := []) :
    IO (Except String ScaleEmergentReport) := do
  let failOnUnavail := profilerOpt != .auto
  match ← captureLiveProfileMulti epMax.argv isOwned profilerOpt epMax.reps timeoutMs cwd epMax.env none timingScope epMax.unset
      (minStackBytes := minStackBytes) (stdinFile? := epMax.stdin?) (failOnUnavailable := failOnUnavail) (event := event) with
  | .unavailable r =>
    return .ok { targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := "none", event, note? := some r }
  | .failed e =>
    return .error s!"N={epMax.n} profile capture failed: {e}"
  | .captured pMax irMax nMaxNote? sub? scopedMax =>
    let aMax := computeOwnedAttribution irMax
    let extMaxBps := divRoundBps aMax.externalCost aMax.totalCost
    let topMax := topOwnedSummary irMax aMax root? 5 extraRoots
    let minOpt := profilerOpt.lockAfterCapture pMax sub?
    match ← captureLiveProfileMulti epMin.argv isOwned minOpt epMin.reps timeoutMs cwd epMin.env sub? timingScope epMin.unset
        (minStackBytes := minStackBytes) (stdinFile? := epMin.stdin?) (failOnUnavailable := false) (event := event) with
    | .failed e =>
      return .error s!"N={epMin.n} profile capture failed: {e}"
    | .unavailable r =>
      let note? := joinNotes? [
        nMaxNote?.map (s!"N={epMax.n}: " ++ ·),
        some s!"N={epMin.n} profile unavailable: {r}"
      ]
      return .ok {
        targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
        steadyScoped := scopedMax, note?,
        totalMin := 0, totalMax := aMax.totalCost, extMaxBps,
        hotspots := #[], externalHotspots := #[], topMaxOwned := topMax
      }
    | .captured _ irMin nMinNote? _ scopedMin =>
      let aMin := computeOwnedAttribution irMin
      if scopedMin != scopedMax then
        let sMinLbl := if scopedMin then "steady" else "whole-process"
        let sMaxLbl := if scopedMax then "steady" else "whole-process"
        let mismatchNote :=
          s!"[READY, DONE] scoping differed between N={epMin.n} ({sMinLbl}) and N={epMax.n} ({sMaxLbl}); emergent hotspot diff skipped"
        let note? := joinNotes? [
          nMinNote?.map (s!"N={epMin.n}: " ++ ·),
          nMaxNote?.map (s!"N={epMax.n}: " ++ ·),
          some mismatchNote
        ]
        return .ok {
          targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
          steadyScoped := false, note?,
          totalMin := aMin.totalCost, totalMax := aMax.totalCost, extMaxBps,
          hotspots := #[], externalHotspots := #[], topMaxOwned := topMax
        }
      let (hotspots, externalHotspots) :=
        computeEmergentHotspotsPair irMin irMax aMin aMax 500 500 root? root? extraRoots extraRoots
      let note? := joinNotes? [
        nMinNote?.map (s!"N={epMin.n}: " ++ ·),
        nMaxNote?.map (s!"N={epMax.n}: " ++ ·)
      ]
      return .ok {
        targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
        steadyScoped := scopedMin && scopedMax, note?,
        totalMin := aMin.totalCost, totalMax := aMax.totalCost, extMaxBps,
        hotspots, externalHotspots, topMaxOwned := topMax
      }

private def runDiagnoseScaleSuite (parsedScales : Array (Nat × String))
    (buildScaleArgv : String → IO (Array String)) (suiteArgs : Array String)
    (scaleCwd : String) (filter? : Option String) (scaleEnv : Array (String × String))
    (scaleReps scaleTimeoutMs : Nat) (scaleIsJit : Bool) (scaleStackBytes : Nat)
    (scaleExplicitJit? : Option Bool) (scaleSeedEnv? : Option (Array String))
    (benchId? resolvedRt? : Option String) (scaleExtras? : Option MatrixExtrasOpt)
    (jsonMode verbose : Bool)
    (profCfg : ScaleProfileConfig := {}) (scaleUnset : Array String := #[]) : IO UInt32 := do
  let mut scaleRuns : Array (Nat × SuiteSingleResult) := Array.emptyWithCapacity parsedScales.size
  for (n, s) in parsedScales do
    let argv := (← buildScaleArgv s) ++ suiteArgs
    match ← runSingleSuiteWorker argv scaleCwd filter? scaleEnv scaleReps scaleTimeoutMs
        scaleIsJit scaleStackBytes scaleExplicitJit? scaleSeedEnv? scaleUnset with
    | .error e =>
      IO.eprintln s!"error: scale suite failed at N={n}: {e}"
      return 1
    | .ok sr =>
      scaleRuns := scaleRuns.push (n, sr)
  let mut activeMaps : Array (Std.HashMap String (Nat × SuiteCaseSample)) := Array.emptyWithCapacity scaleRuns.size
  let mut skippedMaps : Array (Std.HashMap String String) := Array.emptyWithCapacity scaleRuns.size
  let mut orderedCases : Array (String × String) := #[]
  let mut seenActive : Std.HashSet String := {}
  let mut skippedById : Std.HashMap String (String × String) := {}
  let mut skippedOrder : Array String := #[]
  let mut worstPCore? : Option (Nat × String) := none
  for (n, sr) in scaleRuns do
    let mut actMp : Std.HashMap String (Nat × SuiteCaseSample) := {}
    let mut skMp : Std.HashMap String String := {}
    for idx in 0...<sr.active.size do
      let c := sr.active[idx]!
      actMp := actMp.insert c.id (idx, c)
      if !seenActive.contains c.id then
        seenActive := seenActive.insert c.id
        orderedCases := orderedCases.push (c.id, c.group)
    for sk in sr.skipped do
      let rsn := sk.skipped.getD "skipped"
      skMp := skMp.insert sk.id rsn
      if !skippedById.contains sk.id then
        skippedById := skippedById.insert sk.id (sk.group, rsn)
        skippedOrder := skippedOrder.push sk.id
    if let (some cyc, some pCyc) := (sr.cycles?, sr.pCoreCycles?) then
      if cyc >= 2000000 then
        let share := min 10000 ((pCyc * 10000) / cyc)
        if share < 9000 then
          let msg := s!"scale N={n} P-core share {fmtFixed2 share}% (macOS may have scheduled run on E-cores)"
          match worstPCore? with
          | some (w, _) => if share < w then worstPCore? := some (share, msg)
          | none        => worstPCore? := some (share, msg)
    if let some (cid, cp) := findWorstLowPCoreCase (sr.active.map (·.id)) sr.casePCoreDeltas then
      let msg := s!"case '{cid}' at N={n} P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)"
      match worstPCore? with
      | some (w, _) => if cp < w then worstPCore? := some (cp, msg)
      | none        => worstPCore? := some (cp, msg)
    activeMaps := activeMaps.push actMp
    skippedMaps := skippedMaps.push skMp
  let skippedTriples : Array (String × String × String) :=
    skippedOrder.filterMap fun sid =>
      if seenActive.contains sid then none
      else skippedById.get? sid |>.map fun (grp, rsn) => (sid, grp, rsn)
  let scalePerMaps := activeMaps.zip skippedMaps
  let scaleRunMaps := scaleRuns.zip scalePerMaps
  let mut summaries : Array SuiteScaleCaseSummary := Array.emptyWithCapacity orderedCases.size
  for (cid, grp) in orderedCases do
    let mut pts : Array (Nat × Rat) := Array.emptyWithCapacity scaleRuns.size
    let mut cells : Array SuiteScaleCell := Array.emptyWithCapacity scaleRuns.size
    for ((n, sr), (actMp, skMp)) in scaleRunMaps do
      if let some (idx, c) := actMp.get? cid then
        let iters := max 1 c.iters
        let medTot := medianNat sr.caseTotals[idx]!
        pts := pts.push (n, mkRat medTot iters)
        cells := cells.push (.active n medTot iters)
      else if let some rsn := skMp.get? cid then
        cells := cells.push (.skipped n rsn)
      else
        cells := cells.push (.absent n)
    summaries := summaries.push { id := cid, group := grp, diag := classifyScaling pts.toList, cells }
  let alerts := summaries.filter fun s => isScalingAlert s.diag.cls
  let mut scaleProfiles : Array ScaleEmergentReport := #[]
  if let some pOpt := profCfg.profilerOpt? then
    if pOpt != .none && parsedScales.size >= 2 then
      let indexed := (parsedScales.zip scaleRuns).qsort (fun a b => a.1.1 < b.1.1)
      if let (some ((nMin, sMin), (_, srMin)), some ((nMax, sMax), (_, srMax))) :=
          (indexed[0]?, indexed[indexed.size - 1]?) then
        if !srMin.profileCases.isEmpty && !srMax.profileCases.isEmpty then
          let argvMin := (← buildScaleArgv sMin) ++ suiteArgs
          let argvMax := (← buildScaleArgv sMax) ++ suiteArgs
          let timingScope := srMin.hasTimingFd && srMax.hasTimingFd
          let (pEnvMin, pUnsetMin) ← buildWorkerEnv scaleEnv srMin.seed (effectiveSeedEnvKeys argvMin scaleSeedEnv?) filter? srMin.effIsJit "bench" (keepTimingFd := timingScope) scaleUnset
          let (pEnvMax, pUnsetMax) ← buildWorkerEnv scaleEnv srMax.seed (effectiveSeedEnvKeys argvMax scaleSeedEnv?) filter? srMax.effIsJit "bench" (keepTimingFd := timingScope) scaleUnset
          let minProfMap : Std.HashMap String SuiteProfileCase :=
            srMin.profileCases.foldl (fun m c => m.insert c.id c) {}
          let maxProfMap : Std.HashMap String SuiteProfileCase :=
            srMax.profileCases.foldl (fun m c => m.insert c.id c) {}
          let nsAtMax (sm : SuiteScaleCaseSummary) : Nat :=
            (sm.cells.findSome? fun
              | SuiteScaleCell.active n mt it => if n == nMax then some (divRound mt (max 1 it)) else none
              | _ => none).getD 0
          let alertScored := alerts.filterMap fun a =>
            if minProfMap.contains a.id && maxProfMap.contains a.id then
              some (a.id, a.diag.quadShareBps, nsAtMax a)
            else none
          let sortedAlertIds := (alertScored.qsort fun x y =>
            if x.2.1 != y.2.1 then x.2.1 > y.2.1
            else if x.2.2 != y.2.2 then x.2.2 > y.2.2
            else x.1 < y.1).map Prod.fst
          let singleId? : Option String :=
            if summaries.size == 1 then
              summaries[0]?.bind fun s0 =>
                if minProfMap.contains s0.id && maxProfMap.contains s0.id then some s0.id else none
            else none
          let targetCaseIds : Array String :=
            if !sortedAlertIds.isEmpty then
              sortedAlertIds.extract 0 (profCfg.profileCasesN?.getD 3)
            else if let some cap := profCfg.profileCasesN? then
              let scored := summaries.filterMap fun s =>
                if minProfMap.contains s.id && maxProfMap.contains s.id then some (s.id, nsAtMax s)
                else none
              let byMaxSlowest := scored.qsort fun x y =>
                if x.2 != y.2 then x.2 > y.2 else x.1 < y.1
              (byMaxSlowest.map Prod.fst).extract 0 cap
            else match singleId? with
              | some sid => #[sid]
              | none     => #[]
          let profRes : Except String (Array ScaleEmergentReport) ← IO.FS.withTempDir fun tmpDir => do
            let mut repsOut : Array ScaleEmergentReport := #[]
            if !targetCaseIds.isEmpty then
              for i in 0...<targetCaseIds.size do
                let some cid := targetCaseIds[i]? | continue
                if let (some pcMin, some pcMax) := (minProfMap.get? cid, maxProfMap.get? cid) then
                  let pMin ← writeProfileReplayFile tmpDir s!"scale_min_{i}.jsonl" #[pcMin] filter? srMin.effIsJit srMin.hasGc srMin.seed
                  let pMax ← writeProfileReplayFile tmpDir s!"scale_max_{i}.jsonl" #[pcMax] filter? srMax.effIsJit srMax.hasGc srMax.seed
                  let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := pEnvMin, unset := pUnsetMin, stdin? := some pMin }
                  let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := pEnvMax, unset := pUnsetMax, stdin? := some pMax }
                  match ← captureScalePairProfile pOpt profCfg.event scaleTimeoutMs scaleStackBytes
                      epMin epMax scaleCwd profCfg.isOwned timingScope (some cid) profCfg.root? profCfg.extraRoots with
                  | .ok rep  => repsOut := repsOut.push rep
                  | .error e => return .error e
            else
              let pMin ← writeProfileReplayFile tmpDir "scale_min_all.jsonl" srMin.profileCases filter? srMin.effIsJit srMin.hasGc srMin.seed
              let pMax ← writeProfileReplayFile tmpDir "scale_max_all.jsonl" srMax.profileCases filter? srMax.effIsJit srMax.hasGc srMax.seed
              let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := pEnvMin, unset := pUnsetMin, stdin? := some pMin }
              let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := pEnvMax, unset := pUnsetMax, stdin? := some pMax }
              match ← captureScalePairProfile pOpt profCfg.event scaleTimeoutMs scaleStackBytes
                  epMin epMax scaleCwd profCfg.isOwned timingScope none profCfg.root? profCfg.extraRoots with
              | .ok rep  => repsOut := repsOut.push rep
              | .error e => return .error e
            return .ok repsOut
          match profRes with
          | .ok rs   => scaleProfiles := rs
          | .error e => IO.eprintln s!"error: {e}"; return 1
  if jsonMode then
    let casesJson := summaries.map fun s =>
      let obsJson := s.cells.filterMap fun
        | .active n medTot iters =>
          some <| Json.mkObj [
            ("n", toJson n),
            ("ns_per_iter", toJson (divRound medTot iters)),
            ("median_total_ns", toJson medTot),
            ("iters", toJson iters)
          ]
        | .skipped n rsn =>
          some <| Json.mkObj [("n", toJson n), ("skipped", Json.str rsn)]
        | .absent _ => none
      Json.mkObj [
        ("id", Json.str s.id),
        ("group", Json.str s.group),
        ("classification", Json.str s.diag.cls.jsonName),
        ("quad_share_bps", toJson s.diag.quadShareBps),
        ("observations", Json.arr obsJson)
      ]
    let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("scale", Json.bool true), ("suite_mode", Json.bool true),
      ("scales", Json.arr (parsedScales.map fun (n, _) => toJson n)),
      ("active_cases", toJson summaries.size),
      ("alerts", Json.arr (alerts.map fun s => Json.str s.id)),
      ("cases", Json.arr casesJson)
    ]
    if !skippedJson.isEmpty then fields := fields ++ [("skipped", Json.arr skippedJson)]
    if let some (_, w) := worstPCore? then fields := fields ++ [("p_core_warning", Json.str w)]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := resolvedRt? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" scaleExtras?
    if !scaleProfiles.isEmpty then
      fields := fields ++ [("scale_profiles", Json.arr (scaleProfiles.map scaleEmergentReportToJson))]
    IO.println <| (Json.mkObj fields).pretty
  else
    let scaleLabels := String.intercalate ", " (parsedScales.toList.map fun (n, _) => toString n)
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt? false scaleExtras?} (suite: {summaries.size} {plural summaries.size "case" "cases"}, scales: {scaleLabels}):"
    if let some (_, w) := worstPCore? then
      IO.println s!"  Warning: {w}"
    let shown := if verbose || summaries.size <= 30 then summaries else summaries.extract 0 30
    let idW := min 44 (colWidth 12 (shown.map (·.id)))
    let colHdrs := parsedScales.map fun (n, _) => s!"N={n}"
    let mut colCells : Array (Array String) := Array.emptyWithCapacity shown.size
    for s in shown do
      let row := s.cells.map fun
        | .active _ medTot iters => fmtPerIterNs medTot iters
        | .skipped _ _           => "skip"
        | .absent _              => "-"
      colCells := colCells.push row
    let mut colWs : Array Nat := Array.emptyWithCapacity parsedScales.size
    for ci in 0...<parsedScales.size do
      let mut w := colHdrs[ci]!.length
      for row in colCells do
        w := max w row[ci]!.length
      colWs := colWs.push w
    let mut hdr := s!"  {padRight "Case" idW}"
    for ci in 0...<parsedScales.size do
      hdr := hdr ++ s!"  {padLeft colHdrs[ci]! colWs[ci]!}"
    hdr := hdr ++ "  Scaling"
    IO.println hdr
    for (s, row) in shown.zip colCells do
      let mut line := s!"  {truncRight s.id idW}"
      for ci in 0...<parsedScales.size do
        line := line ++ s!"  {padLeft row[ci]! colWs[ci]!}"
      line := line ++ s!"  {s.diag.cls.toString}"
      IO.println line
    if !verbose && summaries.size > shown.size then
      IO.println s!"  ... and {summaries.size - shown.size} more (pass -v for all)"
    if !alerts.isEmpty then
      let alertStrs := alerts.map fun s => s!"{s.id} ({s.diag.cls.toString})"
      IO.println s!"  Scaling alerts ({alerts.size}): {fmtTruncatedList alertStrs (if verbose then alerts.size else 5)}"
    let mut partialSkips : Array String := #[]
    for s in summaries do
      for cell in s.cells do
        if let .skipped n rsn := cell then
          partialSkips := partialSkips.push s!"{s.id}@N={n} ({rsn})"
    if !partialSkips.isEmpty then
      IO.println s!"  Partial skips ({partialSkips.size}): {fmtTruncatedList partialSkips (if verbose then partialSkips.size else 5)}"
    printSkippedCases skippedTriples verbose
    for sp in scaleProfiles do
      printScaleEmergentReportText sp "  "
  return 0

/-- Resolve and execute deduplicated local `build_cmd` tasks for `diagnose --build` (including
    `--all --build` and `--scale --build`). Falls back to repo-root language detection when
    invoked zero-config from a subdirectory, deduplicates identical `(argv, env)` builds while
    preserving the maximum timeout and stack floor across sharing benchmarks, skips `build_cmd = false`
    entries when other selected benchmarks define a build, and fails closed if zero builds resolve. -/
private def runDiagnoseLocalBuildsFor (p : Parsed) (cfg : Config)
    (benches : Array (Option BenchmarkSpec)) (anchor : String) (cliStackMb? : Option Nat) :
    IO (Except String Unit) := do
  if benches.isEmpty then return .ok ()
  let (effCfg, effCwd) ←
    if benches.any (·.isNone) && cfg.buildCmd.isNone then
      let (_, cfgPath?, fallbackRepoRoot?) ←
        resolveConfigAnchorAndPath (p.flag? "config" |>.map (·.as! String))
      match cfgPath?, fallbackRepoRoot? with
      | none, some repoRoot =>
        match ← loadConfig none repoRoot with
        | .ok rootCfg =>
          if rootCfg.buildCmd.isSome then pure (rootCfg, repoRoot)
          else pure (cfg, if anchor != "." then anchor else "")
        | .error e => return .error e
      | _, _ => pure (cfg, if anchor != "." then anchor else "")
    else
      pure (cfg, if anchor != "." then anchor else "")
  let mut tasks : Array BuildTask := #[]
  for bench? in benches do
    match resolveBuildTaskFor effCfg bench? false false cliStackMb? with
    | .error e => return .error e
    | .ok none => pure ()
    | .ok (some task) =>
      match tasks.findIdx? (fun t => t.argv == task.argv && t.env == task.env) with
      | some idx =>
        let prev := tasks[idx]!
        tasks := tasks.set! idx {
          prev with
          timeoutMs := max prev.timeoutMs task.timeoutMs,
          minStackBytes := max prev.minStackBytes task.minStackBytes
        }
      | none =>
        tasks := tasks.push task
  if tasks.isEmpty then
    return .error "--build requested, but no build_cmd is configured (or build_cmd = false)"
  let harnessBase :=
    if !effCfg.repoRoot.isEmpty then effCfg.repoRoot
    else if !effCwd.isEmpty then effCwd
    else anchor
  for task in tasks do
    if let .error e := ← runLocalBuildTask task effCwd harnessBase then
      return .error e
  return .ok ()

private def runDiagnoseLocalBuild (p : Parsed) (cfg : Config) (bench? : Option BenchmarkSpec)
    (anchor : String) (cliStackMb? : Option Nat) : IO (Except String Unit) :=
  runDiagnoseLocalBuildsFor p cfg #[bench?] anchor cliStackMb?

private def runDiagnoseScale (p : Parsed) (cfg : Config) (repsFlag? : Option Nat)
    (suiteArgs : Array String := #[]) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let verbose := p.hasFlag "verbose"
  let suiteFlag := p.hasFlag "suite"
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profileEventFlag? := p.flag? "profile-event" |>.map (·.as! ProfileEvent)
  let profileEvent := profileEventFlag?.getD .cpu
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if profileEventFlag?.isSome && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --profile-event with --scale requires --profiler <backend> (other than 'none')"
    return 1
  if profileCasesN?.isSome && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --profile-cases with --scale requires --profiler <backend> (other than 'none')"
    return 1
  if p.hasFlag "owned-prefix" && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --owned-prefix with --scale requires --profiler <backend> (other than 'none')"
    return 1
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  let scaleAnchor ← cfgAnchorForIO p
  let bOpt? ← match cmdFlag? with
    | some _ => pure none
    | none =>
      match benchFlag? with
      | some bid =>
        match findBenchmark cfg (cfgLabelFor p) bid with
        | .ok b    => pure (some b)
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        if cfg.benchmarks.isEmpty then pure none
        else match cfg.primaryBenchmark? with
          | some b => pure (some b)
          | none   =>
            IO.eprintln s!"error: no default benchmark in {cfgLabelFor p} (all benchmarks have default = false; pass --bench <id>)"
            return 1
  let cmd := match cmdFlag?, bOpt? with
    | some c, _      => c
    | none, some b   => b.command
    | none, none     => ""
  let defaultScales := bOpt?.map (·.scales) |>.getD []
  let scaleIsSuite := (bOpt?.map (·.suite) |>.getD false) || suiteFlag
  if !scaleIsSuite then
    if filter?.isSome then
      IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
      return 1
    if profileCasesN?.isSome then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if verbose then
      IO.eprintln "error: --verbose cannot be combined with non-suite --scale/--scales"
      return 1
    if !suiteArgs.isEmpty then
      IO.eprintln "error: extra arguments after '--' require a suite benchmark (suite = true or --suite)"
      return 1
  let scales : List String := match p.flag? "scales" |>.map (·.as! String) with
    | some (s : String) => s.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    | none              => defaultScales
  let rawTemplateToks := splitArgv cmd
  if !hasValidExe rawTemplateToks then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  if !rawTemplateToks.any (containsPlaceholder · "input") then
    IO.eprintln "error: diagnose --scale requires a command containing '{input}'"
    return 1
  if scales.length < 3 then
    IO.eprintln "error: diagnose --scale requires at least 3 input sizes (via --scales n1,n2,n3,... or benchmark 'scales')"
    return 1
  let mut seenScales : Std.HashSet Nat := {}
  let mut parsedScales : Array (Nat × String) := Array.emptyWithCapacity scales.length
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    if seenScales.contains n then
      IO.eprintln s!"error: duplicate scale '{n}' (use --reps for repeated runs at the same scale)"
      return 1
    seenScales := seenScales.insert n
    parsedScales := parsedScales.push (n, s)
  let (benchId?, defaultRt?, scaleExtras?, scalePt?, scaleTimeoutMs, scaleStackBytes, scaleVarSubsts, scaleExtraArgs, scaleBenchJit?, scaleSeedEnv) ← match bOpt? with
    | some b =>
      let pt ← match expandBenchmarkMatrix cfg b none runtimeFlag? extrasFlag? (ignoreInputAxis := true) with
        | .ok pts  => pickFirstMatrixPoint b pts jsonMode runtimeFlag? none extrasFlag? (allowInput := false)
        | .error e => IO.eprintln s!"error: {e}"; return 1
      let defSec := if scaleIsSuite then 300 else 120
      pure (some pt.displayId, pt.runtime?, pt.extras?, some (b, pt), (b.timeoutSeconds.getD defSec) * 1000, cfg.effectiveMinStackBytes (some b) cliStackMb?, pt.varSubsts, pt.extraArgs, b.jit, b.seedEnv?.map List.toArray)
    | none =>
      let defMs := if scaleIsSuite then 300000 else 120000
      pure (none, none, extrasFlag?, none, defMs, cfg.effectiveMinStackBytes none cliStackMb?, ([] : List (String × String)), "", none, (none : Option (Array String)))
  let chosenRt? := runtimeFlag? <|> defaultRt?
  let scaleRt ←
    match ← resolveTemplateRuntimeSpecWithUvIO rawTemplateToks chosenRt? runtimeFlag?.isSome
        cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot scaleAnchor scaleAnchor
        jsonMode false cfg.uvDefaults scaleExtras? "diagnose --scale command" "--runtime" with
    | .ok res  => pure res
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let resolvedRt? := scaleRt.label?
  let resolvedExe? := scaleRt.exe?
  let scaleUvSpec? := scaleRt.uvSpec?
  let scaleEnv0 : Array (String × String) := match scalePt? with
    | some (b, pt) => (cfg.env ++ pt.mergeRuntimeEnv b scaleRt.env.toList).toArray
    | none         => cfg.env.toArray ++ scaleRt.env
  let baseBindings : List (String × String) :=
    (if cfg.repoRoot.isEmpty then [] else [("repo_root", cfg.repoRoot)]) ++
    cfg.vars ++
    scaleVarSubsts ++
    (match resolvedExe? with | some exe => [("runtime", exe)] | none => [])
  let extraToks :=
    let t := scaleExtraArgs.trimAscii
    if t.isEmpty then #[] else splitArgv t.copy
  let scaleHarnessRoot := if cfg.repoRoot.isEmpty then scaleAnchor else cfg.repoRoot
  if let .error e := expandTokensWithRuntime rawTemplateToks (baseBindings ++ [("input", "1")]) resolvedExe? scaleRt.args (resolvedRt?.getD "") then
    IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "build" then
    if let .error e := ← runDiagnoseLocalBuild p cfg bOpt? scaleAnchor cliStackMb? then
      IO.eprintln s!"error: {e}"; return 1
  let buildScaleArgv (s : String) : IO (Array String) := do
    let expanded0 := match expandTokensWithRuntime rawTemplateToks (baseBindings ++ [("input", s)]) resolvedExe? scaleRt.args (resolvedRt?.getD "") with
      | .ok a    => a
      | .error _ => rawTemplateToks.map (expandBracedPlaceholders · (baseBindings ++ [("input", s)]))
    let expanded := expanded0 ++ extraToks
    let (expandedH, _) := expandHarnessRootArgvEnv expanded #[] scaleHarnessRoot
    resolveAnchorVenvArgv expandedH scaleAnchor benchId?.isSome
  let probeArgv ← buildScaleArgv (parsedScales[0]?.map Prod.snd |>.getD "1")
  if !hasValidExe probeArgv then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  let scaleCwd := if benchId?.isSome && scaleAnchor != "." then scaleAnchor else ""
  let (_, scaleEnvH) := expandHarnessRootArgvEnv #[] scaleEnv0 scaleHarnessRoot
  let (scaleEnv, scaleUnset) ← applyUvProjectEnv scaleEnvH probeArgv resolvedExe?
  let (scaleOwned, normRoot?, normExtras) ← resolveLocalOwnership p cfg scaleCwd (bOpt?.bind (·.ownedPrefixes?)) probeArgv resolvedExe? scaleEnv
  let scaleReps : Nat := repsFlag?.getD 3
  if scaleIsSuite then
    let (scaleExplicitJit?, scaleIsJit) ←
      detectUvRuntimeIsJit scaleBenchJit? scaleUvSpec? resolvedRt? resolvedExe? probeArgv scaleAnchor scaleRt.jit?
    let profCfg : ScaleProfileConfig := {
      profilerOpt? := profilerFlag?, event := profileEvent, isOwned := scaleOwned,
      profileCasesN?, root? := normRoot?, extraRoots := normExtras
    }
    return ← runDiagnoseScaleSuite parsedScales buildScaleArgv suiteArgs scaleCwd filter?
      scaleEnv scaleReps scaleTimeoutMs scaleIsJit scaleStackBytes scaleExplicitJit?
      scaleSeedEnv benchId? resolvedRt? scaleExtras? jsonMode verbose profCfg scaleUnset
  let doWarmup : Bool := repsFlag? != some 1
  let mut expectedSteady? : Option Bool := none
  if doWarmup then
    if let some (n0, s0) := parsedScales[0]? then
      let warmArgv ← buildScaleArgv s0
      let warmRes ← execTimed warmArgv scaleCwd scaleTimeoutMs scaleEnv scaleUnset (timingPipe := true) (minStackBytes := scaleStackBytes)
      if !warmRes.succeeded then
        IO.eprintln s!"error: scale command failed during warmup at N={n0} {warmRes.errSummary}"
        return 1
      expectedSteady? := some warmRes.phaseTiming.isSome
  let mut pts : Array (Nat × Rat) := Array.emptyWithCapacity parsedScales.size
  let mut wallByScale : Array (Nat × String × Nat) := Array.emptyWithCapacity parsedScales.size
  let mut obsJson : Array Json := Array.emptyWithCapacity parsedScales.size
  for (n, s) in parsedScales do
    let argv ← buildScaleArgv s
    let mut reps : Array Nat := Array.emptyWithCapacity scaleReps
    for _ in 0...<scaleReps do
      let res ← execTimed argv scaleCwd scaleTimeoutMs scaleEnv scaleUnset (timingPipe := true) (minStackBytes := scaleStackBytes)
      if !res.succeeded then
        IO.eprintln s!"error: scale command failed at N={n} {res.errSummary}"
        return 1
      let curSteady := res.phaseTiming.isSome
      match expectedSteady? with
      | some exp =>
        if curSteady != exp then
          IO.eprintln s!"error: scale timing protocol mismatch at N={n}: READY signal was inconsistent across runs"
          return 1
      | none => expectedSteady? := some curSteady
      reps := reps.push res.effectiveWallNs
    let med := medianNat reps
    pts := pts.push (n, (med : Rat))
    wallByScale := wallByScale.push (n, s, med)
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let useSteady := expectedSteady? == some true
  let diag := classifyScaling pts.toList
  let mut scaleProfile? : Option ScaleEmergentReport := none
  if let some pOpt := profilerFlag? then
    if pOpt != .none && wallByScale.size >= 2 then
      let sortedW := wallByScale.qsort (fun a b => a.1 < b.1)
      let (nMin, sMin, wMin) := sortedW[0]!
      let (nMax, sMax, wMax) := sortedW[sortedW.size - 1]!
      let argvMin ← buildScaleArgv sMin
      let argvMax ← buildScaleArgv sMax
      let repsMin := chooseProfileReps wMin false pOpt (isPythonCommand argvMin)
      let repsMax := chooseProfileReps wMax false pOpt (isPythonCommand argvMax)
      let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := scaleEnv, unset := scaleUnset, reps := repsMin }
      let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := scaleEnv, unset := scaleUnset, reps := repsMax }
      match ← captureScalePairProfile pOpt profileEvent scaleTimeoutMs scaleStackBytes
          epMin epMax scaleCwd scaleOwned useSteady none normRoot? normExtras with
      | .ok rep  => scaleProfile? := some rep
      | .error e => IO.eprintln s!"error: {e}"; return 1
  if jsonMode then
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("scale", Json.bool true),
      ("classification", diag.cls.jsonName),
      ("quad_share_bps", diag.quadShareBps), ("observations", Json.arr obsJson)
    ]
    if useSteady then fields := fields ++ [("timing_mode", Json.str "steady_state")]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := resolvedRt? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" scaleExtras?
    if let some sp := scaleProfile? then
      fields := fields ++ [("scale_profile", scaleEmergentReportToJson sp)]
    IO.println <| (Json.mkObj fields).pretty
  else
    let stTag := if useSteady then " (steady-state)" else ""
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt? false scaleExtras?}{stTag}: {diag.cls.toString}"
    let nStrs := pts.map fun (n, _) => toString n
    let tStrs := pts.map fun (_, t) => fmtDurationNs t.floor.toNat
    let nW := colWidth 1 nStrs
    let tW := colWidth 1 tStrs
    for i in 0...<pts.size do
      IO.println s!"  N={padLeft nStrs[i]! nW}: {padLeft tStrs[i]! tW}"
    if let some sp := scaleProfile? then
      printScaleEmergentReportText sp "  "
  return 0

private def saveDiagnoseBaseline (anchor : String) (saveName? : Option String) (overwrite : Bool)
    (medExec? : Option ExecResult) (benchId? runtime? runtimeSpec? input? cmd? : Option String)
    (savedEx? : Option (Array String)) (savedAllEx? : Option Bool)
    (timingMode : String) (suiteMode : Bool) (filter? : Option String) (suiteArgs : Array String)
    (wallNs : Nat) (wallSamples : Array Nat) (peakMem : Nat)
    (cases : Array SavedCaseStat := #[]) (skippedCases : Array (String × String × String) := #[])
    (minCasePCore? : Option (String × Nat) := none) : IO (Except String (Option SaveOutcome)) := do
  let some sn := saveName? | return .ok none
  let diagPCore? := medExec?.bind (·.pCoreShareBps)
  let refuseWhy? : Option String :=
    (diagPCore?.bind fun pBps =>
      if pBps < 9000 then
        some s!"P-core share was {fmtFixed2 pBps}% (< 90%; E-core contaminated)"
      else none) <|>
    (minCasePCore?.map fun (cid, cp) =>
      s!"case '{cid}' P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)")
  if let some why := refuseWhy? then
    IO.eprintln s!"warning: baseline '{sn}' not saved because {why}"
    return .ok (some (.refused sn why))
  let (osStr, archStr) ← captureHostMeta
  let (gitSha?, gitDirty?) ← captureGitSnapshotMeta anchor
  let epochS ← currentEpochSeconds
  let medW := if wallSamples.isEmpty then wallNs else medianNat wallSamples
  let snap : SavedBaseline := {
    name := sn, createdEpochS := epochS, gitSha?, gitDirty?,
    os := osStr, arch := archStr, benchmarkId? := benchId?, runtime?,
    extras? := savedEx?, allExtras? := savedAllEx?,
    runtimeSpec?, input?, cmd?,
    timingMode? := some timingMode, suiteMode,
    filter?, suiteArgs,
    wallNs := if suiteMode then medW else wallNs,
    medianWallNs? := some medW,
    minWallNs? := if wallSamples.isEmpty then none else some (minNat wallSamples),
    iqrWallNs? := if wallSamples.isEmpty then none else some (iqrNat wallSamples),
    userNs? := medExec?.map (·.usage.userNs),
    sysNs? := medExec?.map (·.usage.sysNs),
    peakMemBytes := peakMem,
    instructions? := medExec?.bind (·.usage.instructions),
    cycles? := medExec?.bind (·.usage.cycles),
    pCoreShareBps? := diagPCore?,
    ipcX100? := medExec?.bind (·.ipcX100),
    minorFaults? := medExec?.bind (·.usage.minorFaults),
    majorFaults? := medExec?.bind (·.usage.majorFaults),
    volCtxSwitches? := medExec?.bind (·.usage.volCtxSwitches),
    involCtxSwitches? := medExec?.bind (·.usage.involCtxSwitches),
    cases, skippedCases
  }
  match ← saveBaseline anchor snap overwrite with
  | .ok dst  => return .ok (some (.saved sn dst.toString))
  | .error e => return .error e

private structure DiagnoseCell where
  cmdArgvRaw     : Array String
  benchSpec?     : Option BenchmarkSpec := none
  benchId?       : Option String := none
  runtime?       : Option String := none
  rtExe?         : Option String := none
  rtJit?         : Option Bool := none
  extras?        : Option MatrixExtrasOpt := none
  input?         : Option String := none
  uvSpec?        : Option UvRuntimeSpec := none
  envRaw         : Array (String × String) := #[]
  isSuite        : Bool := false
  seedEnv?       : Option (Array String) := none
  benchJit?      : Option Bool := none
  timeoutMs      : Nat := 120000
  stackBytes     : Nat := 0
  useAnchor      : Bool := false
  ownedPrefixes? : Option (List String) := none
  filter?        : Option String := none

private def runDiagnoseLocalBuilds (p : Parsed) (cfg : Config) (cells : Array DiagnoseCell)
    (anchor : String) (cliStackMb? : Option Nat) : IO (Except String Unit) :=
  let benches := cells.filter (fun c => hasValidExe c.cmdArgvRaw) |>.map (·.benchSpec?)
  runDiagnoseLocalBuildsFor p cfg benches anchor cliStackMb?

private def prepareDiagnoseCellRuntime (cfg : Config) (diagAnchor : String) (suiteArgs : Array String)
    (cell : DiagnoseCell) :
    IO (Array String × String × Array (String × String) × Array String × Option Bool × Bool) := do
  let cmdArgv0 ← if hasValidExe cell.cmdArgvRaw then resolveAnchorVenvArgv cell.cmdArgvRaw diagAnchor cell.useAnchor else pure cell.cmdArgvRaw
  let (diagExplicitJit?, diagIsJit) ←
    if hasValidExe cmdArgv0 then
      detectUvRuntimeIsJit cell.benchJit? cell.uvSpec? cell.runtime? cell.rtExe? cmdArgv0 diagAnchor cell.rtJit?
    else pure (none, false)
  let diagHarnessRoot := if cfg.repoRoot.isEmpty then diagAnchor else cfg.repoRoot
  let (cmdArgvH, diagEnv0) := expandHarnessRootArgvEnv cmdArgv0 cell.envRaw diagHarnessRoot
  let cmdArgv := if cell.isSuite then cmdArgvH ++ suiteArgs else cmdArgvH
  let diagCwd := if cell.benchId?.isSome && diagAnchor != "." then diagAnchor else ""
  let (diagEnv, diagUnset) ← applyUvProjectEnv diagEnv0 cmdArgv cell.rtExe?
  return (cmdArgv, diagCwd, diagEnv, diagUnset, diagExplicitJit?, diagIsJit)

private def runDiagnoseCell (p : Parsed) (cfg : Config) (diagAnchor : String)
    (repsFlag? : Option Nat) (profilePath? symsPath? : Option String)
    (profilerOpt : ProfilerOpt) (profileEvent : ProfileEvent) (profileCasesN? : Option Nat)
    (saveName? : Option String) (saveOverwrite : Bool)
    (cmdFlag? : Option String) (suiteArgs : Array String) (cell : DiagnoseCell) :
    IO (Except String DiagnoseOutcome) := do
  let (cmdArgv, diagCwd, diagEnv, diagUnset, diagExplicitJit?, diagIsJit) ←
    prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
  let (diagSavedEx?, diagSavedAllEx?) := savedExtrasFields cell.uvSpec? cell.extras?
  let diagRuntimeSpec? := cell.uvSpec?.map UvRuntimeSpec.summary
  let diagCmdMeta? := if cell.benchId?.isNone then cmdFlag? else none
  let diagSeedKeys := cell.seedEnv?
  let (isOwned, _, _) ← resolveLocalOwnership p cfg diagCwd cell.ownedPrefixes? cmdArgv cell.rtExe? diagEnv
  if cell.isSuite && !cmdArgv.isEmpty then
    return ← IO.FS.withTempDir fun tmpDir => do
      let targetReps := repsFlag?.getD 3
      let sr ← match ← runSingleSuiteWorker cmdArgv diagCwd cell.filter? diagEnv targetReps cell.timeoutMs diagIsJit cell.stackBytes diagExplicitJit? diagSeedKeys diagUnset with
        | .error e => return .error e
        | .ok sr   => pure sr
      let refActive := sr.active
      let skippedCases := sr.skipped
      let caseTotals := sr.caseTotals
      let diagCasePCoreDeltas := sr.casePCoreDeltas
      let diagRepWalls := sr.repWallNs
      let medExec : ExecResult := {
        status := .exited 0, timedOut := false, wallNs := sr.wallNs,
        usage := {
          userNs := sr.userNs, sysNs := sr.sysNs, peakMemBytes := sr.peakMemBytes,
          instructions := sr.instructions?, cycles := sr.cycles?,
          pCoreInstructions := sr.pCoreInstructions?, pCoreCycles := sr.pCoreCycles?
        },
        stdoutTruncated := false, stderrTruncated := false,
        stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty
      }
      let medExec? : Option ExecResult := some medExec
      let bd := WallTimeBreakdown.fromExec medExec
      let peakMem := medExec.peakMemBytes
      let mut caseSummaries : Array (String × String × Nat × Nat × Nat × Option DiagnosticsEntries) := Array.emptyWithCapacity refActive.size
      let mut savedCases : Array SavedCaseStat := Array.emptyWithCapacity refActive.size
      for idx in 0...<refActive.size do
        let c := refActive[idx]!
        let iters := max 1 c.iters
        let tots := caseTotals[idx]!
        let medTot := medianNat tots
        let perIter := medTot / iters
        let minPerIter := minNat tots / iters
        let iqrPerIter := iqrNat tots / iters
        caseSummaries := caseSummaries.push (c.id, c.group, c.iters, medTot, perIter, c.diagnostics?)
        savedCases := savedCases.push {
          id := c.id, group := c.group, iters, perIterNs := perIter,
          medianPerIterNs? := some perIter, minPerIterNs? := some minPerIter,
          iqrPerIterNs? := some iqrPerIter, parity? := c.parity, extraInfo? := c.extraInfo,
          diagnostics? := c.diagnostics?
        }
      let sortedCases := caseSummaries.qsort (fun a b => a.2.2.2.2.1 > b.2.2.2.2.1)
      let mut prof? : Option ProfileIR := none
      let mut profilerUsed : String := "none"
      let mut profileNote? : Option String := none
      let mut profileSteadyScoped : Bool := false
      let mut caseProfiles : Array CaseProfileSummary := #[]
      match profilePath? with
      | some fp =>
        match ← loadProfileFile fp isOwned symsPath? (event := profileEvent) with
        | .ok ir   => prof? := some ir; profilerUsed := "file"
        | .error e => return .error e
      | none =>
        if profilerOpt != .none then
          let (profEnv, profUnset) ← buildWorkerEnv diagEnv sr.seed (effectiveSeedEnvKeys cmdArgv diagSeedKeys) cell.filter? sr.effIsJit "bench" (keepTimingFd := sr.hasTimingFd) diagUnset
          match profileCasesN? with
          | some topN =>
            let targets := sortedCases.extract 0 topN
            let profCaseMap : Std.HashMap String SuiteProfileCase :=
              sr.profileCases.foldl (fun m c => m.insert c.id c) {}
            let mut lockedOpt := profilerOpt
            let mut lockedSub? : Option ProfilerSubBackend := none
            let mut firstCaptured := false
            for ti in 0...<targets.size do
              let some (cid, _, _, _, perIter, _) := targets[ti]? | continue
              if let some pc := profCaseMap.get? cid then
                let replayPath ← writeProfileReplayFile tmpDir s!"diag_replay_case_{ti}.jsonl"
                  #[pc] cell.filter? sr.effIsJit sr.hasGc sr.seed
                let capRes ← captureLiveProfileMulti cmdArgv isOwned lockedOpt 1 cell.timeoutMs diagCwd profEnv
                  lockedSub? sr.hasTimingFd profUnset (minStackBytes := cell.stackBytes)
                  (stdinFile? := some replayPath) (failOnUnavailable := !firstCaptured && profilerOpt != .auto)
                  (event := profileEvent)
                match capRes with
                | .captured backend ir note? sub? steadyScoped =>
                  if !firstCaptured then
                    firstCaptured := true
                    profilerUsed := backend.asStr
                    profileSteadyScoped := steadyScoped
                    lockedSub? := sub?
                    lockedOpt := profilerOpt.lockAfterCapture backend sub?
                  caseProfiles := caseProfiles.push {
                    caseId := cid, perIterNs := perIter, profilerUsed := backend.asStr,
                    steadyScoped, note?, ir? := some ir
                  }
                | .unavailable reason =>
                  if !firstCaptured then
                    profileNote? := some reason
                    break
                  caseProfiles := caseProfiles.push {
                    caseId := cid, perIterNs := perIter, profilerUsed := "none",
                    steadyScoped := false, note? := some reason, ir? := none
                  }
                | .failed err =>
                  return .error err
          | none =>
            let replayPath ← writeProfileReplayFile tmpDir "diag_replay.jsonl"
              sr.profileCases cell.filter? sr.effIsJit sr.hasGc sr.seed
            let capRes ← captureLiveProfileMulti cmdArgv isOwned profilerOpt 1 cell.timeoutMs diagCwd profEnv none sr.hasTimingFd profUnset (minStackBytes := cell.stackBytes) (stdinFile? := some replayPath) (event := profileEvent)
            match capRes with
            | .captured backend ir note? _ steadyScoped =>
              prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
              let steadyNote? :=
                if steadyScoped then some "live profile scoped to suite window [READY, DONE]"
                else some "live profile captures whole-process suite execution"
              profileNote? := joinNotes? [note?, steadyNote?]
            | .unavailable reason => profileNote? := some reason
            | .failed err         => return .error err
      let diagMinCasePCore? : Option (String × Nat) :=
        findWorstLowPCoreCase (refActive.map (·.id)) diagCasePCoreDeltas 2000000
      let saveOut? ← match ← saveDiagnoseBaseline diagAnchor saveName? saveOverwrite medExec?
          cell.benchId? cell.runtime? diagRuntimeSpec? cell.input? diagCmdMeta?
          diagSavedEx? diagSavedAllEx? "wall" true cell.filter? suiteArgs
          bd.wallNs diagRepWalls peakMem savedCases
          (skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped"))
          diagMinCasePCore? with
        | .ok so   => pure so
        | .error e => return .error e
      return .ok (buildDiagnoseOutcome cell.benchId? cell.runtime? bd peakMem medExec? none none
        prof? profilerUsed profileNote? profileSteadyScoped (some (sortedCases, skippedCases))
        (verbose := p.hasFlag "verbose") (saveOutcome? := saveOut?) (diagExtras? := cell.extras?)
        (minCasePCore? := diagMinCasePCore?) (profileEvent := profileEvent)
        (caseProfiles := caseProfiles))
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  let mut steadyWallNs? : Option Nat := none
  let mut startupWallNs? : Option Nat := none
  let mut medExec? : Option ExecResult := none
  let mut diagWallSamples : Array Nat := #[]
  if !cmdArgv.isEmpty then
    let runDiagOne (phaseLbl : String) (expectedSteady? : Option Bool) :
        IO (Except String (ExecResult × Option Bool)) := do
      let res ← execTimed cmdArgv diagCwd cell.timeoutMs diagEnv diagUnset (timingPipe := true) (minStackBytes := cell.stackBytes)
      if !res.succeeded then
        return .error s!"command failed{phaseLbl} {res.errSummary}"
      match expectedSteady? with
      | none     => return .ok (res, some res.phaseTiming.isSome)
      | some exp =>
        if res.phaseTiming.isSome != exp then
          return .error "inconsistent READY timing protocol across diagnose reps"
        return .ok (res, some exp)
    let mut runs : Array ExecResult := #[]
    let mut expectedSteady? : Option Bool := none
    match repsFlag? with
    | some n =>
      for i in 0...<n do
        let lbl := if n == 1 then "" else s!" on rep {i + 1}/{n}"
        match ← runDiagOne lbl expectedSteady? with
        | .error e => return .error e
        | .ok (res, exp') => expectedSteady? := exp'; runs := runs.push res
    | none =>
      let exp0 ← match ← runDiagOne " during warmup" none with
        | .error e => return .error e
        | .ok (_, exp') => pure exp'
      expectedSteady? := exp0
      let r0 ← match ← runDiagOne " on rep 1" expectedSteady? with
        | .error e => return .error e
        | .ok (res, _) => pure res
      runs := runs.push r0
      if r0.wallNs <= 2000000000 then
        for i in 1...<3 do
          match ← runDiagOne s!" on rep {i + 1}/3" expectedSteady? with
          | .error e => return .error e
          | .ok (res, _) => runs := runs.push res
    let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
    medExec? := sorted[sorted.size / 2]?
    diagWallSamples := runs.map (·.effectiveWallNs)
  if let some med := medExec? then
    bd := WallTimeBreakdown.fromExec med
    peakMem := med.peakMemBytes
    steadyWallNs? := med.phaseTiming.map (·.steadyNs)
    startupWallNs? := med.phaseTiming.map (·.startupNs)
  let mut prof? : Option ProfileIR := none
  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut profileSteadyScoped : Bool := false
  match profilePath? with
  | some fp =>
    match ← loadProfileFile fp isOwned symsPath? (event := profileEvent) with
    | .ok ir   => prof? := some ir; profilerUsed := "file"
    | .error e => return .error e
  | none =>
    if !cmdArgv.isEmpty && profilerOpt != .none then
      let profReps := chooseProfileReps bd.wallNs (repsFlag? == some 1) profilerOpt (isPythonCommand cmdArgv)
      match ← captureLiveProfileMulti cmdArgv isOwned profilerOpt profReps cell.timeoutMs diagCwd diagEnv none steadyWallNs?.isSome diagUnset (minStackBytes := cell.stackBytes) (event := profileEvent) with
      | .captured backend ir note? _ steadyScoped =>
        prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
        let steadyNote? :=
          if steadyWallNs?.isSome then
            if steadyScoped then
              some "live profile scoped to steady-state [READY, DONE]"
            else
              some "live profile captures whole-process execution (startup/teardown included)"
          else none
        profileNote? := joinNotes? [note?, steadyNote?]
      | .unavailable reason          => profileNote? := some reason
      | .failed err                  => return .error err
  let saveOut? ← match ← saveDiagnoseBaseline diagAnchor saveName? saveOverwrite medExec?
      cell.benchId? cell.runtime? diagRuntimeSpec? cell.input? diagCmdMeta?
      diagSavedEx? diagSavedAllEx?
      (if steadyWallNs?.isSome then "steady_state" else "wall") false none suiteArgs
      (steadyWallNs?.getD bd.wallNs) diagWallSamples peakMem with
    | .ok so   => pure so
    | .error e => return .error e
  return .ok (buildDiagnoseOutcome cell.benchId? cell.runtime? bd peakMem medExec? steadyWallNs? startupWallNs?
    prof? profilerUsed profileNote? profileSteadyScoped none (saveOutcome? := saveOut?) (diagExtras? := cell.extras?)
    (profileEvent := profileEvent))

private def resolveDiagnoseBenchPoint (cfg : Config) (diagAnchor : String) (jsonMode : Bool)
    (b : BenchmarkSpec) (pt : ExpandedBenchPoint) (suiteFlag explicitRt : Bool)
    (filter? : Option String) (cliStackMb? : Option Nat) :
    IO (Except String DiagnoseCell) := do
  match ← resolveTemplateArgvSpecWithUvIO b.command b.scales pt.inputOverride? true pt.runtime? explicitRt
      cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults pt.varSubsts pt.extraArgs pt.extras? cfg.vars with
  | .error e => return .error e
  | .ok (a, rt) =>
    let isSuite := b.suite || suiteFlag
    let defSec := if isSuite then 300 else 120
    let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
    let mergedEnv := (cfg.env ++ pt.mergeRuntimeEnv b rt.env.toList).toArray
    return .ok {
      cmdArgvRaw := a, benchSpec? := some b, benchId? := some pt.displayId,
      runtime? := rt.label?, rtExe? := rt.exe?, rtJit? := rt.jit?,
      extras? := pt.extras?, input? := resolvedInput?, uvSpec? := rt.uvSpec?,
      envRaw := mergedEnv, isSuite, seedEnv? := b.seedEnv?.map List.toArray,
      benchJit? := b.jit, timeoutMs := (b.timeoutSeconds.getD defSec) * 1000,
      stackBytes := cfg.effectiveMinStackBytes (some b) cliStackMb?,
      useAnchor := true, ownedPrefixes? := b.ownedPrefixes?,
      filter? := if isSuite then filter? else none
    }

def runDiagnose (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let suiteArgs := pre.suitePassArgs
  let repsFlag? := p.flag? "reps" |>.map (·.as! Nat)
  let allMode := p.hasFlag "all"
  let scaleMode := p.hasFlag "scale" || p.hasFlag "scales"
  if allMode && scaleMode then
    IO.eprintln "error: --all cannot be combined with --scale/--scales"
    return 1
  if scaleMode then
    let hasScaleConflict :=
      p.hasFlag "profile" || p.hasFlag "syms" ||
      p.hasFlag "input" || p.hasFlag "list" || p.hasFlag "smoke" ||
      p.hasFlag "save" || p.hasFlag "overwrite"
    if hasScaleConflict then
      IO.eprintln "error: --scale/--scales cannot be combined with --profile, --syms, --input, --list, --smoke, --save, or --overwrite"
      return 1
    if repsFlag? == some 0 then
      IO.eprintln "error: --reps must be at least 1"
      return 1
    return ← runDiagnoseScale p cfg repsFlag? suiteArgs
  let jsonMode := isJsonMode p
  let profilePath? := p.flag? "profile" |>.map (·.as! String)
  let symsPath? := p.flag? "syms" |>.map (·.as! String)
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profilerOpt := profilerFlag?.getD .auto
  let profileEventFlag? := p.flag? "profile-event" |>.map (·.as! ProfileEvent)
  let profileEvent := profileEventFlag?.getD .cpu
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if symsPath?.isSome && profilePath?.isNone then
    IO.eprintln "error: --syms requires --profile <file>"
    return 1
  if profilePath?.isSome && profilerFlag?.isSome then
    IO.eprintln "error: --profiler cannot be combined with --profile"
    return 1
  if profileEventFlag?.isSome && profilerOpt == .none then
    IO.eprintln "error: --profile-event cannot be combined with --profiler none"
    return 1
  if profileCasesN?.isSome && (profilePath?.isSome || profilerOpt == .none) then
    IO.eprintln "error: --profile-cases cannot be combined with --profile or --profiler none"
    return 1
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  let smokeMode := p.hasFlag "smoke"
  let (saveName?, saveOverwrite) ← match parseSaveFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if allMode && (cmdFlag?.isSome || benchFlag?.isSome || inputFlag?.isSome || runtimeFlag?.isSome ||
      extrasFlag?.isSome || suiteFlag || profilePath?.isSome || saveName?.isSome || smokeMode) then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, --input, --runtime, --extra/--all-extras/--no-extras, --suite, --profile, --save, or --smoke"
    return 1
  if profilePath?.isSome && (suiteFlag || (filter?.isSome && benchFlag?.isNone) || listMode || smokeMode || saveName?.isSome || extrasFlag?.isSome) then
    IO.eprintln "error: --suite, --filter, --list, --smoke, --save, and --extra/--all-extras/--no-extras cannot be combined with --profile"
    return 1
  if profilePath?.isSome && !suiteArgs.isEmpty then
    IO.eprintln "error: extra arguments after '--' cannot be combined with --profile"
    return 1
  if profilePath?.isSome && cliStackMb?.isSome && cmdFlag?.isNone && benchFlag?.isNone then
    IO.eprintln "error: --min-stack-mb cannot be combined with offline --profile (requires --cmd or --bench)"
    return 1
  if p.hasFlag "build" && profilePath?.isSome && cmdFlag?.isNone && benchFlag?.isNone then
    IO.eprintln "error: --build cannot be combined with offline --profile (requires --cmd or --bench)"
    return 1
  if listMode && (smokeMode || saveName?.isSome) then
    IO.eprintln "error: --list cannot be combined with --smoke or --save"
    return 1
  if smokeMode && saveName?.isSome then
    IO.eprintln "error: --smoke cannot be combined with --save"
    return 1
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  if repsFlag? == some 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  let diagAnchor ← cfgAnchorForIO p
  let cfgLabel := cfgLabelFor p
  let (isMultiCell, cells) : Bool × Array DiagnoseCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
        return 1
      let defBenches := cfg.defaultBenchmarks
      if defBenches.isEmpty then
        IO.eprintln s!"error: --all matched 0 default benchmarks in {cfgLabel} (pass --bench <id> to select an opt-in benchmark)"
        return 1
      let mut out : Array DiagnoseCell := #[]
      for b in defBenches do
        let pts ← match expandBenchmarkMatrix cfg b none none none with
          | .ok xs   => pure xs
          | .error e => IO.eprintln s!"error: {e}"; return 1
        for pt in pts do
          let keep := match filter? with
            | none     => true
            | some pat =>
              if !b.suite then
                let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                matchesFilter pat ptLbl
              else true
          if !keep then continue
          match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt false false filter? cliStackMb? with
          | .ok c    => out := out.push c
          | .error e => IO.eprintln s!"error: benchmark '{pt.displayId}': {e}"; return 1
      if out.isEmpty then
        match filter? with
        | some pat => IO.eprintln s!"error: --filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"; return 1
        | none     => IO.eprintln s!"error: --all matched 0 benchmarks in {cfgLabel}"; return 1
      pure (true, out)
    else
      match cmdFlag? with
      | some c =>
        match ← resolveTemplateArgvSpecWithUvIO c [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
            cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults [] "" extrasFlag? cfg.vars with
        | .ok (a, rt) =>
          let isSuite := suiteFlag
          if filter?.isSome && !isSuite then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{
            cmdArgvRaw := a, runtime? := rt.label?, rtExe? := rt.exe?, rtJit? := rt.jit?,
            extras? := extrasFlag?, input? := inputFlag?, uvSpec? := rt.uvSpec?,
            envRaw := cfg.env.toArray ++ rt.env, isSuite,
            timeoutMs := if isSuite then 300000 else 120000,
            stackBytes := cfg.effectiveMinStackBytes none cliStackMb?,
            useAnchor := false, filter? := if isSuite then filter? else none
          }])
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        let benchOpt? ← match benchFlag? with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok b    => pure (some b)
            | .error e => IO.eprintln s!"error: {e}"; return 1
          | none =>
            if profilePath?.isSome || cfg.benchmarks.isEmpty then pure none
            else match cfg.primaryBenchmark? with
              | some b => pure (some b)
              | none   =>
                IO.eprintln s!"error: no default benchmark in {cfgLabel} (all benchmarks have default = false; pass --bench <id>)"
                return 1
        match benchOpt? with
        | none =>
          if inputFlag?.isSome then
            IO.eprintln "error: --input requires --cmd or a benchmark with '{input}'"
            return 1
          if runtimeFlag?.isSome then
            IO.eprintln "error: --runtime requires --cmd or a benchmark with '{runtime}'"
            return 1
          if extrasFlag?.isSome then
            IO.eprintln "error: --extra/--all-extras/--no-extras requires --cmd or a benchmark with '{runtime}'"
            return 1
          if filter?.isSome then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{ cmdArgvRaw := #[], envRaw := cfg.env.toArray }])
        | some b =>
          let pts ← match expandBenchmarkMatrix cfg b inputFlag? runtimeFlag? extrasFlag? with
            | .ok xs   => pure xs
            | .error e => IO.eprintln s!"error: {e}"; return 1
          let bIsSuite := b.suite || suiteFlag
          let hasMatrix := cfg.hasMultiCellMatrix b
          if profilePath?.isSome then
            let pt ← match filter? with
              | some pat =>
                if !bIsSuite then
                  if !hasMatrix then
                    IO.eprintln "error: --filter requires a suite or multi-cell matrix benchmark"
                    return 1
                  let kept := pts.filter fun pt =>
                    let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                    matchesFilter pat ptLbl
                  if kept.isEmpty then
                    IO.eprintln s!"error: --filter '{pat}' matched 0 matrix cells for benchmark '{b.id}'"
                    return 1
                  if kept.size > 1 then
                    IO.eprintln s!"error: --profile requires a single benchmark cell (--filter '{pat}' matched {kept.size} cells for benchmark '{b.id}')"
                    return 1
                  pure kept[0]!
                else
                  pickFirstMatrixPoint b pts jsonMode runtimeFlag? inputFlag? extrasFlag? (allowExtras := false)
              | none =>
                pickFirstMatrixPoint b pts jsonMode runtimeFlag? inputFlag? extrasFlag? (allowExtras := false)
            match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt suiteFlag runtimeFlag?.isSome filter? cliStackMb? with
            | .ok c    => pure (false, #[c])
            | .error e => IO.eprintln s!"error: {e}"; return 1
          else
            let keptPts ← match filter? with
              | some pat =>
                if !bIsSuite then
                  if !hasMatrix then
                    IO.eprintln "error: --filter requires a suite or multi-cell matrix benchmark"
                    return 1
                  let kept := pts.filter fun pt =>
                    let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                    matchesFilter pat ptLbl
                  if kept.isEmpty then
                    IO.eprintln s!"error: --filter '{pat}' matched 0 matrix cells for benchmark '{b.id}'"
                    return 1
                  pure kept
                else pure pts
              | none => pure pts
            let mut out : Array DiagnoseCell := Array.emptyWithCapacity keptPts.size
            for pt in keptPts do
              match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt suiteFlag runtimeFlag?.isSome filter? cliStackMb? with
              | .ok c    => out := out.push c
              | .error e => IO.eprintln s!"error: {e}"; return 1
            pure (out.size > 1, out)
  if !suiteArgs.isEmpty && !cells.any (·.isSuite) then
    IO.eprintln "error: extra arguments after '--' require a suite benchmark (suite = true or --suite)"
    return 1
  if profileCasesN?.isSome && (listMode || smokeMode) then
    IO.eprintln "error: --profile-cases cannot be combined with --list or --smoke"
    return 1
  if profileEventFlag?.isSome && (listMode || smokeMode) then
    IO.eprintln "error: --profile-event cannot be combined with --list or --smoke"
    return 1
  if !cells.any (fun c => hasValidExe c.cmdArgvRaw) && profilePath?.isNone then
    IO.eprintln s!"error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in {cfgLabel}"
    return 1
  if isMultiCell && saveName?.isSome then
    IO.eprintln "error: --save requires a single benchmark cell (pass --runtime / --extra / --input / -k to select one cell)"
    return 1
  if isMultiCell && smokeMode then
    IO.eprintln "error: --smoke requires a single suite benchmark cell"
    return 1
  if listMode && !cells.any (·.isSuite) then
    IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
    return 1
  if smokeMode && (cells.isEmpty || !cells.all (·.isSuite)) then
    IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
    return 1
  if profileCasesN?.isSome && cells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if let some sn := saveName? then
    if let .error e := ← checkSaveBaselinePrecondition diagAnchor sn saveOverwrite then
      IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "build" && cells.any (fun c => hasValidExe c.cmdArgvRaw) then
    if let .error e := ← runDiagnoseLocalBuilds p cfg cells diagAnchor cliStackMb? then
      IO.eprintln s!"error: {e}"; return 1
  if listMode then
    let suiteCells := cells.filter (·.isSuite)
    if suiteCells.isEmpty then
      IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
      return 1
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.emptyWithCapacity suiteCells.size
    for cell in suiteCells do
      let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
      let diagLbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
      match ← listSuiteWorkerCases cmdArgv diagCwd cell.filter? diagEnv cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok cs   => listed := listed.push (diagLbl, cs)
    printListedSuites "diagnose" jsonMode listed
    return 0
  if smokeMode then
    let some cell := cells[0]? | do IO.eprintln "error: no benchmark cell to smoke-test"; return 1
    if !cell.isSuite then
      IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
      return 1
    let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
    let diagLbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
    match ← runSuiteSmokeSingle cmdArgv diagCwd cell.filter? diagEnv diagLbl cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok sm   => printSmokeSingleResult jsonMode diagLbl sm.suite; return 0
  let activeCells ←
    if allMode && filter?.isSome && cells.any (·.isSuite) then do
      let mut kept : Array DiagnoseCell := Array.emptyWithCapacity cells.size
      for cell in cells do
        if cell.isSuite then
          let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
          match ← listSuiteWorkerCases cmdArgv diagCwd cell.filter? diagEnv cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
          | .error e =>
            let lbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
            IO.eprintln s!"error: benchmark '{lbl}': {e}"; return 1
          | .ok cs =>
            if cs.any (·.skipped.isNone) then kept := kept.push cell
        else
          kept := kept.push cell
      if kept.isEmpty then
        IO.eprintln s!"error: --filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
        return 1
      pure kept
    else pure cells
  if profileCasesN?.isSome && activeCells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if isMultiCell then
    let res : Except String (Array DiagnoseOutcome) ← withCaffeinate do
      let mut outcomes : Array DiagnoseOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runDiagnoseCell p cfg diagAnchor repsFlag? profilePath? symsPath? profilerOpt profileEvent profileCasesN? none false cmdFlag? suiteArgs cell with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let lbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{lbl}': {e}"
      return .ok outcomes
    match res with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok outcomes =>
      emitMultiCellDiagnoseOutcomes outcomes jsonMode
      return 0
  else
    let some cell := activeCells[0]? | do IO.eprintln "error: no benchmark cell to diagnose"; return 1
    match ← runDiagnoseCell p cfg diagAnchor repsFlag? profilePath? symsPath? profilerOpt profileEvent profileCasesN? saveName? saveOverwrite cmdFlag? suiteArgs cell with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o    => emitSingleDiagnoseOutcome o jsonMode; return 0

def mkDiagnoseCmd (pre : CliPreparse) : Cmd :=
  let run := runDiagnose pre
  `[Cli|
    diagnose VIA run;
    "Measure wall-time breakdown, attribute hotspots to owned code, or classify scaling (--scale)."
    FLAGS:
      cmd : String;            "Command to execute and profile."
      bench : String;          "Benchmark id from melpomene.toml (default: first default entry)."
      all;                     "Diagnose every default [[benchmarks]] x matrix cell from melpomene.toml."
      runtime : String;        "Runtime executable or alias to substitute for {runtime}."
      extra : String;          "Optional project extra for uv runtimes (repeatable or comma-separated)."
      "all-extras";            "Install all optional project extras for uv runtimes."
      "no-extras";             "Install no optional project extras (clears [uv] default extras)."
      input : String;          "Value to substitute for {input} in benchmark command."
      build;                   "Run the effective build_cmd before diagnosing."
      scale;                   "Classify empirical runtime scaling across input sizes (uses benchmark scales or --scales)."
      scales : String;         "Comma-separated natural-number input sizes (at least 3); implies --scale."
      suite;                   "Treat command as a multi-case suite speaking Worker Protocol v1."
      k, filter : String;      "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
      list;                    "List matched suite cases and exit without running benchmarks."
      smoke;                   "Run each matched suite case once (1 iter + parity check) without timing."
      save : String;           "Save measured timings as a named baseline in .melpomene/baselines/<name>.json."
      overwrite;               "Replace an existing saved baseline when combined with --save."
      reps : Nat;              "Timing repetitions (default: warmup + 3; pass 1 for single-shot)."
      "min-stack-mb" : Nat;    "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
      profile : String;            "Offline profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
      syms : String;               "Explicit .syms.json sidecar for a Firefox Profiler JSON profile."
      profiler : ProfilerOpt;      "Live capture backend (auto, samply, perf, xctrace, python, jvm, jfr, asprof, or none)."
      "profile-event" : ProfileEvent; "Profiling channel (cpu, wall, lock, or alloc; default: cpu)."
      "profile-cases" : Nat;       "Profile the top N slowest suite cases individually (or up to N alert/slowest cases with --scale --profiler)."
      "owned-prefix" : String;     "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
      v, verbose;              "Print all suite cases and skip reasons without truncation."
      format : OutputFormat;   "Output format (text or json)."
      json;                    "Shorthand for --format json."
      config : String;         "Path to melpomene.toml."
  ]

end Melpomene.Cli
