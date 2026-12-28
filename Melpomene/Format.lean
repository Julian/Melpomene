import Lean.Data.Json
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Git

namespace Melpomene.Format

open Lean Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

def fmtFixed2 (hundredths : Nat) : String :=
  s!"{hundredths / 100}.{pad2 (hundredths % 100)}"

def fmtMs (ns : Nat) : String :=
  s!"{fmtFixed2 (ns / 10000)} ms"

def fmtDurationNs (ns : Nat) : String :=
  if ns >= 1000000000 then s!"{fmtFixed2 (ns / 10000000)} s"
  else if ns >= 1000000 then s!"{fmtFixed2 (ns / 10000)} ms"
  else if ns >= 1000 then s!"{fmtFixed2 (ns / 10)} us"
  else s!"{ns} ns"

def fmtFactorShort (f : Float) : String :=
  if f <= 0.0 || f.isNaN || f.isInf then "n/a"
  else
    let h := (Float.floor (min 1.0e9 f * 100.0 + 0.5)).toUInt64.toNat
    s!"{fmtFixed2 h}x"

def fmtFactor (f : Float) : String :=
  if f <= 0.0 || f.isNaN || f.isInf then "n/a"
  else if f >= 1.0 then
    s!"{fmtFactorShort f} faster"
  else
    let inv := min 1.0e9 (1.0 / f)
    s!"{fmtFactorShort f} ({fmtFactorShort inv} slower)"

def fmtGroupRollupLine (g : SuiteGroupSummary) : String :=
  let bounds :=
    if g.count <= 1 then ""
    else s!" [min={fmtFactorShort g.minFactor}, max={fmtFactorShort g.maxFactor}]"
  s!"    {g.group} (n={g.count}): {fmtFactor g.geoMeanFactor}{bounds}"

def fmtSignedMs (ns : Int) : String :=
  let sign := if ns < 0 then "-" else "+"
  s!"{sign}{fmtMs ns.natAbs}"

def fmtCountShort (n : Nat) : String :=
  if n >= 1000000000 then s!"{fmtFixed2 (n / 10000000)}B"
  else if n >= 1000000 then s!"{fmtFixed2 (n / 10000)}M"
  else if n >= 1000 then s!"{fmtFixed2 (n / 10)}K"
  else toString n

def fmtBps (bps : Int) : String :=
  let sign := if bps < 0 then "-" else "+"
  s!"{sign}{fmtFixed2 bps.natAbs}%"

def fmtCeil : AmdahlCeiling → String
  | .bound r => s!"<= {fmtFixed2 (r * 100).ceil.toNat}x"
  | .unbounded => "unbounded (100%)"
  | .unavailable reason => s!"n/a ({reason})"

def jsonFloat (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr jn => Json.num jn
  | .inl _  => Json.null

def ceilToJson : AmdahlCeiling → Json
  | .bound r       => jsonFloat (ratToFloat r)
  | .unbounded     => Json.str "unbounded"
  | .unavailable _ => Json.null

def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

def iqrNat (xs : Array Nat) : Nat :=
  if xs.size < 2 then 0
  else
    let s := xs.qsort (· < ·)
    let q1 := s[s.size / 4]!
    let q3 := s[(s.size * 3) / 4]!
    if q3 >= q1 then q3 - q1 else 0

def minNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else xs.foldl (fun a b => min a b) xs[0]!

def meanNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else xs.foldl (· + ·) 0 / xs.size

def fmtSymLoc (sym? : Option Symbol) (sid : Nat) : String :=
  match sym? with
  | none => s!"sym_{sid}"
  | some s =>
    match s.file, s.line with
    | some f, some l => s!"{s.name} ({f}:{l})"
    | some f, none   => s!"{s.name} ({f})"
    | none, _        => s.name

def fmtHotPath (ir : ProfileIR) (frames : Array Nat) (ownerSid? : Option Nat) : String :=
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

def groupTopHotPaths (ir : ProfileIR) (maxPerOwner : Nat := 3) :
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

def hotPathToJson (ir : ProfileIR) (totCost : Nat) (hp : HotCallPath) : Json :=
  let frameNames := hp.frames.map fun fid => Json.str ((ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}")
  let shareBps := if totCost == 0 then 0 else (hp.costNs * 10000) / totCost
  Json.mkObj [("cost_ns", toJson hp.costNs), ("share_bps", toJson shareBps), ("frames", Json.arr frameNames)]

def fmtMcKenneySym (e : McKenneyEntry) : String :=
  match e.file with | some f => s!"{e.symbol} ({f})" | none => e.symbol

def mcKenneyEntryToJson (e : McKenneyEntry) : Json :=
  let base : List (String × Json) := [
    ("symbol", e.symbol), ("cost_a", e.costA), ("cost_b", e.costB), ("delta", e.delta)
  ]
  Json.mkObj (match e.file with | some f => base ++ [("file", Json.str f)] | none => base)

/-- Metadata for a local non-git runtime/extras A/B comparison (`--base-runtime`/`--cand-runtime`
    and/or `--base-extra`/`--cand-extra`). -/
structure RuntimePairMeta where
  baseRt      : String
  candRt      : String
  benchId?    : Option String := none
  baseExtras? : Option MatrixExtrasOpt := none
  candExtras? : Option MatrixExtrasOpt := none
  deriving Repr, BEq

def extrasJsonFields (pfx : String) (ex? : Option MatrixExtrasOpt) : List (String × Json) :=
  match ex? with
  | none => []
  | some ex =>
    let c := ex.canonical
    if c.allExtras then [(s!"{pfx}all_extras", Json.bool true)]
    else [(s!"{pfx}extras", Json.arr (c.extras.toArray.map Json.str))]

def formatRuntimeLabel (rt : String) (ex? : Option MatrixExtrasOpt) : String :=
  match ex? with
  | none    => rt
  | some ex => s!"{rt}[{ex.display}]"

/-- Canonical benchmark × runtime × extras cell label used uniformly across all commands:
    `bench[extras=tag]@rt` (or `rt[extras=tag]` when no benchmark id is present), omitting
    `[extras=...]` when `benchId` already carries `extras=`. -/
def formatCellLabel (benchId? runtime? : Option String)
    (extras? : Option MatrixExtrasOpt := none) : Option String :=
  let exSuffix := match extras? with
    | some ex =>
      if (benchId?.map fun (b : String) => b.contains "extras=").getD false then ""
      else s!"[{ex.display}]"
    | none => ""
  match benchId?, runtime? with
  | some b, some rt => some s!"{b}{exSuffix}@{rt}"
  | some b, none    => some s!"{b}{exSuffix}"
  | none, some rt   => some (if exSuffix.isEmpty then rt else s!"{rt}{exSuffix}")
  | none, none      => none

def formatTargetTag (benchId? runtime? : Option String) (isJit : Bool := false)
    (extras? : Option MatrixExtrasOpt := none) : String :=
  let cell? := formatCellLabel benchId? runtime? extras?
  let parts : List String := cell?.toList ++ (if isJit then ["jit"] else [])
  if parts.isEmpty then "" else s!" [{String.intercalate ", " parts}]"

def makePairTags (verb : String) (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) (isJit : Bool := false)
    (runtimePair? : Option RuntimePairMeta := none)
    (extras? : Option MatrixExtrasOpt := none) :
    String × String × String :=
  match runtimePair? with
  | some rp =>
    let bLbl := formatRuntimeLabel rp.baseRt rp.baseExtras?
    let cLbl := formatRuntimeLabel rp.candRt rp.candExtras?
    let bTag := formatTargetTag rp.benchId? none isJit
    (s!"{verb} {bLbl} vs {cLbl}{bTag}",
     s!"baseline ({bLbl})",
     s!"candidate ({cLbl})")
  | none =>
    match gitMeta? with
    | none =>
      let tag := formatTargetTag none runtime? isJit extras?
      (s!"{verb}{tag}", "baseline", "candidate")
    | some (pair, benchId?) =>
      let bTag := formatTargetTag benchId? runtime? isJit extras?
      (s!"{verb} {pair.baseLabel} vs {pair.candLabel}{bTag}",
       s!"baseline ({pair.baseLabel})",
       s!"candidate ({pair.candLabel})")

def makeGitJsonFields (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none)
    (runtimePair? : Option RuntimePairMeta := none)
    (extras? : Option MatrixExtrasOpt := none) :
    List (String × Json) :=
  match runtimePair? with
  | some rp =>
    [("base_runtime", Json.str rp.baseRt), ("cand_runtime", Json.str rp.candRt)] ++
    extrasJsonFields "base_" rp.baseExtras? ++
    extrasJsonFields "cand_" rp.candExtras? ++
    (match rp.benchId? with | some b => [("benchmark_id", Json.str b)] | none => [])
  | none =>
    let base := match gitMeta? with
      | none => []
      | some (pair, benchId?) =>
        [("base_ref", Json.str pair.baseRef), ("cand_ref", Json.str pair.candRef)] ++
        (match pair.baseSha? with | some s => [("base_sha", Json.str s)] | none => []) ++
        (match pair.candSha? with | some s => [("cand_sha", Json.str s)] | none => []) ++
        (match benchId? with | some b => [("benchmark_id", Json.str b)] | none => [])
    base ++
    (match runtime? with | some rt => [("runtime", Json.str rt)] | none => []) ++
    extrasJsonFields "" extras?

def pCoreSkewWarning? (basePCore? candPCore? : Option Nat) : Option String :=
  match basePCore?, candPCore? with
  | some bp, some cp =>
    let diff := if bp >= cp then bp - cp else cp - bp
    if bp < 9000 || cp < 9000 || diff >= eCoreSkewThresholdBps then
      some s!"P-core share {fmtFixed2 bp}% -> {fmtFixed2 cp}% (macOS may have scheduled runs on E-cores)"
    else none
  | some bp, none =>
    if bp < 9000 then some s!"baseline P-core share {fmtFixed2 bp}% (macOS may have scheduled runs on E-cores)"
    else none
  | none, some cp =>
    if cp < 9000 then some s!"candidate P-core share {fmtFixed2 cp}% (macOS may have scheduled runs on E-cores)"
    else none
  | none, none => none

def pCoreJsonFields (basePCore? candPCore? : Option Nat) (pCoreWarn? : Option String) :
    List (String × Json) :=
  (match basePCore? with | some bp => [("base_p_core_share_bps", toJson bp)] | none => []) ++
  (match candPCore? with | some cp => [("cand_p_core_share_bps", toJson cp)] | none => []) ++
  (match pCoreWarn? with | some w => [("p_core_warning", Json.str w)] | none => [])

structure SuiteCaseReport where
  id                   : String
  group                : String
  iters                : Nat
  singleRoundIters?    : Option Nat := none
  parity?              : Option String := none
  extraInfo?           : Option String := none
  basePerIterNs       : Nat
  candPerIterNs       : Nat
  baseMedianPerIterNs? : Option Nat := none
  candMedianPerIterNs? : Option Nat := none
  baseIqrPerIterNs?   : Option Nat := none
  candIqrPerIterNs?   : Option Nat := none
  baseMinPerIterNs?   : Option Nat := none
  candMinPerIterNs?   : Option Nat := none
  speedupBps          : Int
  factor              : Float
  ci95?               : Option (Int × Int) := none
  rhoCorr?            : Option Float := none
  dfEff?              : Option Nat := none
  winCert             : Bool := false
  regCert             : Bool := false
  regWarn             : Bool := false
  driftBlocked        : Bool := false
  deriving Repr, Inhabited

structure SuiteSummaryDisplay where
  activeCount      : Nat
  skippedCases     : Array (String × String × String)
  overallGeoFactor : Option Float
  minFactor        : Option Float
  maxFactor        : Option Float
  groups           : Array SuiteGroupSummary
  cases            : Array SuiteCaseReport
  aggSpeedupBps?   : Option Int := none
  earlyWinStop     : Bool := false
  deriving Repr

def suiteGroupToJson (g : SuiteGroupSummary) : Json :=
  Json.mkObj [
    ("group", Json.str g.group),
    ("count", toJson g.count),
    ("geo_mean_factor", jsonFloat g.geoMeanFactor),
    ("speedup_bps", toJson (factorToSpeedupBps g.geoMeanFactor)),
    ("min_factor", jsonFloat g.minFactor),
    ("max_factor", jsonFloat g.maxFactor)
  ]

def suiteCaseReportToJson (c : SuiteCaseReport) (includeCerts : Bool := true) : Json :=
  let base : List (String × Json) := [
    ("id", Json.str c.id),
    ("group", Json.str c.group),
    ("iters", toJson c.iters),
    ("base_ns_per_iter", toJson c.basePerIterNs),
    ("cand_ns_per_iter", toJson c.candPerIterNs),
    ("speedup_bps", toJson c.speedupBps),
    ("factor", jsonFloat c.factor)
  ]
  let dist : List (String × Json) :=
    (match c.baseMedianPerIterNs? with | some v => [("base_median_ns_per_iter", toJson v)] | none => []) ++
    (match c.candMedianPerIterNs? with | some v => [("cand_median_ns_per_iter", toJson v)] | none => []) ++
    (match c.baseIqrPerIterNs? with | some v => [("base_iqr_ns_per_iter", toJson v)] | none => []) ++
    (match c.candIqrPerIterNs? with | some v => [("cand_iqr_ns_per_iter", toJson v)] | none => []) ++
    (match c.baseMinPerIterNs? with | some v => [("base_min_ns_per_iter", toJson v)] | none => []) ++
    (match c.candMinPerIterNs? with | some v => [("cand_min_ns_per_iter", toJson v)] | none => [])
  let certs : List (String × Json) :=
    if includeCerts then
      [("win_cert", Json.bool c.winCert), ("reg_cert", Json.bool c.regCert),
       ("reg_warn", Json.bool c.regWarn), ("drift_blocked", Json.bool c.driftBlocked)] ++
      (match c.rhoCorr? with | some r => [("rho_corr", jsonFloat r)] | none => []) ++
      [("df_eff", match c.dfEff? with | some d => toJson d | none => Json.null)]
    else []
  let ci := match c.ci95? with
    | some (lo, hi) => [("speedup_ci_low_bps", toJson lo), ("speedup_ci_high_bps", toJson hi)]
    | none          => []
  Json.mkObj (base ++ dist ++ certs ++ ci)

def suiteSkippedToJson (id group reason : String) : Json :=
  Json.mkObj [("id", Json.str id), ("group", Json.str group), ("reason", Json.str reason)]

private def fmtRho (r : Float) : String :=
  if r.isNaN || r.isInf then "n/a"
  else
    let clamped := max 0.0 (min 1.0 r)
    let h := (Float.floor (clamped * 100.0 + 0.5)).toUInt64.toNat
    fmtFixed2 h

def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

def padLeft (s : String) (w : Nat) : String :=
  if s.length >= w then s else String.ofList (List.replicate (w - s.length) ' ') ++ s

def printSuiteSummary (s : SuiteSummaryDisplay) (aggCi? : Option (Int × Int) := none)
    (showCerts : Bool := true) (verbose : Bool := false) : IO Unit := do
  if let some aggSpd := s.aggSpeedupBps? then
    let ciPart := match aggCi? with
      | some (lo, hi) => s!", 95% CI [{fmtBps lo}, {fmtBps hi}]"
      | none          => ""
    let lbl := if s.activeCount == 1 then "Measured" else "Aggregate (equal-weighted)"
    IO.println s!"  {lbl} (n={s.activeCount}): {fmtBps aggSpd}{ciPart}"
  if let some gm := s.overallGeoFactor then
    let bounds := match s.minFactor, s.maxFactor with
      | some lo, some hi =>
        if s.activeCount > 1 then s!" [min={fmtFactorShort lo}, max={fmtFactorShort hi}]" else ""
      | _, _ => ""
    IO.println s!"  Overall geomean (n={s.activeCount}): {fmtFactor gm} ({fmtBps (factorToSpeedupBps gm)}){bounds}"
  if s.groups.size > 1 then
    IO.println "  By group:"
    for g in s.groups do
      IO.println (fmtGroupRollupLine g)
  -- Always print summary highlights (certified regressions/warnings/drifted/speedups); `-v` appends
  -- the full aligned per-case table underneath rather than hiding highlights.
  if showCerts then
    let regs := (s.cases.filter (·.regCert)).qsort (fun a b => a.speedupBps < b.speedupBps)
    if !regs.isEmpty then
      IO.println s!"  Certified regressions ({regs.size}):"
      for c in regs do
        IO.println s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs} ({fmtBps c.speedupBps}, {fmtFactor c.factor})"
    let warns := (s.cases.filter (·.regWarn)).qsort (fun a b => a.speedupBps < b.speedupBps)
    if !warns.isEmpty then
      IO.println s!"  Suspected regressions ({warns.size}):"
      for c in warns.extract 0 10 do
        IO.println s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs} ({fmtBps c.speedupBps}, {fmtFactor c.factor})"
      if warns.size > 10 then
        IO.println s!"    ... and {warns.size - 10} more"
    let drifted := (s.cases.filter fun c => c.driftBlocked || c.dfEff?.isNone).qsort
      (fun a b => a.rhoCorr?.getD 0.0 > b.rhoCorr?.getD 0.0)
    if !drifted.isEmpty then
      let shown := String.intercalate ", " ((drifted.extract 0 5).toList.map fun c =>
        let rhoStr := match c.rhoCorr? with | some r => s!"rho={fmtRho r}" | none => "rho=n/a"
        let dfStr := if c.dfEff?.isNone then ", df=none" else ""
        s!"{c.id} ({fmtBps c.speedupBps}, {rhoStr}{dfStr})")
      let more := if drifted.size > 5 then s!", ... (+{drifted.size - 5})" else ""
      IO.println s!"  Drifted / low-df cases ({drifted.size}): {shown}{more}"
    let wins := (s.cases.filter (·.winCert)).qsort (fun a b => a.speedupBps > b.speedupBps)
    if !wins.isEmpty then
      IO.println s!"  Certified speedups ({wins.size}):"
      for c in wins.extract 0 10 do
        IO.println s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs} ({fmtBps c.speedupBps}, {fmtFactor c.factor})"
      if wins.size > 10 then
        IO.println s!"    ... and {wins.size - 10} more"
    let noisy := (s.cases.filter fun c =>
      !c.regCert && !c.regWarn && !c.winCert && (c.speedupBps >= 500 || c.speedupBps <= -500)).qsort
      (fun a b => a.speedupBps.natAbs > b.speedupBps.natAbs)
    if !noisy.isEmpty then
      let shown := String.intercalate ", " ((noisy.extract 0 5).toList.map fun c => s!"{c.id} ({fmtBps c.speedupBps})")
      let more := if noisy.size > 5 then s!", ... (+{noisy.size - 5})" else ""
      let shiftHdr :=
        if s.earlyWinStop then s!"Top >5% shifts (stopped early on aggregate win, {noisy.size})"
        else s!"Uncertified >5% shifts ({noisy.size})"
      IO.println s!"  {shiftHdr}: {shown}{more}"
  else
    let shifts := (s.cases.filter fun c => c.speedupBps >= 300 || c.speedupBps <= -300).qsort
      (fun a b => a.speedupBps.natAbs > b.speedupBps.natAbs)
    if !shifts.isEmpty then
      IO.println s!"  Largest shifts (top {min 10 shifts.size} of {shifts.size} >3%):"
      for c in shifts.extract 0 10 do
        IO.println s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs} ({fmtBps c.speedupBps}, {fmtFactor c.factor})"
  if verbose && !s.cases.isEmpty then
    if showCerts && s.earlyWinStop then
      IO.println "  Note: stopped early on aggregate win (per-case win tests run only at final look)"
    let idW := min 44 (max 12 (s.cases.foldl (fun m c => max m c.id.length) 0))
    IO.println s!"  All active cases ({s.cases.size}):"
    let hdr := s!"    {padRight "Case" idW}  {padLeft "Base" 10}  {padLeft "Cand" 10}  {padLeft "Delta" 8}  {padLeft "Med(B/C)" 19}" ++
      (if showCerts then "   Rho   Df Status" else "")
    IO.println hdr
    for c in s.cases do
      let baseS := fmtDurationNs c.basePerIterNs
      let candS := fmtDurationNs c.candPerIterNs
      let dltS := fmtBps c.speedupBps
      let medS := match c.baseMedianPerIterNs?, c.candMedianPerIterNs? with
        | some bm, some cm => s!"{fmtDurationNs bm}/{fmtDurationNs cm}"
        | _, _             => "-"
      let diagS :=
        if showCerts then
          let rhoS := match c.rhoCorr? with | some r => fmtRho r | none => "-"
          let dfS := match c.dfEff? with | some d => toString d | none => "-"
          let tag :=
            if c.regCert then "[REG]"
            else if c.regWarn then "[WARN]"
            else if c.driftBlocked then "[DRIFT]"
            else if c.dfEff?.isNone then "[LOW-DF]"
            else if c.winCert then "[WIN]"
            else ""
          s!"  {padLeft rhoS 5} {padLeft dfS 4} {tag}"
        else ""
      IO.println s!"    {padRight c.id idW}  {padLeft baseS 10}  {padLeft candS 10}  {padLeft dltS 8}  {padLeft medS 19}{diagS}"
  if !s.skippedCases.isEmpty then
    if verbose then
      IO.println s!"  Skipped ({s.skippedCases.size}):"
      for (sid, _, rsn) in s.skippedCases do
        IO.println s!"    {sid}: {rsn}"
    else
      let shown := String.intercalate ", " ((s.skippedCases.extract 0 5).toList.map fun (sid, _, _) => sid)
      let more := if s.skippedCases.size > 5 then s!", ... (+{s.skippedCases.size - 5})" else ""
      IO.println s!"  Skipped ({s.skippedCases.size}): {shown}{more}"

end Melpomene.Format
