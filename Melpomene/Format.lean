module

public import Lean.Data.Json
public import Std.Data.HashMap
public import Melpomene.Config
public import Melpomene.Stats
public import Melpomene.ProfileCore
public import Melpomene.Git

namespace Melpomene.Format

open Lean Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git

def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

public def divRound (n d : Nat) : Nat :=
  if d == 0 then 0 else (n + d / 2) / d

public def plural (n : Nat) (sing plur : String) : String :=
  if n == 1 then sing else plur

public def fmtFixed2 (hundredths : Nat) : String :=
  s!"{hundredths / 100}.{pad2 (hundredths % 100)}"

def fmtMetric1000 (n : Nat) (u0 u1 u2 u3 : String) : String :=
  if n < 1000 then s!"{n}{u0}"
  else
    let v1 := divRound n 10
    if v1 < 100000 then s!"{fmtFixed2 v1}{u1}"
    else
      let v2 := divRound n 10000
      if v2 < 100000 then s!"{fmtFixed2 v2}{u2}"
      else s!"{fmtFixed2 (divRound n 10000000)}{u3}"

/-- Adaptive human-readable duration (`ns`, `us`, `ms`, `s`) rounded to nearest 0.01 unit
    with unit carry so values never display as `1000.00 us` or `1000.00 ms`. -/
public def fmtDurationNs (ns : Nat) : String :=
  fmtMetric1000 ns " ns" " us" " ms" " s"

/-- Adaptive per-iteration duration preserving sub-nanosecond precision (`0.40 ns`) when
    `0 < totalNs < iters` and rounding integer nanosecond durations via `divRound`. -/
public def fmtPerIterNs (totalNs iters : Nat) : String :=
  if iters == 0 then "0 ns"
  else if totalNs > 0 && totalNs < iters then
    let h := max 1 (divRound (totalNs * 100) iters)
    if h >= 100 then fmtDurationNs 1 else s!"{fmtFixed2 h} ns"
  else
    fmtDurationNs (divRound totalNs iters)

/-- Signed adaptive duration (`0 ns`, `-18.22 ms`, `+5.40 us`, `+1.50 s`). -/
public def fmtSignedDurationNs (ns : Int) : String :=
  if ns == 0 then "0 ns"
  else
    let sign := if ns < 0 then "-" else "+"
    s!"{sign}{fmtDurationNs ns.natAbs}"

/-- Human-readable binary byte size (`B`, `KiB`, `MiB`, `GiB`) rounded to nearest 0.01 unit
    with unit carry so values never display as `1024.00 KiB` or `1024.00 MiB`. -/
public def fmtBytes (b : Nat) : String :=
  if b < 1024 then s!"{b} B"
  else
    let kib100 := divRound (b * 100) 1024
    if kib100 < 102400 then s!"{fmtFixed2 kib100} KiB"
    else
      let mib100 := divRound (b * 100) (1024 * 1024)
      if mib100 < 102400 then s!"{fmtFixed2 mib100} MiB"
      else s!"{fmtFixed2 (divRound (b * 100) (1024 * 1024 * 1024))} GiB"

/-- Signed binary byte size (`0 B`, `-12.40 MiB`, `+512.00 KiB`). -/
public def fmtSignedBytes (b : Int) : String :=
  if b == 0 then "0 B"
  else
    let sign := if b < 0 then "-" else "+"
    s!"{sign}{fmtBytes b.natAbs}"

/-- Format a profile sample weight according to `ProfileEvent` (bytes for `alloc`, duration for
    `cpu`/`wall`/`lock`). -/
public def fmtProfileCost (event : ProfileEvent) (v : Nat) : String :=
  if event.isBytes then fmtBytes v else fmtDurationNs v

/-- Format a signed profile delta according to `ProfileEvent` (bytes for `alloc`, duration for
    `cpu`/`wall`/`lock`). -/
public def fmtSignedProfileCost (event : ProfileEvent) (v : Int) : String :=
  if event.isBytes then fmtSignedBytes v else fmtSignedDurationNs v

/-- Short count formatter (`999`, `1.25K`, `12.34M`, `2.50B`) with rounded unit carry. -/
public def fmtCountShort (n : Nat) : String :=
  fmtMetric1000 n "" "K" "M" "B"

/-- Format a value according to `CompareMetric` (adaptive duration for `wall`/`user`, short count
    for `instructions`/`cycles`/`minorFaults`). -/
public def fmtMetricVal (m : CompareMetric) (v : Nat) : String :=
  if m.isDuration then fmtDurationNs v else fmtCountShort v

/-- Signed relative delta in basis points (`0.00%`, `-18.22%`, `+25.00%`), following the standard
    `benchstat`/`criterion` convention where negative = reduction (faster / less memory) and
    positive = increase (slower / more memory). -/
public def fmtDeltaBps (bps : Int) : String :=
  if bps == 0 then "0.00%"
  else
    let sign := if bps < 0 then "-" else "+"
    s!"{sign}{fmtFixed2 bps.natAbs}%"

/-- Relative peak RSS delta, returning `"n/a"` when baseline peak RSS is zero/unavailable. -/
public def fmtPeakRssDelta (baseBytes : Nat) (deltaBps : Int) : String :=
  if baseBytes == 0 then "n/a" else fmtDeltaBps deltaBps

/-- Return a directional multiplier (`"1.22x faster"`, `"1.25x slower"`, or `"1.22x fewer"`,
    `"1.25x more"` for non-duration counts) when `f` is finite, positive, and rounds away from
    `1.00x`; otherwise `none`. -/
def meaningfulFactorWith? (f : Float) (lessWord moreWord : String) : Option String :=
  if f <= 0.0 || f.isNaN || f.isInf then none
  else
    let isLess := f >= 1.0
    let mag := min 1.0e9 (if isLess then f else 1.0 / f)
    let h := (Float.floor (mag * 100.0 + 0.5)).toUInt64.toNat
    if h == 100 then none
    else some s!"{fmtFixed2 h}x {if isLess then lessWord else moreWord}"

def meaningfulFactorForMetric? (m : CompareMetric) (f : Float) : Option String :=
  let (lessW, moreW) := if m.isDuration then ("faster", "slower") else ("fewer", "more")
  meaningfulFactorWith? f lessW moreW

/-- Metric-aware directional multiplier: `faster`/`slower` for durations (`wall`, `user`),
    `fewer`/`more` for counts (`instructions`, `cycles`, `minor-faults`). -/
public def fmtFactorForMetric (m : CompareMetric) (f : Float) : String :=
  if f <= 0.0 || f.isNaN || f.isInf then "n/a"
  else (meaningfulFactorForMetric? m f).getD "1.00x"

/-- Speedup/slowdown multiplier from ratio `base / cand` (`> 1.0` = faster, `< 1.0` = slower).
    Always prints a human-oriented multiplier (`1.22x faster`, `1.25x slower`, or `1.00x` when
    within rounding of unity; never nested `0.80x (1.25x slower)`). -/
public def fmtFactor (f : Float) : String :=
  fmtFactorForMetric .wall f

/-- Pair a signed metric delta with a metric-aware parenthesized multiplier
    (`-18.22% (1.22x faster)` / `-18.22% (1.22x fewer)`, or `-0.20%` when `1.00x`). -/
public def fmtMetricDeltaParenFactor (m : CompareMetric) (deltaBps : Int) (factor : Float) : String :=
  match meaningfulFactorForMetric? m factor with
  | some fStr => s!"{fmtDeltaBps deltaBps} ({fStr})"
  | none      => fmtDeltaBps deltaBps

/-- Pair a signed time delta with a parenthesized multiplier (`-18.22% (1.22x faster)` or `-0.20%`). -/
public def fmtDeltaParenFactor (deltaBps : Int) (factor : Float) : String :=
  fmtMetricDeltaParenFactor .wall deltaBps factor

/-- Relative timing delta, displaying `"n/a"` when timing ratio is undefined (`base == 0` with no
    positive `factor` from sub-ns per-iter totals). -/
public def fmtTimeDeltaBps (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  if base == 0 && (factor <= 0.0 || factor.isNaN || factor.isInf) then "n/a"
  else fmtDeltaBps deltaBps

/-- Pair a metric delta with its metric-aware multiplier (`faster`/`slower` for durations,
    `fewer`/`more` for counts), displaying `"n/a"` when ratio is undefined. -/
public def fmtMetricDeltaWithFactor (m : CompareMetric) (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  if base == 0 && (factor <= 0.0 || factor.isNaN || factor.isInf) then "n/a"
  else match meaningfulFactorForMetric? m factor with
    | some fStr => s!"{fmtDeltaBps deltaBps}, {fStr}"
    | none      => fmtDeltaBps deltaBps

/-- Pair a timing delta with its multiplier, displaying `"n/a"` when timing ratio is undefined. -/
public def fmtTimeDeltaWithFactor (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  fmtMetricDeltaWithFactor .wall base deltaBps factor

/-- Numerically ascending delta range `[range: -52.38% .. +2.04%]` from `(minFactor, maxFactor)`. -/
public def fmtDeltaRange (minFactor maxFactor : Float) : String :=
  if minFactor <= 0.0 || minFactor.isNaN || minFactor.isInf ||
     maxFactor <= 0.0 || maxFactor.isNaN || maxFactor.isInf then
    "[range: n/a]"
  else
    let a := factorToDeltaBps maxFactor
    let b := factorToDeltaBps minFactor
    s!"[range: {fmtDeltaBps (min a b)} .. {fmtDeltaBps (max a b)}]"

public def fmtCeil : AmdahlCeiling → String
  | .bound r            => s!"<= {fmtFixed2 (r * 100).ceil.toNat}x"
  | .unbounded          => "unbounded"
  | .unavailable reason => s!"n/a: {reason}"

/-- Concise human-readable Amdahl ceiling summary without duplicate `wall`/`on-CPU` values
    or repeated boilerplate when wall ceilings are omitted run-wide. -/
public def fmtAmdahlSummary (wallC onCpu : AmdahlCeiling) (omitWall : Bool := false) : String :=
  let cStr := fmtCeil onCpu
  if omitWall then
    s!"max on-CPU speedup {cStr}"
  else
    let wStr := fmtCeil wallC
    if wStr == cStr then
      s!"max speedup {cStr}"
    else
      match wallC with
      | .unavailable reason => s!"max on-CPU speedup {cStr}; wall n/a: {reason}"
      | _                   => s!"max speedup: wall {wStr}, on-CPU {cStr}"

/-- Canonical machine/display reason associated with a `Verdict` across single-cell and multi-cell
    `compare` runs. -/
public def verdictReason? (v : Verdict) (multiCell : Bool := false) : Option String :=
  match v with
  | .provisionalWin  => some "below_layout_floor"
  | .inconclusive r  => some r
  | .memRegression d =>
    let pfx := if multiCell then "max peak RSS" else "peak RSS"
    some s!"{pfx} increased by {fmtFixed2 d.natAbs}%"
  | .parityMismatch  =>
    some (if multiCell then "one or more benchmarks failed parity"
          else "stdout differs between baseline and candidate")
  | .verifyFailed g  => some s!"verification gate '{g}' failed"
  | _                => none

/-- Translate internal machine-readable verdict reason codes into readable prose for text output. -/
public def fmtVerdictReason (reason : String) (layoutFloorBps : Nat := 0) : String :=
  match reason with
  | "underpowered"              => "underpowered; try increasing --blocks"
  | "differential_drift"        => "differential drift detected, rho > 0.45"
  | "insufficient_df_eff"       => "insufficient effective df < 3"
  | "e_core_skew"               => "asymmetric Apple Silicon E-core scheduling"
  | "suspected_case_regression" => "suspected per-case regression"
  | "mixed_shifts"              => "mixed shifts: case win offset by aggregate slowdown"
  | "insufficient_samples"      => "insufficient samples"
  | "empty_suite"               => "empty suite"
  | "below_layout_floor"        =>
    if layoutFloorBps > 0 then s!"below {fmtFixed2 layoutFloorBps}% layout floor"
    else "below layout floor"
  | other                       => other

public def jsonFloat (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr jn => Json.num jn
  | .inl _  => Json.null

def optField {α : Type} [ToJson α] (key : String) : Option α → List (String × Json)
  | some v => [(key, toJson v)]
  | none   => []

public def ceilToJson : AmdahlCeiling → Json
  | .bound r       => jsonFloat (ratToFloat r)
  | .unbounded     => Json.str "unbounded"
  | .unavailable _ => Json.null

public def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

public def iqrNat (xs : Array Nat) : Nat :=
  if xs.size < 2 then 0
  else
    let s := xs.qsort (· < ·)
    let q1 := s[s.size / 4]!
    let q3 := s[(s.size * 3) / 4]!
    if q3 >= q1 then q3 - q1 else 0

public def minNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else xs.foldl min xs[0]!

public def meanNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else xs.foldl (· + ·) 0 / xs.size

public def fmtNameLoc (name : String) (file? : Option String) (line? : Option Nat := none) : String :=
  match file?, line? with
  | some f, some l => s!"{name} ({f}:{l})"
  | some f, none   => s!"{name} ({f})"
  | none, _        => name

public def fmtSymLoc (sym? : Option Symbol) (sid : Nat) : String :=
  match sym? with
  | none   => s!"sym_{sid}"
  | some s => fmtNameLoc s.name s.file s.line

def fmtAnchoredFrameNames (names : Array String) (anchor? : Option Nat) : String :=
  if names.size <= 6 then
    String.intercalate " -> " names.toList
  else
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

def lastIdxOf? {α : Type} [BEq α] (xs : Array α) (target : α) : Option Nat := Id.run do
  let mut last : Option Nat := none
  for i in 0...<xs.size do
    if xs[i]? == some target then last := some i
  return last

public def fmtHotPath (ir : ProfileIR) (frames : Array Nat) (ownerSid? : Option Nat) : String :=
  let names := frames.map fun fid => (ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}"
  fmtAnchoredFrameNames names (ownerSid?.bind (lastIdxOf? frames))

public def groupTopHotPaths (ir : ProfileIR) (maxPerOwner : Nat := 3) :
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

public def profileEventJsonFields (event : ProfileEvent) (enabled : Bool := true) : List (String × Json) :=
  if enabled && event != .cpu then
    [("profile_event", Json.str event.asStr), ("profile_unit", Json.str event.unitStr)]
  else []

public def hotPathToJson (ir : ProfileIR) (totCost : Nat) (hp : HotCallPath)
    (event : ProfileEvent := .cpu) : Json :=
  let frameNames := hp.frames.map fun fid => Json.str ((ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}")
  let shareBps := divRoundBps hp.costNs totCost
  Json.mkObj [(event.costKey "cost", toJson hp.costNs), ("share_bps", toJson shareBps), ("frames", Json.arr frameNames)]

public def fmtMcKenneySym (e : McKenneyEntry) : String :=
  fmtNameLoc e.symbol e.file

public def mcKenneyEntryToJson (e : McKenneyEntry) (event : ProfileEvent := .cpu) : Json :=
  let base : List (String × Json) := [
    ("symbol", e.symbol),
    (event.costKey "cost_a", e.costA),
    (event.costKey "cost_b", e.costB),
    (event.costKey "delta", e.delta)
  ]
  Json.mkObj (base ++ optField "file" e.file)

public def mcKenneyDiffJsonFields (diffs : Array McKenneyEntry) (totDelta : Int)
    (event : ProfileEvent := .cpu) : List (String × Json) :=
  [(event.costKey "total_delta", toJson totDelta),
   ("diffs", Json.arr (diffs.map (mcKenneyEntryToJson · event)))]

/-- Render a McKenney owned-code profile diff with empty and overflow handling. -/
public def printMcKenneyDiff (heading : String) (diffs : Array McKenneyEntry) (totDelta : Int)
    (indent : String := "  ") (event : ProfileEvent := .cpu) : IO Unit := do
  IO.println s!"{indent}{heading} (total delta = {fmtSignedProfileCost event totDelta}):"
  if diffs.isEmpty then
    IO.println s!"{indent}  (none)"
    return
  for e in diffs.extract 0 15 do
    IO.println s!"{indent}  {fmtMcKenneySym e}: {fmtSignedProfileCost event e.delta} ({fmtProfileCost event e.costA} -> {fmtProfileCost event e.costB})"
  if diffs.size > 15 then
    IO.println s!"{indent}  ... and {diffs.size - 15} more"

public def fmtHotFrameNames (frames : Array String) (anchorSym? : Option String := none) : String :=
  fmtAnchoredFrameNames frames (anchorSym?.bind (lastIdxOf? frames))

public def emergentHotspotToJson (e : EmergentHotspot) (event : ProfileEvent := .cpu) : Json :=
  let base : List (String × Json) := [
    ("symbol", Json.str e.symbol),
    ("kind", Json.str e.kind.asStr),
    (event.costKey "cost_min", toJson e.costMin),
    (event.costKey "cost_max", toJson e.costMax),
    ("share_min_bps", toJson e.shareMinBps),
    ("share_max_bps", toJson e.shareMaxBps),
    ("share_delta_bps", toJson e.shareDeltaBps)
  ]
  let fs :=
    base ++
    optField "file" e.file ++
    optField "line" e.line ++
    optField "hot_path_max" (e.hotPathMax?.map fun hp => Json.arr (hp.map Json.str))
  Json.mkObj fs

public structure CaseProfileSummary where
  caseId       : String
  perIterNs    : Nat
  profilerUsed : String
  steadyScoped : Bool
  note?        : Option String := none
  ir?          : Option ProfileIR := none
  deriving Repr, BEq

public structure ScaleEmergentReport where
  targetId?        : Option String := none
  nMin             : Nat
  nMax             : Nat
  profilerUsed     : String
  event            : ProfileEvent := .cpu
  steadyScoped     : Bool := false
  note?            : Option String := none
  totalMin         : Nat := 0
  totalMax         : Nat := 0
  extMaxBps        : Nat := 0
  hotspots         : Array EmergentHotspot := #[]
  externalHotspots : Array EmergentHotspot := #[]
  topMaxOwned      : Array (String × Option String × Nat × Nat) := #[]
  deriving Repr, BEq

public def profileHeadingForEvent (event : ProfileEvent) : String :=
  match event with
  | .cpu   => "Top Owned Hotspots"
  | .wall  => "Top Owned Wall Hotspots"
  | .lock  => "Top Owned Lock Contention"
  | .alloc => "Top Owned Allocations"

public def fmtProfilerTag (profilerUsed : String) (event : ProfileEvent) : String :=
  match profilerUsed == "file", event == .cpu with
  | true, true   => ""
  | true, false  => s!" [{event.asStr}]"
  | false, true  => s!" [{profilerUsed}]"
  | false, false => s!" [{profilerUsed}, {event.asStr}]"

/-- Compute a sound wall-time Amdahl ceiling for `event`:
    - `cpu`: delegates to `wallTimeAmdahlCeiling` unless steady-scoped (rusage is whole-process).
    - `wall`: only emits a finite ceiling when demonstrably single-threaded (`totalCost <= 1.25 * effWallNs`),
      avoiding invalid single-thread bounds when wall samples sum across multiple threads. -/
public def wallAmdahlForEvent (event : ProfileEvent) (bd : WallTimeBreakdown)
    (profileSteadyScoped : Bool) (steadyWallNs? : Option Nat)
    (totalCost cost : Nat) : AmdahlCeiling :=
  match event with
  | .cpu =>
    if profileSteadyScoped then .unavailable "steady-state profile (whole-process rusage)"
    else wallTimeAmdahlCeiling bd.wallNs (bd.userNs + bd.sysNs) totalCost cost
  | .wall =>
    if totalCost == 0 then .unavailable "no samples"
    else
      let effWallNs := if profileSteadyScoped then steadyWallNs?.getD 0 else bd.wallNs
      if effWallNs == 0 then .unavailable "no wall-time measurement"
      else if totalCost > effWallNs * 5 / 4 then .unavailable "multi-threaded wall profile"
      else amdahlCeiling totalCost cost
  | .lock | .alloc =>
    .unavailable s!"not applicable to {event.asStr} profile"

public def profileTargetsToJson (ir : ProfileIR) (attr : OwnedAttribution)
    (pathsByOwner : Std.HashMap Nat (Array HotCallPath)) (event : ProfileEvent)
    (wallCeilFor : Nat → Nat → AmdahlCeiling) (limit : Nat := 10) : Array Json := Id.run do
  let mut targetsJson : Array Json := #[]
  for (sid, cost) in attr.ownedCosts.extract 0 limit do
    let sym? := ir.symbols[sid]?
    let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
    let shareBps := divRoundBps cost attr.totalCost
    let hps := (pathsByOwner.getD sid #[]).map (hotPathToJson ir attr.totalCost · event)
    let mut tf : List (String × Json) := [
      ("symbol", nm), (event.costKey "attributed", toJson cost), ("share_bps", toJson shareBps)
    ]
    match event with
    | .cpu =>
      let onCpu := amdahlCeiling attr.totalCost cost
      let wallC := wallCeilFor attr.totalCost cost
      tf := tf ++ [("on_cpu_amdahl", ceilToJson onCpu), ("wall_amdahl", ceilToJson wallC)]
    | .wall =>
      let wallC := wallCeilFor attr.totalCost cost
      tf := tf ++ [("wall_amdahl", ceilToJson wallC)]
    | .lock | .alloc => pure ()
    tf := tf ++ [("hot_paths", Json.arr hps)] ++
      optField "file" (sym?.bind Symbol.file) ++
      optField "line" (sym?.bind Symbol.line)
    targetsJson := targetsJson.push (Json.mkObj tf)
  return targetsJson

public def printProfileHotspotsText (indent : String) (ir : ProfileIR)
    (attr : OwnedAttribution) (pathsByOwner : Std.HashMap Nat (Array HotCallPath))
    (extPaths : Array HotCallPath)
    (profilerUsed : String) (event : ProfileEvent) (profileSteadyScoped : Bool)
    (bd : WallTimeBreakdown) (steadyWallNs? : Option Nat := none)
    (limit : Nat := 10) (maxPathsPerOwner : Nat := 2) : IO Unit := do
  let cpuTotal := bd.userNs + bd.sysNs
  let wallCeilFor := wallAmdahlForEvent event bd profileSteadyScoped steadyWallNs?
  let srcTag := fmtProfilerTag profilerUsed event
  let extBps := divRoundBps attr.externalCost attr.totalCost
  let omitWallCeil := event != .cpu || profileSteadyScoped || bd.wallNs == 0 || cpuTotal > bd.wallNs
  let effWallNs := if profileSteadyScoped then steadyWallNs?.getD 0 else bd.wallNs
  let wallMultiThread := event == .wall && effWallNs > 0 && attr.totalCost > effWallNs * 5 / 4
  let wallOmitNote :=
    if event == .cpu && !profileSteadyScoped && bd.wallNs > 0 && cpuTotal > bd.wallNs then
      ", wall ceiling n/a: multi-threaded CPU > wall"
    else if wallMultiThread then
      ", wall ceiling n/a: multi-threaded wall profile"
    else ""
  let totNote :=
    if event == .alloc || event == .lock then s!", total={fmtProfileCost event attr.totalCost}"
    else ""
  IO.println s!"{indent}{profileHeadingForEvent event}{srcTag} (external={fmtFixed2 extBps}%{totNote}{wallOmitNote}):"
  if attr.ownedCosts.isEmpty then
    IO.println s!"{indent}  {if extPaths.isEmpty then "(no samples)" else "(none)"}"
  for (sid, cost) in attr.ownedCosts.extract 0 limit do
    let pct := divRoundBps cost attr.totalCost
    let suffix :=
      match event with
      | .cpu =>
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallCeilFor attr.totalCost cost
        s!" ({fmtAmdahlSummary wallC onCpu omitWallCeil})"
      | .wall =>
        match wallCeilFor attr.totalCost cost with
        | .unavailable _ => s!" ({fmtProfileCost event cost})"
        | wallC          => s!" (max wall speedup {fmtCeil wallC})"
      | .lock | .alloc =>
        s!" ({fmtProfileCost event cost})"
    IO.println s!"{indent}  {fmtSymLoc ir.symbols[sid]? sid}: {fmtFixed2 pct}%{suffix}"
    for hp in (pathsByOwner.getD sid #[]).extract 0 maxPathsPerOwner do
      let pPct := divRoundBps hp.costNs attr.totalCost
      IO.println s!"{indent}    path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames (some sid)}"
  if !extPaths.isEmpty && (attr.ownedCosts.isEmpty || (attr.totalCost > 0 && attr.externalCost * 5 >= attr.totalCost)) then
    let extHeader :=
      if attr.ownedCosts.isEmpty then
        s!"{indent}Top External Call Paths (check owned_prefixes if unexpected):"
      else
        s!"{indent}Top External Call Paths (external={fmtFixed2 extBps}%):"
    IO.println extHeader
    for hp in extPaths.extract 0 3 do
      let pPct := divRoundBps hp.costNs attr.totalCost
      IO.println s!"{indent}  path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames none}"

public def scaleEmergentReportToJson (r : ScaleEmergentReport) : Json :=
  let topMaxJson := r.topMaxOwned.map fun (sym, f?, cost, shareBps) =>
    let base : List (String × Json) := [
      ("symbol", Json.str sym), (r.event.costKey "cost_max", toJson cost), ("share_max_bps", toJson shareBps)
    ]
    Json.mkObj (base ++ optField "file" f?)
  let headF := optField "case_id" r.targetId?
  let baseF : List (String × Json) := [
    ("n_min", toJson r.nMin),
    ("n_max", toJson r.nMax),
    ("profiler", Json.str r.profilerUsed),
    ("steady_scoped", Json.bool r.steadyScoped),
    (r.event.costKey "total_min", toJson r.totalMin),
    (r.event.costKey "total_max", toJson r.totalMax),
    ("emergent_hotspots", Json.arr (r.hotspots.map (emergentHotspotToJson · r.event)))
  ]
  let extEmF : List (String × Json) :=
    if !r.externalHotspots.isEmpty then
      [("external_emergent_hotspots", Json.arr (r.externalHotspots.map (emergentHotspotToJson · r.event)))]
    else []
  let evF := profileEventJsonFields r.event (r.profilerUsed != "none")
  let topF : List (String × Json) :=
    if !topMaxJson.isEmpty then [("top_n_max_owned", Json.arr topMaxJson)] else []
  let noteF := optField "profile_note" r.note?
  Json.mkObj (headF ++ baseF ++ extEmF ++ evF ++ topF ++ noteF)

public def printEmergentHotspotItems (items : Array EmergentHotspot) (nMax : Nat)
    (indent : String) (limit : Nat := 8) (anchorOwned : Bool := true) : IO Unit := do
  for e in items.extract 0 limit do
    let loc := fmtNameLoc e.symbol e.file e.line
    IO.println s!"{indent}[{e.kind.asStr}] {loc}: {fmtFixed2 e.shareMinBps}% -> {fmtFixed2 e.shareMaxBps}% ({fmtDeltaBps e.shareDeltaBps}pt)"
    if let some hp := e.hotPathMax? then
      let anchor? := if anchorOwned then some e.symbol else none
      IO.println s!"{indent}  path at N={nMax}: {fmtHotFrameNames hp anchor?}"

public def printScaleEmergentReportText (r : ScaleEmergentReport) (indent : String := "  ") : IO Unit := do
  let tgt := match r.targetId? with | some cid => s!" [{cid}]" | none => ""
  let srcTag := fmtProfilerTag r.profilerUsed r.event
  IO.println s!"{indent}Emergent Hotspots{tgt}{srcTag} (N={r.nMin} -> N={r.nMax}):"
  if let some n := r.note? then
    IO.println s!"{indent}  Note: {n}"
  if r.profilerUsed == "none" then
    return
  if r.hotspots.isEmpty then
    if r.totalMin == 0 && r.totalMax > 0 then
      IO.println s!"{indent}  (N={r.nMin} had 0 samples; top owned hotspots at N={r.nMax}:)"
      if r.topMaxOwned.isEmpty then
        IO.println s!"{indent}    (none; external={fmtFixed2 r.extMaxBps}%)"
      else
        for (sym, f?, _, shareBps) in r.topMaxOwned.extract 0 5 do
          IO.println s!"{indent}    {fmtNameLoc sym f?}: {fmtFixed2 shareBps}%"
    else if r.totalMax == 0 then
      IO.println s!"{indent}  (no samples captured at N={r.nMax})"
    else if r.note?.any (·.contains "emergent hotspot diff skipped") then
      if !r.topMaxOwned.isEmpty then
        IO.println s!"{indent}  (top owned hotspots at N={r.nMax}:)"
        for (sym, f?, _, shareBps) in r.topMaxOwned.extract 0 5 do
          IO.println s!"{indent}    {fmtNameLoc sym f?}: {fmtFixed2 shareBps}%"
    else if r.externalHotspots.isEmpty then
      IO.println s!"{indent}  (no emergent or >=+5%pt growing owned hotspots detected)"
  else
    printEmergentHotspotItems r.hotspots r.nMax (indent ++ "  ") 8 true
  if !r.externalHotspots.isEmpty && (r.hotspots.isEmpty || r.extMaxBps >= 2000) then
    IO.println s!"{indent}  Emergent External Hotspots (external={fmtFixed2 r.extMaxBps}% at N={r.nMax}):"
    printEmergentHotspotItems r.externalHotspots r.nMax (indent ++ "    ") 5 false

/-- Asymmetric side-specific CLI overrides (`--base-args`/`--cand-args`, `--base-env`/`--cand-env`)
    applicable in both local non-git A/B mode and explicit git-ref mode. -/
public structure SideOverrides where
  baseArgs? : Option String := none
  candArgs? : Option String := none
  baseEnv   : Array (String × String) := #[]
  candEnv   : Array (String × String) := #[]
  deriving Repr, BEq, Inhabited

public def SideOverrides.isEmpty (s : SideOverrides) : Bool :=
  s.baseArgs?.isNone && s.candArgs?.isNone && s.baseEnv.isEmpty && s.candEnv.isEmpty

/-- Metadata for a local non-git runtime/extras/args/env A/B comparison (`--base-runtime`/
    `--cand-runtime`, `--base-extra`/`--cand-extra`, `--base-args`/`--cand-args`,
    and/or `--base-env`/`--cand-env`). -/
public structure RuntimePairMeta where
  baseRt      : String := ""
  candRt      : String := ""
  benchId?    : Option String := none
  baseExtras? : Option MatrixExtrasOpt := none
  candExtras? : Option MatrixExtrasOpt := none
  baseArgs?   : Option String := none
  candArgs?   : Option String := none
  baseEnv     : Array (String × String) := #[]
  candEnv     : Array (String × String) := #[]
  deriving Repr, BEq

public def extrasJsonFields (pfx : String) (ex? : Option MatrixExtrasOpt) : List (String × Json) :=
  match ex? with
  | none => []
  | some ex =>
    let c := ex.canonical
    if c.allExtras then [(s!"{pfx}all_extras", Json.bool true)]
    else [(s!"{pfx}extras", Json.arr (c.extras.toArray.map Json.str))]

private def sideOverrideBracketParts (ex? : Option MatrixExtrasOpt)
    (args? : Option String) (env : Array (String × String)) : List String := Id.run do
  let mut parts : Array String := #[]
  if let some ex := ex? then
    parts := parts.push ex.display
  if let some a := args? then
    let t := a.trimAscii.copy
    if !t.isEmpty then parts := parts.push s!"args={t}"
  for (k, v) in env do
    parts := parts.push s!"{k}={v}"
  return parts.toList

public def formatRuntimeLabel (rt : String) (ex? : Option MatrixExtrasOpt)
    (args? : Option String := none) (env : Array (String × String) := #[]) : String :=
  let parts := sideOverrideBracketParts ex? args? env
  if rt.isEmpty then
    if parts.isEmpty then "default"
    else String.intercalate "," parts
  else
    if parts.isEmpty then rt
    else s!"{rt}[{String.intercalate "," parts}]"

private def sideOverridesJsonFields (baseArgs? candArgs? : Option String)
    (baseEnv candEnv : Array (String × String)) : List (String × Json) :=
  let envObj (kvs : Array (String × String)) : Json :=
    Json.mkObj (kvs.toList.map fun (k, v) => (k, Json.str v))
  (match baseArgs? with
   | some a => if a.trimAscii.isEmpty then [] else [("base_args", Json.str a)]
   | none   => []) ++
  (match candArgs? with
   | some a => if a.trimAscii.isEmpty then [] else [("cand_args", Json.str a)]
   | none   => []) ++
  (if baseEnv.isEmpty then [] else [("base_env", envObj baseEnv)]) ++
  (if candEnv.isEmpty then [] else [("cand_env", envObj candEnv)])

/-- Canonical benchmark × runtime × extras cell label used uniformly across all commands:
    `bench[extras=tag]@rt` (or `bench[k=v,extras=tag]@rt` when `bench` already has bracketed axes,
    or `rt[extras=tag]` when no benchmark id is present), omitting `extras=` when already present. -/
public def formatCellLabel (benchId? runtime? : Option String)
    (extras? : Option MatrixExtrasOpt := none) : Option String :=
  let attachExtras (s : String) : String :=
    match extras? with
    | none => s
    | some ex =>
      if s.contains "extras=" then s
      else if s.endsWith "]" then s!"{(s.dropEnd 1).copy},{ex.display}]"
      else s!"{s}[{ex.display}]"
  match benchId?, runtime? with
  | some b, some rt => some s!"{attachExtras b}@{rt}"
  | some b, none    => some (attachExtras b)
  | none, some rt   => some (attachExtras rt)
  | none, none      => none

/-- Derive the benchmark group name from a cell label by stripping trailing `@runtime` and
    trailing `[axis=...]` suffixes (e.g. `check_st[input=cslib]@rpylean` -> `check_st`,
    `validate[extras=format]@cpython` -> `validate`, `pkg@v2@rpylean` -> `pkg@v2`,
    `import@pypy` -> `import`). -/
public def deriveBenchGroup (cellLabel : String) : String := Id.run do
  let chars := cellLabel.toList.toArray
  let n := chars.size
  let mut depth : Nat := 0
  let mut atIdx? : Option Nat := none
  for i in 0...<n do
    let c := chars[i]!
    if c == '[' then depth := depth + 1
    else if c == ']' && depth > 0 then depth := depth - 1
    else if c == '@' && depth == 0 && i > 0 then
      atIdx? := some i
  let end1 := match atIdx? with
    | some ai =>
      if (chars.extract (ai + 1) n).any (fun c => c == '[' || c == ']') then n else ai
    | none => n
  let mut end2 := end1
  if end1 > 0 && chars[end1 - 1]! == ']' then
    let mut bDepth : Nat := 0
    let mut openIdx? : Option Nat := none
    let mut i := end1
    while i > 0 do
      i := i - 1
      let c := chars[i]!
      if c == ']' then bDepth := bDepth + 1
      else if c == '[' then
        if bDepth > 0 then bDepth := bDepth - 1
        if bDepth == 0 then
          openIdx? := some i
          break
    if let some oi := openIdx? then
      if oi > 0 then end2 := oi
  return String.ofList (chars.extract 0 end2).toList

public def formatTargetTag (benchId? runtime? : Option String) (isJit : Bool := false)
    (extras? : Option MatrixExtrasOpt := none) : String :=
  let cell? := formatCellLabel benchId? runtime? extras?
  let parts : List String := cell?.toList ++ (if isJit then ["jit"] else [])
  if parts.isEmpty then "" else s!" [{String.intercalate ", " parts}]"

public def makePairTags (verb : String) (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) (isJit : Bool := false)
    (runtimePair? : Option RuntimePairMeta := none)
    (extras? : Option MatrixExtrasOpt := none)
    (sideOv : SideOverrides := {}) :
    String × String × String :=
  match runtimePair? with
  | some rp =>
    let bLbl := formatRuntimeLabel rp.baseRt rp.baseExtras? rp.baseArgs? rp.baseEnv
    let cLbl := formatRuntimeLabel rp.candRt rp.candExtras? rp.candArgs? rp.candEnv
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
      let bParts := sideOverrideBracketParts none sideOv.baseArgs? sideOv.baseEnv
      let cParts := sideOverrideBracketParts none sideOv.candArgs? sideOv.candEnv
      let bLbl := if bParts.isEmpty then pair.baseLabel else s!"{pair.baseLabel}[{String.intercalate "," bParts}]"
      let cLbl := if cParts.isEmpty then pair.candLabel else s!"{pair.candLabel}[{String.intercalate "," cParts}]"
      let bTag := formatTargetTag benchId? runtime? isJit extras?
      (s!"{verb} {bLbl} vs {cLbl}{bTag}",
       s!"baseline ({bLbl})",
       s!"candidate ({cLbl})")

public def makeGitJsonFields (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none)
    (runtimePair? : Option RuntimePairMeta := none)
    (extras? : Option MatrixExtrasOpt := none)
    (sideOv : SideOverrides := {}) :
    List (String × Json) :=
  match runtimePair? with
  | some rp =>
    (if rp.baseRt.isEmpty then [] else [("base_runtime", Json.str rp.baseRt)]) ++
    (if rp.candRt.isEmpty then [] else [("cand_runtime", Json.str rp.candRt)]) ++
    extrasJsonFields "base_" rp.baseExtras? ++
    extrasJsonFields "cand_" rp.candExtras? ++
    sideOverridesJsonFields rp.baseArgs? rp.candArgs? rp.baseEnv rp.candEnv ++
    optField "benchmark_id" rp.benchId?
  | none =>
    let base := match gitMeta? with
      | none => []
      | some (pair, benchId?) =>
        [("base_ref", Json.str pair.baseRef), ("cand_ref", Json.str pair.candRef)] ++
        optField "base_sha" pair.baseSha? ++
        optField "cand_sha" pair.candSha? ++
        optField "benchmark_id" benchId?
    base ++
    optField "runtime" runtime? ++
    extrasJsonFields "" extras? ++
    sideOverridesJsonFields sideOv.baseArgs? sideOv.candArgs? sideOv.baseEnv sideOv.candEnv

public def pCoreSkewWarning? (basePCore? candPCore? : Option Nat) : Option String :=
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

public def pCoreJsonFields (basePCore? candPCore? : Option Nat) (pCoreWarn? : Option String) :
    List (String × Json) :=
  optField "base_p_core_share_bps" basePCore? ++
  optField "cand_p_core_share_bps" candPCore? ++
  optField "p_core_warning" pCoreWarn?

public def involCtxSkewWarning? (baseInvol? candInvol? : Option Nat) : Option String :=
  if hasAsymmetricInvolCtxSwitches baseInvol? candInvol? then
    match baseInvol?, candInvol? with
    | some b, some c =>
      some s!"asymmetric involuntary context switches ({fmtCountShort b} -> {fmtCountShort c}; OS preemption may have affected wall time)"
    | _, _ => none
  else none

/-- Warn when hardware instruction/cycle counts appear far below total user CPU time, indicating
    forked child processes whose work is omitted from task-scoped PMU counters (such as macOS
    `proc_pid_rusage`). -/
public def taskScopedPmuWarning? (m : CompareMetric)
    (baseUser? candUser? baseCyc? candCyc? : Option Nat) : Option String :=
  if m != .instructions && m != .cycles then none
  else
    let bGap := match baseUser? with | some u => hasMissingChildPmuCounters u baseCyc? | none => false
    let cGap := match candUser? with | some u => hasMissingChildPmuCounters u candCyc? | none => false
    if bGap || cGap then
      some "hardware instructions/cycles appear far below total user CPU time (forked child processes are not included in task-scoped PMU counters (such as macOS proc_pid_rusage); prefer --metric user, wall, or minor-faults for multi-process workloads)"
    else none

/-- Single-run OS `wait4` `rusage` summary line (`minor`/`major` page faults and context switches). -/
public def fmtSingleRusageLine? (minF? majF? vol? invol? : Option Nat) : Option String :=
  match minF?, majF?, vol?, invol? with
  | some mn, some mj, some v, some iv =>
    some s!"{fmtCountShort mn} minor faults, {fmtCountShort mj} major | {fmtCountShort v} vol, {fmtCountShort iv} invol ctx switches"
  | _, _, _, _ => none

/-- Paired hardware counter summary (`inst`, `cyc`, `IPC`) when at least one side-pair is present. -/
public def fmtPairCpuLine? (bInst? cInst? bCyc? cCyc? bIpc? cIpc? : Option Nat) : Option String :=
  let instPart := match bInst?, cInst? with
    | some bi, some ci =>
      let d := if bi > 0 then s!" ({fmtDeltaBps (relDeltaBps bi ci)})" else ""
      s!"{fmtCountShort bi} -> {fmtCountShort ci} inst{d}"
    | _, _ => ""
  let cycPart := match bCyc?, cCyc? with
    | some bc, some cc =>
      let d := if bc > 0 then s!" ({fmtDeltaBps (relDeltaBps bc cc)})" else ""
      s!"{fmtCountShort bc} -> {fmtCountShort cc} cyc{d}"
    | _, _ => ""
  let ipcPart := match bIpc?, cIpc? with
    | some bi, some ci => s!"IPC {fmtFixed2 bi} -> {fmtFixed2 ci}"
    | _, _ => ""
  let parts := [instPart, cycPart, ipcPart].filter (!·.isEmpty)
  if parts.isEmpty then none else some (String.intercalate " | " parts)

/-- Paired CPU user/sys duration summary when non-zero CPU time was recorded. -/
public def fmtPairUserSysLine? (bUser? cUser? bSys? cSys? : Option Nat) : Option String :=
  match bUser?, cUser? with
  | some bu, some cu =>
    let bs := bSys?.getD 0
    let cs := cSys?.getD 0
    if bu == 0 && cu == 0 && bs == 0 && cs == 0 then none
    else
      let d := if bu > 0 then s!" ({fmtDeltaBps (relDeltaBps bu cu)})" else ""
      let userPart := s!"{fmtDurationNs bu} -> {fmtDurationNs cu} user{d}"
      let sysPart := match bSys?, cSys? with
        | some bs', some cs' => s!", {fmtDurationNs bs'} -> {fmtDurationNs cs'} sys"
        | _, _               => ""
      some (userPart ++ sysPart)
  | _, _ => none

/-- Paired OS `wait4` `rusage` summary (`minor`/`major` page faults and context switches). -/
public def fmtPairRusageLine? (bMin? cMin? bMaj? cMaj? bVol? cVol? bInvol? cInvol? : Option Nat) :
    Option String :=
  match bMin?, cMin?, bMaj?, cMaj?, bVol?, cVol?, bInvol?, cInvol? with
  | some bm, some cm, some bmj, some cmj, some bv, some cv, some bi, some ci =>
    let d := if bm > 0 then s!" ({fmtDeltaBps (relDeltaBps bm cm)})" else ""
    some s!"{fmtCountShort bm} -> {fmtCountShort cm} minor faults{d}, {fmtCountShort bmj} -> {fmtCountShort cmj} major | ctx sw: {fmtCountShort bv} -> {fmtCountShort cv} vol, {fmtCountShort bi} -> {fmtCountShort ci} invol"
  | _, _, _, _, _, _, _, _ => none

/-- Shared optional JSON fields for paired CPU, hardware counter, and `wait4` OS telemetry. -/
public def pairTelemetryJsonFields
    (bUser? cUser? bSys? cSys? : Option Nat)
    (bInst? cInst? bCyc? cCyc? bIpc? cIpc? : Option Nat)
    (bMin? cMin? bMaj? cMaj? bVol? cVol? bInvol? cInvol? : Option Nat)
    (involWarn? : Option String := none) : List (String × Json) :=
  (match bUser?, cUser? with
    | some bu, some cu => [("base_user_ns", toJson bu), ("cand_user_ns", toJson cu)]
    | _, _             => []) ++
  (match bSys?, cSys? with
    | some bs, some cs => [("base_sys_ns", toJson bs), ("cand_sys_ns", toJson cs)]
    | _, _             => []) ++
  (match bInst?, cInst? with
    | some bi, some ci =>
      [("base_instructions", toJson bi), ("cand_instructions", toJson ci),
       ("instructions_delta_bps", toJson (relDeltaBps bi ci))]
    | _, _ => []) ++
  (match bCyc?, cCyc? with
    | some bc, some cc =>
      [("base_cycles", toJson bc), ("cand_cycles", toJson cc),
       ("cycles_delta_bps", toJson (relDeltaBps bc cc))]
    | _, _ => []) ++
  (match bIpc?, cIpc? with
    | some bi, some ci => [("base_ipc_x100", toJson bi), ("cand_ipc_x100", toJson ci)]
    | _, _             => []) ++
  (match bMin?, cMin? with
    | some bm, some cm =>
      [("base_minor_faults", toJson bm), ("cand_minor_faults", toJson cm),
       ("minor_faults_delta_bps", toJson (relDeltaBps bm cm))]
    | _, _ => []) ++
  (match bMaj?, cMaj? with
    | some bm, some cm => [("base_major_faults", toJson bm), ("cand_major_faults", toJson cm)]
    | _, _             => []) ++
  (match bVol?, cVol? with
    | some bv, some cv => [("base_vol_ctx_switches", toJson bv), ("cand_vol_ctx_switches", toJson cv)]
    | _, _             => []) ++
  (match bInvol?, cInvol? with
    | some bi, some ci => [("base_invol_ctx_switches", toJson bi), ("cand_invol_ctx_switches", toJson ci)]
    | _, _             => []) ++
  optField "invol_ctx_warning" involWarn?

/-- Wrapper around `Lean.Json` providing a clean `Repr` instance without orphan instances. -/
public structure DiagJson where
  val : Json
  deriving BEq, Inhabited

public instance : Repr DiagJson where
  reprPrec d _ := d.val.compress

/-- Canonical key-sorted non-gating diagnostic key-value entries for a suite case. -/
public abbrev DiagnosticsEntries := Array (String × DiagJson)

/-- Maximum compressed UTF-8 byte size for a single case's `diagnostics` JSON object. -/
public def maxDiagnosticsBytes : Nat := 16384

public def diagnosticsToJson (entries : DiagnosticsEntries) : Json :=
  Json.mkObj (entries.toList.map fun (k, v) => (k, v.val))

def canonicalizeDiagnosticsEntries (raw : Array (String × DiagJson)) : DiagnosticsEntries := Id.run do
  let mut byKey : Std.HashMap String DiagJson := {}
  for (k, v) in raw do
    byKey := byKey.insert k v
  let mut out : Array (String × DiagJson) := Array.emptyWithCapacity byKey.size
  for (k, v) in byKey do
    out := out.push (k, v)
  return out.qsort (fun a b => a.1 < b.1)

/-- Validate and canonicalize an optional `diagnostics` JSON value (must be an object or `null`,
    with compressed UTF-8 size `<= 16 KiB`). Empty objects normalize to `none`. -/
public def parseDiagnosticsJson (ctx : String) (v : Json) : Except String (Option DiagnosticsEntries) := do
  match v with
  | Json.null => return none
  | Json.obj m =>
    let mut raw : Array (String × DiagJson) := #[]
    for (k, val) in m.toArray do
      raw := raw.push (k, ⟨val⟩)
    let sorted := canonicalizeDiagnosticsEntries raw
    if sorted.isEmpty then return none
    let bytes := (diagnosticsToJson sorted).compress.utf8ByteSize
    if bytes > maxDiagnosticsBytes then
      throw s!"{ctx}: 'diagnostics' exceeds {maxDiagnosticsBytes} bytes ({bytes} bytes)"
    return some sorted
  | _ => throw s!"{ctx}: 'diagnostics' must be a JSON object or null"

/-- Shallow-merge `base?` and `over?` diagnostics objects (`over?` keys win on conflict) and
    enforce the `16 KiB` UTF-8 size cap on the merged result. -/
public def mergeDiagnostics (base? over? : Option DiagnosticsEntries) (ctx : String := "diagnostics") :
    Except String (Option DiagnosticsEntries) := do
  match base?, over? with
  | none, none     => return none
  | some b, none   => return some b
  | none, some o   => return some o
  | some b, some o =>
    let merged := canonicalizeDiagnosticsEntries (b ++ o)
    if merged.isEmpty then return none
    let bytes := (diagnosticsToJson merged).compress.utf8ByteSize
    if bytes > maxDiagnosticsBytes then
      throw s!"{ctx}: merged 'diagnostics' exceeds {maxDiagnosticsBytes} bytes ({bytes} bytes)"
    return some merged

public structure DiagnosticsDiffEntry where
  key   : String
  base? : Option DiagJson := none
  cand? : Option DiagJson := none
  deriving Repr, BEq, Inhabited

/-- Compute sorted per-key differences between baseline and candidate diagnostics objects. -/
public def diffDiagnostics (base? cand? : Option DiagnosticsEntries) : Array DiagnosticsDiffEntry := Id.run do
  let mut bMap : Std.HashMap String DiagJson := {}
  if let some bs := base? then
    for (k, v) in bs do bMap := bMap.insert k v
  let mut cMap : Std.HashMap String DiagJson := {}
  if let some cs := cand? then
    for (k, v) in cs do cMap := cMap.insert k v
  let mut keys : Array String := #[]
  if let some bs := base? then
    for (k, _) in bs do keys := keys.push k
  if let some cs := cand? then
    for (k, _) in cs do
      if !bMap.contains k then keys := keys.push k
  let sortedKeys := keys.qsort (· < ·)
  let mut out : Array DiagnosticsDiffEntry := #[]
  for k in sortedKeys do
    let bv := bMap.get? k
    let cv := cMap.get? k
    let same := match bv, cv with
      | some a, some b => a.val.compress == b.val.compress
      | none, none     => true
      | _, _           => false
    if !same then
      out := out.push { key := k, base? := bv, cand? := cv }
  return out

public def diagnosticsDiffToJson (diffs : Array DiagnosticsDiffEntry) : Json :=
  Json.mkObj <| diffs.toList.map fun d =>
    (d.key, Json.mkObj [("base", (d.base?.map DiagJson.val).getD Json.null),
                        ("cand", (d.cand?.map DiagJson.val).getD Json.null)])

public def fmtDiagValue (v : DiagJson) (verbose : Bool := false) : String :=
  let raw := match v.val with
    | Json.str s => s
    | other      => other.compress
  let clean := (raw.replace "\n" " ").replace "\r" ""
  if verbose || clean.length <= 80 then clean
  else (clean.take 77).copy ++ "..."

public def fmtDiagnosticsInline (entries : DiagnosticsEntries) (verbose : Bool := false) : String :=
  String.intercalate ", " <| entries.toList.map fun (k, v) => s!"{k}={fmtDiagValue v verbose}"

public def printDiagnosticsChanges (items : Array (String × Array DiagnosticsDiffEntry))
    (verbose : Bool := false) : IO Unit := do
  let changed := items.filter fun (_, ds) => !ds.isEmpty
  if changed.isEmpty then return
  let cap := if verbose then changed.size else 10
  IO.println s!"  Diagnostics changes ({changed.size} {plural changed.size "case" "cases"}):"
  for (cid, ds) in changed.extract 0 cap do
    let parts := ds.toList.map fun d =>
      match d.base?, d.cand? with
      | some bv, some cv => s!"{d.key}: {fmtDiagValue bv verbose} -> {fmtDiagValue cv verbose}"
      | none, some cv    => s!"+{d.key}={fmtDiagValue cv verbose}"
      | some bv, none    => s!"-{d.key}={fmtDiagValue bv verbose}"
      | none, none       => ""
    IO.println s!"    {cid}: {String.intercalate "; " (parts.filter (!·.isEmpty))}"
  if changed.size > cap then
    IO.println s!"    ... and {changed.size - cap} more"

public structure SuiteCaseReport where
  id                   : String
  group                : String
  iters                : Nat
  singleRoundIters?    : Option Nat := none
  parity?              : Option String := none
  extraInfo?           : Option String := none
  baseDiagnostics?     : Option DiagnosticsEntries := none
  candDiagnostics?     : Option DiagnosticsEntries := none
  basePerIterNs        : Nat
  candPerIterNs        : Nat
  baseMedianPerIterNs? : Option Nat := none
  candMedianPerIterNs? : Option Nat := none
  baseIqrPerIterNs?    : Option Nat := none
  candIqrPerIterNs?    : Option Nat := none
  baseMinPerIterNs?    : Option Nat := none
  candMinPerIterNs?    : Option Nat := none
  deltaBps             : Int
  factor               : Float
  ci95?                : Option (Int × Int) := none
  rhoCorr?             : Option Float := none
  dfEff?               : Option Nat := none
  winCert              : Bool := false
  regCert              : Bool := false
  regWarn              : Bool := false
  driftBlocked         : Bool := false
  deriving Repr, Inhabited

public structure SuiteSummaryDisplay where
  activeCount      : Nat
  geoCount         : Nat := 0
  skippedCases     : Array (String × String × String)
  overallGeoFactor : Option Float
  minFactor        : Option Float
  maxFactor        : Option Float
  groups           : Array SuiteGroupSummary
  cases            : Array SuiteCaseReport
  aggBaseNs        : Nat := 0
  aggDeltaBps?     : Option Int := none
  aggFactor?       : Option Float := none
  earlyWinStop     : Bool := false
  deriving Repr

public def suiteGroupToJson (g : SuiteGroupSummary) : Json :=
  Json.mkObj [
    ("group", Json.str g.group),
    ("count", toJson g.count),
    ("geo_mean_factor", jsonFloat g.geoMeanFactor),
    ("delta_bps", toJson (factorToDeltaBps g.geoMeanFactor)),
    ("min_factor", jsonFloat g.minFactor),
    ("max_factor", jsonFloat g.maxFactor)
  ]

/-- Emit optional `base_diagnostics`, `cand_diagnostics`, and `diagnostics_diff` JSON fields
    (shared by live `compare`/`probe` case reports and offline `store diff`). -/
public def diagnosticsPairJsonFields (baseD? candD? : Option DiagnosticsEntries) : List (String × Json) :=
  let dd := diffDiagnostics baseD? candD?
  optField "base_diagnostics" (baseD?.map diagnosticsToJson) ++
  optField "cand_diagnostics" (candD?.map diagnosticsToJson) ++
  (if !dd.isEmpty then [("diagnostics_diff", diagnosticsDiffToJson dd)] else [])

public def suiteCaseReportToJson (c : SuiteCaseReport) (includeCerts : Bool := true) : Json :=
  let base : List (String × Json) := [
    ("id", Json.str c.id),
    ("group", Json.str c.group),
    ("iters", toJson c.iters),
    ("base_ns_per_iter", toJson c.basePerIterNs),
    ("cand_ns_per_iter", toJson c.candPerIterNs),
    ("delta_bps", toJson c.deltaBps),
    ("factor", jsonFloat c.factor)
  ]
  let dist : List (String × Json) :=
    optField "base_median_ns_per_iter" c.baseMedianPerIterNs? ++
    optField "cand_median_ns_per_iter" c.candMedianPerIterNs? ++
    optField "base_iqr_ns_per_iter" c.baseIqrPerIterNs? ++
    optField "cand_iqr_ns_per_iter" c.candIqrPerIterNs? ++
    optField "base_min_ns_per_iter" c.baseMinPerIterNs? ++
    optField "cand_min_ns_per_iter" c.candMinPerIterNs?
  let certs : List (String × Json) :=
    if includeCerts then
      [("win_cert", Json.bool c.winCert), ("reg_cert", Json.bool c.regCert),
       ("reg_warn", Json.bool c.regWarn), ("drift_blocked", Json.bool c.driftBlocked)] ++
      optField "rho_corr" (c.rhoCorr?.map jsonFloat) ++
      [("df_eff", match c.dfEff? with | some d => toJson d | none => Json.null)]
    else []
  let ci := match c.ci95? with
    | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
    | none          => []
  Json.mkObj (base ++ dist ++ certs ++ ci ++ diagnosticsPairJsonFields c.baseDiagnostics? c.candDiagnostics?)

public def suiteSkippedToJson (id group reason : String) : Json :=
  Json.mkObj [("id", Json.str id), ("group", Json.str group), ("reason", Json.str reason)]

public def fmtRho (r : Float) : String :=
  if r.isNaN || r.isInf then "n/a"
  else
    let clamped := max 0.0 (min 1.0 r)
    let h := (Float.floor (clamped * 100.0 + 0.5)).toUInt64.toNat
    fmtFixed2 h

public def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

public def padLeft (s : String) (w : Nat) : String :=
  if s.length >= w then s else String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- Left-align `s` in width `w`, truncating with `"..."` when longer than `w` so table columns
    never shift out of alignment. -/
public def truncRight (s : String) (w : Nat) : String :=
  if s.length <= w then padRight s w
  else if w <= 3 then (s.take w).copy
  else (s.take (w - 3)).copy ++ "..."

public def colWidth (minW : Nat) (vals : Array String) : Nat :=
  vals.foldl (fun m s => max m s.length) minW

public def fmtTruncatedList (items : Array String) (cap : Nat := 5) : String :=
  let shown := String.intercalate ", " (items.extract 0 cap).toList
  if items.size > cap then s!"{shown}, ... (+{items.size - cap})" else shown

public def printSkippedCases (skipped : Array (String × String × String)) (verbose : Bool) : IO Unit := do
  if skipped.isEmpty then return
  if verbose then
    IO.println s!"  Skipped ({skipped.size}):"
    for (sid, _, rsn) in skipped do
      IO.println s!"    {sid}: {rsn}"
  else
    IO.println s!"  Skipped ({skipped.size}): {fmtTruncatedList (skipped.map Prod.fst) 5}"

public def printHighlightBucket (title : String) (items : Array α) (render : α → String)
    (cap : Nat := 10) : IO Unit := do
  if items.isEmpty then return
  IO.println s!"  {title}"
  for x in items.extract 0 cap do
    IO.println (render x)
  if items.size > cap then
    IO.println s!"    ... and {items.size - cap} more"

def printMetricGroupRollups (entries : Array (SuiteGroupSummary × CompareMetric))
    (showMetric : Bool := false) : IO Unit := do
  if entries.isEmpty then return
  IO.println "  By group:"
  let lbls := entries.map fun (g, met) =>
    let gName := if g.group.length <= 28 then g.group else (g.group.take 25).copy ++ "..."
    let metPart := if showMetric then s!", {met.asStr}" else ""
    s!"{gName} (n={g.count}{metPart}):"
  let vals := entries.map fun (g, met) =>
    fmtMetricDeltaParenFactor met (factorToDeltaBps g.geoMeanFactor) g.geoMeanFactor
  let lblW := colWidth 0 lbls
  let valW := colWidth 0 vals
  for i in 0...<entries.size do
    let g := entries[i]!.1
    let bounds := if g.count <= 1 then "" else s!"  {fmtDeltaRange g.minFactor g.maxFactor}"
    let valStr := if bounds.isEmpty then vals[i]! else padRight vals[i]! valW
    IO.println s!"    {padRight lbls[i]! lblW} {valStr}{bounds}"

/-- Aligned per-group geometric-mean rollups (printed when a suite has > 1 group). Truncates only
    the group name so `(n=...)` and `:` are always preserved. -/
public def printGroupRollups (groups : Array SuiteGroupSummary) : IO Unit := do
  if groups.size <= 1 then return
  printMetricGroupRollups (groups.map (·, .wall)) false

public structure CaseTableRow where
  id       : String
  baseStr  : String
  candStr  : String
  deltaStr : String
  facStr   : String
  medStr   : String := "-"
  rhoStr   : String := "-"
  dfStr    : String := "-"
  status   : String := ""

/-- Shared dynamically aligned per-case table renderer used by `compare -v`, `probe -v`,
    and `store diff -v`. Truncates overly long IDs cleanly and auto-sizes every numeric
    column so rows never overflow out of alignment. -/
public def printCaseTable (title : String) (rows : Array CaseTableRow)
    (showMedians showCerts : Bool) : IO Unit := do
  if rows.isEmpty then return
  let idW := min 40 (colWidth 12 (rows.map (·.id)))
  let baseW := colWidth 4 (rows.map (·.baseStr))
  let candW := colWidth 4 (rows.map (·.candStr))
  let deltaW := colWidth 5 (rows.map (·.deltaStr))
  let facW := colWidth 6 (rows.map (·.facStr))
  let medW := if showMedians then colWidth 8 (rows.map (·.medStr)) else 0
  let rhoW := if showCerts then colWidth 3 (rows.map (·.rhoStr)) else 0
  let dfW := if showCerts then colWidth 2 (rows.map (·.dfStr)) else 0
  IO.println s!"  {title}"
  let hdr :=
    s!"    {padRight "Case" idW}  {padLeft "Base" baseW}  {padLeft "Cand" candW}  {padLeft "Delta" deltaW}  {padLeft "Factor" facW}" ++
    (if showMedians then s!"  {padLeft "Med(B/C)" medW}" else "") ++
    (if showCerts then s!"  {padLeft "Rho" rhoW}  {padLeft "Df" dfW}  Status" else "")
  IO.println hdr
  for r in rows do
    let line :=
      s!"    {truncRight r.id idW}  {padLeft r.baseStr baseW}  {padLeft r.candStr candW}  {padLeft r.deltaStr deltaW}  {padLeft r.facStr facW}" ++
      (if showMedians then s!"  {padLeft r.medStr medW}" else "") ++
      (if showCerts then
        let stPart := if r.status.isEmpty then "" else s!"  {r.status}"
        s!"  {padLeft r.rhoStr rhoW}  {padLeft r.dfStr dfW}{stPart}"
      else "")
    IO.println line
  if showCerts then
    IO.println "    (Rho: lag-1 autocorr, >0.45 = drift; Df: effective df, <3 = low-df)"

def fmtCaseHighlightLine (c : SuiteCaseReport) : String :=
  s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs}/iter ({fmtTimeDeltaWithFactor c.basePerIterNs c.deltaBps c.factor})"

public def printSuiteSummary (s : SuiteSummaryDisplay) (aggCi? : Option (Int × Int) := none)
    (showCerts : Bool := true) (verbose : Bool := false) : IO Unit := do
  if s.activeCount == 1 && s.cases.size == 1 then
    let c := s.cases[0]!
    let statLbl := if showCerts then "mean" else "median"
    let ciPart := match aggCi? with
      | some (lo, hi) => s!"; 95% CI [{fmtDeltaBps lo}, {fmtDeltaBps hi}]"
      | none          => ""
    IO.println s!"  Case ({statLbl}): {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs}/iter ({fmtTimeDeltaWithFactor c.basePerIterNs c.deltaBps c.factor}{ciPart})"
    if showCerts && (c.driftBlocked || c.dfEff?.isNone) then
      let rhoStr := match c.rhoCorr? with | some r => fmtRho r | none => "n/a"
      let dfStr := match c.dfEff? with | some d => toString d | none => "none"
      IO.println s!"  Diagnostics: rho={rhoStr}, df={dfStr}"
  else
    if let some aggDelta := s.aggDeltaBps? then
      let aggFac := s.aggFactor?.getD 0.0
      let facPart := (s.aggFactor?.bind (meaningfulFactorForMetric? .wall)).getD ""
      let ciPart := match aggCi? with
        | some (lo, hi) => s!"95% CI [{fmtDeltaBps lo}, {fmtDeltaBps hi}]"
        | none          => ""
      let parenParts := [facPart, ciPart].filter (!·.isEmpty)
      let paren := if parenParts.isEmpty then "" else s!" ({String.intercalate "; " parenParts})"
      IO.println s!"  Suite aggregate (n={s.activeCount}, tested): {fmtTimeDeltaBps s.aggBaseNs aggDelta aggFac}{paren}"
    if let some gm := s.overallGeoFactor then
      let gCount := if s.geoCount > 0 then s.geoCount else s.activeCount
      let bounds := match s.minFactor, s.maxFactor with
        | some lo, some hi => if gCount > 1 then s!" {fmtDeltaRange lo hi}" else ""
        | _, _             => ""
      IO.println s!"  Suite geomean (n={gCount}): {fmtDeltaParenFactor (factorToDeltaBps gm) gm}{bounds}"
    printGroupRollups s.groups
    if showCerts then
      if s.earlyWinStop then
        IO.println "  Note: stopped early on aggregate win (per-case win tests skipped)"
      let regs := (s.cases.filter (·.regCert)).qsort (fun a b => a.deltaBps > b.deltaBps)
      printHighlightBucket s!"Certified regressions ({regs.size}):" regs fmtCaseHighlightLine regs.size
      let warns := (s.cases.filter (·.regWarn)).qsort (fun a b => a.deltaBps > b.deltaBps)
      printHighlightBucket s!"Suspected regressions ({warns.size}):" warns fmtCaseHighlightLine
      let drifted := (s.cases.filter fun c => c.driftBlocked || c.dfEff?.isNone).qsort
        (fun a b => a.rhoCorr?.getD 0.0 > b.rhoCorr?.getD 0.0)
      printHighlightBucket s!"Drifted / low-df cases ({drifted.size}):" drifted fun c =>
        let rhoStr := match c.rhoCorr? with | some r => s!"rho={fmtRho r}" | none => "rho=n/a"
        let dfStr := if c.dfEff?.isNone then ", df=none" else ""
        s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs}/iter ({fmtTimeDeltaBps c.basePerIterNs c.deltaBps c.factor}; {rhoStr}{dfStr})"
      let wins := (s.cases.filter (·.winCert)).qsort (fun a b => a.deltaBps < b.deltaBps)
      printHighlightBucket s!"Certified speedups ({wins.size}):" wins fmtCaseHighlightLine
      let noisy := (s.cases.filter fun c =>
        !c.regCert && !c.regWarn && !c.winCert && !c.driftBlocked && c.dfEff?.isSome && c.deltaBps.natAbs >= 500).qsort
        (fun a b => a.deltaBps.natAbs > b.deltaBps.natAbs)
      let shiftHdr :=
        if s.earlyWinStop then s!"Top >=5% shifts ({noisy.size}):"
        else s!"Uncertified >=5% shifts ({noisy.size}):"
      printHighlightBucket shiftHdr noisy fmtCaseHighlightLine
    else
      let shifts := (s.cases.filter fun c =>
        (c.basePerIterNs > 0 || c.factor > 0.0) && c.deltaBps.natAbs >= 300).qsort
        (fun a b => a.deltaBps.natAbs > b.deltaBps.natAbs)
      printHighlightBucket s!"Largest shifts (top {min 10 shifts.size} of {shifts.size} >=3%):" shifts fmtCaseHighlightLine
  if verbose && !s.cases.isEmpty && (showCerts || s.cases.size > 1) then
    let rows : Array CaseTableRow := s.cases.map fun c =>
      let medS := match c.baseMedianPerIterNs?, c.candMedianPerIterNs? with
        | some bm, some cm => s!"{fmtDurationNs bm}/{fmtDurationNs cm}"
        | _, _             => "-"
      let rhoS := match c.rhoCorr? with | some r => fmtRho r | none => "-"
      let dfS := match c.dfEff? with | some d => toString d | none => "-"
      let tag :=
        if c.regCert then "[REG]"
        else if c.regWarn then "[WARN]"
        else if c.driftBlocked then "[DRIFT]"
        else if c.dfEff?.isNone then "[LOW-DF]"
        else if c.winCert then "[WIN]"
        else ""
      { id := c.id
        baseStr := fmtDurationNs c.basePerIterNs
        candStr := fmtDurationNs c.candPerIterNs
        deltaStr := fmtTimeDeltaBps c.basePerIterNs c.deltaBps c.factor
        facStr := fmtFactor c.factor
        medStr := medS, rhoStr := rhoS, dfStr := dfS, status := tag }
    let statKind := if showCerts then "per-iter means" else "per-iter medians"
    printCaseTable s!"All active cases ({s.cases.size}, {statKind}):" rows (showMedians := showCerts) (showCerts := showCerts)
  printDiagnosticsChanges (s.cases.map fun c => (c.id, diffDiagnostics c.baseDiagnostics? c.candDiagnostics?)) verbose
  printSkippedCases s.skippedCases verbose

public structure MultiCellSummaryRow where
  label          : String
  group          : String
  metric         : CompareMetric := .wall
  isSuite        : Bool := false
  verdict?       : Option String := none
  parityMismatch : Bool := false
  basePrimary    : Nat := 0
  candPrimary    : Nat := 0
  deltaBps       : Int := 0
  factor         : Float := 0.0
  baseWallNs     : Nat := 0
  candWallNs     : Nat := 0
  baseUserNs?    : Option Nat := none
  candUserNs?    : Option Nat := none
  baseInst?      : Option Nat := none
  candInst?      : Option Nat := none
  baseCyc?       : Option Nat := none
  candCyc?       : Option Nat := none
  baseMinFaults? : Option Nat := none
  candMinFaults? : Option Nat := none
  basePeakMem    : Nat := 0
  candPeakMem    : Nat := 0
  memDeltaBps    : Int := 0
  deriving Repr, Inhabited

public structure MultiCellGroupRollup where
  group   : String
  metric  : CompareMetric
  summary : SuiteGroupSummary
  deriving Repr, Inhabited

public structure MultiCellRollups where
  overall? : Option (CompareMetric × Nat × Float × Float × Float) := none
  groups   : Array MultiCellGroupRollup := #[]
  deriving Repr, Inhabited

def isValidPositiveFactor (f : Float) : Bool :=
  f > 0.0 && !f.isNaN && !f.isInf

def rowEffectiveFactor? (r : MultiCellSummaryRow) : Option Float :=
  if r.parityMismatch then none
  else if isValidPositiveFactor r.factor then some r.factor
  else if r.basePrimary > 0 && r.candPrimary > 0 then
    let f := speedupRatio r.basePrimary r.candPrimary
    if isValidPositiveFactor f then some f else none
  else none

/-- Geometric mean of positive finite speedup/reduction factors (`> 1.0` = faster/fewer,
    `< 1.0` = slower/more), computed in log-space for numerical stability. Returns `none` when
    no positive finite factors exist. -/
public def geoMeanFactors (fs : List Float) : Option Float := Id.run do
  let mut logSum : Float := 0.0
  let mut cnt : Nat := 0
  let mut firstF : Float := 1.0
  for f in fs do
    if isValidPositiveFactor f then
      if cnt == 0 then firstF := f
      logSum := logSum + Float.log f
      cnt := cnt + 1
  if cnt == 0 then return none
  if cnt == 1 then return some firstF
  let gm := Float.exp (logSum / Float.ofNat cnt)
  if isValidPositiveFactor gm then return some gm else return none

def factorMinMax (fs : Array Float) : Float × Float := Id.run do
  if fs.isEmpty then return (0.0, 0.0)
  let mut lo := fs[0]!
  let mut hi := lo
  for f in fs do
    if f < lo then lo := f
    if f > hi then hi := f
  return (lo, hi)

/-- Compute homogeneous-metric per-group and overall geometric-mean rollups across multi-cell
    comparison/probe rows. Excludes `parityMismatch` rows and rows without a positive finite
    factor; never mixes distinct metrics (`wall` vs `instructions`, etc.) into a single geomean. -/
public def computeMultiCellRollups (rows : Array MultiCellSummaryRow) : MultiCellRollups := Id.run do
  let mut valid : Array (String × CompareMetric × Float) := #[]
  for r in rows do
    if let some f := rowEffectiveFactor? r then
      valid := valid.push (r.group, r.metric, f)
  let overall? : Option (CompareMetric × Nat × Float × Float × Float) :=
    if valid.size > 1 then
      let m0 := valid[0]!.2.1
      if valid.all (fun x => x.2.1 == m0) then
        let fs := valid.map (·.2.2)
        match geoMeanFactors fs.toList with
        | some gm =>
          let (lo, hi) := factorMinMax fs
          some (m0, valid.size, gm, lo, hi)
        | none => none
      else none
    else none
  let mut byGroup : Array (String × Array (CompareMetric × Float)) := #[]
  for (grp, met, f) in valid do
    match byGroup.findIdx? (·.1 == grp) with
    | some idx =>
      byGroup := byGroup.modify idx fun (g, xs) => (g, xs.push (met, f))
    | none =>
      byGroup := byGroup.push (grp, #[(met, f)])
  let mut groups : Array MultiCellGroupRollup := #[]
  for (grp, xs) in byGroup do
    if !xs.isEmpty then
      let m0 := xs[0]!.1
      if xs.all (fun x => x.1 == m0) then
        let fs := xs.map Prod.snd
        if let some gm := geoMeanFactors fs.toList then
          let (lo, hi) := factorMinMax fs
          groups := groups.push {
            group := grp
            metric := m0
            summary := { group := grp, count := xs.size, geoMeanFactor := gm, minFactor := lo, maxFactor := hi }
          }
  return { overall?, groups := groups.qsort (·.group < ·.group) }

def shouldShowMultiCellGroups (rollups : MultiCellRollups) : Bool :=
  rollups.groups.size > 1 || (rollups.groups.size == 1 && rollups.overall?.isNone)

/-- Dynamically aligned multi-cell summary table with optional per-group and overall geometric-mean
    rollups, shared by multi-cell `compare` (`isProbe = false`) and `probe` (`isProbe = true`). -/
public def printMultiCellTable (rows : Array MultiCellSummaryRow) (isProbe : Bool := false) : IO Unit := do
  if rows.size <= 1 then return
  let effFactor (r : MultiCellSummaryRow) : Float :=
    if isValidPositiveFactor r.factor then r.factor
    else speedupRatio r.basePrimary r.candPrimary
  let fmtOptDelta (b? c? : Option Nat) (pm : Bool) : String :=
    if pm then "-"
    else match b?, c? with
      | some bv, some cv => if bv == 0 then "-" else fmtDeltaBps (relDeltaBps bv cv)
      | _, _             => "-"
  let cellStrs := rows.map (·.label)
  let rssStrs := rows.map fun r =>
    if r.parityMismatch then "-"
    else s!"{fmtBytes r.candPeakMem} ({fmtPeakRssDelta r.basePeakMem r.memDeltaBps})"
  let cellW := min 48 (colWidth 4 cellStrs)
  let rssW := colWidth 8 rssStrs
  let hasInstData :=
    rows.any (fun r => !r.parityMismatch && r.baseInst?.getD 0 > 0 && r.candInst?.isSome)
  let hasCycData :=
    rows.any (fun r => !r.parityMismatch && r.baseCyc?.getD 0 > 0 && r.candCyc?.isSome)
  let hasUserData :=
    rows.any (fun r => !r.parityMismatch && r.baseUserNs?.getD 0 > 0 && r.candUserNs?.isSome)
  let hasMinFltData :=
    rows.any (fun r => !r.parityMismatch && r.baseMinFaults?.getD 0 > 0 && r.candMinFaults?.isSome)
  let instDStrs := rows.map fun r => fmtOptDelta r.baseInst? r.candInst? r.parityMismatch
  let cycDStrs := rows.map fun r => fmtOptDelta r.baseCyc? r.candCyc? r.parityMismatch
  let userDStrs := rows.map fun r => fmtOptDelta r.baseUserNs? r.candUserNs? r.parityMismatch
  let minFltDStrs := rows.map fun r => fmtOptDelta r.baseMinFaults? r.candMinFaults? r.parityMismatch
  let instDW := colWidth 6 instDStrs
  let cycDW := colWidth 5 cycDStrs
  let userDW := colWidth 6 userDStrs
  let minFltDW := colWidth 8 minFltDStrs
  IO.println s!"Summary ({rows.size} cells):"
  if !isProbe then
    let showMetric := rows.any (·.metric != .wall)
    let showWallDelta := showMetric
    let showInstDelta := hasInstData && !rows.all (·.metric == .instructions)
    let showCycDelta := hasCycData && !rows.all (·.metric == .cycles)
    let showUserDelta := hasUserData && !rows.all (·.metric == .user)
    let showMinFltDelta := hasMinFltData && !rows.all (·.metric == .minorFaults)
    let metStrs := rows.map fun r => r.metric.asStr
    let verdStrs := rows.map fun r =>
      if r.parityMismatch then Verdict.parityMismatch.name else r.verdict?.getD "-"
    let deltaStrs := rows.map fun r =>
      if r.parityMismatch then "-"
      else fmtTimeDeltaBps r.basePrimary r.deltaBps (effFactor r)
    let facStrs := rows.map fun r =>
      if r.parityMismatch then "-"
      else fmtFactorForMetric r.metric (effFactor r)
    let wallDStrs := rows.map fun r =>
      if r.parityMismatch then "-"
      else if r.metric == .wall then fmtTimeDeltaBps r.basePrimary r.deltaBps (effFactor r)
      else if r.baseWallNs == 0 then "-"
      else fmtDeltaBps (relDeltaBps r.baseWallNs r.candWallNs)
    let metW := colWidth 6 metStrs
    let verdW := colWidth 7 verdStrs
    let deltaW := colWidth 5 deltaStrs
    let facW := colWidth 6 facStrs
    let wallDW := colWidth 6 wallDStrs
    let mut hdr := s!"  {padRight "Cell" cellW}"
    if showMetric then hdr := hdr ++ s!"  {padRight "Metric" metW}"
    hdr := hdr ++ s!"  {padRight "Verdict" verdW}  {padLeft "Delta" deltaW}  {padLeft "Factor" facW}"
    if showWallDelta then hdr := hdr ++ s!"  {padLeft "Wall Δ" wallDW}"
    if showInstDelta then hdr := hdr ++ s!"  {padLeft "Inst Δ" instDW}"
    if showCycDelta then hdr := hdr ++ s!"  {padLeft "Cyc Δ" cycDW}"
    if showUserDelta then hdr := hdr ++ s!"  {padLeft "User Δ" userDW}"
    if showMinFltDelta then hdr := hdr ++ s!"  {padLeft "MinFlt Δ" minFltDW}"
    hdr := hdr ++ s!"  {padLeft "Peak RSS" rssW}"
    IO.println hdr
    for i in 0...<rows.size do
      let mut line := s!"  {truncRight cellStrs[i]! cellW}"
      if showMetric then line := line ++ s!"  {padRight metStrs[i]! metW}"
      line := line ++ s!"  {padRight verdStrs[i]! verdW}  {padLeft deltaStrs[i]! deltaW}  {padLeft facStrs[i]! facW}"
      if showWallDelta then line := line ++ s!"  {padLeft wallDStrs[i]! wallDW}"
      if showInstDelta then line := line ++ s!"  {padLeft instDStrs[i]! instDW}"
      if showCycDelta then line := line ++ s!"  {padLeft cycDStrs[i]! cycDW}"
      if showUserDelta then line := line ++ s!"  {padLeft userDStrs[i]! userDW}"
      if showMinFltDelta then line := line ++ s!"  {padLeft minFltDStrs[i]! minFltDW}"
      line := line ++ s!"  {padLeft rssStrs[i]! rssW}"
      IO.println line
  else
    let showMetric := rows.any (·.metric != .wall)
    if showMetric then
      let showInstDelta := hasInstData && !rows.all (·.metric == .instructions)
      let showCycDelta := hasCycData && !rows.all (·.metric == .cycles)
      let showUserDelta := hasUserData && !rows.all (·.metric == .user)
      let showMinFltDelta := hasMinFltData && !rows.all (·.metric == .minorFaults)
      let metStrs := rows.map fun r => r.metric.asStr
      let deltaStrs := rows.map fun r =>
        if r.parityMismatch then Verdict.parityMismatch.name
        else fmtTimeDeltaBps r.basePrimary r.deltaBps (effFactor r)
      let facStrs := rows.map fun r =>
        if r.parityMismatch then "-"
        else fmtFactorForMetric r.metric (effFactor r)
      let wallDStrs := rows.map fun r =>
        if r.parityMismatch then "-"
        else if r.metric == .wall then fmtTimeDeltaBps r.basePrimary r.deltaBps (effFactor r)
        else if r.baseWallNs == 0 then "-"
        else fmtDeltaBps (relDeltaBps r.baseWallNs r.candWallNs)
      let metW := colWidth 6 metStrs
      let deltaW := colWidth 5 deltaStrs
      let facW := colWidth 6 facStrs
      let wallDW := colWidth 6 wallDStrs
      let mut hdr := s!"  {padRight "Cell" cellW}  {padRight "Metric" metW}  {padLeft "Delta" deltaW}  {padLeft "Factor" facW}  {padLeft "Wall Δ" wallDW}"
      if showInstDelta then hdr := hdr ++ s!"  {padLeft "Inst Δ" instDW}"
      if showCycDelta then hdr := hdr ++ s!"  {padLeft "Cyc Δ" cycDW}"
      if showUserDelta then hdr := hdr ++ s!"  {padLeft "User Δ" userDW}"
      if showMinFltDelta then hdr := hdr ++ s!"  {padLeft "MinFlt Δ" minFltDW}"
      hdr := hdr ++ s!"  {padLeft "Peak RSS" rssW}"
      IO.println hdr
      for i in 0...<rows.size do
        let mut line := s!"  {truncRight cellStrs[i]! cellW}  {padRight metStrs[i]! metW}  {padLeft deltaStrs[i]! deltaW}  {padLeft facStrs[i]! facW}  {padLeft wallDStrs[i]! wallDW}"
        if showInstDelta then line := line ++ s!"  {padLeft instDStrs[i]! instDW}"
        if showCycDelta then line := line ++ s!"  {padLeft cycDStrs[i]! cycDW}"
        if showUserDelta then line := line ++ s!"  {padLeft userDStrs[i]! userDW}"
        if showMinFltDelta then line := line ++ s!"  {padLeft minFltDStrs[i]! minFltDW}"
        line := line ++ s!"  {padLeft rssStrs[i]! rssW}"
        IO.println line
    else
      let showInstDelta := hasInstData
      let showCycDelta := hasCycData
      let showUserDelta := hasUserData
      let showMinFltDelta := hasMinFltData
      let wallStrs := rows.map fun r =>
        if r.parityMismatch || r.isSuite || (r.baseWallNs == 0 && r.candWallNs == 0) then "-"
        else s!"{fmtDurationNs r.baseWallNs} -> {fmtDurationNs r.candWallNs}"
      let wallDStrs := rows.map fun r =>
        if r.parityMismatch then Verdict.parityMismatch.name
        else fmtTimeDeltaBps r.basePrimary r.deltaBps (effFactor r)
      let wallW := colWidth 4 wallStrs
      let wallDW := colWidth 6 wallDStrs
      let mut hdr := s!"  {padRight "Cell" cellW}  {padLeft "Wall" wallW}  {padLeft "Wall Δ" wallDW}"
      if showInstDelta then hdr := hdr ++ s!"  {padLeft "Inst Δ" instDW}"
      if showCycDelta then hdr := hdr ++ s!"  {padLeft "Cyc Δ" cycDW}"
      if showUserDelta then hdr := hdr ++ s!"  {padLeft "User Δ" userDW}"
      if showMinFltDelta then hdr := hdr ++ s!"  {padLeft "MinFlt Δ" minFltDW}"
      hdr := hdr ++ s!"  {padLeft "Peak RSS" rssW}"
      IO.println hdr
      for i in 0...<rows.size do
        let mut line := s!"  {truncRight cellStrs[i]! cellW}  {padLeft wallStrs[i]! wallW}  {padLeft wallDStrs[i]! wallDW}"
        if showInstDelta then line := line ++ s!"  {padLeft instDStrs[i]! instDW}"
        if showCycDelta then line := line ++ s!"  {padLeft cycDStrs[i]! cycDW}"
        if showUserDelta then line := line ++ s!"  {padLeft userDStrs[i]! userDW}"
        if showMinFltDelta then line := line ++ s!"  {padLeft minFltDStrs[i]! minFltDW}"
        line := line ++ s!"  {padLeft rssStrs[i]! rssW}"
        IO.println line
  let rollups := computeMultiCellRollups rows
  if shouldShowMultiCellGroups rollups then
    let multiGroupMetrics :=
      rollups.groups.size > 1 &&
      rollups.groups.any (fun g => g.metric != rollups.groups[0]!.metric)
    let showMetricOnGroup :=
      multiGroupMetrics || (rollups.overall?.isNone && rollups.groups.any (·.metric != .wall))
    printMetricGroupRollups (rollups.groups.map fun g => (g.summary, g.metric)) showMetricOnGroup
  if let some (met, cnt, gm, lo, hi) := rollups.overall? then
    let metSuffix := if met != .wall then s!", {met.asStr}" else ""
    let bounds := if cnt > 1 then s!" {fmtDeltaRange lo hi}" else ""
    IO.println s!"  Overall geomean (n={cnt}{metSuffix}): {fmtMetricDeltaParenFactor met (factorToDeltaBps gm) gm}{bounds}"

public structure DiagnoseSummaryRow where
  label       : String
  wallNs      : Nat := 0
  steadyState : Bool := false
  userNs?     : Option Nat := none
  inst?       : Option Nat := none
  cyc?        : Option Nat := none
  ipcX100?    : Option Nat := none
  minFaults?  : Option Nat := none
  peakMem     : Nat := 0
  deriving Repr, Inhabited

/-- Dynamically aligned summary table for multi-cell `mel diagnose` (`--all` or matrix `--bench`). -/
public def printMultiCellDiagnoseTable (rows : Array DiagnoseSummaryRow) : IO Unit := do
  if rows.size <= 1 then return
  let cellStrs := rows.map (·.label)
  let wallStrs := rows.map fun r => if r.wallNs > 0 then fmtDurationNs r.wallNs else "-"
  let userStrs := rows.map fun r => match r.userNs? with | some u => if u > 0 then fmtDurationNs u else "-" | none => "-"
  let instStrs := rows.map fun r => match r.inst? with | some v => fmtCountShort v | none => "-"
  let cycStrs := rows.map fun r => match r.cyc? with | some v => fmtCountShort v | none => "-"
  let ipcStrs := rows.map fun r => match r.ipcX100? with | some v => fmtFixed2 v | none => "-"
  let minFltStrs := rows.map fun r => match r.minFaults? with | some v => fmtCountShort v | none => "-"
  let rssStrs := rows.map fun r => if r.peakMem > 0 then fmtBytes r.peakMem else "n/a"
  let showUser := rows.any (fun r => r.userNs?.getD 0 > 0)
  let showInst := rows.any (·.inst?.isSome)
  let showCyc := rows.any (·.cyc?.isSome)
  let showIpc := rows.any (·.ipcX100?.isSome)
  let showMinFlt := rows.any (·.minFaults?.isSome)
  let timeHdr := if rows.any (·.steadyState) then "Time" else "Wall"
  let cellW := min 48 (colWidth 4 cellStrs)
  let wallW := colWidth timeHdr.length wallStrs
  let userW := colWidth 4 userStrs
  let instW := colWidth 4 instStrs
  let cycW := colWidth 3 cycStrs
  let ipcW := colWidth 3 ipcStrs
  let minFltW := colWidth 6 minFltStrs
  let rssW := colWidth 8 rssStrs
  IO.println s!"Summary ({rows.size} cells):"
  let mut hdr := s!"  {padRight "Cell" cellW}  {padLeft timeHdr wallW}"
  if showUser then hdr := hdr ++ s!"  {padLeft "User" userW}"
  if showInst then hdr := hdr ++ s!"  {padLeft "Inst" instW}"
  if showCyc then hdr := hdr ++ s!"  {padLeft "Cyc" cycW}"
  if showIpc then hdr := hdr ++ s!"  {padLeft "IPC" ipcW}"
  if showMinFlt then hdr := hdr ++ s!"  {padLeft "MinFlt" minFltW}"
  hdr := hdr ++ s!"  {padLeft "Peak RSS" rssW}"
  IO.println hdr
  for i in 0...<rows.size do
    let mut line := s!"  {truncRight cellStrs[i]! cellW}  {padLeft wallStrs[i]! wallW}"
    if showUser then line := line ++ s!"  {padLeft userStrs[i]! userW}"
    if showInst then line := line ++ s!"  {padLeft instStrs[i]! instW}"
    if showCyc then line := line ++ s!"  {padLeft cycStrs[i]! cycW}"
    if showIpc then line := line ++ s!"  {padLeft ipcStrs[i]! ipcW}"
    if showMinFlt then line := line ++ s!"  {padLeft minFltStrs[i]! minFltW}"
    line := line ++ s!"  {padLeft rssStrs[i]! rssW}"
    IO.println line

public def multiCellGroupToJson (g : MultiCellGroupRollup) : Json :=
  Json.mkObj [
    ("group", Json.str g.group),
    ("metric", Json.str g.metric.asStr),
    ("count", toJson g.summary.count),
    ("geo_mean_factor", jsonFloat g.summary.geoMeanFactor),
    ("delta_bps", toJson (factorToDeltaBps g.summary.geoMeanFactor)),
    ("min_factor", jsonFloat g.summary.minFactor),
    ("max_factor", jsonFloat g.summary.maxFactor)
  ]

public def multiCellRollupJsonFields (rows : Array MultiCellSummaryRow) : List (String × Json) :=
  if rows.size <= 1 then []
  else
    let rollups := computeMultiCellRollups rows
    let overallFields : List (String × Json) :=
      match rollups.overall? with
      | some (met, _, gm, _, _) =>
        [("overall_geo_mean_factor", jsonFloat gm),
         ("overall_geo_mean_delta_bps", toJson (factorToDeltaBps gm)),
         ("overall_geo_mean_metric", Json.str met.asStr)]
      | none => []
    let groupFields : List (String × Json) :=
      if shouldShowMultiCellGroups rollups then
        [("groups", Json.arr (rollups.groups.map multiCellGroupToJson))]
      else []
    overallFields ++ groupFields

end Melpomene.Format
