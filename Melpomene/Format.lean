import Lean.Data.Json
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Git

namespace Melpomene.Format

open Lean Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

def divRound (n d : Nat) : Nat :=
  if d == 0 then 0 else (n + d / 2) / d

def plural (n : Nat) (sing plur : String) : String :=
  if n == 1 then sing else plur

def fmtFixed2 (hundredths : Nat) : String :=
  s!"{hundredths / 100}.{pad2 (hundredths % 100)}"

private def fmtMetric1000 (n : Nat) (u0 u1 u2 u3 : String) : String :=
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
def fmtDurationNs (ns : Nat) : String :=
  fmtMetric1000 ns " ns" " us" " ms" " s"

/-- Signed adaptive duration (`0 ns`, `-18.22 ms`, `+5.40 us`, `+1.50 s`). -/
def fmtSignedDurationNs (ns : Int) : String :=
  if ns == 0 then "0 ns"
  else
    let sign := if ns < 0 then "-" else "+"
    s!"{sign}{fmtDurationNs ns.natAbs}"

/-- Human-readable binary byte size (`B`, `KiB`, `MiB`, `GiB`) rounded to nearest 0.01 unit
    with unit carry so values never display as `1024.00 KiB` or `1024.00 MiB`. -/
def fmtBytes (b : Nat) : String :=
  if b < 1024 then s!"{b} B"
  else
    let kib100 := divRound (b * 100) 1024
    if kib100 < 102400 then s!"{fmtFixed2 kib100} KiB"
    else
      let mib100 := divRound (b * 100) (1024 * 1024)
      if mib100 < 102400 then s!"{fmtFixed2 mib100} MiB"
      else s!"{fmtFixed2 (divRound (b * 100) (1024 * 1024 * 1024))} GiB"

/-- Short count formatter (`999`, `1.25K`, `12.34M`, `2.50B`) with rounded unit carry. -/
def fmtCountShort (n : Nat) : String :=
  fmtMetric1000 n "" "K" "M" "B"

/-- Format a value according to `CompareMetric` (adaptive duration for `wall`/`user`, short count
    for `instructions`/`cycles`/`minorFaults`). -/
def fmtMetricVal (m : CompareMetric) (v : Nat) : String :=
  if m.isDuration then fmtDurationNs v else fmtCountShort v

/-- Signed relative delta in basis points (`0.00%`, `-18.22%`, `+25.00%`), following the standard
    `benchstat`/`criterion` convention where negative = reduction (faster / less memory) and
    positive = increase (slower / more memory). -/
def fmtDeltaBps (bps : Int) : String :=
  if bps == 0 then "0.00%"
  else
    let sign := if bps < 0 then "-" else "+"
    s!"{sign}{fmtFixed2 bps.natAbs}%"

/-- Relative peak RSS delta, returning `"n/a"` when baseline peak RSS is zero/unavailable. -/
def fmtPeakRssDelta (baseBytes : Nat) (deltaBps : Int) : String :=
  if baseBytes == 0 then "n/a" else fmtDeltaBps deltaBps

/-- Return a directional multiplier (`"1.22x faster"`, `"1.25x slower"`, or `"1.22x fewer"`,
    `"1.25x more"` for non-duration counts) when `f` is finite, positive, and rounds away from
    `1.00x`; otherwise `none`. -/
private def meaningfulFactorWith? (f : Float) (lessWord moreWord : String) : Option String :=
  if f <= 0.0 || f.isNaN || f.isInf then none
  else
    let isLess := f >= 1.0
    let mag := min 1.0e9 (if isLess then f else 1.0 / f)
    let h := (Float.floor (mag * 100.0 + 0.5)).toUInt64.toNat
    if h == 100 then none
    else some s!"{fmtFixed2 h}x {if isLess then lessWord else moreWord}"

private def meaningfulFactor? (f : Float) : Option String :=
  meaningfulFactorWith? f "faster" "slower"

/-- Speedup/slowdown multiplier from ratio `base / cand` (`> 1.0` = faster, `< 1.0` = slower).
    Always prints a human-oriented multiplier (`1.22x faster`, `1.25x slower`, or `1.00x` when
    within rounding of unity; never nested `0.80x (1.25x slower)`). -/
def fmtFactor (f : Float) : String :=
  if f <= 0.0 || f.isNaN || f.isInf then "n/a"
  else (meaningfulFactor? f).getD "1.00x"

/-- Metric-aware directional multiplier: `faster`/`slower` for durations (`wall`, `user`),
    `fewer`/`more` for counts (`instructions`, `cycles`, `minor-faults`). -/
def fmtFactorForMetric (m : CompareMetric) (f : Float) : String :=
  if f <= 0.0 || f.isNaN || f.isInf then "n/a"
  else
    let (lessW, moreW) := if m.isDuration then ("faster", "slower") else ("fewer", "more")
    (meaningfulFactorWith? f lessW moreW).getD "1.00x"

/-- Pair a signed time delta with its multiplier (`-18.22%, 1.22x faster` or `-0.20%` when `1.00x`). -/
def fmtDeltaWithFactor (deltaBps : Int) (factor : Float) : String :=
  match meaningfulFactor? factor with
  | some fStr => s!"{fmtDeltaBps deltaBps}, {fStr}"
  | none      => fmtDeltaBps deltaBps

/-- Pair a signed time delta with a parenthesized multiplier (`-18.22% (1.22x faster)` or `-0.20%`). -/
def fmtDeltaParenFactor (deltaBps : Int) (factor : Float) : String :=
  match meaningfulFactor? factor with
  | some fStr => s!"{fmtDeltaBps deltaBps} ({fStr})"
  | none      => fmtDeltaBps deltaBps

/-- Relative timing delta, displaying `"n/a"` when timing ratio is undefined (`base == 0` with no
    positive `factor` from sub-ns per-iter totals). -/
def fmtTimeDeltaBps (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  if base == 0 && (factor <= 0.0 || factor.isNaN || factor.isInf) then "n/a"
  else fmtDeltaBps deltaBps

/-- Pair a timing delta with its multiplier, displaying `"n/a"` when timing ratio is undefined. -/
def fmtTimeDeltaWithFactor (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  if base == 0 && (factor <= 0.0 || factor.isNaN || factor.isInf) then "n/a"
  else fmtDeltaWithFactor deltaBps factor

/-- Pair a metric delta with its metric-aware multiplier (`faster`/`slower` for durations,
    `fewer`/`more` for counts), displaying `"n/a"` when ratio is undefined. -/
def fmtMetricDeltaWithFactor (m : CompareMetric) (base : Nat) (deltaBps : Int) (factor : Float) : String :=
  if base == 0 && (factor <= 0.0 || factor.isNaN || factor.isInf) then "n/a"
  else
    let (lessW, moreW) := if m.isDuration then ("faster", "slower") else ("fewer", "more")
    match meaningfulFactorWith? factor lessW moreW with
    | some fStr => s!"{fmtDeltaBps deltaBps}, {fStr}"
    | none      => fmtDeltaBps deltaBps

/-- Numerically ascending delta range `[range: -52.38% .. +2.04%]` from `(minFactor, maxFactor)`. -/
def fmtDeltaRange (minFactor maxFactor : Float) : String :=
  if minFactor <= 0.0 || minFactor.isNaN || minFactor.isInf ||
     maxFactor <= 0.0 || maxFactor.isNaN || maxFactor.isInf then
    "[range: n/a]"
  else
    let a := factorToDeltaBps maxFactor
    let b := factorToDeltaBps minFactor
    s!"[range: {fmtDeltaBps (min a b)} .. {fmtDeltaBps (max a b)}]"

def fmtCeil : AmdahlCeiling → String
  | .bound r            => s!"<= {fmtFixed2 (r * 100).ceil.toNat}x"
  | .unbounded          => "unbounded"
  | .unavailable reason => s!"n/a: {reason}"

/-- Concise human-readable Amdahl ceiling summary without duplicate `wall`/`on-CPU` values
    or repeated boilerplate when wall ceilings are omitted run-wide. -/
def fmtAmdahlSummary (wallC onCpu : AmdahlCeiling) (omitWall : Bool := false) : String :=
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
def verdictReason? (v : Verdict) (multiCell : Bool := false) : Option String :=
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
def fmtVerdictReason (reason : String) (layoutFloorBps : Nat := 0) : String :=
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
  let shareBps := if totCost == 0 then 0 else divRound (hp.costNs * 10000) totCost
  Json.mkObj [("cost_ns", toJson hp.costNs), ("share_bps", toJson shareBps), ("frames", Json.arr frameNames)]

def fmtMcKenneySym (e : McKenneyEntry) : String :=
  match e.file with | some f => s!"{e.symbol} ({f})" | none => e.symbol

def mcKenneyEntryToJson (e : McKenneyEntry) : Json :=
  let base : List (String × Json) := [
    ("symbol", e.symbol), ("cost_a_ns", e.costA), ("cost_b_ns", e.costB), ("delta_ns", e.delta)
  ]
  Json.mkObj (match e.file with | some f => base ++ [("file", Json.str f)] | none => base)

/-- Render a McKenney owned-code profile diff with empty and overflow handling. -/
def printMcKenneyDiff (heading : String) (diffs : Array McKenneyEntry) (totDelta : Int)
    (indent : String := "  ") : IO Unit := do
  IO.println s!"{indent}{heading} (total delta = {fmtSignedDurationNs totDelta}):"
  if diffs.isEmpty then
    IO.println s!"{indent}  (none)"
    return
  for e in diffs.extract 0 15 do
    IO.println s!"{indent}  {fmtMcKenneySym e}: {fmtSignedDurationNs e.delta} ({fmtDurationNs e.costA} -> {fmtDurationNs e.costB})"
  if diffs.size > 15 then
    IO.println s!"{indent}  ... and {diffs.size - 15} more"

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
    `bench[extras=tag]@rt` (or `bench[k=v,extras=tag]@rt` when `bench` already has bracketed axes,
    or `rt[extras=tag]` when no benchmark id is present), omitting `extras=` when already present. -/
def formatCellLabel (benchId? runtime? : Option String)
    (extras? : Option MatrixExtrasOpt := none) : Option String :=
  let attachExtras (s : String) : String :=
    match extras? with
    | none => s
    | some ex =>
      if s.contains "extras=" then s
      else if s.endsWith "]" then s!"{(s.take (s.length - 1)).toString},{ex.display}]"
      else s!"{s}[{ex.display}]"
  match benchId?, runtime? with
  | some b, some rt => some s!"{attachExtras b}@{rt}"
  | some b, none    => some (attachExtras b)
  | none, some rt   => some (attachExtras rt)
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

def involCtxSkewWarning? (baseInvol? candInvol? : Option Nat) : Option String :=
  if hasAsymmetricInvolCtxSwitches baseInvol? candInvol? then
    match baseInvol?, candInvol? with
    | some b, some c =>
      some s!"asymmetric involuntary context switches ({fmtCountShort b} -> {fmtCountShort c}; OS preemption may have affected wall time)"
    | _, _ => none
  else none

/-- Single-run OS `wait4` `rusage` summary line (`minor`/`major` page faults and context switches). -/
def fmtSingleRusageLine? (minF? majF? vol? invol? : Option Nat) : Option String :=
  match minF?, majF?, vol?, invol? with
  | some mn, some mj, some v, some iv =>
    some s!"{fmtCountShort mn} minor faults, {fmtCountShort mj} major | {fmtCountShort v} vol, {fmtCountShort iv} invol ctx switches"
  | _, _, _, _ => none

/-- Paired hardware counter summary (`inst`, `cyc`, `IPC`) when at least one side-pair is present. -/
def fmtPairCpuLine? (bInst? cInst? bCyc? cCyc? bIpc? cIpc? : Option Nat) : Option String :=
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

/-- Paired OS `wait4` `rusage` summary (`minor`/`major` page faults and context switches). -/
def fmtPairRusageLine? (bMin? cMin? bMaj? cMaj? bVol? cVol? bInvol? cInvol? : Option Nat) :
    Option String :=
  match bMin?, cMin?, bMaj?, cMaj?, bVol?, cVol?, bInvol?, cInvol? with
  | some bm, some cm, some bmj, some cmj, some bv, some cv, some bi, some ci =>
    let d := if bm > 0 then s!" ({fmtDeltaBps (relDeltaBps bm cm)})" else ""
    some s!"{fmtCountShort bm} -> {fmtCountShort cm} minor faults{d}, {fmtCountShort bmj} -> {fmtCountShort cmj} major | ctx sw: {fmtCountShort bv} -> {fmtCountShort cv} vol, {fmtCountShort bi} -> {fmtCountShort ci} invol"
  | _, _, _, _, _, _, _, _ => none

/-- Shared optional JSON fields for paired CPU, hardware counter, and `wait4` OS telemetry. -/
def pairTelemetryJsonFields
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
  (match involWarn? with | some w => [("invol_ctx_warning", Json.str w)] | none => [])

structure SuiteCaseReport where
  id                   : String
  group                : String
  iters                : Nat
  singleRoundIters?    : Option Nat := none
  parity?              : Option String := none
  extraInfo?           : Option String := none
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

structure SuiteSummaryDisplay where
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

def suiteGroupToJson (g : SuiteGroupSummary) : Json :=
  Json.mkObj [
    ("group", Json.str g.group),
    ("count", toJson g.count),
    ("geo_mean_factor", jsonFloat g.geoMeanFactor),
    ("delta_bps", toJson (factorToDeltaBps g.geoMeanFactor)),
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
    ("delta_bps", toJson c.deltaBps),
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
    | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
    | none          => []
  Json.mkObj (base ++ dist ++ certs ++ ci)

def suiteSkippedToJson (id group reason : String) : Json :=
  Json.mkObj [("id", Json.str id), ("group", Json.str group), ("reason", Json.str reason)]

def fmtRho (r : Float) : String :=
  if r.isNaN || r.isInf then "n/a"
  else
    let clamped := max 0.0 (min 1.0 r)
    let h := (Float.floor (clamped * 100.0 + 0.5)).toUInt64.toNat
    fmtFixed2 h

def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

def padLeft (s : String) (w : Nat) : String :=
  if s.length >= w then s else String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- Left-align `s` in width `w`, truncating with `"..."` when longer than `w` so table columns
    never shift out of alignment. -/
def truncRight (s : String) (w : Nat) : String :=
  if s.length <= w then padRight s w
  else if w <= 3 then (s.take w).toString
  else (s.take (w - 3)).toString ++ "..."

def colWidth (minW : Nat) (vals : Array String) : Nat :=
  vals.foldl (fun m s => max m s.length) minW

def fmtTruncatedList (items : Array String) (cap : Nat := 5) : String :=
  let shown := String.intercalate ", " (items.extract 0 cap).toList
  if items.size > cap then s!"{shown}, ... (+{items.size - cap})" else shown

def printSkippedCases (skipped : Array (String × String × String)) (verbose : Bool) : IO Unit := do
  if skipped.isEmpty then return
  if verbose then
    IO.println s!"  Skipped ({skipped.size}):"
    for (sid, _, rsn) in skipped do
      IO.println s!"    {sid}: {rsn}"
  else
    IO.println s!"  Skipped ({skipped.size}): {fmtTruncatedList (skipped.map Prod.fst) 5}"

def printHighlightBucket (title : String) (items : Array α) (render : α → String)
    (cap : Nat := 10) : IO Unit := do
  if items.isEmpty then return
  IO.println s!"  {title}"
  for x in items.extract 0 cap do
    IO.println (render x)
  if items.size > cap then
    IO.println s!"    ... and {items.size - cap} more"

/-- Aligned per-group geometric-mean rollups (printed when a suite has > 1 group). Truncates only
    the group name so `(n=...)` and `:` are always preserved. -/
def printGroupRollups (groups : Array SuiteGroupSummary) : IO Unit := do
  if groups.size <= 1 then return
  IO.println "  By group:"
  let lbls := groups.map fun g =>
    let gName := if g.group.length <= 28 then g.group else (g.group.take 25).toString ++ "..."
    s!"{gName} (n={g.count}):"
  let vals := groups.map fun g => fmtDeltaParenFactor (factorToDeltaBps g.geoMeanFactor) g.geoMeanFactor
  let lblW := colWidth 0 lbls
  let valW := colWidth 0 vals
  for i in [0:groups.size] do
    let g := groups[i]!
    let bounds := if g.count <= 1 then "" else s!"  {fmtDeltaRange g.minFactor g.maxFactor}"
    let valStr := if bounds.isEmpty then vals[i]! else padRight vals[i]! valW
    IO.println s!"    {padRight lbls[i]! lblW} {valStr}{bounds}"

structure CaseTableRow where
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
def printCaseTable (title : String) (rows : Array CaseTableRow)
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

private def fmtCaseHighlightLine (c : SuiteCaseReport) : String :=
  s!"    {c.id}: {fmtDurationNs c.basePerIterNs} -> {fmtDurationNs c.candPerIterNs}/iter ({fmtTimeDeltaWithFactor c.basePerIterNs c.deltaBps c.factor})"

def printSuiteSummary (s : SuiteSummaryDisplay) (aggCi? : Option (Int × Int) := none)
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
      let facPart := (s.aggFactor?.bind meaningfulFactor?).getD ""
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
  printSkippedCases s.skippedCases verbose

end Melpomene.Format
