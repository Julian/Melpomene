module

public import Lean.Data.Json
public import Melpomene.Exec
import Std.Time
import Std.Internal.UV.Timer
import Std.Sync.Mutex
import Process

namespace Melpomene.ProfileTiming

open Melpomene.Exec

/-!
# Steady-State Profiling Timing Windows & Exact Timestamp Algebra

Pure exact-integer timestamp parsers (RFC 3339 / ISO-8601, exact `Lean.JsonNumber` scaling,
decimal seconds, and Apple `xctrace export --toc` XML metadata), a unified `List.mergeSort`-backed
generic closed-interval normalization core (`ClosedInterval α`), and a POSIX FIFO-backed
`[READY, DONE]` timing monitor (`withTimingFifo` / `execTimedMaybeFifo`) for live profilers
(`samply`, `perf`, `xctrace`, `jfr`, `asprof`).
-/

def isAsciiDigit (c : Char) : Bool :=
  c >= '0' && c <= '9'

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11              => 30
  | 2                           => if isLeapYear y then 29 else 28
  | _                           => 0

/-- Howard Hinnant's proleptic Gregorian civil-date-to-days algorithm (relative to 1970-01-01). -/
def daysFromCivil (year month day : Nat) : Int :=
  let y : Int := (year : Int) - (if month <= 2 then 1 else 0)
  let era : Int := Int.fdiv y 400
  let yoe : Int := y - era * 400
  let mAdj : Int := if month > 2 then (month : Int) - 3 else (month : Int) + 9
  let doy : Int := (153 * mAdj + 2) / 5 + (day : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def parseFixedDigits? (cs : Array Char) (pos len : Nat) : Option Nat :=
  let rec go (i rem acc : Nat) : Option Nat :=
    match rem with
    | 0 => some acc
    | rem' + 1 =>
      match cs[i]? with
      | none => none
      | some c =>
        if isAsciiDigit c then go (i + 1) rem' (acc * 10 + (c.toNat - '0'.toNat))
        else none
  go pos len 0

def parseFractionalNs? (cs : Array Char) (start : Nat) : Option (Nat × Nat) :=
  let rec go (pos fracNs taken : Nat) : Option (Nat × Nat) :=
    if h : pos < cs.size then
      let c := cs[pos]'h
      if isAsciiDigit c then
        if taken < 9 then
          go (pos + 1) (fracNs * 10 + (c.toNat - '0'.toNat)) (taken + 1)
        else
          go (pos + 1) fracNs taken
      else if pos == start then none
      else some (fracNs * (10 ^ (9 - taken)), pos)
    else if pos == start then none
    else some (fracNs * (10 ^ (9 - taken)), pos)
  termination_by cs.size - pos
  go start 0 0

/-- Parse an RFC 3339 / ISO-8601 timestamp (e.g. `2026-12-30T09:51:58.893291917-05:00`,
    `2026-12-30T14:51:58Z`, `2026-12-30T09:54:35+0530`, `2026-12-30T09:54:35.1z`) into exact
    signed nanoseconds since the Unix epoch (`1970-01-01T00:00:00Z`). -/
public def parseIso8601EpochNs? (s : String) : Option Int := do
  let trimmed := s.trimAscii
  if trimmed.isEmpty then none
  let cs := trimmed.copy.toList.toArray
  if hMin : cs.size < 20 then none
  else
    let year ← parseFixedDigits? cs 0 4
    if cs[4]'(by omega) != '-' then none
    let month ← parseFixedDigits? cs 5 2
    if cs[7]'(by omega) != '-' then none
    let day ← parseFixedDigits? cs 8 2
    let sep := cs[10]'(by omega)
    if sep != 'T' && sep != 't' then none
    let hour ← parseFixedDigits? cs 11 2
    if cs[13]'(by omega) != ':' then none
    let minute ← parseFixedDigits? cs 14 2
    if cs[16]'(by omega) != ':' then none
    let second ← parseFixedDigits? cs 17 2
    if month < 1 || month > 12 then none
    let maxDay := daysInMonth year month
    if day < 1 || day > maxDay then none
    if hour > 23 || minute > 59 || second > 60 then none
    let (fracNs, posAfterFrac) ←
      if cs[19]'(by omega) == '.' then
        parseFractionalNs? cs 20
      else
        some (0, 19)
    let tzChar ← cs[posAfterFrac]?
    let tzOffsetSec : Int ←
      if tzChar == 'Z' || tzChar == 'z' then
        if posAfterFrac + 1 == cs.size then some 0 else none
      else if tzChar == '+' || tzChar == '-' then
        let sign : Int := if tzChar == '+' then 1 else -1
        let rem := cs.size - (posAfterFrac + 1)
        let (tzH, tzM) ←
          if rem == 5 && cs[posAfterFrac + 3]? == some ':' then do
            let h ← parseFixedDigits? cs (posAfterFrac + 1) 2
            let m ← parseFixedDigits? cs (posAfterFrac + 4) 2
            some (h, m)
          else if rem == 4 then do
            let h ← parseFixedDigits? cs (posAfterFrac + 1) 2
            let m ← parseFixedDigits? cs (posAfterFrac + 3) 2
            some (h, m)
          else none
        if tzH > 23 || tzM > 59 then none
        some (sign * ((tzH * 3600 + tzM * 60 : Nat) : Int))
      else none
    let (effSec, effFracNs) := if second == 60 then (59, 999_999_999) else (second, fracNs)
    let days := daysFromCivil year month day
    let totalSec : Int := days * 86400 + ((hour * 3600 + minute * 60 + effSec : Nat) : Int) - tzOffsetSec
    some (totalSec * 1_000_000_000 + (effFracNs : Int))

def cancelPow10 (mul : Nat) : Nat → Nat × Nat
  | 0        => (mul, 0)
  | exp' + 1 =>
    if mul % 10 == 0 then cancelPow10 (mul / 10) exp'
    else (mul, exp' + 1)

def decDigitsNat (k acc : Nat) : Nat :=
  if k >= 1_000_000_000 then decDigitsNat (k / 1_000_000_000) (acc + 9)
  else if k >= 10 then decDigitsNat (k / 10) (acc + 1)
  else acc + 1
termination_by k

/-- Convert a `Lean.JsonNumber` (`mantissa * 10^(-exponent)`) measured in units of `unitMulNs`
    nanoseconds into exact signed integer nanoseconds (half-away-from-zero rounding for
    sub-nanosecond digits), without IEEE-754 precision loss or exponential allocation. -/
public def jsonNumberToNs? (n : Lean.JsonNumber) (unitMulNs : Nat) : Option Int :=
  if unitMulNs == 0 then none
  else if n.mantissa == 0 then some 0
  else
    let (mul', exp') := cancelPow10 unitMulNs n.exponent
    let mag : Nat := n.mantissa.natAbs * mul'
    let rounded : Nat :=
      if exp' == 0 then mag
      else
        let digs := decDigitsNat mag 0
        if exp' > digs then 0
        else
          let denom := 10 ^ exp'
          (mag + denom / 2) / denom
    some (if n.mantissa < 0 then -(rounded : Int) else (rounded : Int))

/-- Exact integer conversion of a JSON millisecond timestamp (e.g. Firefox Profiler
    `meta.startTime` or sample offset) to signed integer nanoseconds. -/
public def jsonMsToEpochNs? (n : Lean.JsonNumber) : Option Int :=
  jsonNumberToNs? n 1_000_000

/-- Parse a non-negative decimal seconds string (e.g. `"1.781576"`, `"12345.678901"`, `"2"`)
    into exact integer nanoseconds (first 9 fractional digits right-padded to nanoseconds). -/
public def parseDecimalSecondsToNs? (raw : String) : Option Nat :=
  let trimmed := raw.trimAscii
  if trimmed.isEmpty then none
  else
    match trimmed.copy.splitOn "." with
    | [whole] =>
      if !whole.isEmpty && whole.all isAsciiDigit then
        whole.toNat?.map (· * 1_000_000_000)
      else none
    | [whole, frac] =>
      if frac.isEmpty || !frac.all isAsciiDigit then none
      else if !whole.isEmpty && !whole.all isAsciiDigit then none
      else
        let wholeNat? := if whole.isEmpty then some 0 else whole.toNat?
        match wholeNat?, ((frac ++ "000000000").take 9).toNat? with
        | some w, some f => some (w * 1_000_000_000 + f)
        | _, _           => none
    | _ => none

/-- Parse an ISO-8601 non-negative `java.time.Duration` string emitted by `jfr print --json`
    for `@Timespan` fields (e.g. `"PT0.001S"`, `"PT0.000017041S"`, `"PT1M2.5S"`,
    `"PT1H2M3.004S"`, `"PT0S"`) into exact integer nanoseconds. Rejects negative durations
    (`"-PT..."`), empty `"PT"`, out-of-order or duplicate designators, and trailing garbage. -/
public def parseIso8601DurationNs? (s : String) : Option Nat := do
  let trimmed := s.trimAscii
  if !trimmed.startsWith "PT" then none
  let bodySlice := trimmed.drop 2
  if bodySlice.isEmpty then none
  let body := bodySlice.copy
  let (hoursNs, afterH) ←
    match body.splitOn "H" with
    | [rem]       => some (0, rem)
    | [hStr, rem] =>
      if hStr.isEmpty || !hStr.all isAsciiDigit then none
      else hStr.toNat?.map fun h => (h * 3_600_000_000_000, rem)
    | _ => none
  let (minsNs, afterM) ←
    match afterH.splitOn "M" with
    | [rem]       => some (0, rem)
    | [mStr, rem] =>
      if mStr.isEmpty || !mStr.all isAsciiDigit then none
      else mStr.toNat?.map fun m => (m * 60_000_000_000, rem)
    | _ => none
  let secsNs ←
    if afterM.isEmpty then some 0
    else if afterM.endsWith "S" then
      let sSlice := afterM.dropEnd 1
      if sSlice.isEmpty || sSlice.startsWith "." || sSlice != sSlice.trimAscii then none
      else parseDecimalSecondsToNs? sSlice.copy
    else none
  some (hoursNs + minsNs + secsNs)

/-! ### Unified Generic Closed-Interval Algebra -/

@[expose] public section

/-- Generic closed interval `[startVal, endVal]` over an ordered endpoint type `α`. -/
structure ClosedInterval (α : Type) where
  startVal : α
  endVal   : α
  deriving Repr, BEq, Inhabited

/-- Structural helper for `mergeSortedClosed`, carrying the active merged interval. -/
def mergeSortedClosedAux {α : Type} [LE α] [DecidableLE α] [Max α]
    (cur : ClosedInterval α) : List (ClosedInterval α) → List (ClosedInterval α)
  | [] => [cur]
  | w :: rest =>
    if w.startVal ≤ cur.endVal then
      mergeSortedClosedAux { startVal := cur.startVal, endVal := max cur.endVal w.endVal } rest
    else
      cur :: mergeSortedClosedAux w rest

/-- Merge a list of valid closed intervals sorted ascending by `startVal`, coalescing
    overlapping or adjacent intervals (`next.startVal ≤ cur.endVal`). -/
def mergeSortedClosed {α : Type} [LE α] [DecidableLE α] [Max α] :
    List (ClosedInterval α) → List (ClosedInterval α)
  | []        => []
  | w :: rest => mergeSortedClosedAux w rest

/-- Drop inverted intervals (`startVal > endVal`), sort ascending by `startVal` with total
    transitive `List.mergeSort`, and coalesce overlapping or adjacent intervals. -/
def normalizeClosedList {α : Type} [LE α] [DecidableLE α] [Max α]
    (ws : List (ClosedInterval α)) : List (ClosedInterval α) :=
  let valid := ws.filter fun w => decide (w.startVal ≤ w.endVal)
  let sorted := valid.mergeSort fun a b => decide (a.startVal ≤ b.startVal)
  mergeSortedClosed sorted

/-- Array wrapper around `normalizeClosedList`. -/
def normalizeClosed {α : Type} [LE α] [DecidableLE α] [Max α]
    (ws : Array (ClosedInterval α)) : Array (ClosedInterval α) :=
  (normalizeClosedList ws.toList).toArray

/-- True iff `t` lies in any closed interval `[w.startVal, w.endVal]` of `ws`. -/
def inClosedList {α : Type} [LE α] [DecidableLE α] (t : α) (ws : List (ClosedInterval α)) : Bool :=
  ws.any fun w => decide (w.startVal ≤ t) && decide (t ≤ w.endVal)

/-- A steady-state `[READY, DONE]` interval captured on both UTC epoch and monotonic clocks. -/
structure TimingWindow where
  startEpochNs : Int
  endEpochNs   : Int
  startMonoNs  : Nat
  endMonoNs    : Nat
  deriving Repr, BEq, Inhabited

/-- A closed relative nanosecond interval `[startNs, endNs]`. -/
structure OffsetWindow where
  startNs : Nat
  endNs   : Nat
  deriving Repr, BEq, Inhabited

@[inline] def OffsetWindow.toClosed (w : OffsetWindow) : ClosedInterval Nat :=
  { startVal := w.startNs, endVal := w.endNs }

@[inline] def OffsetWindow.ofClosed (w : ClosedInterval Nat) : OffsetWindow :=
  { startNs := w.startVal, endNs := w.endVal }

/-- Drop inverted intervals (`s > e`), sort ascending with `List.mergeSort`, and coalesce
    overlapping or adjacent UTC epoch-nanosecond intervals. -/
def normalizeEpochWindows (ws : Array (Int × Int)) : Array (Int × Int) :=
  (normalizeClosed (ws.map fun (s, e) => { startVal := s, endVal := e })).map fun w => (w.startVal, w.endVal)

/-- Drop inverted windows (`startNs > endNs`), sort ascending with `List.mergeSort`, and coalesce
    overlapping or adjacent relative offset windows. -/
def normalizeOffsetWindows (ws : Array OffsetWindow) : Array OffsetWindow :=
  (normalizeClosed (ws.map OffsetWindow.toClosed)).map OffsetWindow.ofClosed

/-- True iff `tNs` lies in any closed epoch-nanosecond window `[s, e]`. -/
@[inline] def inEpochWindows (tNs : Int) (ws : Array (Int × Int)) : Bool :=
  ws.any fun (s, e) => decide (s ≤ tNs) && decide (tNs ≤ e)

/-- Binary search for the smallest index `i ∈ [lo, hi)` with `t ≤ ws[i].2` (or `hi` if none). -/
def findFirstEpochEndGe (t : Int) (ws : Array (Int × Int)) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hMid : mid < ws.size then
      if ws[mid].2 < t then findFirstEpochEndGe t ws (mid + 1) hi
      else findFirstEpochEndGe t ws lo mid
    else lo
  else lo
termination_by hi - lo

/-- `O(log W)` membership test for normalized (valid, sorted, strictly disjoint) UTC
    epoch-nanosecond windows `normWs`. Provably equivalent to `inEpochWindows` on
    `normalizeEpochWindows ws`. -/
@[inline] def inSortedEpochWindows (tNs : Int) (normWs : Array (Int × Int)) : Bool :=
  let idx := findFirstEpochEndGe tNs normWs 0 normWs.size
  if h : idx < normWs.size then
    decide (normWs[idx].1 ≤ tNs) && decide (tNs ≤ normWs[idx].2)
  else false

/-- Binary search for the smallest index `i ∈ [lo, hi)` with `t < ws[i].2` (or `hi` if none). -/
def findFirstEpochEndGt (t : Int) (ws : Array (Int × Int)) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hMid : mid < ws.size then
      if ws[mid].2 ≤ t then findFirstEpochEndGt t ws (mid + 1) hi
      else findFirstEpochEndGt t ws lo mid
    else lo
  else lo
termination_by hi - lo

/-- Accumulate overlap between `[startNs, endNs]` and sorted disjoint `normWs` starting at `idx`,
    stopping as soon as `endNs ≤ wS`. -/
def intervalOverlapEpochWindowsFrom (startNs endNs : Int) (normWs : Array (Int × Int))
    (idx acc : Nat) : Nat :=
  if h : idx < normWs.size then
    let (wS, wE) := normWs[idx]
    if endNs ≤ wS then acc
    else
      let lo := max startNs wS
      let hi := min endNs wE
      let acc' := if lo < hi then acc + (hi - lo).toNat else acc
      intervalOverlapEpochWindowsFrom startNs endNs normWs (idx + 1) acc'
  else acc
termination_by normWs.size - idx

/-- Exact total overlap length (in nanoseconds) between `[startNs, endNs]` and a normalized list
    of valid, pairwise-disjoint UTC epoch-nanosecond windows `normWs` in `O(log W + K)` time
    (where `K` is the number of overlapping windows). Returns `0` when `startNs >= endNs` or no
    window overlaps. -/
def intervalOverlapEpochWindows (startNs endNs : Int) (normWs : Array (Int × Int)) : Nat :=
  if startNs >= endNs then 0
  else
    let idx := findFirstEpochEndGt startNs normWs 0 normWs.size
    intervalOverlapEpochWindowsFrom startNs endNs normWs idx 0

/-- True iff `tNs` lies in any closed relative offset window `[startNs, endNs]`. -/
@[inline] def inOffsetWindows (tNs : Nat) (ws : Array OffsetWindow) : Bool :=
  ws.any fun w => decide (w.startNs ≤ tNs) && decide (tNs ≤ w.endNs)

/-- Binary search for the smallest index `i ∈ [lo, hi)` with `t ≤ ws[i].endNs` (or `hi` if none). -/
def findFirstOffsetEndGe (t : Nat) (ws : Array OffsetWindow) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hMid : mid < ws.size then
      if ws[mid].endNs < t then findFirstOffsetEndGe t ws (mid + 1) hi
      else findFirstOffsetEndGe t ws lo mid
    else lo
  else lo
termination_by hi - lo

/-- `O(log W)` membership test for normalized (valid, sorted, strictly disjoint) relative
    offset windows `normWs`. Provably equivalent to `inOffsetWindows` on
    `normalizeOffsetWindows ws`. -/
@[inline] def inSortedOffsetWindows (tNs : Nat) (normWs : Array OffsetWindow) : Bool :=
  let idx := findFirstOffsetEndGe tNs normWs 0 normWs.size
  if h : idx < normWs.size then
    decide (normWs[idx].startNs ≤ tNs) && decide (tNs ≤ normWs[idx].endNs)
  else false

/-- Helper coalescing consecutive sorted disjoint offset windows whose gap is `< minGapNs`. -/
def coalesceSmallGapListAux (minGapNs : Nat) (cur : OffsetWindow) :
    List OffsetWindow → List OffsetWindow
  | [] => [cur]
  | w :: rest =>
    if w.startNs < cur.endNs + minGapNs then
      coalesceSmallGapListAux minGapNs { startNs := cur.startNs, endNs := max cur.endNs w.endNs } rest
    else
      cur :: coalesceSmallGapListAux minGapNs w rest

/-- Coalesce consecutive sorted disjoint offset windows separated by strictly less than `minGapNs`. -/
def coalesceSmallGapList (minGapNs : Nat) : List OffsetWindow → List OffsetWindow
  | []        => []
  | w :: rest => coalesceSmallGapListAux minGapNs w rest

/-- Linear-pass merge of sorted disjoint offset windows, splitting to a new span only at indices
    `idx` where `splits.getD idx false` is `true` and at most `remSplits` times. -/
def mergeBySplitsAux (splits : Array Bool) (idx remSplits : Nat) (cur : OffsetWindow) :
    List OffsetWindow → List OffsetWindow
  | [] => [cur]
  | w :: rest =>
    if remSplits > 0 && splits.getD idx false then
      cur :: mergeBySplitsAux splits (idx + 1) (remSplits - 1) w rest
    else
      mergeBySplitsAux splits (idx + 1) remSplits
        { startNs := cur.startNs, endNs := max cur.endNs w.endNs } rest

/-- Select the `max 1 maxWindows - 1` largest inter-window gaps in `O(W log W)` time and merge
    all smaller gaps in a single `O(W)` pass until at most `max 1 maxWindows` spans remain. -/
def capOffsetWindows (maxWindows : Nat) (ws : Array OffsetWindow) : Array OffsetWindow :=
  let cap := max 1 maxWindows
  if ws.size ≤ cap then ws
  else
    let nGaps := ws.size - 1
    let gaps : Array (Nat × Nat) := (Array.range nGaps).map fun k =>
      let g := if h : k + 1 < ws.size then ws[k + 1].startNs - ws[k].endNs else 0
      (g, k)
    let sortedGaps := gaps.qsort fun a b =>
      if a.1 != b.1 then a.1 > b.1 else a.2 > b.2
    let keepSplits := min (cap - 1) sortedGaps.size
    let splits : Array Bool := Id.run do
      let mut arr := Array.replicate nGaps false
      for i in 0...<keepSplits do
        if hi : i < sortedGaps.size then
          let k := (sortedGaps[i]'hi).2
          if hk : k < arr.size then
            arr := arr.set k true hk
      return arr
    match ws.toList with
    | []        => #[]
    | w :: rest => (mergeBySplitsAux splits 0 (cap - 1) w rest).toArray

/-- Coalesce normalized offset windows for `xctrace show --time-start ... --time-end ...` so
    per-iteration `[READY, DONE]` signals never spawn unbounded `xctrace` subprocesses:
    first bridges sub-sampling-interval gaps (`< minGapNs`, default 1 ms), then merges
    smallest remaining gaps in `O(W log W)` time until at most `max 1 maxWindows` (default 32)
    spans remain. Returns `(spans, bridgedGaps)` where `bridgedGaps` is `true` iff any gaps
    between normalized input windows were bridged (`spans.size < (normalizeOffsetWindows ws).size`). -/
def coalesceOffsetWindowsForXctrace (ws : Array OffsetWindow)
    (minGapNs : Nat := 1_000_000) (maxWindows : Nat := 32) : Array OffsetWindow × Bool :=
  let norm := normalizeOffsetWindows ws
  let step1 := (coalesceSmallGapList minGapNs norm.toList).toArray
  let step2 := capOffsetWindows maxWindows step1
  (step2, step2.size < norm.size)

/-- Convert UTC epoch-nanosecond windows into clamped, normalized relative offset windows
    anchored at `originEpochNs`, optionally capped at `maxDurationNs?`. -/
def epochWindowsToOffsetWindows (originEpochNs : Int) (ws : Array (Int × Int))
    (maxDurationNs? : Option Nat := none) : Array OffsetWindow :=
  let mapped := ws.filterMap fun (s, e) =>
    if s > e || e < originEpochNs then none
    else
      let lo : Nat := if s <= originEpochNs then 0 else (s - originEpochNs).toNat
      let hi0 : Nat := (e - originEpochNs).toNat
      let hi : Nat := match maxDurationNs? with
        | some cap => min hi0 cap
        | none     => hi0
      if lo <= hi then some { startNs := lo, endNs := hi } else none
  normalizeOffsetWindows mapped

end

/-- Extract normalized UTC epoch-nanosecond intervals from captured `TimingWindow`s (`none` if empty). -/
public def TimingWindow.toEpochIntervals? (ws : Array TimingWindow) : Option (Array (Int × Int)) :=
  if ws.isEmpty then none
  else
    let norm := normalizeEpochWindows (ws.map fun w => (w.startEpochNs, w.endEpochNs))
    if norm.isEmpty then none else some norm

/-- Extract normalized monotonic offset windows from captured `TimingWindow`s (`none` if empty). -/
public def TimingWindow.toMonoOffsetWindows? (ws : Array TimingWindow) : Option (Array OffsetWindow) :=
  if ws.isEmpty then none
  else
    let norm := normalizeOffsetWindows (ws.map fun w => { startNs := w.startMonoNs, endNs := w.endMonoNs })
    if norm.isEmpty then none else some norm

/-! ### Apple `xctrace export --toc` XML Metadata Parsing -/

def isXmlTagWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Scan all `<tag>...</tag>` (or `<tag attr="...">...</tag>`) elements in `xml`, returning the
    first non-empty inner text accepted by `parse`. Exact tag-name boundary matching avoids
    matching prefix tags such as `<duration-unit>` when searching for `duration`. -/
public def findXmlTagParsed? (xml tag : String) (parse : String → Option α) : Option α :=
  match xml.splitOn s!"<{tag}" with
  | [] | [_] => none
  | _ :: cands =>
    let closeTag := s!"</{tag}>"
    cands.findSome? fun rest =>
      let afterOpen? : Option String :=
        if rest.startsWith ">" then
          some (rest.drop 1).copy
        else if rest.toSlice.front?.any isXmlTagWs then
          match rest.splitOn ">" with
          | attrs :: afterGt :: more =>
            if attrs.trimAsciiEnd.endsWith "/" then none
            else some (String.intercalate ">" (afterGt :: more))
          | _ => none
        else none
      afterOpen?.bind fun after =>
        match after.splitOn closeTag with
        | inner :: _ :: _ =>
          let t := inner.trimAscii
          if t.isEmpty then none else parse t.copy
        | _ => none

/-- Extract `<start-date>...</start-date>` from `xctrace export --toc` XML as UTC epoch nanoseconds. -/
public def parseXctraceTocStartEpochNs? (tocXml : String) : Option Int :=
  findXmlTagParsed? tocXml "start-date" parseIso8601EpochNs?

/-- Extract `<duration>...</duration>` (decimal seconds) from `xctrace export --toc` XML as exact
    integer nanoseconds. -/
public def parseXctraceTocDurationNs? (tocXml : String) : Option Nat :=
  findXmlTagParsed? tocXml "duration" parseDecimalSecondsToNs?

/-! ### IO Steady-State Timing FIFO Monitor -/

/-- Current UTC wall-clock timestamp in nanoseconds since the Unix epoch. -/
public def epochNanosNow : IO Int := do
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val

@[expose] public section

/-- Bounded-memory raw-byte parser state for newline-delimited `[READY, DONE]` timing signals
    read directly from a POSIX FIFO (zero shell subprocesses). Enforces a 64-byte raw line cap,
    embedded NUL (`0x00`) rejection, strict at-most-one trailing `\r` (`0x0d`) stripping
    (matching RFC `\r\n` / `\n`, stricter than `lean-process`'s `process_shim.c` which strips
    runs of trailing `\r`s), and no emission of unterminated EOF fragments. -/
structure TimingLineState where
  buf      : ByteArray := ByteArray.empty
  overflow : Bool := false
  hasNul   : Bool := false
  deriving Inhabited

/-- Decode a single raw timing line payload (excluding the terminating `\n`), rejecting lines
    longer than 64 bytes or containing embedded NUL (`0x00`) bytes, stripping at most one
    trailing `\r` (`0x0d`), and decoding valid UTF-8. -/
def parseRawTimingLine? (bs : ByteArray) : Option String :=
  if bs.size > 64 || bs.data.any (· == 0) then none
  else
    let trimmed :=
      if h : bs.size > 0 then
        if bs[bs.size - 1]'(by omega) == 0x0d then bs.extract 0 (bs.size - 1)
        else bs
      else bs
    String.fromUTF8? trimmed

/-- Feed one raw byte into `TimingLineState`, emitting `some tok` only upon `\n` (`0x0a`) when
    the line remained within 64 raw bytes, contained no NUL byte, and decoded as valid UTF-8. -/
def TimingLineState.feedByte (st : TimingLineState) (b : UInt8) :
    TimingLineState × Option String :=
  if b == 0x0a then
    let tok? := if st.overflow || st.hasNul then none else parseRawTimingLine? st.buf
    ({}, tok?)
  else if b == 0x00 then
    ({ st with buf := ByteArray.empty, hasNul := true }, none)
  else if st.overflow || st.hasNul then
    (st, none)
  else if st.buf.size >= 64 then
    ({ st with buf := ByteArray.empty, overflow := true }, none)
  else
    ({ st with buf := st.buf.push b }, none)

end

/-- Feed a chunk of raw bytes into `TimingLineState`, returning the updated state and all
    completed decoded lines (any unterminated trailing bytes remain buffered, never emitted). -/
public def TimingLineState.feedBytes (st : TimingLineState) (bs : ByteArray) :
    TimingLineState × Array String := Id.run do
  let mut cur := st
  let mut out : Array String := #[]
  for b in bs.data do
    let (next, tok?) := cur.feedByte b
    cur := next
    if let some tok := tok? then
      out := out.push tok
  return (cur, out)

/-- Guard a UTC wall-clock observation `obsEpoch` (sampled at monotonic time `obsMono`) against
    NTP clock steps relative to the spawn anchor `(spawnMono, spawnEpoch)`. When wall time
    diverges from elapsed monotonic time by more than 50 ms (`50_000_000` ns), fall back to
    the monotonic projection `spawnEpoch + (obsMono - spawnMono)`. -/
@[expose] public def driftCorrectEpoch (spawnMono : Nat) (spawnEpoch : Int) (obsMono : Nat) (obsEpoch : Int) : Int :=
  let monoDelta : Int := if obsMono >= spawnMono then Int.ofNat (obsMono - spawnMono) else 0
  let wallDelta : Int := obsEpoch - spawnEpoch
  let diff : Nat := (wallDelta - monoDelta).natAbs
  if diff > 50_000_000 then spawnEpoch + monoDelta
  else obsEpoch

/-- Close an active timing window while guarding against backward NTP wall-clock steps: if
    `endEpoch < startEpoch`, synthesize `endEpoch := startEpoch + elapsedMono` so the steady-state
    window never collapses to zero duration. -/
@[expose] public def closeTimingWindow (startEpoch : Int) (startMono : Nat) (endEpoch : Int) (endMono : Nat) :
    TimingWindow :=
  let effEndMono := max startMono endMono
  let elapsedMono := effEndMono - startMono
  let effEndEpoch :=
    if endEpoch < startEpoch then startEpoch + Int.ofNat elapsedMono
    else endEpoch
  { startEpochNs := startEpoch, endEpochNs := effEndEpoch,
    startMonoNs := startMono, endMonoNs := effEndMono }

def waitTaskUpToMs {α : Type} (t : Task α) (timeoutMs : Nat) : BaseIO Unit := do
  if ← IO.hasFinished t then return ()
  let timer ← match ← (Std.Internal.UV.Timer.mk timeoutMs.toUInt64 false).toBaseIO with
    | .ok tm   => pure tm
    | .error _ => return ()
  try
    match ← timer.nextResult.toBaseIO with
    | .error _ => pure ()
    | .ok p =>
      let tDone : Task Unit := t.map (sync := true) (fun _ => ())
      let tOut  : Task Unit := p.result?.map (sync := true) (fun _ => ())
      discard <| IO.waitAny [tDone, tOut]
  finally
    discard <| timer.stop.toBaseIO

structure TimingFifoState where
  opened     : Bool := false
  exiting    : Bool := false
  cancelled  : Bool := false
  bytesRead  : Nat  := 0
  active     : Bool := false
  startEpoch : Int  := 0
  startMono  : Nat  := 0
  windows    : Array TimingWindow := #[]

/-- Canonical state transition for a decoded `READY` / `DONE` timing signal at
    `(obsMono, obsEpoch)`, ignoring duplicate `READY` while active and stray `DONE` while
    inactive. After `cancelled = true`, rejects new `READY` windows while still allowing an
    already-buffered `DONE` to close an active window cleanly. -/
def TimingFifoState.applySignal (st : TimingFifoState) (tok : String)
    (obsMono : Nat) (obsEpoch : Int) : TimingFifoState :=
  if tok == "READY" then
    if !st.cancelled && !st.active then
      { st with active := true, startEpoch := obsEpoch, startMono := obsMono }
    else st
  else if tok == "DONE" && st.active then
    { st with
      active  := false
      windows := st.windows.push (closeTimingWindow st.startEpoch st.startMono obsEpoch obsMono) }
  else st

/-- Close an active `[READY, ...)` timing window at `(endMono, endEpoch)` (writer EOF or finish). -/
def TimingFifoState.closeActive (st : TimingFifoState)
    (endMono : Nat) (endEpoch : Int) : TimingFifoState :=
  if !st.active then st
  else
    { st with
      active  := false
      windows := st.windows.push (closeTimingWindow st.startEpoch st.startMono endEpoch endMono) }

/-- Read a single byte from `h`, retrying transparently on `EINTR` so signal delivery never
    closes the FIFO reader early or triggers `EPIPE`/`SIGPIPE` in the writer.
    Note: Lean's `IO.FS.Handle.read` wraps C stdio `fread(buf, 1, n, fp)` on a fully-buffered
    `FILE*`. Calling `h.read n` with `n > 1` on a pipe/FIFO blocks until `n` bytes accumulate
    or EOF (destroying real-time `READY`/`DONE` timestamps), whereas `h.read 1` pulls from C
    stdio's internal userspace buffer (one kernel `read()` per burst) and returns immediately. -/
def readOneByteRetryEintr (h : IO.FS.Handle) : IO ByteArray := do
  while true do
    try
      return (← h.read 1)
    catch
    | .interrupted .. => continue
    | _               => return ByteArray.empty
  return ByteArray.empty

/-- Handle to a live `[READY, DONE]` timing FIFO monitor spawned by `withTimingFifo`. -/
public structure TimingFifoHandle where private mk ::
  fifoPath : String
  private finishFn : Bool → IO (Array TimingWindow)

/-- Wrap `cmdArgv` with a POSIX `/bin/sh` exec shim that opens `fifoPath` on fd 3, exports
    `MEL_TIMING_FD=3`, optionally redirects stdin from `redirectStdin?` before opening the FIFO
    (so unreadable stdin fails fast without blocking on FIFO open), and `exec`s `cmdArgv`
    in-place (preserving PID for external profilers and exiting 127 if `cmdArgv` is empty).
    Required because `lean-process`'s `execArgv` closes all fds >= 3 unless single-shot
    `phaseTiming` is enabled (which only tracks the first `READY`/`DONE` scalar duration, not
    repeatable UTC/monotonic window arrays), and Apple `xctrace` launches targets via XPC where
    parent fds are not inherited.
    Avoids unconditional `exec --` because POSIX `dash` (Linux `/bin/sh`) does not parse `--`
    on `exec` and tries to execute a binary named `--`; hyphen-prefixed `cmdArgv[0]` still uses
    `exec --` so `bash` (`/bin/sh` on macOS) cannot interpret it as an `exec` option. -/
public def TimingFifoHandle.wrapArgv (h : TimingFifoHandle) (cmdArgv : Array String)
    (redirectStdin? : Option String := none) : Array String :=
  match redirectStdin? with
  | none =>
    #["/bin/sh", "-c",
      "exec 3>\"$1\"; export MEL_TIMING_FD=3; shift; [ $# -gt 0 ] || exit 127; case \"$1\" in -*) exec -- \"$@\" ;; *) exec \"$@\" ;; esac",
      "_", h.fifoPath] ++ cmdArgv
  | some stdinPath =>
    #["/bin/sh", "-c",
      "exec < \"$2\"; exec 3>\"$1\"; export MEL_TIMING_FD=3; shift 2; [ $# -gt 0 ] || exit 127; case \"$1\" in -*) exec -- \"$@\" ;; *) exec \"$@\" ;; esac",
      "_", h.fifoPath, stdinPath] ++ cmdArgv

/-- Idempotently finalize the timing FIFO monitor and return all observed `[READY, DONE]` windows.
    When `childSucceeded` is `true`, waits up to 500 ms (via libuv timer, zero busy-spin) for
    buffered lines to flush on writer EOF before snapshotting under the mutex. -/
public def TimingFifoHandle.finish (h : TimingFifoHandle) (childSucceeded : Bool := true) :
    IO (Array TimingWindow) :=
  h.finishFn childSucceeded

/-- Bracket `k` with a mode-`0600` POSIX FIFO and a direct in-process raw-byte reader task
    (zero `/bin/sh` reader or unblock subprocesses) capturing NTP-drift-guarded UTC epoch +
    monotonic timestamps for every newline-terminated `READY`/`DONE` pair written to
    `MEL_TIMING_FD`. Uses in-process `O_RDWR` open-only unblock for pending `open(O_RDONLY)`
    and guarded NUL wake-byte delivery (only when `readerTask` is open, non-exiting, and
    quiescent on `bytesRead` so a full FIFO can never block `write`) to cleanly reap the
    `.dedicated` thread even if a stray grandchild keeps fd 3 open, and removes the FIFO file
    in `finally`. -/
public def withTimingFifo (tmpAbs : System.FilePath) (k : TimingFifoHandle → IO α) :
    IO (Except String α) := do
  let fifoPath := (tmpAbs / "mel_timing.fifo").toString
  if (← lstatType? ⟨fifoPath⟩).isSome then
    try IO.FS.removeFile ⟨fifoPath⟩ catch _ => pure ()
  -- Lean stdlib and `lean-process` do not expose `mkfifo(2)`; create mode-0600 FIFO once.
  let mk ← Process.execArgv #["mkfifo", "-m", "0600", "--", fifoPath] {
    timeoutMs    := some 5000
    preferPCores := false
  }
  if !mk.succeeded then
    return .error s!"mkfifo '{fifoPath}' failed {mk.errSummary}"
  let spawnMono ← IO.monoNanosNow
  let spawnEpoch ← epochNanosNow
  let nowGuarded : IO (Nat × Int) := do
    let m ← IO.monoNanosNow
    let eRaw ← epochNanosNow
    return (m, driftCorrectEpoch spawnMono spawnEpoch m eRaw)
  let stateMu ← Std.Mutex.new ({} : TimingFifoState)
  let readerTask ← IO.asTask (prio := .dedicated) do
    try
      if ← stateMu.atomically (return (← get).cancelled) then return ()
      let h ← try IO.FS.Handle.mk ⟨fifoPath⟩ .read catch _ => return ()
      let wasCancelled ← stateMu.atomically do
        let st ← get
        set { st with opened := true }
        return st.cancelled
      if wasCancelled then return ()
      let mut parser : TimingLineState := {}
      while true do
        let b ← readOneByteRetryEintr h
        if hNonEmpty : 0 < b.size then
          let byte := b[0]'hNonEmpty
          let isCancelled ← stateMu.atomically do
            let st ← get
            set { st with bytesRead := st.bytesRead + 1 }
            return st.cancelled
          -- Break before `feedByte` only on the explicit NUL wake sentinel or overflow spam;
          -- let `0x0a` feed through so an already-buffered `DONE\n` closes any active window.
          if isCancelled && (byte == 0x00 || parser.overflow) then
            break
          let (nextParser, tok?) := parser.feedByte byte
          parser := nextParser
          if let some tok := tok? then
            if tok == "READY" || tok == "DONE" then
              let (obsMono, obsEpoch) ← nowGuarded
              stateMu.atomically (modify fun st => st.applySignal tok obsMono obsEpoch)
          if byte == 0x0a then
            if isCancelled || (← stateMu.atomically (return (← get).cancelled)) then
              break
        else
          let (endMono, endEpoch) ← nowGuarded
          stateMu.atomically (modify fun st => st.closeActive endMono endEpoch)
          break
    finally
      stateMu.atomically (modify fun st => { st with exiting := true })
  let finishedRef ← IO.mkRef (none : Option (Array TimingWindow))
  let finishFn (childSucceeded : Bool) : IO (Array TimingWindow) := do
    if let some cached := ← finishedRef.get then
      return cached
    if childSucceeded then
      waitTaskUpToMs readerTask 500
    stateMu.atomically (modify fun st => { st with cancelled := true })
    -- In-process `O_RDWR` wake-up (zero `/bin/sh` spawns):
    -- (1) If `readerTask` has not finished `open(O_RDONLY)`, opening & closing `.readWrite`
    --     without writing any byte unblocks `open` safely with zero full-pipe write risk.
    -- (2) If `readerTask` is open and not exiting, wait 50 ms first and only write a `0x00`
    --     wake byte if `bytesRead` did not advance (proving `readerTask` is blocked in
    --     `read(2)` on an empty FIFO held open by a stray grandchild, never a full FIFO).
    for wakeWaitMs in [50, 100, 150] do
      if ← IO.hasFinished readerTask then break
      let (wasOpened, isExiting, bytesBefore) ← stateMu.atomically do
        let st ← get
        return (st.opened, st.exiting, st.bytesRead)
      if isExiting then
        waitTaskUpToMs readerTask wakeWaitMs
        continue
      if !wasOpened then
        try IO.FS.withFile ⟨fifoPath⟩ .readWrite fun _ => pure () catch _ => pure ()
        waitTaskUpToMs readerTask wakeWaitMs
        continue
      waitTaskUpToMs readerTask 50
      if ← IO.hasFinished readerTask then break
      let (isExitingNow, bytesAfter) ← stateMu.atomically do
        let st ← get
        return (st.exiting, st.bytesRead)
      if !isExitingNow && bytesAfter == bytesBefore then
        try
          IO.FS.withFile ⟨fifoPath⟩ .readWrite fun uh => do
            uh.write (ByteArray.mk #[0x00])
            uh.flush
        catch _ => pure ()
      waitTaskUpToMs readerTask wakeWaitMs
    if ← IO.hasFinished readerTask then
      discard <| IO.wait readerTask
    let (endMono, endEpoch) ← nowGuarded
    let ws ← stateMu.atomically do
      let st := (← get).closeActive endMono endEpoch
      set st
      return st.windows
    finishedRef.set (some ws)
    return ws
  let handle : TimingFifoHandle := { fifoPath, finishFn }
  try
    let res ← k handle
    return .ok res
  finally
    if (← finishedRef.get).isNone then
      discard <| finishFn false
    if (← lstatType? ⟨fifoPath⟩).isSome then
      try IO.FS.removeFile ⟨fifoPath⟩ catch _ => pure ()

/-- Execute a command via `execTimed`, optionally wrapped with a `[READY, DONE]` timing FIFO
    monitor (`withTimingFifo`). `buildArgv` receives `some fifo` when `useFifo = true` and `none`
    otherwise. -/
public def execTimedMaybeFifo (tmpAbs : System.FilePath) (useFifo : Bool)
    (buildArgv : Option TimingFifoHandle → Array String)
    (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (minStackBytes : Nat := 0) (stdinFile? : Option String := none) :
    IO (Except String (ExecResult × Array TimingWindow)) := do
  if useFifo then
    withTimingFifo tmpAbs fun fifo => do
      let r ← execTimed (buildArgv (some fifo)) cwd timeoutMs env unsetEnv
        (minStackBytes := minStackBytes) (stdinFile? := stdinFile?)
      let ws ← fifo.finish r.succeeded
      return (r, ws)
  else
    let r ← execTimed (buildArgv none) cwd timeoutMs env unsetEnv
      (minStackBytes := minStackBytes) (stdinFile? := stdinFile?)
    return .ok (r, #[])

end Melpomene.ProfileTiming
