import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Zip.Native.Gzip
import Melpomene.Exec
import Melpomene.ProfileTiming
import Melpomene.ProfileCore

namespace Melpomene.Profile

open Lean Melpomene.Exec Melpomene.ProfileTiming

/-!
# Profile Format Importers, Sidecar Resolution, Tool Discovery & Symbol Demangling

Imports folded stacks (`a;b;c 42`), Firefox Profiler / `samply` JSON (with `.syms.json`
presymbolication sidecars), Linux `perf script`, Apple `xctrace show` JSON, and JDK Flight
Recorder (`.jfr` binary & `jfr print --json`), with optional `[READY, DONE]` steady-state
window filtering, in-process `.gz` decompression, and chunked symbol demangling (`c++filt`,
`llvm-cxxfilt`, versioned `llvm-cxxfilt-*`, and `rustfilt`).
-/

def importFoldedStacks (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : ProfileIR := Id.run do
  let mut b : CctBuilder := {}
  for raw in text.splitOn "\n" do
    let lineSlice := raw.trimAscii
    if lineSlice.isEmpty then continue
    let parts := lineSlice.copy.splitOn " "
    match parts.reverse with
    | cntStr :: revStack =>
      match cntStr.toNat? with
      | none => pure ()
      | some cnt =>
        let stackStr := String.intercalate " " revStack.reverse
        let frames := (stackStr.splitOn ";").filter (!·.isEmpty) |>.map fun nm =>
          (nm, none, none, isOwnedFn nm none)
        b := b.addPath frames (cnt * nsPerSample)
    | _ => pure ()
  return b.toIR

private def jField? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => kvs.get? k
  | _        => none

@[inline] private def jArr (j : Option Json) : Array Json :=
  match j with | some (.arr a) => a | _ => #[]

@[inline] private def jNat? (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa >= 0 then some n.mantissa.natAbs else none
  | _      => none

@[inline] private def jStr? (j : Json) : Option String :=
  match j with
  | .str s => some s
  | _      => none

private def jFloat? (j : Json) : Option Float :=
  match j with
  | .num n =>
    let f := n.toFloat
    if f.isFinite then some f else none
  | _ => none

/-- Largest integer `k` for which `k + 0.5` is exactly representable in IEEE-754 double (`2^52 - 1`). -/
private def maxExactHalfUpNat : Nat := 4503599627370495

private def scaledFloatToNs (scaled : Float) : Nat :=
  if !scaled.isFinite || scaled < 1.0 then 0
  else if scaled >= Float.ofNat (UInt64.size - 1) then UInt64.size - 1
  else scaled.toUInt64.toNat

private def jsonNumWeightSlowToNs (n : JsonNumber) (nsPerUnit : Float) : Nat :=
  let wUnits := n.toFloat
  if !wUnits.isFinite || wUnits <= 0.0 then 0
  else scaledFloatToNs (wUnits * nsPerUnit + 0.5)

/-- Convert a Firefox Profiler sample weight JSON value to integer nanoseconds, taking a
    zero-allocation integer fast path whenever `unitNs > 0` is exact and `w ≤ maxExactW`
    (so `w * unitNs + 0.5 ≤ 2^52 - 0.5` is exact in IEEE-754 double). -/
@[inline] private def sampleWeightToNs (v : Json) (nsPerUnit : Float) (unitNs maxExactW : Nat) : Nat :=
  match v with
  | .num n =>
    if n.exponent == 0 then
      if n.mantissa <= 0 then 0
      else
        let w := n.mantissa.natAbs
        if unitNs > 0 && w <= maxExactW then w * unitNs
        else jsonNumWeightSlowToNs n nsPerUnit
    else jsonNumWeightSlowToNs n nsPerUnit
  | _ => 0

/-- Walk parent links from `startIdx` up to the nearest cached CCT node, breaking immediately on
    cycles via `seenStamp`. Returns `(pendingRootToLeaf, baseCct, seenStamp')`. -/
@[inline] private def collectUnmemoizedChain (parentOf : Nat → Option Nat)
    (nodeCct : Array (Option Nat)) (seenStamp : Array Nat) (startIdx : Nat) :
    List Nat × Nat × Array Nat := Id.run do
  let n := min nodeCct.size seenStamp.size
  let stamp := startIdx + 1
  let mut stamps := seenStamp
  let mut pending : List Nat := []
  let mut cur? : Option Nat := some startIdx
  let mut baseCct : Nat := 0
  let mut fuel : Nat := min 4096 (n + 1)
  while fuel > 0 do
    fuel := fuel - 1
    let some i := cur? | break
    if i >= n then break
    match nodeCct[i]! with
    | some cached => baseCct := cached; break
    | none =>
      if stamps[i]! == stamp then break
      stamps := stamps.set! i stamp
      pending := i :: pending
      cur? := parentOf i
  return (pending, baseCct, stamps)

/-- Normalize Breakpad / debug / code IDs by stripping dashes and lowercasing ASCII. -/
private def normDebugId (s : String) : String :=
  String.ofList <| s.toList.filterMap fun c =>
    if c == '-' then none else some c.toLower

/-- Per-symbol RVA range entry from a `.syms.json` sidecar.
    `frames` follows `samply` / `wholesym` order (innermost inlinee first, outermost caller last). -/
structure SymsEntry where
  rva    : Nat
  size   : Option Nat := none
  symbol : String
  frames : List ResolvedFrame := []
  deriving Repr, BEq, Inhabited

/-- Per-library RVA symbol table from a `.syms.json` sidecar (`entries` sorted by unique `rva` asc).
    `knownAddresses` maps exact RVAs to `some entry` or explicit negative `none` (`[rva, null]`). -/
structure LibSyms where
  debugIdNorm    : String
  codeIdNorm     : String
  entries        : Array SymsEntry
  knownAddresses : Std.HashMap Nat (Option SymsEntry)
  deriving Inhabited

/-- Parsed `samply` `--unstable-presymbolicate` `.syms.json` sidecar with `O(1)` lookup indices. -/
structure SymsSidecar where
  libs       : Array LibSyms
  byDebugKey : Std.HashMap (String × String) Nat := {}
  byCodeId   : Std.HashMap String Nat := {}
  byDebugId  : Std.HashMap String Nat := {}
  byName     : Std.HashMap String Nat := {}

/-- Parse a `samply` `.syms.json` sidecar using `Lean.Data.Json`. -/
def parseSymsJson (text : String) : Except String SymsSidecar := do
  let root ← Json.parse text
  let some (.arr dataArr) := jField? root "data"
    | throw "syms.json missing 'data' array"
  let strTbl := (jArr (jField? root "string_table")).map fun v => (jStr? v).getD ""
  let resolveStr (j : Option Json) : Option String :=
    match j with
    | some (.str s) => if s.isEmpty then none else some s
    | some v        => (jNat? v).bind fun i => (strTbl[i]?).filter (!·.isEmpty)
    | none          => none
  let parseFrames (j : Option Json) : List ResolvedFrame :=
    (jArr j).toList.filterMap fun fr =>
      match resolveStr (jField? fr "function") with
      | none      => none
      | some fnNm =>
        let fileOpt := resolveStr (jField? fr "file")
        let lineOpt := jField? fr "line" >>= jNat?
        some (fnNm, fileOpt, lineOpt)
  let mut outLibs : Array LibSyms := #[]
  let mut byDebugKey : Std.HashMap (String × String) Nat := {}
  let mut byCodeId : Std.HashMap String Nat := {}
  let mut byDebugId : Std.HashMap String Nat := {}
  let mut byName : Std.HashMap String Nat := {}
  for libObj in dataArr do
    let debugName := (jField? libObj "debug_name" >>= jStr?).getD ""
    let debugIdNorm := normDebugId ((jField? libObj "debug_id" >>= jStr?).getD "")
    let codeIdNorm := normDebugId ((jField? libObj "code_id" >>= jStr?).getD "")
    -- Keep 1-to-1 row indices before filtering/sorting so `known_addresses` `[rva, symIdx]` stays aligned.
    let mut rawEntries : Array (Option SymsEntry) := #[]
    for row in jArr (jField? libObj "symbol_table") do
      match jField? row "rva" >>= jNat? with
      | none => rawEntries := rawEntries.push none
      | some rva =>
        let size := jField? row "size" >>= jNat?
        let sym := (resolveStr (jField? row "symbol")).getD s!"0x{String.ofList (Nat.toDigits 16 rva)}"
        let framesJson := jField? row "frames" <|> jField? row "inline_frames"
        let frames := parseFrames framesJson
        rawEntries := rawEntries.push (some { rva, size, symbol := sym, frames })
    let mut known : Std.HashMap Nat (Option SymsEntry) := {}
    for ka in jArr (jField? libObj "known_addresses") do
      match ka with
      | .arr a =>
        if a.size >= 2 then
          if let some rva := jNat? a[0]! then
            match a[1]! with
            | .null => known := known.insert rva none
            | idxJ  =>
              if let some idx := jNat? idxJ then
                if let some e := (rawEntries[idx]?).join then
                  known := known.insert rva (some e)
      | _ => pure ()
    -- Range fallback strips per-address `frames` and collapses duplicate RVAs to the widest extent.
    let mut byRva : Std.HashMap Nat SymsEntry := {}
    for entryOpt in rawEntries do
      let some e := entryOpt | continue
      let outer : SymsEntry := { e with frames := [] }
      match byRva.get? outer.rva with
      | none => byRva := byRva.insert outer.rva outer
      | some prev =>
        if outer.size.getD 0 > prev.size.getD 0 then
          byRva := byRva.insert outer.rva outer
    let sorted := (byRva.toArray.map Prod.snd).qsort (fun a b => a.rva < b.rva)
    let libIdx := outLibs.size
    outLibs := outLibs.push { debugIdNorm, codeIdNorm, entries := sorted, knownAddresses := known }
    if !debugName.isEmpty && !debugIdNorm.isEmpty then
      byDebugKey := byDebugKey.insert (debugName, debugIdNorm) libIdx
    if !codeIdNorm.isEmpty then byCodeId := byCodeId.insert codeIdNorm libIdx
    if !debugIdNorm.isEmpty then byDebugId := byDebugId.insert debugIdNorm libIdx
    if !debugName.isEmpty && !byName.contains debugName then byName := byName.insert debugName libIdx
  return { libs := outLibs, byDebugKey, byCodeId, byDebugId, byName }

/-- Resolve a relative virtual address (RVA) in a per-library symbol table.
    Exact matches in `knownAddresses` preserve inline `frames` and negative caches;
    range fallback over `entries` requires `rva < e.rva + sz` for positive `size` or exact `rva == e.rva`. -/
def LibSyms.lookupRva (lib : LibSyms) (rva : Nat) : Option SymsEntry :=
  match lib.knownAddresses.get? rva with
  | some res => res
  | none =>
    if lib.entries.isEmpty || rva < lib.entries[0]!.rva then none
    else Id.run do
      let mut lo : Nat := 0
      let mut hi : Nat := lib.entries.size
      while lo + 1 < hi do
        let mid := lo + (hi - lo) / 2
        if lib.entries[mid]!.rva <= rva then lo := mid else hi := mid
      let e := lib.entries[lo]!
      match e.size with
      | some sz =>
        if sz > 0 then (if rva < e.rva + sz then return some e else return none)
        else (if rva == e.rva then return some e else return none)
      | none => if rva == e.rva then return some e else return none

private def matchProfileLib (syms : SymsSidecar) (libObj : Json) : Option LibSyms :=
  let debugName := (jField? libObj "debugName" >>= jStr?).getD ""
  let name := (jField? libObj "name" >>= jStr?).getD ""
  let bpId := normDebugId ((jField? libObj "breakpadId" >>= jStr?).getD "")
  let dbgId := normDebugId ((jField? libObj "debugId" >>= jStr?).getD "")
  let idNorm := if !bpId.isEmpty then bpId else dbgId
  let codeNorm := normDebugId ((jField? libObj "codeId" >>= jStr?).getD "")
  let byIdx (i? : Option Nat) : Option LibSyms := i?.bind fun i => syms.libs[i]?
  let idMatch :=
    (if !debugName.isEmpty && !idNorm.isEmpty then byIdx (syms.byDebugKey.get? (debugName, idNorm)) else none) <|>
    (if !codeNorm.isEmpty then byIdx (syms.byCodeId.get? codeNorm) else none) <|>
    (if !idNorm.isEmpty then byIdx (syms.byDebugId.get? idNorm) else none)
  -- Never match by name when non-empty debug/code IDs disagree (prevents stale sidecar corruption).
  idMatch <|>
    (((if !debugName.isEmpty then byIdx (syms.byName.get? debugName) else none) <|>
      (if !name.isEmpty then byIdx (syms.byName.get? name) else none)).filter fun ls =>
        (idNorm.isEmpty || ls.debugIdNorm.isEmpty) && (codeNorm.isEmpty || ls.codeIdNorm.isEmpty))

private def tableField? (th : Json) (shared? : Option Json) (k : String) : Option Json :=
  jField? th k <|> (shared? >>= (jField? · k))

private def isHexPlaceholder (s : String) : Bool :=
  s.startsWith "0x" && s.length > 2

@[inline] private def jNum? (j : Json) : Option JsonNumber :=
  match j with
  | .num n => some n
  | _      => none

/-- Convert a sub-second SI time unit string (`ns`, `us`/`µs`/`μs`, `ms`) to exact nanoseconds. -/
private def subsecTimeUnitToNs? : String → Option Nat
  | "ns"               => some 1
  | "us" | "µs" | "μs" => some 1_000
  | "ms"               => some 1_000_000
  | _                  => none

private def firefoxMetaStartEpochNs? (root : Json) : Option Int :=
  match jField? root "meta" >>= (jField? · "startTime") >>= jNum? with
  | none   => none
  | some n =>
    match jsonMsToEpochNs? n with
    | some t => if t > 0 then some t else none
    | none   => none

private def hasAnyValidMsNum (arr : Array Json) : Bool :=
  arr.any fun v => (jNum? v >>= jsonMsToEpochNs?).isSome

/-- True iff `root` has a positive `meta.startTime` and every thread containing samples provides
    aligned `samples.time` or `samples.timeDeltas` containing at least one valid numeric timestamp
    (or `threads` is empty with `meta.startTime`). -/
def firefoxJsonHasSampleTimestamps (root : Json) : Bool :=
  if (firefoxMetaStartEpochNs? root).isNone then false
  else
    match jField? root "threads" with
    | some (.arr threads) =>
      if threads.isEmpty then true
      else
        threads.all fun th =>
          let samples := jField? th "samples"
          let nSamples := (jArr (samples >>= (jField? · "stack"))).size
          if nSamples == 0 then true
          else
            let times := jArr (samples >>= (jField? · "time"))
            let deltas := jArr (samples >>= (jField? · "timeDeltas"))
            (times.size == nSamples && hasAnyValidMsNum times) ||
            (deltas.size == nSamples && hasAnyValidMsNum deltas)
    | _ => false

def importFirefoxProfilerJsonValue (root : Json)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (syms? : Option SymsSidecar := none)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String ProfileIR := do
  let rawInterval := (jField? root "meta" >>= (jField? · "interval") >>= jFloat?).getD 1.0
  let intervalMs := if rawInterval > 0.0 && rawInterval.isFinite then rawInterval else 1.0
  if event == .lock then
    throw "Firefox Profiler JSON does not support --profile-event lock (only cpu, wall, or byte-weighted alloc profiles are supported)"
  let some threadsVal := jField? root "threads"
    | throw "Firefox Profiler JSON has no threads"
  let .arr threads := threadsVal
    | throw "Firefox Profiler JSON 'threads' must be an array"
  if threads.isEmpty then
    -- Zero-sample profiler exports (e.g. CPython 3.15 Tachyon `GeckoCollector` when a short
    -- `[READY, DONE]` window finishes within one sampling interval) emit `"threads": []` with `"meta"`.
    if (jField? root "meta").isSome then
      return emptyProfileIR
    throw "Firefox Profiler JSON has no threads"
  let hasAnyNonEmptySamples := threads.any fun th =>
    !(jArr (jField? th "samples" >>= (jField? · "stack"))).isEmpty
  if hasAnyNonEmptySamples then
    if event == .alloc then
      let hasBytesThread := threads.any fun th =>
        let s := jField? th "samples"
        !(jArr (s >>= (jField? · "stack"))).isEmpty &&
        (s >>= (jField? · "weightType") >>= jStr?).getD "samples" == "bytes"
      if !hasBytesThread then
        throw "Firefox Profiler JSON has no byte-weighted allocation threads (weightType='bytes') for --profile-event alloc"
    else if event == .wall then
      let allBytesThreads := threads.all fun th =>
        let s := jField? th "samples"
        (jArr (s >>= (jField? · "stack"))).isEmpty ||
        (s >>= (jField? · "weightType") >>= jStr?).getD "samples" == "bytes"
      if allBytesThreads then
        throw "Firefox Profiler JSON contains only byte-weighted samples (use --profile-event alloc)"
  let normWs? := epochWindows?.map normalizeEpochWindows
  let startEpochNs? := firefoxMetaStartEpochNs? root
  let cpuDeltaUnitStr? : Option String :=
    jField? root "meta" >>= (jField? · "sampleUnits") >>= (jField? · "threadCPUDelta") >>= jStr?
  let hasCpuDeltaUnit : Bool := cpuDeltaUnitStr?.any (!·.trimAscii.isEmpty)
  let cpuDeltaUnitNs? : Option Nat := cpuDeltaUnitStr?.bind subsecTimeUnitToNs?
  let anyThreadHasCpuDelta : Bool := threads.any fun th =>
    let s := jField? th "samples"
    let stks := jArr (s >>= (jField? · "stack"))
    let cds := jArr (s >>= (jField? · "threadCPUDelta"))
    cds.size == stks.size && cds.any fun v =>
      match v with | .num cn => cn.mantissa > 0 | _ => false
  let matchedLibs : Array (Option LibSyms) := match syms? with
    | none      => #[]
    | some syms => (jArr (jField? root "libs")).map (matchProfileLib syms)
  let shared? := jField? root "shared"
  let sharedStrs := (jArr (shared? >>= (jField? · "stringArray"))).map fun v => (jStr? v).getD ""
  let sharedSourceFiles := jArr (shared? >>= (jField? · "sources") >>= (jField? · "filename"))
  let mut b : CctBuilder := {}
  for th in threads do
    let samples := jField? th "samples"
    let weightType := (samples >>= (jField? · "weightType") >>= jStr?).getD "samples"
    if (event == .alloc && weightType != "bytes") || (event == .wall && weightType == "bytes") then
      continue
    let thStrs := (jArr (jField? th "stringArray")).map fun v => (jStr? v).getD ""
    let strs := if thStrs.isEmpty then sharedStrs else thStrs
    let thSourceFiles := jArr (jField? th "sources" >>= (jField? · "filename"))
    let sourceFiles := if thSourceFiles.isEmpty then sharedSourceFiles else thSourceFiles
    let resLibs := jArr (tableField? th shared? "resourceTable" >>= (jField? · "lib"))
    let nativeSyms := tableField? th shared? "nativeSymbols"
    let nativeSymLibs := jArr (nativeSyms >>= (jField? · "libIndex"))
    let nativeSymAddrs := jArr (nativeSyms >>= (jField? · "address"))
    let funcTbl := tableField? th shared? "funcTable"
    let funcNames := jArr (funcTbl >>= (jField? · "name"))
    let funcFiles := jArr (funcTbl >>= (jField? · "fileName"))
    let funcSources := jArr (funcTbl >>= (jField? · "source"))
    let funcLines := jArr (funcTbl >>= (jField? · "lineNumber"))
    let funcResources := jArr (funcTbl >>= (jField? · "resource"))
    let frameTbl := tableField? th shared? "frameTable"
    let frameFuncs := jArr (frameTbl >>= (jField? · "func"))
    let frameLines := jArr (frameTbl >>= (jField? · "line"))
    let frameAddrs := jArr (frameTbl >>= (jField? · "address"))
    let frameNativeSyms := jArr (frameTbl >>= (jField? · "nativeSymbol"))
    let frameInlineDepths := jArr (frameTbl >>= (jField? · "inlineDepth"))
    let alreadyInlined := frameInlineDepths.any fun v => (jNat? v).getD 0 > 0
    -- Pre-intern unique frames once per thread into symbol ID arrays (outermost-to-innermost).
    let nFrames := max frameFuncs.size frameAddrs.size
    let mut frameSymIds : Array (Array Nat) := Array.emptyWithCapacity nFrames
    for fid in 0...<nFrames do
      let fnId? := frameFuncs[fid]? >>= jNat?
      let baseNm :=
        (fnId?.bind fun fnId => (funcNames[fnId]? >>= jNat?).bind fun i => strs[i]?).getD s!"frame_{fid}"
      let baseFile := (fnId?.bind fun fnId =>
        let legacy := (funcFiles[fnId]? >>= jNat?).bind fun i => strs[i]?
        let modern := (funcSources[fnId]? >>= jNat?).bind fun srcId =>
          (sourceFiles[srcId]? >>= jNat?).bind fun i => strs[i]?
        legacy <|> modern).filter (!·.isEmpty)
      let baseLine :=
        (frameLines[fid]? >>= jNat?) <|> (fnId?.bind fun fnId => funcLines[fnId]? >>= jNat?)
      let fromSyms? : Option (List ResolvedFrame) :=
        if matchedLibs.isEmpty then none
        else do
          let nid? := frameNativeSyms[fid]? >>= jNat?
          let rva ← (frameAddrs[fid]? >>= jNat?) <|> (nid?.bind fun nid => nativeSymAddrs[nid]? >>= jNat?)
          let libIdx ←
            (fnId?.bind fun fnId => (funcResources[fnId]? >>= jNat?).bind fun rid => resLibs[rid]? >>= jNat?) <|>
            (nid?.bind fun nid => nativeSymLibs[nid]? >>= jNat?)
          let libSyms ← (matchedLibs[libIdx]?).join
          let entry ← libSyms.lookupRva rva
          if !alreadyInlined && !entry.frames.isEmpty then
            pure entry.frames.reverse
          else if !alreadyInlined || isHexPlaceholder baseNm then
            pure [(entry.symbol, baseFile, baseLine)]
          else
            none
      let frames := fromSyms?.getD [(baseNm, baseFile, baseLine)]
      let mut sids : Array Nat := Array.emptyWithCapacity frames.length
      for (nm, fOpt, lOpt) in frames do
        let cleanF := fOpt.filter (!·.isEmpty)
        let (b', sid) := b.internSym nm cleanF lOpt (isOwnedFn nm cleanF)
        b := b'; sids := sids.push sid
      frameSymIds := frameSymIds.push sids
    let stackTbl := tableField? th shared? "stackTable"
    let stackFrames := jArr (stackTbl >>= (jField? · "frame"))
    let stackPrefixes := jArr (stackTbl >>= (jField? · "prefix"))
    let nsPerUnit :=
      if weightType == "tracing-ms" then 1000000.0
      else if weightType == "samples" then intervalMs * 1000000.0
      else 1.0
    let sampleStacks := jArr (samples >>= (jField? · "stack"))
    let sampleWeights := jArr (samples >>= (jField? · "weight"))
    let sampleTimes := jArr (samples >>= (jField? · "time"))
    let sampleTimeDeltas := jArr (samples >>= (jField? · "timeDeltas"))
    let cpuDeltas := jArr (samples >>= (jField? · "threadCPUDelta"))
    let hasWeightArr := !sampleWeights.isEmpty
    let threadHasNumericCpuDelta :=
      cpuDeltas.size == sampleStacks.size &&
      cpuDeltas.any fun v => match v with | .num _ => true | _ => false
    let filterIdleCpu :=
      event == .cpu &&
      weightType == "samples" &&
      threadHasNumericCpuDelta &&
      (anyThreadHasCpuDelta || hasCpuDeltaUnit)
    -- Pass 1 (`O(samples)`): aggregate weights per unique `stackId`.
    let exactUnitNs : Nat :=
      if nsPerUnit.isFinite && nsPerUnit >= 1.0 && nsPerUnit <= Float.ofNat maxExactHalfUpNat then
        let u := nsPerUnit.toUInt64.toNat
        if u > 0 && Float.ofNat u == nsPerUnit then u else 0
      else 0
    let maxExactW : Nat := if exactUnitNs > 0 then maxExactHalfUpNat / exactUnitNs else 0
    let defaultWeightNs : Nat :=
      if exactUnitNs > 0 then exactUnitNs else scaledFloatToNs (nsPerUnit + 0.5)
    let nStacks := stackFrames.size
    let mut stackWeights : Array Nat := Array.replicate nStacks 0
    if nStacks > 0 then
      let nSamples := sampleStacks.size
      let nWeights := sampleWeights.size
      let useAbsTimes := sampleTimes.size == nSamples
      let useTimeDeltas := !useAbsTimes && sampleTimeDeltas.size == nSamples
      let mut cumDeltaNs : Int := 0
      for hIdx : idx in 0...<nSamples do
        -- Always advance cumulative `timeDeltas` before skipping null/idle samples.
        let mut sampleEndEpochNs? : Option Int := none
        if normWs?.isSome then
          if let some startEpochNs := startEpochNs? then
            if useAbsTimes then
              sampleEndEpochNs? := (sampleTimes[idx]? >>= jNum? >>= jsonMsToEpochNs?).map (startEpochNs + ·)
            else if useTimeDeltas then
              if let some deltaNs := sampleTimeDeltas[idx]? >>= jNum? >>= jsonMsToEpochNs? then
                cumDeltaNs := cumDeltaNs + deltaNs
                sampleEndEpochNs? := some (startEpochNs + cumDeltaNs)
        if event != .wall then
          if let some ws := normWs? then
            match sampleEndEpochNs? with
            | some tEnd => if !inSortedEpochWindows tEnd ws then continue
            | none      => continue
        match sampleStacks[idx]'((Std.Rco.mem_iff.mp hIdx).2) with
        | .num sn =>
          if sn.exponent == 0 && sn.mantissa >= 0 then
            let stId := sn.mantissa.natAbs
            if hSt : stId < stackWeights.size then
              let mut cpuWeightNs? : Option Nat := none
              if filterIdleCpu then
                match cpuDeltas[idx]? with
                | some (.num cn) =>
                  if cn.mantissa <= 0 then continue
                  if let some unitNs := cpuDeltaUnitNs? then
                    match jsonNumberToNs? cn unitNs with
                    | some ns =>
                      if ns <= 0 then continue
                      cpuWeightNs? := some ns.toNat
                    | none => continue
                | _ => continue
              let baseWeightNs : Nat :=
                if hasWeightArr then
                  if hW : idx < nWeights then
                    sampleWeightToNs sampleWeights[idx] nsPerUnit exactUnitNs maxExactW
                  else 0
                else defaultWeightNs
              if hasWeightArr && baseWeightNs == 0 then continue
              let wNs : Nat :=
                if event == .wall then
                  -- Coalesced wall/idle samples represent `[tEnd - baseWeightNs, tEnd]`;
                  -- clamp by exact interval overlap when steady-state windows are active.
                  match normWs? with
                  | none => baseWeightNs
                  | some ws =>
                    match sampleEndEpochNs? with
                    | some tEnd => intervalOverlapEpochWindows (tEnd - (baseWeightNs : Int)) tEnd ws
                    | none      => 0
                else
                  cpuWeightNs?.getD baseWeightNs
              if wNs > 0 then
                stackWeights := stackWeights.set stId (stackWeights[stId] + wNs) hSt
        | _ => pure ()
    -- Pass 2 (`O(stackTable)`): memoize `stackId -> cctNodeId` so each unique stack is inserted once.
    let mut stackCct : Array (Option Nat) := Array.replicate nStacks none
    let mut seenStamp : Array Nat := Array.replicate nStacks 0
    for stId in 0...<nStacks do
      let wNs := stackWeights[stId]!
      if wNs == 0 then continue
      let (pending, baseCct, stamps') :=
        collectUnmemoizedChain (fun s => stackPrefixes[s]? >>= jNat?) stackCct seenStamp stId
      seenStamp := stamps'
      let mut cctCur := baseCct
      for sid in pending do
        if let some fid := stackFrames[sid]? >>= jNat? then
          let sids := frameSymIds[fid]?.getD #[]
          for symId in sids do
            let (b', nid) := b.ensureChild cctCur symId
            b := b'; cctCur := nid
        stackCct := stackCct.set! sid (some cctCur)
      b := b.addSelfNs cctCur wNs
  return b.toIR

def importFirefoxProfilerJson (text : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (syms? : Option SymsSidecar := none)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String ProfileIR := do
  let root ← Json.parse text
  importFirefoxProfilerJsonValue root isOwnedFn syms? epochWindows? event

private def isAsciiHex (c : Char) : Bool :=
  (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')

/-- Split trailing balanced `" (<dso>)"` tag from a `perf script` stack frame line. -/
private def splitTrailingParenTag (s : String) : String × Option String :=
  let cs := s.toList.toArray
  if cs.isEmpty || cs[cs.size - 1]! != ')' then (s, none)
  else Id.run do
    let mut depth : Nat := 0
    let mut idx := cs.size
    while idx > 0 do
      idx := idx - 1
      let c := cs[idx]!
      if c == ')' then depth := depth + 1
      else if c == '(' then
        depth := depth - 1
        if depth == 0 then
          if idx > 0 && cs[idx - 1]! == ' ' then
            let head := (String.ofList (cs.extract 0 (idx - 1)).toList).trimAscii.copy
            let tag := (String.ofList (cs.extract (idx + 1) (cs.size - 1)).toList).trimAscii.copy
            let dso? := if tag.isEmpty || tag == "inlined" then none else some tag
            return (head, dso?)
          else return (s, none)
    return (s, none)

private def stripHexOffset (sym : String) : String :=
  match (sym.splitOn "+0x").reverse with
  | hexPart :: revHead =>
    if !revHead.isEmpty && !hexPart.isEmpty && hexPart.all isAsciiHex then
      (String.intercalate "+0x" revHead.reverse).trimAscii.copy
    else sym
  | _ => sym

private def isPerfIpToken (tok : String) : Bool :=
  if tok.startsWith "0x" then tok.length > 2 && (tok.drop 2).all isAsciiHex
  else tok.length >= 6 && tok.all isAsciiHex

private def parsePerfFrameLine (raw : String) : Option (String × Option String) :=
  let sSlice := raw.trimAscii
  if sSlice.isEmpty then none
  else
    let s := sSlice.copy
    let cs := s.toList
    let tok0 := String.ofList (cs.takeWhile fun c => c != ' ' && c != '\t')
    let tail := (String.ofList (cs.dropWhile fun c => c != ' ' && c != '\t')).trimAscii.copy
    let afterIp := if isPerfIpToken tok0 && !tail.isEmpty then tail else s
    let (rawSym, dso?) := splitTrailingParenTag afterIp
    let sym := stripHexOffset rawSym
    if sym.isEmpty then none else some (sym, dso?)

private def isPerfTimestampTok (tok : String) : Bool :=
  if !tok.endsWith ":" then false
  else
    let body := (tok.dropEnd 1).copy
    match body.splitOn "." with
    | [s, frac] => !s.isEmpty && frac.length >= 6 && s.all Char.isDigit && frac.all Char.isDigit
    | _ => false

/-- Parse adaptive sample `period` from a `perf script` header line (`comm pid time: <period> event:`),
    scanning right-to-left for the `<sec>.<≥6 frac>:` timestamp token so colons or numbers inside
    `comm` (e.g. `kworker/u16:2` or `v1.2:`) never spoof the timestamp. -/
private def parsePerfHeaderPeriod (trimmed : String) : Option Nat :=
  let rec go : List String → Option Nat
    | [] => none
    | t :: next :: rest =>
      match go (next :: rest) with
      | some p => some p
      | none   => if isPerfTimestampTok t then next.toNat?.filter (· > 0) else none
    | [_] => none
  go ((trimmed.splitOn " ").flatMap (·.splitOn "\t") |>.filter (!·.isEmpty))

/-- Parse the `<sec>.<frac>:` timestamp token from a `perf script` header line into exact integer nanoseconds. -/
def parsePerfHeaderTimestampNs? (trimmed : String) : Option Nat :=
  let toks := (trimmed.splitOn " ").flatMap (·.splitOn "\t") |>.filter (!·.isEmpty)
  toks.reverse.findSome? fun tok =>
    if !isPerfTimestampTok tok then none
    else parseDecimalSecondsToNs? (tok.dropEnd 1).copy

/-- Parse `perf script` call-graph output into `ProfileIR` alongside a symbol-indexed array of
    DSO paths (leaving `Symbol.file := none` so DSO paths never pollute source-file locations,
    while allowing `demangleProfileIRWithHints` to preserve DSO-based ownership). -/
def importPerfScriptWithDsos (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (monoWindows? : Option (Array OffsetWindow) := none) :
    ProfileIR × Array (Option String) := Id.run do
  let normWs? := monoWindows?.map normalizeOffsetWindows
  let mut b : CctBuilder := {}
  let mut dsoHints : Array (Option String) := #[none]
  let mut curFrames : List (String × Option String × Bool) := []
  let mut curWeight : Nat := nsPerSample
  let mut curTimestampNs? : Option Nat := none
  let flush (b : CctBuilder) (hints : Array (Option String))
      (frames : List (String × Option String × Bool))
      (w : Nat) (ts? : Option Nat) : CctBuilder × Array (Option String) :=
    if frames.isEmpty then (b, hints)
    else
      let keep := match normWs? with
        | none    => true
        | some ws => ts?.any (inSortedOffsetWindows · ws)
      if !keep then (b, hints)
      else Id.run do
        let mut st := b
        let mut hs := hints
        let mut cur : Nat := 0
        for (name, dso?, owned) in frames do
          let (st1, sid) := st.internSym name none none owned
          if st1.symbols.size > hs.size then
            hs := hs.push dso?
          else if hSid : sid < hs.size then
            if hs[sid].isNone && dso?.isSome then
              hs := hs.set sid dso? hSid
          let (st2, nid) := st1.ensureChild cur sid
          st := st2; cur := nid
        return (st.addSelfNs cur w, hs)
  for raw in text.splitOn "\n" do
    let trimmedSlice := raw.trimAscii
    if trimmedSlice.isEmpty then
      let (b', hs') := flush b dsoHints curFrames curWeight curTimestampNs?
      b := b'; dsoHints := hs'
      curFrames := []; curWeight := nsPerSample; curTimestampNs? := none
    else if trimmedSlice.startsWith "#" then
      continue
    else if raw.startsWith "\t" then
      if let some (fnNm, dso?) := parsePerfFrameLine raw then
        -- Pass DSO for ownership checks without polluting source-file `Symbol.file`.
        curFrames := (fnNm, dso?, isOwnedFn fnNm dso?) :: curFrames
    else
      let (b', hs') := flush b dsoHints curFrames curWeight curTimestampNs?
      b := b'; dsoHints := hs'
      curFrames := []
      let trimmed := trimmedSlice.copy
      curWeight := (parsePerfHeaderPeriod trimmed).getD nsPerSample
      curTimestampNs? := parsePerfHeaderTimestampNs? trimmed
  let (b', hs') := flush b dsoHints curFrames curWeight curTimestampNs?
  return (b'.toIR, hs')

/-- Parse `perf script` call-graph output into `ProfileIR`.
    Only tab-indented lines are stack frames (headers are right-aligned with leading spaces via `%16s`),
    and frames are emitted leaf-to-root so prepending yields root-to-leaf order. When `monoWindows?`
    is provided, samples whose header timestamp falls outside those monotonic windows are skipped. -/
def importPerfScript (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (monoWindows? : Option (Array OffsetWindow) := none) : ProfileIR :=
  (importPerfScriptWithDsos text nsPerSample isOwnedFn monoWindows?).1

private def looksLikeSourceFile (s : String) : Bool :=
  if s.isEmpty then false
  else if s.contains '/' then true
  else
    match (s.splitOn ".").reverse with
    | ext :: stem :: _ => !stem.isEmpty && !ext.isEmpty && ext.all Char.isAlpha
    | _ => false

/-- Parse `xctrace show --include-source-info` node names (`sym (file:line) [disassembly]`).
    Returns `(name, fileOpt, lineOpt, hadDisasmTag)`. -/
private def parseXctraceNodeName (raw : String) : String × Option String × Option Nat × Bool :=
  let trimmed := raw.trimAscii
  let (noDisasm, hadDisasm) :=
    if trimmed.endsWith " [disassembly]" then ((trimmed.dropEnd 14).trimAscii.copy, true)
    else (trimmed.copy, false)
  let (head, tag?) := splitTrailingParenTag noDisasm
  if head.isEmpty then (noDisasm, none, none, hadDisasm)
  else match tag? with
  | none => (noDisasm, none, none, hadDisasm)
  | some tag =>
    match (tag.splitOn ":").reverse with
    | p1 :: p2 :: revRest =>
      if !p1.isEmpty && p1.all Char.isDigit then
        let file1 := String.intercalate ":" (p2 :: revRest).reverse
        if !p2.isEmpty && p2.all Char.isDigit && !revRest.isEmpty then
          -- Handle `file:line:col` by taking `p2` as the line number.
          let file2 := String.intercalate ":" revRest.reverse
          if looksLikeSourceFile file2 then (head, some file2, p2.toNat?, hadDisasm)
          else (noDisasm, none, none, hadDisasm)
        else if looksLikeSourceFile file1 then (head, some file1, p1.toNat?, hadDisasm)
        else (noDisasm, none, none, hadDisasm)
      else (noDisasm, none, none, hadDisasm)
    | _ => (noDisasm, none, none, hadDisasm)

private def xctraceUnitToNs? (unit : String) : Option Float :=
  match subsecTimeUnitToNs? unit with
  | some ns => some (Float.ofNat ns)
  | none =>
    match unit with
    | "s"   => some 1000000000.0
    | "min" => some 60000000000.0
    | "h"   => some 3600000000000.0
    | _     => none

private def isXctraceWrapperName (nm : String) : Bool :=
  if nm.startsWith "Main Thread" || nm.startsWith "Thread " || nm == "All Processes" then true
  else
    let (_, tag?) := splitTrailingParenTag nm
    match tag? with
    | some tag =>
      (!tag.isEmpty && tag.all Char.isDigit) ||
      (tag.startsWith "0x" && tag.length > 2 && (tag.drop 2).all isAsciiHex)
    | none => false

private def importXctraceShowJsonValue (root : Json)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : Except String ProfileIR := do
  let some (.arr nodesArr) := jField? root "nodes"
    | throw "xctrace show JSON missing 'nodes' array"
  let some colsObj := jField? root "columns"
    | throw "xctrace show JSON missing 'columns' object"
  let some selfCol := jField? colsObj "Self Weight"
    | throw "xctrace show JSON missing 'Self Weight' column"
  let unit := (jField? selfCol "unit" >>= jStr?).getD "ns"
  let some unitMul := xctraceUnitToNs? unit
    | throw s!"xctrace show JSON has unsupported Self Weight unit '{unit}'"
  let nNodes := nodesArr.size
  let mut parents : Array (Option Nat) := Array.emptyWithCapacity nNodes
  let mut names : Array String := Array.emptyWithCapacity nNodes
  let mut selfWeights : Array Nat := Array.emptyWithCapacity nNodes
  for idx in 0...<nNodes do
    let nd := nodesArr[idx]!
    parents := parents.push (jField? nd "parentIndex" >>= jNat?)
    names := names.push ((jField? nd "name" >>= jStr?).getD s!"node_{idx}")
    let rawW := (jField? nd "columns" >>= (jField? · "Self Weight") >>= (jField? · "value") >>= jFloat?).getD 0.0
    let wNs := if !rawW.isFinite || rawW <= 0.0 then 0 else scaledFloatToNs (rawW * unitMul + 0.5)
    selfWeights := selfWeights.push wNs
  let mut b : CctBuilder := {}
  let mut nodeCct : Array (Option Nat) := Array.replicate nNodes none
  let mut seenStamp : Array Nat := Array.replicate nNodes 0
  for idx in 0...<nNodes do
    let wNs := selfWeights[idx]!
    if wNs == 0 then continue
    let (pending, baseCct, stamps') :=
      collectUnmemoizedChain (fun i => parents[i]!) nodeCct seenStamp idx
    seenStamp := stamps'
    let mut cctCur := baseCct
    for i in pending do
      let (nm, fileOpt, lineOpt, hadDisasm) := parseXctraceNodeName names[i]!
      let isTopHierarchy := match parents[i]! with
        | none    => true
        | some p0 => p0 < nNodes && parents[p0]!.isNone
      -- Only treat zero-self-weight, non-code process/thread container nodes as wrappers
      -- so flat `--top-functions` or inverted trees never lose real depth-0/1 functions.
      let isWrapper :=
        isTopHierarchy && selfWeights[i]! == 0 && !hadDisasm && fileOpt.isNone && isXctraceWrapperName nm
      let owned := if isWrapper then false else isOwnedFn nm fileOpt
      let (b1, sid) := b.internSym nm fileOpt lineOpt owned
      let (b2, nid) := b1.ensureChild cctCur sid
      b := b2; cctCur := nid
      nodeCct := nodeCct.set! i (some cctCur)
    b := b.addSelfNs cctCur wNs
  return b.toIR

/-- Parse Apple `xctrace show --calltree Profile --include-source-info --format json` output into `ProfileIR`. -/
def importXctraceShowJson (text : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : Except String ProfileIR := do
  let root ← Json.parse text
  importXctraceShowJsonValue root isOwnedFn

private def parseJfrTimespanNs? (j : Json) : Option Nat :=
  match j with
  | .str s => parseIso8601DurationNs? s
  | .num n => (jsonNumberToNs? n 1).bind fun x => if x > 0 then some x.toNat else none
  | _      => none

private def jfrEventInWindow (vals : Json) (normWs? : Option (Array (Int × Int))) : Bool :=
  match normWs? with
  | none    => true
  | some ws =>
    match jField? vals "startTime" >>= jStr? >>= parseIso8601EpochNs? with
    | some tNs => inSortedEpochWindows tNs ws
    | none     => false

private def isParkPrimitiveFrame (fr : Json) : Bool :=
  let method? := jField? fr "method"
  let cls := (method? >>= (jField? · "type") >>= (jField? · "name") >>= jStr?).getD ""
  let mName := (method? >>= (jField? · "name") >>= jStr?).getD ""
  mName.startsWith "park" &&
  (cls.endsWith "/Unsafe" || cls.endsWith ".Unsafe" ||
   cls.endsWith "/LockSupport" || cls.endsWith ".LockSupport")

private def isIdleThreadPoolPark (vals : Json) (rawFrames : Array Json) : Bool :=
  let blockerIdle := match jField? vals "parkedClass" >>= (jField? · "name") >>= jStr? with
    | none     => false
    | some cls =>
      cls.contains "ForkJoinPool" ||
      cls.contains "ThreadPoolExecutor" ||
      cls.contains "CoroutineScheduler" ||
      cls.contains "kotlinx/coroutines/DefaultExecutor" ||
      cls.contains "kotlinx.coroutines.DefaultExecutor" ||
      cls.contains "kotlinx/coroutines/EventLoopImplBase" ||
      cls.contains "kotlinx.coroutines.EventLoopImplBase" ||
      (cls.contains "io/netty/" && cls.contains "EventLoop") ||
      (cls.contains "io.netty." && cls.contains "EventLoop") ||
      cls.contains "java/lang/ref/ReferenceQueue" ||
      cls.contains "java.lang.ref.ReferenceQueue" ||
      cls.contains "java/lang/ref/Finalizer" ||
      cls.contains "java.lang.ref.Finalizer"
  if blockerIdle then true
  else Id.run do
    -- Idle coroutine/thread-pool workers often call `LockSupport.parkNanos(t)` with
    -- `parkedClass = null`. Match explicit idle-park methods in top 8 frames, and match
    -- worker loop frames (`CoroutineScheduler$Worker.runWorker`, `DefaultExecutor.run`)
    -- ONLY when invoked directly beneath `Unsafe.park` / `LockSupport.park*` (depth <= 2)
    -- so real user lock contention inside a coroutine worker is never suppressed.
    let lim := min 8 rawFrames.size
    for idx in 0...<lim do
      let fr := rawFrames[idx]!
      let method? := jField? fr "method"
      let cls := (method? >>= (jField? · "type") >>= (jField? · "name") >>= jStr?).getD ""
      let mName := (method? >>= (jField? · "name") >>= jStr?).getD ""
      let directPark := idx <= 2 && (rawFrames.extract 0 idx).all isParkPrimitiveFrame
      if (cls.contains "CoroutineScheduler$Worker" &&
            (mName == "park" || mName == "tryPark" || (mName == "runWorker" && directPark))) ||
         (cls.contains "ForkJoinPool" && (mName == "awaitWork" || mName == "scan")) ||
         (cls.contains "ThreadPoolExecutor" && mName == "getTask") ||
         (cls.contains "BlockingCoroutine" && mName == "joinBlocking") ||
         ((cls.contains "kotlinx/coroutines/DefaultExecutor" || cls.contains "kotlinx.coroutines.DefaultExecutor") &&
            mName == "run" && directPark) ||
         cls.contains "java/lang/ref/ReferenceQueue" ||
         cls.contains "java.lang.ref.ReferenceQueue" ||
         cls.contains "java/lang/ref/Finalizer" ||
         cls.contains "java.lang.ref.Finalizer" then
        return true
    return false

private def jfrWallClockWeight? (vals : Json) (nsPerSample : Nat)
    (normWs? : Option (Array (Int × Int))) : Option Nat :=
  let spanOpt := (jField? vals "timeSpan" >>= parseJfrTimespanNs?).filter (· > 0)
  let samplesCnt := (jField? vals "samples" >>= jNat?).filter (· > 0) |>.getD 1
  let rawW := spanOpt.getD (samplesCnt * nsPerSample)
  if rawW == 0 then none
  else match normWs? with
    | none => some rawW
    | some ws =>
      match jField? vals "startTime" >>= jStr? >>= parseIso8601EpochNs? with
      | none => none
      | some tStart =>
        let w :=
          if spanOpt.isSome || samplesCnt > 1 then
            intervalOverlapEpochWindows tStart (tStart + (rawW : Int)) ws
          else if inSortedEpochWindows tStart ws then rawW else 0
        if w > 0 then some w else none

private def isJfrNativeLibraryTypeName (clsRaw : String) : Bool :=
  isSharedLibFileName clsRaw (allowTmp := true)

private def isRelevantJfrEventType (event : ProfileEvent)
    (hasCpuTimeSample hasWallClockSample hasTlabAlloc : Bool) (evType : String) : Bool :=
  match event with
  | .cpu =>
    if hasCpuTimeSample then evType == "jdk.CPUTimeSample"
    else evType == "jdk.ExecutionSample" || evType == "jdk.NativeMethodSample"
  | .wall =>
    if hasWallClockSample then evType == "profiler.WallClockSample"
    else evType == "jdk.ExecutionSample" || evType == "jdk.NativeMethodSample"
  | .lock =>
    evType == "jdk.JavaMonitorEnter" || evType == "jdk.ThreadPark"
  | .alloc =>
    if hasTlabAlloc then
      evType == "jdk.ObjectAllocationInNewTLAB" || evType == "jdk.ObjectAllocationOutsideTLAB"
    else evType == "jdk.ObjectAllocationSample"

private def jfrEventsHaveValidCpuTimeSample (events : Array Json)
    (normWs? : Option (Array (Int × Int)) := none) : Bool :=
  events.any fun ev =>
    if (jField? ev "type" >>= jStr?) != some "jdk.CPUTimeSample" then false
    else
      match jField? ev "values" with
      | none => false
      | some vals =>
        jfrEventInWindow vals normWs? &&
        jField? vals "failed" != some (.bool true) &&
        !(jArr (jField? vals "stackTrace" >>= (jField? · "frames"))).isEmpty

/-- True when a parsed `jfr print --json` document contains at least one valid (non-failed,
    non-empty stack trace) `jdk.CPUTimeSample` event (optionally within `normWs?`). -/
def jfrJsonHasValidCpuTimeSample (root : Json)
    (normWs? : Option (Array (Int × Int)) := none) : Bool :=
  match jField? root "recording" >>= (jField? · "events") with
  | some (.arr events) => jfrEventsHaveValidCpuTimeSample events normWs?
  | _                  => false

private inductive JfrEventAction where
  | skip
  | failed (weight : Nat) (isNative : Bool)
  | sample (weight : Nat) (isNative : Bool)

/-- Parse a `jfr print --json` value (`{"recording": {"events": [...]}}`) into
    `(ir, nativeSampleWeight, dsoHints)` for `event` (`cpu`, `wall`, `lock`, `alloc`), preserving
    native library DSO hints for post-demangle ownership checks without polluting `Symbol.file`. -/
def importJfrJsonValueWithMetaAndDsos (root : Json) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String (ProfileIR × Nat × Array (Option String)) := do
  let some recObj := jField? root "recording"
    | throw "JFR JSON missing 'recording' object"
  let some (.arr events) := jField? recObj "events"
    | throw "JFR JSON missing 'recording.events' array"
  let normWs? := epochWindows?.map normalizeEpochWindows
  let hasCpuTimeSample := event == .cpu && jfrEventsHaveValidCpuTimeSample events normWs?
  let hasWallClockSample :=
    event == .wall &&
    events.any fun ev =>
      if (jField? ev "type" >>= jStr?) != some "profiler.WallClockSample" then false
      else
        match jField? ev "values" with
        | none => false
        | some vals =>
          (jfrWallClockWeight? vals nsPerSample normWs?).isSome &&
          !(jArr (jField? vals "stackTrace" >>= (jField? · "frames"))).isEmpty
  let hasTlabAlloc :=
    event == .alloc &&
    events.any fun ev =>
      match jField? ev "type" >>= jStr? with
      | some "jdk.ObjectAllocationInNewTLAB" =>
        match jField? ev "values" with
        | some vals =>
          let sz := (((jField? vals "tlabSize" >>= jNat?).filter (· > 0)) <|>
            (jField? vals "allocationSize" >>= jNat?)).getD 0
          sz > 0 && jfrEventInWindow vals normWs? &&
          !(jArr (jField? vals "stackTrace" >>= (jField? · "frames"))).isEmpty
        | none => false
      | some "jdk.ObjectAllocationOutsideTLAB" =>
        match jField? ev "values" with
        | some vals =>
          let sz := (jField? vals "allocationSize" >>= jNat?).getD 0
          sz > 0 && jfrEventInWindow vals normWs? &&
          !(jArr (jField? vals "stackTrace" >>= (jField? · "frames"))).isEmpty
        | none => false
      | _ => false
  let mut b : CctBuilder := {}
  let mut dsoHints : Array (Option String) := #[none]
  let mut nativeWeight : Nat := 0
  let internHint (b : CctBuilder) (hints : Array (Option String))
      (name : String) (lineOpt : Option Nat) (owned : Bool) (hint? : Option String) :
      CctBuilder × Array (Option String) × Nat :=
    let (b1, sid) := b.internSym name none lineOpt owned
    let hints1 :=
      if b1.symbols.size > hints.size then hints.push hint?
      else if hSid : sid < hints.size then
        if hints[sid].isNone && hint?.isSome then hints.set sid hint? hSid else hints
      else hints
    (b1, hints1, sid)
  for ev in events do
    let some evType := jField? ev "type" >>= jStr? | continue
    if !isRelevantJfrEventType event hasCpuTimeSample hasWallClockSample hasTlabAlloc evType then
      continue
    let some vals := jField? ev "values" | continue
    let (action, rawFrames) : JfrEventAction × Array Json :=
      match event with
      | .cpu =>
        if !jfrEventInWindow vals normWs? then (.skip, #[])
        else
          let rf := jArr (jField? vals "stackTrace" >>= (jField? · "frames"))
          if hasCpuTimeSample then
            let w := (jField? vals "samplingPeriod" >>= parseJfrTimespanNs?).filter (· > 0) |>.getD nsPerSample
            if jField? vals "failed" == some (.bool true) then
              (.failed w true, rf)
            else
              let leafNative := (rf[0]? >>= (jField? · "type") >>= jStr?) == some "Native"
              (.sample w leafNative, rf)
          else
            (.sample nsPerSample (evType == "jdk.NativeMethodSample"), rf)
      | .wall =>
        if hasWallClockSample then
          match jfrWallClockWeight? vals nsPerSample normWs? with
          | some w => (.sample w false, jArr (jField? vals "stackTrace" >>= (jField? · "frames")))
          | none   => (.skip, #[])
        else if !jfrEventInWindow vals normWs? then (.skip, #[])
        else
          (.sample nsPerSample (evType == "jdk.NativeMethodSample"),
           jArr (jField? vals "stackTrace" >>= (jField? · "frames")))
      | .lock =>
        let dur := (jField? vals "duration" >>= parseJfrTimespanNs?).getD 0
        if dur == 0 then (.skip, #[])
        else
          let w := match normWs? with
            | none => dur
            | some ws =>
              match jField? vals "startTime" >>= jStr? >>= parseIso8601EpochNs? with
              | some tStart => intervalOverlapEpochWindows tStart (tStart + (dur : Int)) ws
              | none        => 0
          if w == 0 then (.skip, #[])
          else
            let rf := jArr (jField? vals "stackTrace" >>= (jField? · "frames"))
            if evType == "jdk.ThreadPark" && isIdleThreadPoolPark vals rf then (.skip, #[])
            else (.sample w false, rf)
      | .alloc =>
        let sz :=
          if hasTlabAlloc then
            if evType == "jdk.ObjectAllocationInNewTLAB" then
              (((jField? vals "tlabSize" >>= jNat?).filter (· > 0)) <|>
                (jField? vals "allocationSize" >>= jNat?)).getD 0
            else
              (jField? vals "allocationSize" >>= jNat?).getD 0
          else
            (((jField? vals "weight" >>= jNat?).filter (· > 0)) <|>
              (jField? vals "allocationSize" >>= jNat?)).getD 0
        if sz == 0 || !jfrEventInWindow vals normWs? then (.skip, #[])
        else (.sample sz false, jArr (jField? vals "stackTrace" >>= (jField? · "frames")))
    match action with
    | .skip => continue
    | .failed weight countAsNative =>
      if weight == 0 then continue
      if countAsNative then nativeWeight := nativeWeight + weight
      let (b1, hs1, sid) := internHint b dsoHints "[unknown]" none false none
      let (b2, nid) := b1.ensureChild 0 sid
      b := b2.addSelfNs nid weight
      dsoHints := hs1
    | .sample weight countAsNative =>
      if weight == 0 then continue
      if rawFrames.isEmpty then
        if hasCpuTimeSample then
          if countAsNative then nativeWeight := nativeWeight + weight
          let (b1, hs1, sid) := internHint b dsoHints "[unknown]" none false none
          let (b2, nid) := b1.ensureChild 0 sid
          b := b2.addSelfNs nid weight
          dsoHints := hs1
        continue
      -- JFR `stackTrace.frames` is leaf-to-root; prepending produces root-to-leaf order.
      let mut frames : List (String × Option Nat × Bool × Option String) := []
      for fr in rawFrames do
        let method? := jField? fr "method"
        let frameType := (jField? fr "type" >>= jStr?).getD ""
        let clsRaw := (method? >>= (jField? · "type") >>= (jField? · "name") >>= jStr?).getD ""
        let clsDot := clsRaw.replace "/" "."
        let mName := (method? >>= (jField? · "name") >>= jStr?).getD ""
        if clsDot.isEmpty && mName.isEmpty then continue
        let isNativeFrame := frameType == "C++" || frameType == "Native" || frameType == "Kernel"
        let isNativeLib := isNativeFrame && isJfrNativeLibraryTypeName clsRaw && !mName.isEmpty
        let fullName :=
          if isNativeFrame && mName == "unknown" then "[unknown]"
          else if isNativeLib then mName
          else if clsDot.isEmpty then mName
          else if mName.isEmpty then clsDot
          else s!"{clsDot}.{mName}"
        let dsoHint? : Option String :=
          if frameType == "Kernel" then some "[kernel]"
          else if isNativeFrame && isJfrNativeLibraryTypeName clsRaw then some clsRaw
          else none
        let lineOpt := (jField? fr "lineNumber" >>= jNat?).filter (· > 0)
        frames := (fullName, lineOpt, isOwnedFn fullName dsoHint?, dsoHint?) :: frames
      if frames.isEmpty then
        if hasCpuTimeSample then
          if countAsNative then nativeWeight := nativeWeight + weight
          let (b1, hs1, sid) := internHint b dsoHints "[unknown]" none false none
          let (b2, nid) := b1.ensureChild 0 sid
          b := b2.addSelfNs nid weight
          dsoHints := hs1
      else
        if countAsNative then nativeWeight := nativeWeight + weight
        let mut cur : Nat := 0
        for (fullName, lineOpt, owned, hint?) in frames do
          let (b1, hs1, sid) := internHint b dsoHints fullName lineOpt owned hint?
          let (b2, nid) := b1.ensureChild cur sid
          b := b2; dsoHints := hs1; cur := nid
        b := b.addSelfNs cur weight
  return (b.toIR, nativeWeight, dsoHints)

/-- Parse a `jfr print --json` value (`{"recording": {"events": [...]}}`) into `(ir, nativeSampleWeight)`
    for `event` (`cpu`, `wall`, `lock`, `alloc`). -/
def importJfrJsonValueWithMeta (root : Json) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String (ProfileIR × Nat) :=
  (importJfrJsonValueWithMetaAndDsos root nsPerSample isOwnedFn epochWindows? event).map
    fun (ir, natW, _) => (ir, natW)

/-- Parse a `jfr print --json` value (`{"recording": {"events": [...]}}`) into `ProfileIR`. -/
def importJfrJsonValue (root : Json) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String ProfileIR :=
  (importJfrJsonValueWithMeta root nsPerSample isOwnedFn epochWindows? event).map Prod.fst

/-- Parse `jfr print --json` text into `ProfileIR` with optional `[READY, DONE]` epoch-window filtering. -/
def importJfrJson (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : Except String ProfileIR := do
  let root ← Json.parse text
  importJfrJsonValue root nsPerSample isOwnedFn epochWindows? event

/-! ### Environment, JDK / async-profiler Discovery & Symbol Demangling -/

/-- Resolve an environment variable honoring explicit `env` overrides and `unsetEnv` removals. -/
def lookupEnvOverride (env : Array (String × String)) (key : String)
    (unsetEnv : Array String := #[]) : IO (Option String) := do
  let last? := env.foldl (fun acc (k, v) => if k == key then some v else acc) none
  match last? with
  | some v => return if v.isEmpty then none else some v
  | none =>
    if unsetEnv.contains key then return none
    match ← IO.getEnv key with
    | some v => return if v.isEmpty then none else some v
    | none   => return none

/-- Search for executable `cmd` along the effective `PATH` (resolving relative entries against `cwd`). -/
def findInEnvPath (cmd : String) (cwd : String := "")
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) : IO (Option String) := do
  let some pathVal ← lookupEnvOverride env "PATH" unsetEnv | return none
  let effPath ←
    if cwd.isEmpty then pure pathVal
    else
      let baseCwd ← try IO.FS.realPath ⟨cwd⟩ catch _ => pure ⟨cwd⟩
      let dirs := (pathVal.splitOn ":").filter (!·.isEmpty) |>.map fun d =>
        if d.startsWith "/" then d else (baseCwd / d).toString
      if dirs.isEmpty then return none
      pure (String.intercalate ":" dirs)
  return (← Process.Env.findInPath cmd (some effPath)).map System.FilePath.toString

/-- True when `cmdArgv[0]` invokes a `java` launcher. -/
def isJavaCommand (cmdArgv : Array String) : Bool :=
  match cmdArgv[0]? with
  | none     => false
  | some exe => (System.FilePath.mk exe).fileName.getD exe == "java"

/-- Insert `(k, v)` into a bounded `Std.HashMap` cache, clearing when capacity `maxEntries`
    is reached so process-wide `IO.Ref` probe caches never grow unboundedly. -/
def boundedCacheInsert {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α β)
    (k : α) (v : β) (maxEntries : Nat := 64) : Std.HashMap α β :=
  if maxEntries == 0 then {}
  else
    let base := if m.size >= maxEntries && !m.contains k then {} else m
    base.insert k v

/-- Strip JVM global option overrides (`JAVA_TOOL_OPTIONS`, `_JAVA_OPTIONS`, `JDK_JAVA_OPTIONS`)
    before invoking auxiliary JDK probe commands (`java -XshowSettings:properties`,
    `java -version`, JFR/async-profiler probes). -/
def sanitizeJvmProbeEnv (env : Array (String × String)) (unsetEnv : Array String) :
    Array (String × String) × Array String :=
  (env.filter fun (k, _) =>
      k != "JAVA_TOOL_OPTIONS" && k != "_JAVA_OPTIONS" && k != "JDK_JAVA_OPTIONS",
   unsetEnv ++ #["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"])

private def isMacOsJdkStub (p : String) : Bool :=
  System.Platform.isOSX && p.startsWith "/usr/bin/"

private initialize jdkToolCacheRef :
    IO.Ref (Std.HashMap (Option String × String × String × Option String × Option String) String) ← IO.mkRef {}

private def findJdkToolUncached (javaExe? : Option String) (toolName : String) (cwd : String)
    (env : Array (String × String)) (unsetEnv : Array String) : IO (Option String) := do
  let checkExec (p : System.FilePath) : IO (Option String) := do
    let s := p.toString
    if isMacOsJdkStub s then return none
    if ← isExecutable s then return some s else return none
  let checkBinDir (binDir : System.FilePath) : IO (Option String) :=
    checkExec (binDir / toolName)
  let checkHomeDir (homeDir : String) : IO (Option String) := do
    let t := homeDir.trimAscii
    if t.isEmpty then return none
    checkExec (System.FilePath.mk t.copy / "bin" / toolName)
  -- 1. Sibling of `javaExe?` (skipping macOS `/usr/bin/java` stub)
  if let some jExe := javaExe? then
    let resolvedJava? : Option System.FilePath ←
      if jExe.contains '/' then
        let cand : System.FilePath :=
          if jExe.startsWith "/" || cwd.isEmpty then ⟨jExe⟩ else System.FilePath.mk cwd / jExe
        pure (some cand)
      else
        pure ((← findInEnvPath jExe cwd env unsetEnv).map System.FilePath.mk)
    if let some rawJava := resolvedJava? then
      let realJava? ← try pure (some (← IO.FS.realPath rawJava)) catch _ => pure none
      let isStub := match realJava? with
        | some rj => isMacOsJdkStub rj.toString
        | none    => isMacOsJdkStub rawJava.toString
      if !isStub then
        if let some rj := realJava? then
          if let some parent := rj.parent then
            if let some hit ← checkBinDir parent then return some hit
        if let some parent := rawJava.parent then
          if let some hit ← checkBinDir parent then return some hit
  -- 2. JAVA_HOME override or host env (honoring `unsetEnv`)
  if let some jh ← lookupEnvOverride env "JAVA_HOME" unsetEnv then
    if let some hit ← checkHomeDir jh then return some hit
  let (probeEnv, probeUnset) := sanitizeJvmProbeEnv env unsetEnv
  -- 3. macOS `/usr/libexec/java_home`
  if ← isExecutable "/usr/libexec/java_home" then
    let r ← execTimed #["/usr/libexec/java_home"] "" 5000 probeEnv probeUnset
    if r.succeeded then
      if let some hit ← checkHomeDir r.stdout then return some hit
  -- 4. `java -XshowSettings:properties -version` (`java.home = <dir>` on stderr),
  --    scrubbing JVM global option vars so target agents/flags never poison the probe.
  let probeJava := javaExe?.getD "java"
  let rProp ← execTimed #[probeJava, "-XshowSettings:properties", "-version"] cwd 5000 probeEnv probeUnset
  if rProp.spawnErrno == 0 then
    for line in rProp.stderr.splitOn "\n" do
      let t := line.trimAscii
      if t.startsWith "java.home =" then
        let dir := (t.drop 11).trimAscii.copy
        if let some hit ← checkHomeDir dir then return some hit
  -- 5. PATH fallback (rejecting macOS `/usr/bin/*` stubs)
  if let some hit ← findInEnvPath toolName cwd env unsetEnv then
    if !isMacOsJdkStub hit && (← isExecutable hit) then return some hit
  return none

/-- Locate a JDK sibling binary such as `jfr` by checking: (1) sibling of `realPath javaExe?`
    (skipping macOS `/usr/bin/*` stubs so `JAVA_HOME` / `/usr/libexec/java_home` win),
    (2) `JAVA_HOME/bin/<tool>`, (3) `/usr/libexec/java_home`,
    (4) `<java> -XshowSettings:properties -version` (`java.home = ...`, with JVM option env
    vars scrubbed), and (5) `PATH` (rejecting macOS `/usr/bin/*` stubs). Positive hits are
    cached in a bounded table and re-validated with `isExecutable`. -/
def findJdkTool (javaExe? : Option String) (toolName : String) (cwd : String := "")
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) : IO (Option String) := do
  let javaHome? ← lookupEnvOverride env "JAVA_HOME" unsetEnv
  let pathVal? ← lookupEnvOverride env "PATH" unsetEnv
  let cacheKey := (javaExe?, toolName, cwd, javaHome?, pathVal?)
  if let some cached := (← jdkToolCacheRef.get).get? cacheKey then
    if !isMacOsJdkStub cached && (← isExecutable cached) then
      return some cached
  let hit? ← findJdkToolUncached javaExe? toolName cwd env unsetEnv
  if let some hit := hit? then
    jdkToolCacheRef.modify fun m => boundedCacheInsert m cacheKey hit
  return hit?

/-- Discover the async-profiler native agent library (`libasyncProfiler.dylib` on macOS,
    `libasyncProfiler.so` on Linux/Unix) via `ASPROF_LIB`, `ASPROF_HOME/{lib,build/lib}`,
    sibling dirs of `asprof`, and `profiler.sh`. -/
def findAsprofAgent (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (cwd : String := "") : IO (Option String) := do
  let libNames : List String :=
    if System.Platform.isOSX then ["libasyncProfiler.dylib", "libasyncProfiler.so"]
    else ["libasyncProfiler.so"]
  let checkLibFile (p : System.FilePath) : IO (Option String) := do
    if (← p.pathExists) && !(← p.isDir) then return some p.toString
    else return none
  let checkLibInDir (d : System.FilePath) : IO (Option String) := do
    for nm in libNames do
      if let some hit ← checkLibFile (d / nm) then return some hit
    return none
  if let some p ← lookupEnvOverride env "ASPROF_LIB" unsetEnv then
    if let some hit ← checkLibFile ⟨p⟩ then return some hit
  if let some home ← lookupEnvOverride env "ASPROF_HOME" unsetEnv then
    let h : System.FilePath := ⟨home⟩
    for sub in [h / "lib", h / "build" / "lib"] do
      if let some hit ← checkLibInDir sub then return some hit
  if let some asprofBin ← findInEnvPath "asprof" cwd env unsetEnv then
    let realPath ← try IO.FS.realPath ⟨asprofBin⟩ catch _ => pure ⟨asprofBin⟩
    if let some binDir := realPath.parent then
      if let some hit ← checkLibInDir binDir then return some hit
      if let some rootDir := binDir.parent then
        for sub in [rootDir / "lib", rootDir / "build" / "lib"] do
          if let some hit ← checkLibInDir sub then return some hit
  if let some profSh ← findInEnvPath "profiler.sh" cwd env unsetEnv then
    let realPath ← try IO.FS.realPath ⟨profSh⟩ catch _ => pure ⟨profSh⟩
    if let some baseDir := realPath.parent then
      for sub in [baseDir / "build" / "lib", baseDir / "lib"] do
        if let some hit ← checkLibInDir sub then return some hit
      if let some parentDir := baseDir.parent then
        for sub in [parentDir / "lib", parentDir / "build" / "lib"] do
          if let some hit ← checkLibInDir sub then return some hit
  return none

private def needsDemangle (name : String) : Bool :=
  !name.contains '\n' && !name.contains '\r' && !name.contains '\x00' &&
  (name.startsWith "_R" || name.startsWith "_Z" ||
   name.startsWith "__R" || name.startsWith "__Z")

private def toDemangleInput (name : String) : String :=
  if name.startsWith "__R" || name.startsWith "__Z" then (name.drop 1).copy
  else name

/-- Candidate symbol demanglers in priority order: GNU/Apple `c++filt`, unversioned and
    versioned `llvm-cxxfilt` (Debian/Ubuntu), and `rustfilt` fallback for minimal Rust containers. -/
def demanglerCandidates : List (String × Array String) := [
  ("c++filt", #["--no-strip-underscore"]),
  ("llvm-cxxfilt", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-21", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-20", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-19", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-18", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-17", #["--no-strip-underscore"]),
  ("llvm-cxxfilt-16", #["--no-strip-underscore"]),
  ("rustfilt", #[])
]

/-- Probe whether a `c++filt` binary accepts a candidate flag set (e.g. GNU binutils
    `--no-strip-underscores --no-verbose` to clear `DMGL_VERBOSE`, which otherwise appends
    `[<hex>]` crate disambiguators to Rust v0 symbols and `::h<16-hex>` hashes to legacy Rust
    symbols; Apple/LLVM `c++filt` hides disambiguators by default and rejects `--no-verbose`). -/
private def probeDemanglerFlags (bin : String) (flags : Array String)
    (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  let demEnv := env.filter fun (k, _) => k == "PATH"
  let r ← Process.execArgv (#[bin] ++ flags) {
    env       := buildMelEnvPolicy demEnv unsetEnv false
    stdin     := .null
    stdout    := .capture 1024
    stderr    := .discard
    timeoutMs := some 3000
  }
  return r.succeeded && !r.stdoutTruncated && r.stdoutBytes.isEmpty

/-- Locate the highest-priority available demangler binary and its CLI flags via `PATH`.
    For `c++filt`, probes GNU binutils `--no-strip-underscores --no-verbose` first so Rust v0
    crate disambiguators (`[hex]`) are suppressed consistently across Linux and macOS. -/
def findDemangler (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) :
    IO (Option (String × Array String)) := do
  for (tool, flags) in demanglerCandidates do
    if let some p ← findInEnvPath tool "" env unsetEnv then
      if tool == "c++filt" then
        let gnuFlags := #["--no-strip-underscores", "--no-verbose"]
        if ← probeDemanglerFlags p gnuFlags env unsetEnv then
          return some (p, gnuFlags)
      return some (p, flags)
  return none

private def hasLegacyRustHashSuffix (s : String) : Bool :=
  match (s.splitOn "::h").reverse with
  | hashPart :: _ :: _ => hashPart.length == 16 && hashPart.all isAsciiHex
  | _                  => false

private def needsRustfiltFallback (s : String) : Bool :=
  s.startsWith "_R" || s.startsWith "__R" ||
  s.contains "_$LT$" || s.contains "$LT$" || s.contains "$GT$" || s.contains "$u" ||
  (s.contains ".." && s.contains "::h") || hasLegacyRustHashSuffix s

private def runDemanglerBatch (demangler : String) (demFlags : Array String)
    (demEnv : Array (String × String)) (unsetEnv : Array String)
    (chunk : Array String) (demMap : Std.HashMap String String) :
    IO (Std.HashMap String String) := do
  if chunk.isEmpty then
    return demMap
  let inputs := chunk.map toDemangleInput
  let payload := String.intercalate "\n" inputs.toList ++ "\n"
  let r ← Process.execArgv (#[demangler] ++ demFlags) {
    env       := buildMelEnvPolicy demEnv unsetEnv false
    stdin     := .bytes payload.toUTF8
    stdout    := .capture (32 * 1024 * 1024)
    timeoutMs := some 10000
  }
  if hSplit : r.stdoutTruncated && chunk.size > 1 then
    let mid := chunk.size / 2
    let left := chunk.extract 0 mid
    let right := chunk.extract mid chunk.size
    let m1 ← runDemanglerBatch demangler demFlags demEnv unsetEnv left demMap
    return ← runDemanglerBatch demangler demFlags demEnv unsetEnv right m1
  if !r.succeeded || r.stdoutTruncated then
    return demMap
  let rawOut := String.fromUTF8Lossy r.stdoutBytes
  let trimmedOut :=
    if rawOut.endsWith "\r\n" then (rawOut.dropEnd 2).copy
    else if rawOut.endsWith "\n" then (rawOut.dropEnd 1).copy
    else rawOut
  let outLines := (trimmedOut.splitOn "\n").toArray.map fun l =>
    (l.dropEndWhile (· == '\r')).copy
  if outLines.size != chunk.size then
    return demMap
  let mut acc := demMap
  for h : i in 0...<chunk.size do
    let orig := chunk[i]'((Std.Rco.mem_iff.mp h).2)
    let inp := inputs[i]!
    let dem := outLines[i]!
    if !dem.isEmpty && dem != inp && dem != orig then
      acc := acc.insert orig dem
  return acc
termination_by chunk.size
decreasing_by
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
    simp only [Array.size_extract]
    omega

private def runDemanglerChunks (demangler : String) (demFlags : Array String)
    (demEnv : Array (String × String)) (unsetEnv : Array String)
    (items : Array String) (demMap : Std.HashMap String String) :
    IO (Std.HashMap String String) := do
  let maxChunkItems : Nat := 2048
  let maxChunkBytes : Nat := 256 * 1024
  let mut acc := demMap
  let mut offset : Nat := 0
  while offset < items.size do
    let mut stop := offset
    let mut bytes : Nat := 0
    while stop < items.size && (stop - offset) < maxChunkItems do
      let itemBytes := items[stop]!.utf8ByteSize + 1
      if stop > offset && bytes + itemBytes > maxChunkBytes then
        break
      bytes := bytes + itemBytes
      stop := stop + 1
    acc ← runDemanglerBatch demangler demFlags demEnv unsetEnv (items.extract offset stop) acc
    offset := stop
  return acc

/-- Batch-demangle Rust v0 (`_R...`, `__R...`) and Itanium C++ (`_Z...`, `__Z...`) symbols in
    `ir` via chunked `c++filt`/`llvm-cxxfilt`/`llvm-cxxfilt-*`/`rustfilt` invocations (up to
    2048 symbols / 256 KiB input per batch with automatic halving on capture truncation and an
    optional secondary `rustfilt` pass for un-demangled `_R` or legacy `$LT$`/`$u` Rust symbols).
    Recomputes `Symbol.isOwned` using `sym.file` or optional parallel `fileHints?` (e.g. `perf`
    DSOs), preserving non-owned `xctrace` wrappers and re-interning duplicate `(name, file,
    isOwned)` buckets via `mergeProfileIRs` when needed. Returns immediately with zero
    subprocesses when no mangled symbols are present. -/
def demangleProfileIRWithHints (ir : ProfileIR) (isOwnedFn : String → Option String → Bool)
    (fileHints? : Option (Array (Option String)) := none)
    (unsetEnv : Array String := #[]) (env : Array (String × String) := #[]) : IO ProfileIR := do
  if !ir.symbols.any (fun s => needsDemangle s.name) then
    return ir
  let mut unique : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for sym in ir.symbols do
    if needsDemangle sym.name && !seen.contains sym.name then
      seen := seen.insert sym.name
      unique := unique.push sym.name
  if unique.isEmpty then
    return ir
  let some (demangler, demFlags) ← findDemangler env unsetEnv | return ir
  let demEnv := env.filter fun (k, _) => k == "PATH"
  let mut demMap ← runDemanglerChunks demangler demFlags demEnv unsetEnv unique {}
  -- Secondary `rustfilt` pass when primary demangler wasn't `rustfilt` and Rust v0 / legacy
  -- escaped symbols remain unresolved or only partially Itanium-demangled.
  if (System.FilePath.mk demangler).fileName != some "rustfilt" then
    let rustTargets := unique.filter fun orig =>
      needsRustfiltFallback (demMap.getD orig orig)
    if !rustTargets.isEmpty then
      if let some rustfiltBin ← findInEnvPath "rustfilt" "" env unsetEnv then
        demMap ← runDemanglerChunks rustfiltBin #[] demEnv unsetEnv rustTargets demMap
  if demMap.isEmpty then
    return ir
  let symbols' := ir.symbols.mapIdx fun idx sym =>
    match demMap.get? sym.name with
    | some dem =>
      let keepWrapper := !sym.isOwned && isXctraceWrapperName sym.name
      let fileCtx := sym.file <|> (fileHints?.bind fun hs => (hs[idx]?).join)
      let newOwned := if keepWrapper then false else isOwnedFn dem fileCtx
      { sym with name := dem, isOwned := newOwned }
    | none => sym
  let mut keySeen : Std.HashSet (String × Option String × Bool) := {}
  let mut hasDup := false
  for sym in symbols' do
    let k := (sym.name, sym.file, sym.isOwned)
    if keySeen.contains k then
      hasDup := true
      break
    keySeen := keySeen.insert k
  let ir' : ProfileIR := { ir with symbols := symbols' }
  return if hasDup then mergeProfileIRs #[ir'] else ir'

/-- Batch-demangle Rust v0 and Itanium C++ symbols in `ir` without external file hints. -/
def demangleProfileIR (ir : ProfileIR) (isOwnedFn : String → Option String → Bool)
    (unsetEnv : Array String := #[]) (env : Array (String × String) := #[]) : IO ProfileIR :=
  demangleProfileIRWithHints ir isOwnedFn none unsetEnv env

/-- Sanitize environment variables before invoking the JDK `jfr` CLI tool, forwarding only
    `JAVA_HOME` and `PATH` and stripping JVM global option overrides. -/
def sanitizeJfrEnv (env : Array (String × String)) (unsetEnv : Array String) :
    Array (String × String) × Array String :=
  (env.filter fun (k, _) => k == "JAVA_HOME" || k == "PATH",
   unsetEnv ++ #["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"])

private def jfrEventsArg : ProfileEvent → String
  | .cpu   => "jdk.CPUTimeSample,jdk.ExecutionSample,jdk.NativeMethodSample"
  | .wall  => "profiler.WallClockSample,jdk.ExecutionSample,jdk.NativeMethodSample"
  | .lock  => "jdk.JavaMonitorEnter,jdk.ThreadPark"
  | .alloc => "jdk.ObjectAllocationInNewTLAB,jdk.ObjectAllocationOutsideTLAB,jdk.ObjectAllocationSample"

/-- Decode a binary `.jfr` file via `jfr print --json --stack-depth 256`, parse into `ProfileIR`
    for `event` with optional `[READY, DONE]` epoch-window scoping, demangle native frames, and
    return `(ir, nativeMethodSampleWeight)`. Only `JAVA_HOME` and `PATH` are forwarded so target
    JVM option vars never affect `jfr print`. -/
def decodeJfrFileWithMeta (jfrBin jfrPath : String)
    (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : IO (Except String (ProfileIR × Nat)) := do
  let (jfrEnv, jfrUnset) := sanitizeJfrEnv env unsetEnv
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let jfrJsonPath := (tmpAbs / "jfr.json").toString
      let r ← execTimedToFile #[jfrBin, "print", "--json", "--stack-depth", "256",
                                "--events", jfrEventsArg event,
                                jfrPath] jfrJsonPath "" timeoutMs jfrEnv jfrUnset
      if !r.succeeded then
        return .error s!"jfr print failed {r.errSummary}"
      let jsonBytes ← try IO.FS.readBinFile ⟨jfrJsonPath⟩
        catch e => return .error s!"failed to read jfr JSON output: {e}"
      match Json.parse (String.fromUTF8Lossy jsonBytes) with
      | .error e => return .error s!"failed to parse jfr JSON: {e}"
      | .ok root =>
        match importJfrJsonValueWithMetaAndDsos root 1000000 isOwnedFn epochWindows? event with
        | .ok (ir, natW, dsoHints) =>
          return .ok (← demangleProfileIRWithHints ir isOwnedFn (some dsoHints) unsetEnv jfrEnv, natW)
        | .error e => return .error s!"failed to parse jfr JSON: {e}"
  catch e =>
    return .error s!"JFR workspace error: {e}"

/-- Decode a binary `.jfr` file via `jfr print --json --stack-depth 256` into `ProfileIR`. -/
def decodeJfrFile (jfrBin jfrPath : String)
    (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (epochWindows? : Option (Array (Int × Int)) := none)
    (event : ProfileEvent := .cpu) : IO (Except String ProfileIR) := do
  return (← decodeJfrFileWithMeta jfrBin jfrPath isOwnedFn timeoutMs env unsetEnv epochWindows? event).map Prod.fst

private def isAsciiWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0b || b == 0x0c

/-- Scan at most the first 64 non-comment, non-blank lines (bounded at 64 KiB) of raw `data`
    without splitting the full file to detect `perf script` output (at least one tab-indented
    frame line and one colon-terminated non-comment header line). Skipping `#` comments and
    blank lines ensures `perf script --header` files with >64 header comments are still detected. -/
private def looksLikePerfScriptBytes (data : ByteArray) : Bool := Id.run do
  let limit := min data.size 65536
  let mut i : Nat := 0
  let mut nonCommentLines : Nat := 0
  let mut sawTab := false
  let mut sawHeader := false
  while i < limit && nonCommentLines < 64 && !(sawTab && sawHeader) do
    let lineStart := i
    while i < limit && data[i]! != 0x0a do
      i := i + 1
    let lineEnd := i
    if i < limit then i := i + 1
    if lineStart < lineEnd then
      if data[lineStart]! == 0x09 then
        nonCommentLines := nonCommentLines + 1
        sawTab := true
      else
        let mut s := lineStart
        while s < lineEnd && isAsciiWsByte data[s]! do
          s := s + 1
        let mut e := lineEnd
        while e > s && isAsciiWsByte data[e - 1]! do
          e := e - 1
        if s < e && data[s]! != 0x23 then
          nonCommentLines := nonCommentLines + 1
          if data[e - 1]! == 0x3a then
            sawHeader := true
  return sawTab && sawHeader

/-- Read a file as raw bytes, inflating gzip streams in-process via `Zip.Native.GzipDecode`.
    Returns `(bytes, wasGzip)`. -/
private def readBytesMaybeGz (path : String) (notFoundLabel : String := "file") :
    IO (Except String (ByteArray × Bool)) := do
  if !(← System.FilePath.pathExists ⟨path⟩) then
    return .error s!"{notFoundLabel} not found: {path}"
  let raw ← try IO.FS.readBinFile ⟨path⟩
    catch e => return .error s!"failed to read '{path}': {e}"
  let hasGzipMagic := raw.size >= 2 && raw[0]! == 0x1f && raw[1]! == 0x8b
  let wasGz := path.endsWith ".gz" || hasGzipMagic
  if wasGz then
    match Zip.Native.GzipDecode.decompress raw with
    | .error e  => return .error s!"failed to decompress '{path}': {e}"
    | .ok bytes => return .ok (bytes, true)
  else
    return .ok (raw, false)

/-- Read a text file, inflating gzip streams in-process via `Zip.Native.GzipDecode`. -/
private def readTextMaybeGz (path : String) : IO (Except String String) := do
  match ← readBytesMaybeGz path with
  | .ok (bytes, _) => return .ok (String.fromUTF8Lossy bytes)
  | .error e       => return .error e

/-- Discover an adjacent `samply` `.syms.json` (or `.syms.json.gz`) sidecar for `profilePath`. -/
def findSidecarSymsPath (profilePath : String) : IO (Option String) := do
  let baseName := (System.FilePath.mk profilePath).fileName.getD ""
  let stemOk (s : String) : Bool := !s.isEmpty && !s.endsWith "/"
  let rawCandidates : List String :=
    if profilePath.endsWith ".json.gz" && baseName != ".json.gz" then
      let noGz := (profilePath.dropEnd 3).copy
      let noJsonGz := (profilePath.dropEnd 8).copy
      [noGz ++ ".syms.json", noGz ++ ".syms.json.gz"] ++
      (if stemOk noJsonGz then [noJsonGz ++ ".syms.json", noJsonGz ++ ".syms.json.gz"] else []) ++
      [profilePath ++ ".syms.json"]
    else if profilePath.endsWith ".json" && baseName != ".json" then
      let noJson := (profilePath.dropEnd 5).copy
      [profilePath ++ ".syms.json", profilePath ++ ".syms.json.gz"] ++
      (if stemOk noJson then [noJson ++ ".syms.json", noJson ++ ".syms.json.gz"] else [])
    else
      [profilePath ++ ".syms.json", profilePath ++ ".syms.json.gz"]
  for c in rawCandidates do
    let fp : System.FilePath := ⟨c⟩
    if (← fp.pathExists) && !(← fp.isDir) then
      return some c
  return none

private def loadSidecarForPath (profPath : String) (symsPath? : Option String) :
    IO (Except String (Option SymsSidecar)) := do
  let resolvedSymsPath? ← match symsPath? with
    | some sp => pure (some sp)
    | none    => findSidecarSymsPath profPath
  match resolvedSymsPath? with
  | none => return .ok none
  | some sp =>
    match ← readTextMaybeGz sp with
    | .error e => return .error s!"failed to load sidecar '{sp}': {e}"
    | .ok sText =>
      match parseSymsJson sText with
      | .ok sc   => return .ok (some sc)
      | .error e => return .error s!"failed to parse sidecar '{sp}': {e}"

/-- Load a Firefox Profiler JSON (or `.json.gz`) profile with optional adjacent `.syms.json`
    sidecar. When `epochWindows?` is `some ws` and sample timestamps are present
    (`firefoxJsonHasSampleTimestamps`), filters samples to `ws` and returns `steadyScoped = true`;
    otherwise falls back to unfiltered import with `steadyScoped = false`. -/
def loadFirefoxProfileWithSidecar (profPath : String)
    (isOwnedFn : String → Option String → Bool)
    (epochWindows? : Option (Array (Int × Int)) := none)
    (symsPath? : Option String := none)
    (event : ProfileEvent := .cpu) : IO (Except String (ProfileIR × Bool)) := do
  let text ← match ← readTextMaybeGz profPath with
    | .ok t    => pure t
    | .error e => return .error e
  let root ← match Json.parse text with
    | .ok r    => pure r
    | .error e => return .error e
  let syms? ← match ← loadSidecarForPath profPath symsPath? with
    | .ok s    => pure s
    | .error e => return .error e
  let (effWs?, wasScoped) := match epochWindows? with
    | some ws =>
      if firefoxJsonHasSampleTimestamps root then (some ws, true)
      else (none, false)
    | none => (none, false)
  match importFirefoxProfilerJsonValue root isOwnedFn syms? effWs? event with
  | .ok ir   => return .ok (ir, wasScoped)
  | .error e => return .error e

private def hasJfrBinaryMagic (bs : ByteArray) : Bool :=
  bs.size >= 4 && bs[0]! == 0x46 && bs[1]! == 0x4c && bs[2]! == 0x52 && bs[3]! == 0x00

def loadProfileFile (path : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (symsPath? : Option String := none)
    (unsetEnv : Array String := #[])
    (env : Array (String × String) := #[])
    (event : ProfileEvent := .cpu) : IO (Except String ProfileIR) := do
  let (data, wasGz) ← match ← readBytesMaybeGz path "profile file" with
    | .ok x    => pure x
    | .error e => return .error e
  if hasJfrBinaryMagic data || path.endsWith ".jfr" || path.endsWith ".jfr.gz" then
    if let some sp := symsPath? then
      return .error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles"
    let some jfrBin ← findJdkTool none "jfr" "" env unsetEnv
      | return .error "JFR profile requires the JDK 'jfr' tool (not found via JAVA_HOME, /usr/libexec/java_home, or PATH)"
    if wasGz then
      return ← try
        IO.FS.withTempDir fun tmpDir => do
          let tmpAbs ← IO.FS.realPath tmpDir
          let tmpJfr := (tmpAbs / "decompressed.jfr").toString
          IO.FS.writeBinFile ⟨tmpJfr⟩ data
          decodeJfrFile jfrBin tmpJfr isOwnedFn (env := env) (unsetEnv := unsetEnv) (event := event)
      catch e =>
        return .error s!"JFR workspace error: {e}"
    else
      return ← decodeJfrFile jfrBin path isOwnedFn (env := env) (unsetEnv := unsetEnv) (event := event)
  let text := String.fromUTF8Lossy data
  let isJson := path.endsWith ".json" || path.endsWith ".json.gz" || text.trimAsciiStart.startsWith "{"
  let irHintsRes : Except String (ProfileIR × Option (Array (Option String))) ←
    if isJson then
      match Json.parse text with
      | .error e => pure (.error e)
      | .ok root =>
        if (jField? root "threads").isNone && (jField? root "nodes").isSome && (jField? root "columns").isSome then
          if let some sp := symsPath? then
            pure (.error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles")
          else if event != .cpu then
            pure (.error s!"xctrace JSON profiles only support --profile-event cpu (got '{event.asStr}')")
          else
            pure ((importXctraceShowJsonValue root isOwnedFn).map (·, none))
        else if (jField? root "recording" >>= (jField? · "events")).isSome then
          if let some sp := symsPath? then
            pure (.error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles")
          else
            pure ((importJfrJsonValueWithMetaAndDsos root 1000000 isOwnedFn none event).map
              fun (ir, _, dsoHints) => (ir, some dsoHints))
        else
          match ← loadSidecarForPath path symsPath? with
          | .error e   => pure (.error e)
          | .ok syms?  => pure ((importFirefoxProfilerJsonValue root isOwnedFn syms? none event).map (·, none))
    else
      if let some sp := symsPath? then
        pure (.error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles")
      else if looksLikePerfScriptBytes data then
        if event != .cpu then
          pure (.error s!"perf script profiles only support --profile-event cpu (got '{event.asStr}')")
        else
          let (ir, dsoHints) := importPerfScriptWithDsos text 1000000 isOwnedFn
          pure (.ok (ir, some dsoHints))
      else if event != .cpu then
        pure (.error s!"folded stack profiles only support --profile-event cpu (got '{event.asStr}')")
      else
        pure (.ok (importFoldedStacks text 1000000 isOwnedFn, none))
  match irHintsRes with
  | .ok (ir, hints?) => return .ok (← demangleProfileIRWithHints ir isOwnedFn hints? unsetEnv env)
  | .error e         => return .error e

end Melpomene.Profile
