import Init.Data.Rat.Basic
import Lean.Data.Json
import Zip.Native.Gzip
import Melpomene.Exec

namespace Melpomene.Profile

open Lean Melpomene.Exec

/-!
# Profile Representation, Owned-Code Attribution, Amdahl Ceilings & McKenney Diffs

Supports folded stacks (`a;b;c 42`), Linux `perf script`, Firefox Profiler / `samply` JSON
(via `Lean.Data.Json`), `.syms.json` presymbolication sidecars, and in-process `.gz` inflation
(via `Zip.Native.GzipDecode`). Attribution computes exact total-cost conservation over an
`Array Nat` bucket table, exact-`Rat` Amdahl ceilings (on-CPU & wall-time), and exact signed-`Int`
McKenney diffs.
-/

structure WallTimeBreakdown where
  wallNs       : Nat
  userNs       : Nat
  sysNs        : Nat
  offCpuWaitNs : Nat
  deriving Repr, BEq

def WallTimeBreakdown.fromExec (r : ExecResult) : WallTimeBreakdown :=
  let cpu := r.userNs + r.sysNs
  { wallNs := r.wallNs, userNs := r.userNs, sysNs := r.sysNs,
    offCpuWaitNs := if r.wallNs > cpu then r.wallNs - cpu else 0 }

structure Symbol where
  symbolId : Nat
  name     : String
  file     : Option String := none
  line     : Option Nat := none
  isOwned  : Bool := true
  deriving Repr, BEq

structure CctNode where
  nodeId   : Nat
  parentId : Option Nat
  symbolId : Nat
  children : Array Nat := #[]
  selfNs   : Nat := 0
  deriving Repr, BEq, Inhabited

structure ProfileIR where
  symbols  : Array Symbol
  cctNodes : Array CctNode
  deriving Repr, BEq

def totalSelfNs (nodes : Array CctNode) : Nat :=
  nodes.foldl (fun acc n => acc + n.selfNs) 0

/-- Default ownership heuristic: flags common libc/kernel/allocator/runtime/idle frames as external. -/
def defaultSymbolIsOwned (sym : String) (fileOpt : Option String) : Bool :=
  let externalPrefixes := [
    "libc::", "libsystem", "libSystem", "libpthread", "libdyld", "dyld", "_libxpc_", "_xpc_",
    "_kernelrpc_", "mach_o::", "lsl::", "vm_protect", "malloc", "free", "realloc",
    "calloc", "memcpy", "memmove", "memset",
    "mi_malloc", "mi_free", "mi_realloc", "mi_calloc", "mi_heap_", "mi_page_", "mi_segment_", "_mi_",
    "pthread_", "__", "_platform_", "_tlv_", "OUTLINED_FUNCTION_",
    "std::", "core::", "alloc::", "runtime.", "runtime_", "gc_", "PyObject_", "PyEval_",
    "lean_", "lean::", "[kernel", "[vdso]", "[unknown]", "kernel",
    "kevent", "mach_msg", "select", "poll"
  ]
  let isSystemHex :=
    sym.startsWith "0x" &&
    (sym.contains "(dyld " || sym.contains "(libsystem" || sym.contains "(libSystem" ||
     sym.contains "(CoreFoundation " || sym.contains "(Foundation ")
  if (sym == "start" && fileOpt.isNone) || isSystemHex ||
     externalPrefixes.any (fun p => sym.startsWith p) then false
  else match fileOpt with
    | some f =>
      !(f.startsWith "/usr/" || f.startsWith "/System/" || f.startsWith "/Library/" ||
        f.startsWith "/lib/" || f.startsWith "/lib64/" ||
        f.startsWith "[kernel" || f == "[vdso]" || f == "[unknown]")
    | none => true

def makeOwnershipFn (ownedPrefixes : List String) : String → Option String → Bool :=
  if ownedPrefixes.isEmpty then defaultSymbolIsOwned
  else fun sym fileOpt =>
    ownedPrefixes.any (fun p => sym.startsWith p || (fileOpt.map (·.startsWith p) |>.getD false))

/-- Walk up the CCT from `nodeIdx` to find the deepest owned ancestor symbol ID. -/
def deepestOwnedAncestor (ir : ProfileIR) (nodeIdx : Nat) : Option Nat :=
  let rec go (fuel cur : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ir.cctNodes[cur]? with
      | none => none
      | some nd =>
        match ir.symbols[nd.symbolId]? with
        | some sym =>
          if sym.isOwned then some nd.symbolId
          else match nd.parentId with | none => none | some p => go fuel' p
        | none =>
          match nd.parentId with | none => none | some p => go fuel' p
  go (nodeIdx + 1) nodeIdx

def attributionAssignments (ir : ProfileIR) : List (Option Nat × Nat) :=
  (List.range ir.cctNodes.size).map fun i =>
    let cost := match ir.cctNodes[i]? with | some nd => nd.selfNs | none => 0
    (deepestOwnedAncestor ir i, cost)

def addBucketArr (buckets : Array Nat) (sid cost : Nat) : Array Nat :=
  if h : sid < buckets.size then buckets.set sid (buckets[sid] + cost) h else buckets

def aggregateAssignmentsArr (nSyms : Nat) (assigns : List (Option Nat × Nat)) : Array Nat × Nat :=
  assigns.foldl (fun (acc : Array Nat × Nat) (p : Option Nat × Nat) =>
    match p.1 with
    | some sid =>
      if sid < acc.1.size then (addBucketArr acc.1 sid p.2, acc.2)
      else (acc.1, acc.2 + p.2)
    | none => (acc.1, acc.2 + p.2)) (Array.replicate nSyms 0, 0)

/-- Single-pass zero-allocation owned-cost aggregation over `ir.cctNodes`, skipping zero-weight
    nodes without walking `deepestOwnedAncestor` or materializing an assignment list. -/
def aggregateCctLoop (ir : ProfileIR) (i : Nat) (buckets : Array Nat) (ext : Nat) : Array Nat × Nat :=
  if h : i < ir.cctNodes.size then
    let nd := ir.cctNodes[i]
    if nd.selfNs == 0 then
      aggregateCctLoop ir (i + 1) buckets ext
    else
      match deepestOwnedAncestor ir i with
      | some sid =>
        if sid < buckets.size then
          aggregateCctLoop ir (i + 1) (addBucketArr buckets sid nd.selfNs) ext
        else
          aggregateCctLoop ir (i + 1) buckets (ext + nd.selfNs)
      | none =>
        aggregateCctLoop ir (i + 1) buckets (ext + nd.selfNs)
  else (buckets, ext)
termination_by ir.cctNodes.size - i

def aggregateCctArr (ir : ProfileIR) : Array Nat × Nat :=
  aggregateCctLoop ir 0 (Array.replicate ir.symbols.size 0) 0

structure OwnedAttribution where
  ownedCosts   : Array (Nat × Nat)
  externalCost : Nat
  totalCost    : Nat
  deriving Repr, BEq

def computeOwnedAttribution (ir : ProfileIR) : OwnedAttribution :=
  let (buckets, ext) := aggregateCctArr ir
  let nonZero := Id.run do
    let mut out : Array (Nat × Nat) := #[]
    for i in [0:buckets.size] do
      let c := buckets[i]!
      if c > 0 then out := out.push (i, c)
    return out.qsort (fun a b => a.2 > b.2)
  let tot := buckets.foldl (· + ·) ext
  { ownedCosts := nonZero, externalCost := ext, totalCost := tot }

structure HotCallPath where
  ownerSid : Option Nat
  frames   : Array Nat
  costNs   : Nat
  deriving Repr, BEq

/-- Reconstruct root-to-node symbol IDs for `nodeIdx`, omitting a leading synthetic `<root>`
    sentinel when child frames exist and breaking immediately on any cycle. -/
def cctNodePath (ir : ProfileIR) (nodeIdx : Nat) : Array Nat :=
  let rec go (fuel cur : Nat) (visited acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if visited.contains cur then acc
      else
        match ir.cctNodes[cur]? with
        | none => acc
        | some nd =>
          let isSyntheticRoot :=
            nd.parentId.isNone &&
            match ir.symbols[nd.symbolId]? with
            | some s => !s.isOwned && s.name == "<root>"
            | none   => false
          let acc' :=
            if isSyntheticRoot && !acc.isEmpty then acc
            else nd.symbolId :: acc
          match nd.parentId with
          | none   => acc'
          | some p => go fuel' p (cur :: visited) acc'
  (go ir.cctNodes.size nodeIdx [] []).toArray

/-- Collect non-zero-weight CCT nodes as `(ownerSid, frames, costNs)` entries in index order. -/
def collectHotCallPathsLoop (ir : ProfileIR) (i : Nat) (acc : Array HotCallPath) : Array HotCallPath :=
  if h : i < ir.cctNodes.size then
    let nd := ir.cctNodes[i]
    if nd.selfNs == 0 then
      collectHotCallPathsLoop ir (i + 1) acc
    else
      let entry : HotCallPath := {
        ownerSid := deepestOwnedAncestor ir i
        frames   := cctNodePath ir i
        costNs   := nd.selfNs
      }
      collectHotCallPathsLoop ir (i + 1) (acc.push entry)
  else acc
termination_by ir.cctNodes.size - i

def collectHotCallPaths (ir : ProfileIR) : Array HotCallPath :=
  collectHotCallPathsLoop ir 0 #[]

/-- All non-zero-weight call paths sorted descending by `costNs`. -/
def computeHotCallPaths (ir : ProfileIR) : Array HotCallPath :=
  (collectHotCallPaths ir).qsort (fun a b => a.costNs > b.costNs)

inductive AmdahlCeiling where
  | bound (r : Rat)
  | unbounded
  | unavailable (reason : String)
  deriving Repr, BEq

/-- Exact on-CPU Amdahl ceiling `totalCost / (totalCost - regionCost)`. -/
def amdahlCeilingRat (totalCost regionCost : Nat) : Option Rat :=
  if totalCost == 0 || regionCost >= totalCost then none
  else some (mkRat totalCost (totalCost - regionCost))

def amdahlCeiling (totalCost regionCost : Nat) : AmdahlCeiling :=
  if totalCost == 0 then .unavailable "no samples"
  else if regionCost >= totalCost then .unbounded
  else .bound (mkRat totalCost (totalCost - regionCost))

/-- Exact wall-time Amdahl ceiling when `cpuTotalNs ≤ wallNs`; returns `none` on parallel
    multi-thread runs (`cpuTotalNs > wallNs`) where on-CPU share does not bound wall time. -/
def wallTimeAmdahlCeilingRat (wallNs cpuTotalNs sampleTotal regionOnCpu : Nat) : Option Rat :=
  if wallNs == 0 || sampleTotal == 0 then amdahlCeilingRat sampleTotal regionOnCpu
  else if cpuTotalNs > wallNs then none
  else
    let activeCpu := if cpuTotalNs == 0 then wallNs else cpuTotalNs
    let num := sampleTotal * wallNs
    let sub := regionOnCpu * activeCpu
    if sub >= num then none else some (mkRat num (num - sub))

def wallTimeAmdahlCeiling (wallNs cpuTotalNs sampleTotal regionOnCpu : Nat) : AmdahlCeiling :=
  if sampleTotal == 0 then .unavailable "no samples"
  else if wallNs == 0 then .unavailable "no wall-time measurement"
  else if cpuTotalNs > wallNs then .unavailable "parallel workload"
  else
    let activeCpu := if cpuTotalNs == 0 then wallNs else cpuTotalNs
    let num := sampleTotal * wallNs
    let sub := regionOnCpu * activeCpu
    if sub >= num then .unbounded else .bound (mkRat num (num - sub))

structure McKenneyEntry where
  symbol : String
  costA  : Nat
  costB  : Nat
  delta  : Int
  deriving Repr, BEq

def mckenneyDelta (costA costB : Nat) : Int :=
  (costB : Int) - (costA : Int)

def diffOwnedProfiles (irA irB : ProfileIR) : Array McKenneyEntry × Int := Id.run do
  let aA := computeOwnedAttribution irA
  let aB := computeOwnedAttribution irB
  let mut mapA : Std.HashMap String Nat := {}
  let mut mapB : Std.HashMap String Nat := {}
  for (sid, c) in aA.ownedCosts do
    let nm := (irA.symbols[sid]?.map Symbol.name).getD s!"sym_{sid}"
    mapA := mapA.insert nm (mapA.getD nm 0 + c)
  if aA.externalCost > 0 then mapA := mapA.insert "<external>" aA.externalCost
  for (sid, c) in aB.ownedCosts do
    let nm := (irB.symbols[sid]?.map Symbol.name).getD s!"sym_{sid}"
    mapB := mapB.insert nm (mapB.getD nm 0 + c)
  if aB.externalCost > 0 then mapB := mapB.insert "<external>" aB.externalCost
  let mut seen : Std.HashMap String Unit := {}
  let mut out : Array McKenneyEntry := #[]
  for (nm, _) in mapA.toArray ++ mapB.toArray do
    if seen.contains nm then continue
    seen := seen.insert nm ()
    let ca := mapA.getD nm 0; let cb := mapB.getD nm 0
    out := out.push { symbol := nm, costA := ca, costB := cb, delta := mckenneyDelta ca cb }
  let sorted := out.qsort (fun x y => x.delta.natAbs > y.delta.natAbs)
  return (sorted, mckenneyDelta aA.totalCost aB.totalCost)

/-! ### CCT Builder & Importers -/

/-- Resolved frame tuple `(symbolName, sourceFile, sourceLine)`. -/
abbrev ResolvedFrame := String × Option String × Option Nat

/-- Incremental CCT builder interning symbols by function identity `(name, sourceFile)` so
    multi-line DWARF samples within one function aggregate under a single attribution bucket. -/
private structure CctBuilder where
  symbols : Array Symbol := #[{ symbolId := 0, name := "<root>", isOwned := false }]
  symMap  : Std.HashMap (String × Option String × Bool) Nat := {}
  nodes   : Array CctNode := #[{ nodeId := 0, parentId := none, symbolId := 0 }]
  edgeMap : Std.HashMap (Nat × Nat) Nat := {}

private def CctBuilder.internSym (b : CctBuilder) (name : String)
    (fileOpt : Option String) (lineOpt : Option Nat) (isOwned : Bool) : CctBuilder × Nat :=
  let cleanFile := fileOpt.filter (!·.isEmpty)
  let key := (name, cleanFile, isOwned)
  match b.symMap.get? key with
  | some id =>
    match lineOpt, b.symbols[id]? with
    | some l, some sym =>
      if sym.line.isNone then
        ({ b with symbols := b.symbols.modify id fun s => { s with line := some l } }, id)
      else (b, id)
    | _, _ => (b, id)
  | none =>
    let id := b.symbols.size
    let sym : Symbol := { symbolId := id, name, file := cleanFile, line := lineOpt, isOwned }
    ({ b with symbols := b.symbols.push sym, symMap := b.symMap.insert key id }, id)

private def CctBuilder.ensureChild (b : CctBuilder) (parentNodeId sid : Nat) : CctBuilder × Nat :=
  match b.edgeMap.get? (parentNodeId, sid) with
  | some nid => (b, nid)
  | none =>
    let nid := b.nodes.size
    let nodes := (b.nodes.push { nodeId := nid, parentId := some parentNodeId, symbolId := sid }).modify
      parentNodeId fun pnd => { pnd with children := pnd.children.push nid }
    ({ b with nodes, edgeMap := b.edgeMap.insert (parentNodeId, sid) nid }, nid)

private def CctBuilder.addSelfNs (b : CctBuilder) (nodeId weightNs : Nat) : CctBuilder :=
  if weightNs == 0 then b
  else { b with nodes := b.nodes.modify nodeId fun nd => { nd with selfNs := nd.selfNs + weightNs } }

private def CctBuilder.addPath (b : CctBuilder)
    (frames : List (String × Option String × Option Nat × Bool)) (weightNs : Nat) : CctBuilder := Id.run do
  let mut st := b
  let mut cur : Nat := 0
  for (name, fileOpt, lineOpt, owned) in frames do
    let (st1, sid) := st.internSym name fileOpt lineOpt owned
    let (st2, nid) := st1.ensureChild cur sid
    st := st2; cur := nid
  return st.addSelfNs cur weightNs

private def CctBuilder.toIR (b : CctBuilder) : ProfileIR :=
  { symbols := b.symbols, cctNodes := b.nodes }

def importFoldedStacks (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : ProfileIR := Id.run do
  let mut b : CctBuilder := {}
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn " "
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
  debugName      : String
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
        let framesJson := (jField? row "frames").orElse fun _ => jField? row "inline_frames"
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
    outLibs := outLibs.push { debugName, debugIdNorm, codeIdNorm, entries := sorted, knownAddresses := known }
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
    (if !debugName.isEmpty && !idNorm.isEmpty then byIdx (syms.byDebugKey.get? (debugName, idNorm)) else none)
    |>.orElse (fun _ => if !codeNorm.isEmpty then byIdx (syms.byCodeId.get? codeNorm) else none)
    |>.orElse (fun _ => if !idNorm.isEmpty then byIdx (syms.byDebugId.get? idNorm) else none)
  idMatch.orElse fun _ =>
    let nameCand :=
      (if !debugName.isEmpty then byIdx (syms.byName.get? debugName) else none)
      |>.orElse (fun _ => if !name.isEmpty then byIdx (syms.byName.get? name) else none)
    -- Never match by name when non-empty debug/code IDs disagree (prevents stale sidecar corruption).
    nameCand.filter fun ls =>
      (idNorm.isEmpty || ls.debugIdNorm.isEmpty) && (codeNorm.isEmpty || ls.codeIdNorm.isEmpty)

private def tableField? (th : Json) (shared? : Option Json) (k : String) : Option Json :=
  (jField? th k).orElse fun _ => shared? >>= (jField? · k)

private def isHexPlaceholder (s : String) : Bool :=
  s.startsWith "0x" && s.length > 2

private def importFirefoxProfilerJsonValue (root : Json)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (syms? : Option SymsSidecar := none) : Except String ProfileIR := do
  let rawInterval := (jField? root "meta" >>= (jField? · "interval") >>= jFloat?).getD 1.0
  let intervalMs := if rawInterval > 0.0 && rawInterval.isFinite then rawInterval else 1.0
  let threads := jArr (jField? root "threads")
  if threads.isEmpty then throw "Firefox Profiler JSON has no threads"
  let matchedLibs : Array (Option LibSyms) := match syms? with
    | none      => #[]
    | some syms => (jArr (jField? root "libs")).map (matchProfileLib syms)
  let shared? := jField? root "shared"
  let sharedStrs := (jArr (shared? >>= (jField? · "stringArray"))).map fun v => (jStr? v).getD ""
  let sharedSourceFiles := jArr (shared? >>= (jField? · "sources") >>= (jField? · "filename"))
  let mut b : CctBuilder := {}
  for th in threads do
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
    let mut frameSymIds : Array (Array Nat) := Array.mkEmpty nFrames
    for fid in [0:nFrames] do
      let fnId? := frameFuncs[fid]? >>= jNat?
      let baseNm :=
        (fnId?.bind fun fnId => (funcNames[fnId]? >>= jNat?).bind fun i => strs[i]?).getD s!"frame_{fid}"
      let baseFile := (fnId?.bind fun fnId =>
        let legacy := (funcFiles[fnId]? >>= jNat?).bind fun i => strs[i]?
        let modern := (funcSources[fnId]? >>= jNat?).bind fun srcId =>
          (sourceFiles[srcId]? >>= jNat?).bind fun i => strs[i]?
        legacy.orElse fun _ => modern).filter (!·.isEmpty)
      let baseLine :=
        (frameLines[fid]? >>= jNat?).orElse fun _ => fnId?.bind fun fnId => funcLines[fnId]? >>= jNat?
      let fromSyms? : Option (List ResolvedFrame) :=
        if matchedLibs.isEmpty then none
        else do
          let nid? := frameNativeSyms[fid]? >>= jNat?
          let rva ← (frameAddrs[fid]? >>= jNat?).orElse fun _ => nid?.bind fun nid => nativeSymAddrs[nid]? >>= jNat?
          let libIdx ←
            (fnId?.bind fun fnId => (funcResources[fnId]? >>= jNat?).bind fun rid => resLibs[rid]? >>= jNat?).orElse
              fun _ => nid?.bind fun nid => nativeSymLibs[nid]? >>= jNat?
          let libSyms ← (matchedLibs[libIdx]?).join
          let entry ← libSyms.lookupRva rva
          if !alreadyInlined && !entry.frames.isEmpty then
            pure entry.frames.reverse
          else if !alreadyInlined || isHexPlaceholder baseNm then
            pure [(entry.symbol, baseFile, baseLine)]
          else
            none
      let frames := fromSyms?.getD [(baseNm, baseFile, baseLine)]
      let mut sids : Array Nat := Array.mkEmpty frames.length
      for (nm, fOpt, lOpt) in frames do
        let cleanF := fOpt.filter (!·.isEmpty)
        let (b', sid) := b.internSym nm cleanF lOpt (isOwnedFn nm cleanF)
        b := b'; sids := sids.push sid
      frameSymIds := frameSymIds.push sids
    let stackTbl := tableField? th shared? "stackTable"
    let stackFrames := jArr (stackTbl >>= (jField? · "frame"))
    let stackPrefixes := jArr (stackTbl >>= (jField? · "prefix"))
    let samples := jField? th "samples"
    let weightType := (samples >>= (jField? · "weightType") >>= jStr?).getD "samples"
    let nsPerUnit :=
      if weightType == "tracing-ms" then 1000000.0
      else if weightType == "samples" then intervalMs * 1000000.0
      else 1.0
    let sampleStacks := jArr (samples >>= (jField? · "stack"))
    let sampleWeights := jArr (samples >>= (jField? · "weight"))
    let cpuDeltas := jArr (samples >>= (jField? · "threadCPUDelta"))
    let hasWeightArr := !sampleWeights.isEmpty
    let filterIdleCpu :=
      !hasWeightArr && cpuDeltas.size == sampleStacks.size &&
      cpuDeltas.any fun v => (jNat? v).getD 0 > 0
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
      for hIdx : idx in [0:nSamples] do
        match sampleStacks[idx] with
        | .num sn =>
          if sn.exponent == 0 && sn.mantissa >= 0 then
            let stId := sn.mantissa.natAbs
            if hSt : stId < stackWeights.size then
              if filterIdleCpu then
                match cpuDeltas[idx]? with
                | some (.num cn) => if cn.exponent != 0 || cn.mantissa <= 0 then continue
                | _              => continue
              let wNs : Nat :=
                if hasWeightArr then
                  if hW : idx < nWeights then
                    sampleWeightToNs sampleWeights[idx] nsPerUnit exactUnitNs maxExactW
                  else 0
                else defaultWeightNs
              if wNs > 0 then
                stackWeights := stackWeights.set stId (stackWeights[stId] + wNs) hSt
        | _ => pure ()
    -- Pass 2 (`O(stackTable)`): memoize `stackId -> cctNodeId` so each unique stack is inserted once.
    let mut stackCct : Array (Option Nat) := Array.replicate nStacks none
    let mut seenStamp : Array Nat := Array.replicate nStacks 0
    let maxDepth := min 4096 (nStacks + 1)
    for stId in [0:nStacks] do
      let wNs := stackWeights[stId]!
      if wNs == 0 then continue
      -- Collect unmemoized suffix from `stId` up to the nearest already-memoized ancestor,
      -- breaking immediately on any cycle in `stackPrefixes`.
      let stamp := stId + 1
      let mut pending : List Nat := []
      let mut cur? : Option Nat := some stId
      let mut baseCct : Nat := 0
      let mut fuel : Nat := maxDepth
      while fuel > 0 do
        fuel := fuel - 1
        let some sid := cur? | break
        if sid >= nStacks then break
        match stackCct[sid]! with
        | some cached => baseCct := cached; break
        | none =>
          if seenStamp[sid]! == stamp then break
          seenStamp := seenStamp.set! sid stamp
          pending := sid :: pending
          cur? := stackPrefixes[sid]? >>= jNat?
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
    (syms? : Option SymsSidecar := none) : Except String ProfileIR := do
  let root ← Json.parse text
  importFirefoxProfilerJsonValue root isOwnedFn syms?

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
            let head := (String.ofList (cs.extract 0 (idx - 1)).toList).trimAscii.toString
            let tag := (String.ofList (cs.extract (idx + 1) (cs.size - 1)).toList).trimAscii.toString
            let dso? := if tag.isEmpty || tag == "inlined" then none else some tag
            return (head, dso?)
          else return (s, none)
    return (s, none)

private def stripHexOffset (sym : String) : String :=
  match (sym.splitOn "+0x").reverse with
  | hexPart :: revHead =>
    if !revHead.isEmpty && !hexPart.isEmpty && hexPart.all isAsciiHex then
      (String.intercalate "+0x" revHead.reverse).trimAscii.toString
    else sym
  | _ => sym

private def isPerfIpToken (tok : String) : Bool :=
  if tok.startsWith "0x" then tok.length > 2 && (tok.drop 2).toString.all isAsciiHex
  else tok.length >= 6 && tok.all isAsciiHex

private def parsePerfFrameLine (raw : String) : Option (String × Option String) :=
  let s := raw.trimAscii.toString
  if s.isEmpty then none
  else
    let cs := s.toList
    let tok0 := String.ofList (cs.takeWhile fun c => c != ' ' && c != '\t')
    let tail := (String.ofList (cs.dropWhile fun c => c != ' ' && c != '\t')).trimAscii.toString
    let afterIp := if isPerfIpToken tok0 && !tail.isEmpty then tail else s
    let (rawSym, dso?) := splitTrailingParenTag afterIp
    let sym := stripHexOffset rawSym
    if sym.isEmpty then none else some (sym, dso?)

private def isPerfTimestampTok (tok : String) : Bool :=
  if !tok.endsWith ":" then false
  else
    let body := (tok.dropEnd 1).toString
    match body.splitOn "." with
    | [s, frac] => !s.isEmpty && !frac.isEmpty && s.all Char.isDigit && frac.all Char.isDigit
    | _ => false

/-- Parse adaptive sample `period` from a `perf script` header line (`comm pid time: <period> event:`),
    locating the `<sec>.<frac>:` timestamp token so colons inside `comm` (e.g. `kworker/u16:2`) never confuse it. -/
private def parsePerfHeaderPeriod (trimmed : String) : Option Nat :=
  let rec go : List String → Option Nat
    | [] => none
    | t :: next :: rest =>
      if isPerfTimestampTok t then next.toNat?.filter (· > 0)
      else go (next :: rest)
    | [_] => none
  go ((trimmed.splitOn " ").flatMap (·.splitOn "\t") |>.filter (!·.isEmpty))

/-- Parse `perf script` call-graph output into `ProfileIR`.
    Only tab-indented lines are stack frames (headers are right-aligned with leading spaces via `%16s`),
    and frames are emitted leaf-to-root so prepending yields root-to-leaf order. -/
def importPerfScript (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : ProfileIR := Id.run do
  let mut b : CctBuilder := {}
  let mut curFrames : List (String × Option String × Option Nat × Bool) := []
  let mut curWeight : Nat := nsPerSample
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      if !curFrames.isEmpty then b := b.addPath curFrames curWeight
      curFrames := []; curWeight := nsPerSample
    else if trimmed.startsWith "#" then
      continue
    else if raw.startsWith "\t" then
      if let some (fnNm, dso?) := parsePerfFrameLine raw then
        -- Pass DSO for ownership checks without polluting source-file `Symbol.file`.
        curFrames := (fnNm, none, none, isOwnedFn fnNm dso?) :: curFrames
    else
      if !curFrames.isEmpty then b := b.addPath curFrames curWeight
      curFrames := []
      curWeight := (parsePerfHeaderPeriod trimmed).getD nsPerSample
  if !curFrames.isEmpty then b := b.addPath curFrames curWeight
  return b.toIR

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
  let trimmed := raw.trimAscii.toString
  let (noDisasm, hadDisasm) :=
    if trimmed.endsWith " [disassembly]" then ((trimmed.dropEnd 14).toString.trimAscii.toString, true)
    else (trimmed, false)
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
  match unit with
  | "ns"        => some 1.0
  | "us" | "µs" | "μs" => some 1000.0
  | "ms"        => some 1000000.0
  | "s"         => some 1000000000.0
  | "min"       => some 60000000000.0
  | "h"         => some 3600000000000.0
  | _           => none

private def isXctraceWrapperName (nm : String) : Bool :=
  if nm.startsWith "Main Thread" || nm.startsWith "Thread " || nm == "All Processes" then true
  else
    let (_, tag?) := splitTrailingParenTag nm
    match tag? with
    | some tag =>
      (!tag.isEmpty && tag.all Char.isDigit) ||
      (tag.startsWith "0x" && tag.length > 2 && (tag.drop 2).toString.all isAsciiHex)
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
  let mut parents : Array (Option Nat) := Array.mkEmpty nNodes
  let mut names : Array String := Array.mkEmpty nNodes
  let mut selfWeights : Array Nat := Array.mkEmpty nNodes
  for idx in [0:nNodes] do
    let nd := nodesArr[idx]!
    parents := parents.push (jField? nd "parentIndex" >>= jNat?)
    names := names.push ((jField? nd "name" >>= jStr?).getD s!"node_{idx}")
    let rawW := (jField? nd "columns" >>= (jField? · "Self Weight") >>= (jField? · "value") >>= jFloat?).getD 0.0
    let wNs := if !rawW.isFinite || rawW <= 0.0 then 0 else scaledFloatToNs (rawW * unitMul + 0.5)
    selfWeights := selfWeights.push wNs
  let mut b : CctBuilder := {}
  let mut nodeCct : Array (Option Nat) := Array.replicate nNodes none
  let mut seenStamp : Array Nat := Array.replicate nNodes 0
  let maxDepth := min 4096 (nNodes + 1)
  for idx in [0:nNodes] do
    let wNs := selfWeights[idx]!
    if wNs == 0 then continue
    let stamp := idx + 1
    let mut pending : List Nat := []
    let mut cur? : Option Nat := some idx
    let mut baseCct : Nat := 0
    let mut fuel : Nat := maxDepth
    while fuel > 0 do
      fuel := fuel - 1
      let some i := cur? | break
      if i >= nNodes then break
      match nodeCct[i]! with
      | some cached => baseCct := cached; break
      | none =>
        if seenStamp[i]! == stamp then break
        seenStamp := seenStamp.set! i stamp
        pending := i :: pending
        cur? := parents[i]!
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

private def looksLikePerfScript (text : String) : Bool :=
  let lines := (text.splitOn "\n").take 64
  lines.any (·.startsWith "\t") &&
  lines.any fun l =>
    let t := l.trimAscii.toString
    !l.startsWith "\t" && !t.isEmpty && !t.startsWith "#" && t.endsWith ":"

/-- Read a text file, inflating gzip streams in-process via `Zip.Native.GzipDecode`. -/
private def readTextMaybeGz (path : String) : IO (Except String String) := do
  if !(← System.FilePath.pathExists ⟨path⟩) then
    return .error s!"file not found: {path}"
  let raw ← try IO.FS.readBinFile ⟨path⟩
    catch e => return .error s!"failed to read '{path}': {e}"
  let hasGzipMagic := raw.size >= 2 && raw[0]! == 0x1f && raw[1]! == 0x8b
  if path.endsWith ".gz" || hasGzipMagic then
    match Zip.Native.GzipDecode.decompress raw with
    | .error e    => return .error s!"failed to decompress '{path}': {e}"
    | .ok bytes   => return .ok (String.fromUTF8Lossy bytes)
  else
    return .ok (String.fromUTF8Lossy raw)

/-- Discover an adjacent `samply` `.syms.json` (or `.syms.json.gz`) sidecar for `profilePath`. -/
def findSidecarSymsPath (profilePath : String) : IO (Option String) := do
  let baseName := (System.FilePath.mk profilePath).fileName.getD ""
  let stemOk (s : String) : Bool := !s.isEmpty && !s.endsWith "/"
  let rawCandidates : List String :=
    if profilePath.endsWith ".json.gz" && baseName != ".json.gz" then
      let noGz := (profilePath.dropEnd 3).toString
      let noJsonGz := (profilePath.dropEnd 8).toString
      [noGz ++ ".syms.json", noGz ++ ".syms.json.gz"] ++
      (if stemOk noJsonGz then [noJsonGz ++ ".syms.json", noJsonGz ++ ".syms.json.gz"] else []) ++
      [profilePath ++ ".syms.json"]
    else if profilePath.endsWith ".json" && baseName != ".json" then
      let noJson := (profilePath.dropEnd 5).toString
      [profilePath ++ ".syms.json", profilePath ++ ".syms.json.gz"] ++
      (if stemOk noJson then [noJson ++ ".syms.json", noJson ++ ".syms.json.gz"] else [])
    else
      [profilePath ++ ".syms.json", profilePath ++ ".syms.json.gz"]
  for c in rawCandidates do
    let fp : System.FilePath := ⟨c⟩
    if (← fp.pathExists) && !(← fp.isDir) then
      return some c
  return none

def loadProfileFile (path : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (symsPath? : Option String := none) : IO (Except String ProfileIR) := do
  let text ← match ← readTextMaybeGz path with
    | .ok t    => pure t
    | .error e => return .error (if e.startsWith "file not found:" then s!"profile {e}" else e)
  let isJson := path.endsWith ".json" || path.endsWith ".json.gz" || text.trimAsciiStart.startsWith "{"
  if isJson then
    let root ← match Json.parse text with
      | .ok r    => pure r
      | .error e => return .error e
    if (jField? root "threads").isNone && (jField? root "nodes").isSome && (jField? root "columns").isSome then
      if let some sp := symsPath? then
        return .error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles"
      return importXctraceShowJsonValue root isOwnedFn
    let resolvedSymsPath? ← match symsPath? with
      | some sp => pure (some sp)
      | none    => findSidecarSymsPath path
    let syms? ← match resolvedSymsPath? with
      | none => pure none
      | some sp =>
        match ← readTextMaybeGz sp with
        | .error e => return .error s!"failed to load sidecar '{sp}': {e}"
        | .ok sText =>
          match parseSymsJson sText with
          | .ok sc   => pure (some sc)
          | .error e => return .error s!"failed to parse sidecar '{sp}': {e}"
    return importFirefoxProfilerJsonValue root isOwnedFn syms?
  else
    if let some sp := symsPath? then
      return .error s!"--syms '{sp}' is only supported for Firefox Profiler JSON profiles"
    if looksLikePerfScript text then
      return .ok (importPerfScript text 1000000 isOwnedFn)
    return .ok (importFoldedStacks text 1000000 isOwnedFn)

inductive LiveCaptureResult where
  | captured (profiler : String) (ir : ProfileIR) (note? : Option String := none)
  | unavailable (reason : String)
  | failed (err : String)

private def captureWithSamply (samplyBin : String) (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool) (timeoutMs : Nat) (cwd : String := "") : IO LiveCaptureResult := do
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let profPath := (tmpAbs / "profile.json.gz").toString
      let argv1 := #[samplyBin, "record", "--save-only", "--unstable-presymbolicate", "-o", profPath, "--"] ++ cmdArgv
      let r1 ← execTimed argv1 cwd timeoutMs
      let mut usedPresym := true
      let r ←
        if r1.spawnErrno == 0 && !r1.timedOut && r1.exitCode != 0 &&
           r1.stderr.contains "unstable-presymbolicate" then
          usedPresym := false
          execTimed (#[samplyBin, "record", "--save-only", "-o", profPath, "--"] ++ cmdArgv) cwd timeoutMs
        else pure r1
      if !r.succeeded then
        return .failed s!"samply capture failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨profPath⟩) then
        return .failed s!"samply exited cleanly but did not write '{profPath}'"
      let note? :=
        if !usedPresym then some "samply lacks --unstable-presymbolicate; native frames may be unsymbolicated"
        else none
      match ← loadProfileFile profPath isOwnedFn with
      | .ok ir   => return .captured "samply" ir note?
      | .error e => return .failed s!"failed to load samply profile: {e}"
  catch e =>
    return .failed s!"samply workspace error: {e}"

private def captureWithPerf (perfBin : String) (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool) (timeoutMs : Nat) (cwd : String := "") : IO LiveCaptureResult := do
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let perfData := (tmpAbs / "perf.data").toString
      let scriptOut := (tmpAbs / "perf.script").toString
      let r ← execTimed (#[perfBin, "record", "-F", "999", "-g", "-o", perfData, "--"] ++ cmdArgv) cwd timeoutMs
      if !r.succeeded then
        return .failed s!"perf record failed {r.errSummary}"
      let scr ← execTimedToFile #[perfBin, "script", "-i", perfData, "-F", "comm,pid,time,period,event,ip,sym,dso"] scriptOut "" timeoutMs
      if !scr.succeeded then
        return .failed s!"perf script failed {scr.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨scriptOut⟩
        catch e => return .failed s!"failed to read perf script output: {e}"
      return .captured "perf" (importPerfScript (String.fromUTF8Lossy raw) 1000000 isOwnedFn) none
  catch e =>
    return .failed s!"perf workspace error: {e}"

private def captureWithXctrace (xctraceBin : String) (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool) (timeoutMs : Nat) (cwd : String := "") : IO LiveCaptureResult := do
  -- Fail fast on older Xcode (< 26) or CLT-only macOS where `xctrace show` is absent.
  let probe ← execTimed #[xctraceBin, "help", "show"] "" 10000
  if !probe.succeeded then
    return .failed "xctrace 'show' is unavailable (requires Xcode 26+; install samply or upgrade Xcode)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tracePath := (tmpAbs / "profile.trace").toString
      let jsonPath := (tmpAbs / "calltree.json").toString
      -- Resolve relative path executables against an absolute base directory so Instruments XPC
      -- launches the exact binary without double-prepending a relative `cwd`.
      let launchArgv ←
        if !cmdArgv.isEmpty && cmdArgv[0]!.contains '/' && !cmdArgv[0]!.startsWith "/" then do
          let baseDir ← if cwd.isEmpty then IO.currentDir else IO.FS.realPath ⟨cwd⟩
          pure (cmdArgv.set! 0 (baseDir / cmdArgv[0]!).toString)
        else pure cmdArgv
      let recArgv := #[xctraceBin, "record", "--template", "Time Profiler", "--no-prompt",
                       "--output", tracePath, "--launch", "--"] ++ launchArgv
      let r ← execTimed recArgv cwd timeoutMs
      if !r.succeeded then
        return .failed s!"xctrace record failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨tracePath⟩) then
        return .failed s!"xctrace exited cleanly but did not write '{tracePath}'"
      let showArgv := #[xctraceBin, "show", tracePath, "--track", "Time Profiler",
                        "--calltree", "Profile", "--include-source-info", "--format", "json"]
      let sh ← execTimedToFile showArgv jsonPath "" timeoutMs
      if !sh.succeeded then
        return .failed s!"xctrace show failed {sh.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨jsonPath⟩
        catch e => return .failed s!"failed to read xctrace calltree JSON: {e}"
      match importXctraceShowJson (String.fromUTF8Lossy raw) isOwnedFn with
      | .ok ir =>
        let note? :=
          if totalSelfNs ir.cctNodes == 0 then
            some "xctrace captured 0 samples (command may have exited faster than the 1 ms sampling interval)"
          else none
        return .captured "xctrace" ir note?
      | .error e => return .failed s!"failed to parse xctrace calltree JSON: {e}"
  catch e =>
    return .failed s!"xctrace workspace error: {e}"

/-- Live-profile `cmdArgv` with `samply`, `perf`, or `xctrace` (`backend` in `{"auto", "samply", "perf", "xctrace"}`).
    In `"auto"` mode, missing or permission-blocked profilers degrade to `.unavailable` so
    callers still receive wall-time and RSS diagnostics. -/
def captureLiveProfile (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : String := "auto") (timeoutMs : Nat := 120000) (cwd : String := "") : IO LiveCaptureResult := do
  if cmdArgv.isEmpty then
    return .failed "cannot profile empty command"
  match backend with
  | "samply" =>
    match ← findInPath "samply" with
    | some bin => captureWithSamply bin cmdArgv isOwnedFn timeoutMs cwd
    | none     => return .failed "profiler 'samply' not found in PATH"
  | "perf" =>
    match ← findInPath "perf" with
    | some bin => captureWithPerf bin cmdArgv isOwnedFn timeoutMs cwd
    | none     => return .failed "profiler 'perf' not found in PATH"
  | "xctrace" =>
    match ← findInPath "xctrace" with
    | some bin => captureWithXctrace bin cmdArgv isOwnedFn timeoutMs cwd
    | none     => return .failed "profiler 'xctrace' not found in PATH"
  | "auto" =>
    let mut errs : Array String := #[]
    if let some bin ← findInPath "samply" then
      match ← captureWithSamply bin cmdArgv isOwnedFn timeoutMs cwd with
      | .captured p ir n => return .captured p ir n
      | .failed err      => errs := errs.push err
      | .unavailable r   => errs := errs.push r
    if let some bin ← findInPath "perf" then
      match ← captureWithPerf bin cmdArgv isOwnedFn timeoutMs cwd with
      | .captured p ir n => return .captured p ir n
      | .failed err      => errs := errs.push err
      | .unavailable r   => errs := errs.push r
    if let some bin ← findInPath "xctrace" then
      match ← captureWithXctrace bin cmdArgv isOwnedFn timeoutMs cwd with
      | .captured p ir n => return .captured p ir n
      | .failed err      => errs := errs.push err
      | .unavailable r   => errs := errs.push r
    if !errs.isEmpty then
      let joined := String.intercalate "; " errs.toList
      return .unavailable s!"live capture skipped ({joined}; pass --profiler samply|perf|xctrace to fail hard or --profile <file>)"
    return .unavailable "neither 'samply', 'perf', nor 'xctrace' found in PATH; install samply or pass --profile <file>"
  | other =>
    return .failed s!"unknown profiler '{other}' (expected auto, samply, perf, xctrace, or none)"

end Melpomene.Profile
