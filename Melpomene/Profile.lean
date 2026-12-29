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
  let cpu := r.usage.userNs + r.usage.sysNs
  { wallNs := r.wallNs, userNs := r.usage.userNs, sysNs := r.usage.sysNs,
    offCpuWaitNs := if r.wallNs > cpu then r.wallNs - cpu else 0 }

structure Symbol where
  name     : String
  file     : Option String := none
  line     : Option Nat := none
  isOwned  : Bool := true
  deriving Repr, BEq

structure CctNode where
  parentId : Option Nat
  symbolId : Nat
  selfNs   : Nat := 0
  deriving Repr, BEq, Inhabited

structure ProfileIR where
  symbols  : Array Symbol
  cctNodes : Array CctNode
  deriving Repr, BEq

def totalSelfNs (nodes : Array CctNode) : Nat :=
  nodes.foldl (fun acc n => acc + n.selfNs) 0

/-- Default ownership heuristic: flags common libc/kernel/allocator/runtime/stdlib/venv frames as external. -/
def defaultSymbolIsOwned (sym : String) (fileOpt : Option String) : Bool :=
  let externalPrefixes := [
    "libc::", "libsystem", "libSystem", "libpthread", "libdyld", "dyld", "_libxpc_", "_xpc_",
    "_kernelrpc_", "mach_o::", "lsl::", "vm_protect", "malloc", "free", "realloc",
    "calloc", "memcpy", "memmove", "memset",
    "mi_malloc", "mi_free", "mi_realloc", "mi_calloc", "mi_heap_", "mi_page_", "mi_segment_", "_mi_",
    "pthread_", "_platform_", "_tlv_", "OUTLINED_FUNCTION_",
    "std::", "core::", "alloc::", "runtime.", "runtime_", "gc_",
    "<native>", "<GC>",
    "pypy_g_IncrementalMiniMarkGC_", "pypy_g_ArenaCollection_",
    "pypy_g_ll_malloc", "pypy_g__ll_malloc", "pypy_g_ll_arena", "pypy_g_rgc_",
    "lean_", "lean::", "[kernel", "[vdso]", "[unknown]", "kernel",
    "kevent", "mach_msg", "select", "poll"
  ]
  let isPyFile := fileOpt.map (·.endsWith ".py") |>.getD false
  -- Match CPython C-API / C-runtime prefixes only on non-`.py` frames so user Python dunders
  -- (`__getattr__`, `__call__`) and `Py*` user classes/crates (`Pyramid.build`, `PyAst::parse`) stay owned.
  let isCRuntimeSym :=
    !isPyFile &&
    (sym.startsWith "__" || sym.startsWith "_Py" ||
     (sym.startsWith "Py" && sym.contains '_' && !sym.contains '.' && !sym.contains "::"))
  let isSystemHex :=
    sym.startsWith "0x" &&
    (sym.contains "(dyld " || sym.contains "(libsystem" || sym.contains "(libSystem" ||
     sym.contains "(CoreFoundation " || sym.contains "(Foundation ")
  if (sym == "start" && fileOpt.isNone) || isSystemHex || isCRuntimeSym ||
     externalPrefixes.any (fun p => sym.startsWith p) then false
  else match fileOpt with
    | some f =>
      !(f.startsWith "/usr/" || f.startsWith "/System/" || f.startsWith "/Library/" ||
        f.startsWith "/lib/" || f.startsWith "/lib64/" ||
        f.startsWith "/opt/homebrew/" || f.startsWith "/usr/local/Cellar/" ||
        f.startsWith "[kernel" || f == "[vdso]" || f == "[unknown]" ||
        f.startsWith "<frozen " || f.startsWith "<attrs " ||
        f.contains "/site-packages/" || f.contains "/dist-packages/" ||
        f.contains "/.venv/" || f.contains "/lib/python3." ||
        f.contains "/lib/python2." || f.contains "/lib/pypy3." ||
        f.endsWith "/mel_py_suite.py")
    | none => true

private def normMacAliasPath (s : String) : String :=
  if s.startsWith "/private/var/" then "/var/" ++ (s.drop 13).toString
  else if s.startsWith "/private/tmp/" then "/tmp/" ++ (s.drop 13).toString
  else s

/-- Split a character list on `'*'` into literal segments (always non-empty). -/
def splitGlobSegments : List Char → List (List Char)
  | []      => [[]]
  | c :: ps =>
    if c == '*' then [] :: splitGlobSegments ps
    else
      match splitGlobSegments ps with
      | []      => [[c]]
      | s :: ss => (c :: s) :: ss

/-- Strip prefix `pfx` from `str`, returning the remaining suffix or `none`. -/
def stripCharPrefix : List Char → List Char → Option (List Char)
  | [], s            => some s
  | _ :: _, []       => none
  | p :: ps, c :: cs => if p == c then stripCharPrefix ps cs else none

/-- True when `sfx` is a suffix of `str`. -/
def hasCharSuffix (sfx str : List Char) : Bool :=
  if sfx.isEmpty then true
  else (stripCharPrefix sfx.reverse str.reverse).isSome

/-- Find the earliest occurrence of `needle` in `haystack` and return the suffix after it. -/
def findAfterCharSublist (needle : List Char) : List Char → Option (List Char)
  | []      => if needle.isEmpty then some [] else none
  | c :: cs =>
    match stripCharPrefix needle (c :: cs) with
    | some rest => some rest
    | none      => findAfterCharSublist needle cs

/-- Match the literal segments following the first `'*'` against `rem`: each non-final segment is
    matched greedily at its earliest occurrence (preventing exponential backtracking), and the final
    segment must match as a suffix of the remaining characters (preventing prefix/suffix overlap). -/
def matchGlobTail : List (List Char) → List Char → Bool
  | [], _            => false
  | [sfx], rem       => hasCharSuffix sfx rem
  | seg :: more, rem =>
    match findAfterCharSublist seg rem with
    | none      => false
    | some rem' => matchGlobTail more rem'

/-- Match pre-split `*`-glob literal segments against a character list (anchored to full input). -/
def globMatchSegments (segs : List (List Char)) (str : List Char) : Bool :=
  match segs with
  | []          => false
  | [exact]     => exact == str
  | pfx :: rest =>
    match stripCharPrefix pfx str with
    | none     => false
    | some rem => matchGlobTail rest rem

/-- Pure, total, non-backtracking `*`-glob matcher on character lists (anchored to full input). -/
def globMatchChars (pat str : List Char) : Bool :=
  globMatchSegments (splitGlobSegments pat) str

/-- Pure, total, non-backtracking `*`-glob matcher anchored to the full string
    (`*` matches zero or more arbitrary characters). -/
def globMatch (pat str : String) : Bool :=
  if pat == "*" then true
  else globMatchChars pat.toList str.toList

private structure CompiledOwnershipPat where
  isGlob        : Bool
  raw           : String
  norm          : String
  rel           : String
  rawStar       : Bool
  normStar      : Bool
  relStar       : Bool
  rawSegs       : List (List Char)
  normSegs      : List (List Char)
  relSegs       : List (List Char)
  allowNormRel  : Bool
  allowRelFiles : Bool

/-- Build a symbol/file ownership predicate supporting optional `!` exclusion patterns and `*`
    globs (e.g. `["jsonschema/", "!jsonschema/benchmarks/"]` or `["pypy_g_*", "!*GC_*"]`).
    Patterns without `*` use backwards-compatible prefix matching; patterns containing `*` use
    full-string `*`-glob matching (`globMatch`) across symbol names, raw/normalized paths, and
    project-root-relative paths. When `ownedPrefixes` contains positive entries, at least one
    positive entry must match and no `!` exclusion entry may match; when only `!` exclusions are
    given, `defaultSymbolIsOwned` is refined by those exclusions. Degenerate prefixes (`""`,
    `"/"`, `"."`, `"./"`) are ignored, and all-wildcard exclusions (`"!*"`, `"!**"`, `"!./*"`)
    are rejected so exclusions cannot silently discard all symbols (while `"*"` is permitted as
    an explicit positive include). Relative file patterns match files inside any `projectRoots`
    even when profiles emit absolute or `/private/var`-aliased source paths. -/
def makeOwnershipFn (ownedPrefixes : List String) (projectRoots : List String := []) :
    String → Option String → Bool :=
  let isDegeneratePrefix (p : String) : Bool :=
    p.isEmpty || p == "/" || p == "." || p == "./"
  let isAllWildcards (p : String) : Bool :=
    !p.isEmpty && p.all (· == '*')
  let stripDotSlash (s : String) : String :=
    if s.startsWith "./" then (s.drop 2).toString else s
  let cleaned := ownedPrefixes.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let excludes := cleaned.filterMap fun p =>
    if p.startsWith "!" then
      let rest := (p.drop 1).trimAscii.toString
      if isDegeneratePrefix rest || isAllWildcards rest || isAllWildcards (stripDotSlash rest) then none
      else some rest
    else none
  let includes := cleaned.filter fun p => !p.startsWith "!" && !isDegeneratePrefix p
  if includes.isEmpty && excludes.isEmpty then defaultSymbolIsOwned
  else
    let rootPrefixes : List String := projectRoots.filterMap fun r =>
      let clean := ((normMacAliasPath r).dropEndWhile (· == '/')).toString
      if clean.isEmpty then none else some (clean ++ "/")
    let compilePat (p : String) : CompiledOwnershipPat :=
      let pNorm := normMacAliasPath p
      let pRel := stripDotSlash p
      let isGlob := p.contains '*'
      { isGlob := isGlob,
        raw := p,
        norm := pNorm,
        rel := pRel,
        rawStar := p == "*",
        normStar := pNorm == "*",
        relStar := pRel == "*",
        rawSegs := if isGlob then splitGlobSegments p.toList else [],
        normSegs := if isGlob then splitGlobSegments pNorm.toList else [],
        relSegs := if isGlob then splitGlobSegments pRel.toList else [],
        allowNormRel := !pRel.isEmpty && (!isGlob || !isAllWildcards pRel),
        allowRelFiles := !pRel.isEmpty }
    let compiledIncludes := includes.map compilePat
    let compiledExcludes := excludes.map compilePat
    let matchSegs (isStar : Bool) (segs : List (List Char)) (s : String) : Bool :=
      isStar || globMatchSegments segs s.toList
    fun sym fileOpt =>
      let normFile? := fileOpt.map normMacAliasPath
      let normRelFile? := normFile?.map stripDotSlash
      let relFiles : List String := match normFile? with
        | some f => rootPrefixes.filterMap fun rp =>
            if f.startsWith rp then some (f.drop rp.length).toString else none
        | none => []
      let matchesPat (cp : CompiledOwnershipPat) : Bool :=
        if cp.isGlob then
          matchSegs cp.rawStar cp.rawSegs sym ||
          (fileOpt.map (matchSegs cp.rawStar cp.rawSegs) |>.getD false) ||
          (normFile?.map (matchSegs cp.normStar cp.normSegs) |>.getD false) ||
          (cp.allowNormRel && (normRelFile?.map (matchSegs cp.relStar cp.relSegs) |>.getD false)) ||
          (cp.allowRelFiles && relFiles.any (matchSegs cp.relStar cp.relSegs))
        else
          sym.startsWith cp.raw ||
          (fileOpt.map (·.startsWith cp.raw) |>.getD false) ||
          (normFile?.map (·.startsWith cp.norm) |>.getD false) ||
          (cp.allowNormRel && (normRelFile?.map (·.startsWith cp.rel) |>.getD false)) ||
          (cp.allowRelFiles && relFiles.any (·.startsWith cp.rel))
      let incOk :=
        if compiledIncludes.isEmpty then defaultSymbolIsOwned sym fileOpt
        else compiledIncludes.any matchesPat
      incOk && !compiledExcludes.any matchesPat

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
  go ir.cctNodes.size nodeIdx

def addBucketArr (buckets : Array Nat) (sid cost : Nat) : Array Nat :=
  if h : sid < buckets.size then buckets.set sid (buckets[sid] + cost) h else buckets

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
def amdahlCeiling (totalCost regionCost : Nat) : AmdahlCeiling :=
  if totalCost == 0 then .unavailable "no samples"
  else if regionCost >= totalCost then .unbounded
  else .bound (mkRat totalCost (totalCost - regionCost))

/-- Exact wall-time Amdahl ceiling when `cpuTotalNs ≤ wallNs`; returns `.unavailable` on parallel
    multi-thread runs (`cpuTotalNs > wallNs`) where on-CPU share does not bound wall time. -/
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
  file   : Option String := none
  costA  : Nat
  costB  : Nat
  delta  : Int
  deriving Repr, BEq

def mckenneyDelta (costA costB : Nat) : Int :=
  (costB : Int) - (costA : Int)

private def normDiffFileRoots (roots : List String) (file? : Option String) : Option String :=
  file?.map fun f =>
    let nf := normMacAliasPath f
    match roots.findSome? fun r =>
      let clean := (r.dropEndWhile (· == '/')).toString
      if clean.isEmpty then none
      else
        let pfx := normMacAliasPath (clean ++ "/")
        if nf.startsWith pfx then some (nf.drop pfx.length).toString else none
    with
    | some rel => rel
    | none     => nf

/-- Diff owned symbol attributions between two profiles keyed by `(isExternal, symbolName, normalizedFile)`
    so functions sharing a name (e.g. `__init__`, `<module>`, `<listcomp>`) across different files do
    not collide. Optional `rootA?`/`rootB?` (and `extraRootsA`/`extraRootsB`, e.g. for `--harness-from`)
    strip distinct worktree roots so identical repo files still align across detached worktrees. -/
def diffOwnedProfiles (irA irB : ProfileIR)
    (rootA? : Option String := none) (rootB? : Option String := none)
    (extraRootsA : List String := []) (extraRootsB : List String := []) :
    Array McKenneyEntry × Int := Id.run do
  let toCostMap (ir : ProfileIR) (a : OwnedAttribution) (roots : List String) :
      Std.HashMap (Bool × String × Option String) Nat := Id.run do
    let mut m : Std.HashMap (Bool × String × Option String) Nat := {}
    for (sid, c) in a.ownedCosts do
      let sym? := ir.symbols[sid]?
      let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
      let f? := normDiffFileRoots roots (sym?.bind Symbol.file)
      let key := (false, nm, f?)
      m := m.insert key (m.getD key 0 + c)
    if a.externalCost > 0 then
      let extKey : Bool × String × Option String := (true, "<external>", none)
      m := m.insert extKey (m.getD extKey 0 + a.externalCost)
    return m
  let aA := computeOwnedAttribution irA
  let aB := computeOwnedAttribution irB
  let mapA := toCostMap irA aA (rootA?.toList ++ extraRootsA)
  let mapB := toCostMap irB aB (rootB?.toList ++ extraRootsB)
  let mut out : Array McKenneyEntry := Array.mkEmpty (mapA.size + mapB.size)
  for (key, ca) in mapA do
    let cb := mapB.getD key 0
    out := out.push { symbol := key.2.1, file := key.2.2, costA := ca, costB := cb, delta := mckenneyDelta ca cb }
  for (key, cb) in mapB do
    if !mapA.contains key then
      out := out.push { symbol := key.2.1, file := key.2.2, costA := 0, costB := cb, delta := mckenneyDelta 0 cb }
  let sorted := out.qsort fun x y =>
    if x.delta.natAbs != y.delta.natAbs then x.delta.natAbs > y.delta.natAbs
    else if x.symbol != y.symbol then x.symbol < y.symbol
    else x.file.getD "" < y.file.getD ""
  return (sorted, mckenneyDelta aA.totalCost aB.totalCost)

/-! ### CCT Builder & Importers -/

/-- Resolved frame tuple `(symbolName, sourceFile, sourceLine)`. -/
abbrev ResolvedFrame := String × Option String × Option Nat

/-- Incremental CCT builder interning symbols by function identity `(name, sourceFile)` so
    multi-line DWARF samples within one function aggregate under a single attribution bucket. -/
private structure CctBuilder where
  symbols : Array Symbol := #[{ name := "<root>", isOwned := false }]
  symMap  : Std.HashMap (String × Option String × Bool) Nat := {}
  nodes   : Array CctNode := #[{ parentId := none, symbolId := 0 }]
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
    let sym : Symbol := { name, file := cleanFile, line := lineOpt, isOwned }
    ({ b with symbols := b.symbols.push sym, symMap := b.symMap.insert key id }, id)

private def CctBuilder.ensureChild (b : CctBuilder) (parentNodeId sid : Nat) : CctBuilder × Nat :=
  match b.edgeMap.get? (parentNodeId, sid) with
  | some nid => (b, nid)
  | none =>
    let nid := b.nodes.size
    let nodes := b.nodes.push { parentId := some parentNodeId, symbolId := sid }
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

/-- Merge multiple `ProfileIR` captures into a single CCT, aggregating identical call stacks
    across repeated runs to reduce sampling noise on short-lived workloads. -/
def mergeProfileIRs (irs : Array ProfileIR) : ProfileIR := Id.run do
  let mut b : CctBuilder := {}
  for ir in irs do
    for i in [0:ir.cctNodes.size] do
      let nd := ir.cctNodes[i]!
      if nd.selfNs == 0 then continue
      let path := cctNodePath ir i
      let frames := path.toList.filterMap fun sid =>
        match ir.symbols[sid]? with
        | some s =>
          if !s.isOwned && s.name == "<root>" && path.size == 1 then none
          else some (s.name, s.file, s.line, s.isOwned)
        | none => some (s!"sym_{sid}", none, none, false)
      b := b.addPath frames nd.selfNs
  return b.toIR

/-- Normalize a `div`-run merged profile back to average per-run nanoseconds (`no-op` for `div ≤ 1`). -/
def scaleProfileIR (ir : ProfileIR) (div : Nat) : ProfileIR :=
  if div <= 1 then ir
  else { ir with cctNodes := ir.cctNodes.map fun nd => { nd with selfNs := nd.selfNs / div } }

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
  let some threadsVal := jField? root "threads"
    | throw "Firefox Profiler JSON has no threads"
  let .arr threads := threadsVal
    | throw "Firefox Profiler JSON 'threads' must be an array"
  if threads.isEmpty then
    -- Zero-sample profiler exports (e.g. CPython 3.15 Tachyon `GeckoCollector` when a short
    -- `[READY, DONE]` window finishes within one sampling interval) emit `"threads": []` with `"meta"`.
    if (jField? root "meta").isSome then
      return { symbols := #[{ name := "<root>", isOwned := false }]
               cctNodes := #[{ parentId := none, symbolId := 0 }] }
    throw "Firefox Profiler JSON has no threads"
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
    for stId in [0:nStacks] do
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
  for idx in [0:nNodes] do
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

inductive ProfilerOpt where
  | auto | samply | perf | xctrace | python | none
  deriving BEq, Inhabited

def ProfilerOpt.asStr : ProfilerOpt → String
  | .auto    => "auto"
  | .samply  => "samply"
  | .perf    => "perf"
  | .xctrace => "xctrace"
  | .python  => "python"
  | .none    => "none"

inductive LiveCaptureResult where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (note? : Option String := none)
      (pyUsedTachyon? : Option Bool := none) (steadyScoped : Bool := false)
  | unavailable (reason : String)
  | failed (err : String)

private def isPyVersionSuffix (s : String) : Bool :=
  let digits := s.toList.takeWhile Char.isDigit
  let rest := s.toList.dropWhile Char.isDigit
  !digits.isEmpty && rest.all (fun c => c == 't' || c == 'd')

/-- True when `cmdArgv[0]` invokes a Python interpreter (`python`, `python3`, `python3.15t`, `pypy3`, ...). -/
def isPythonCommand (cmdArgv : Array String) : Bool :=
  match cmdArgv[0]? with
  | none => false
  | some exe =>
    let base := (System.FilePath.mk exe).fileName.getD exe
    base == "python" || base == "python3" || base == "python3t" || base == "pypy" || base == "pypy3" ||
    (base.startsWith "python3." && isPyVersionSuffix (base.drop 8).toString) ||
    (base.startsWith "pypy3." && isPyVersionSuffix (base.drop 6).toString)

private structure PyInvocation where
  pyExe      : String
  pyFlags    : Array String
  mode       : String
  target     : String
  targetArgs : Array String

private def parsePythonInvocation (cmdArgv : Array String) : Option PyInvocation := Id.run do
  if !isPythonCommand cmdArgv || cmdArgv.size < 2 then return none
  let pyExe := cmdArgv[0]!
  let mut flags : Array String := #[]
  let mut i : Nat := 1
  while i < cmdArgv.size do
    let tok := cmdArgv[i]!
    if tok == "-m" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "module", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-c" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "code", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-X" || tok == "-W" || tok == "--check-hash-based-pycs" then
      if i + 1 >= cmdArgv.size then return none
      flags := flags.push tok |>.push cmdArgv[i + 1]!
      i := i + 2
    else if tok == "-B" || tok == "-E" || tok == "-I" || tok == "-O" || tok == "-OO" ||
            tok == "-P" || tok == "-S" || tok == "-s" || tok == "-u" || tok == "-v" ||
            tok == "-q" || tok == "-b" || tok == "-bb" || tok == "-d" || tok == "-R" ||
            tok.startsWith "-X" || tok.startsWith "-W" || tok.startsWith "--check-hash-based-pycs=" then
      flags := flags.push tok
      i := i + 1
    else if tok == "-" || tok.startsWith "-" then
      return none
    else
      return some { pyExe, pyFlags := flags, mode := "script", target := tok,
                    targetArgs := cmdArgv.extract (i + 1) cmdArgv.size }
  return none

/-- Pure-stdlib Python `ITIMER_PROF` CPU sampler (single-thread main-frame sampling) emitting
    Firefox Profiler JSON calibrated to `time.process_time()` so sample weights reflect true
    CPU milliseconds on both macOS (~325 Hz kernel tick) and Linux (~1000 Hz) unprivileged.
    When `MEL_PY_PROF_TIMING=1` is set, exposes an inheritable in-process `MEL_TIMING_FD` pipe
    and supports repeatable `READY`/`DONE` pause/resume pairs so multi-case suites accumulate
    samples and CPU calibration strictly inside active timed windows. -/
private def melPyProfScript : String :=
  "import atexit, json, os, runpy, signal, sys, time, types\n" ++
  "_out = os.environ.pop('MEL_PY_PROF_OUT')\n" ++
  "_timing = os.environ.pop('MEL_PY_PROF_TIMING', '') == '1'\n" ++
  "_scoped_out = os.environ.pop('MEL_PY_PROF_SCOPED_OUT', '')\n" ++
  "_self = os.path.abspath(__file__)\n" ++
  "_counts, _total = {}, 0\n" ++
  "_scounts, _stotal = {}, 0\n" ++
  "_flushed = _in_handler = False\n" ++
  "_t0 = time.process_time()\n" ++
  "_r_fd = _w_fd = _r_orig = _w_orig = -1\n" ++
  "_r_id = _w_id = None\n" ++
  "_ctl_buf = bytearray()\n" ++
  "_ctl_over = False\n" ++
  "_saw_ready = _active = False\n" ++
  "_seg_start = 0.0\n" ++
  "_active_cpu = 0.0\n" ++
  "def _fd_id(fd):\n" ++
  "    try:\n" ++
  "        st = os.fstat(fd)\n" ++
  "        return (st.st_dev, st.st_ino)\n" ++
  "    except OSError:\n" ++
  "        return None\n" ++
  "if _timing:\n" ++
  "    _r_fd, _w_fd = os.pipe()\n" ++
  "    _r_orig, _w_orig = _r_fd, _w_fd\n" ++
  "    _r_id, _w_id = _fd_id(_r_orig), _fd_id(_w_orig)\n" ++
  "    os.set_blocking(_r_fd, False)\n" ++
  "    os.set_inheritable(_w_fd, True)\n" ++
  "    os.environ['MEL_TIMING_FD'] = str(_w_fd)\n" ++
  "def _drain_ctl():\n" ++
  "    global _r_fd, _ctl_over, _saw_ready, _active, _seg_start, _active_cpu\n" ++
  "    if _r_fd < 0:\n" ++
  "        return\n" ++
  "    rem = 65536\n" ++
  "    while rem > 0:\n" ++
  "        try:\n" ++
  "            chunk = os.read(_r_fd, 256)\n" ++
  "        except BlockingIOError:\n" ++
  "            return\n" ++
  "        except OSError:\n" ++
  "            _r_fd = -1\n" ++
  "            return\n" ++
  "        if not chunk:\n" ++
  "            _r_fd = -1\n" ++
  "            return\n" ++
  "        rem -= len(chunk)\n" ++
  "        now = time.process_time()\n" ++
  "        for b in chunk:\n" ++
  "            if b == 10:\n" ++
  "                if not _ctl_over:\n" ++
  "                    line = bytes(_ctl_buf).rstrip(b'\\r')\n" ++
  "                    if line == b'READY' and not _active:\n" ++
  "                        _seg_start = now\n" ++
  "                        _active = True\n" ++
  "                        _saw_ready = True\n" ++
  "                    elif line == b'DONE' and _active:\n" ++
  "                        if now > _seg_start:\n" ++
  "                            _active_cpu += (now - _seg_start)\n" ++
  "                        _active = False\n" ++
  "                _ctl_buf.clear()\n" ++
  "                _ctl_over = False\n" ++
  "            elif len(_ctl_buf) < 64:\n" ++
  "                _ctl_buf.append(b)\n" ++
  "            else:\n" ++
  "                _ctl_over = True\n" ++
  "def _handler(_sig, frame):\n" ++
  "    global _total, _stotal, _in_handler\n" ++
  "    if _flushed or _in_handler:\n" ++
  "        return\n" ++
  "    _in_handler = True\n" ++
  "    try:\n" ++
  "        if _timing:\n" ++
  "            _drain_ctl()\n" ++
  "            if _saw_ready and not _active:\n" ++
  "                return\n" ++
  "        stk = []\n" ++
  "        f = frame\n" ++
  "        while f is not None:\n" ++
  "            c = f.f_code\n" ++
  "            fn = c.co_filename\n" ++
  "            if fn != _self:\n" ++
  "                nm = getattr(c, 'co_qualname', None) or c.co_name\n" ++
  "                stk.append((nm, fn, f.f_lineno))\n" ++
  "            f = f.f_back\n" ++
  "        while stk and (stk[-1][1] == '<frozen runpy>' or stk[-1][1].endswith('/runpy.py') or stk[-1][1].endswith('\\\\runpy.py')):\n" ++
  "            stk.pop()\n" ++
  "        if _timing and _active:\n" ++
  "            _stotal += 1\n" ++
  "            if stk:\n" ++
  "                k = tuple(reversed(stk))\n" ++
  "                _scounts[k] = _scounts.get(k, 0) + 1\n" ++
  "        elif not (_timing and _saw_ready):\n" ++
  "            _total += 1\n" ++
  "            if stk:\n" ++
  "                k = tuple(reversed(stk))\n" ++
  "                _counts[k] = _counts.get(k, 0) + 1\n" ++
  "    finally:\n" ++
  "        _in_handler = False\n" ++
  "def _flush():\n" ++
  "    global _flushed, _active, _active_cpu\n" ++
  "    if _flushed:\n" ++
  "        return\n" ++
  "    _flushed = True\n" ++
  "    signal.setitimer(signal.ITIMER_PROF, 0)\n" ++
  "    signal.signal(signal.SIGPROF, signal.SIG_IGN)\n" ++
  "    if _timing:\n" ++
  "        _drain_ctl()\n" ++
  "        for fd, fid in ((_r_orig, _r_id), (_w_orig, _w_id)):\n" ++
  "            if fd >= 0 and fid is not None and _fd_id(fd) == fid:\n" ++
  "                try: os.close(fd)\n" ++
  "                except OSError: pass\n" ++
  "    use_steady = _timing and _saw_ready\n" ++
  "    if use_steady:\n" ++
  "        if _active:\n" ++
  "            now = time.process_time()\n" ++
  "            if now > _seg_start:\n" ++
  "                _active_cpu += (now - _seg_start)\n" ++
  "            _active = False\n" ++
  "        cpu_ms = max(0.001, _active_cpu * 1000.0)\n" ++
  "        use_counts, use_total = _scounts, _stotal\n" ++
  "    else:\n" ++
  "        cpu_ms = max(0.001, (time.process_time() - _t0) * 1000.0)\n" ++
  "        use_counts, use_total = _counts, _total\n" ++
  "    interval_ms = (cpu_ms / use_total) if use_total > 0 else 1.0\n" ++
  "    strs, str_idx = [], {}\n" ++
  "    def istr(s):\n" ++
  "        i = str_idx.get(s)\n" ++
  "        if i is None:\n" ++
  "            i = len(strs); strs.append(s); str_idx[s] = i\n" ++
  "        return i\n" ++
  "    func_idx, fn_name, fn_file, fn_line = {}, [], [], []\n" ++
  "    frame_idx, fr_func, fr_line = {}, [], []\n" ++
  "    stack_idx, st_frame, st_pref = {}, [], []\n" ++
  "    s_stack, s_weight = [], []\n" ++
  "    for stk, w in use_counts.items():\n" ++
  "        pref = None\n" ++
  "        for nm, fn, ln in stk:\n" ++
  "            fk = (nm, fn)\n" ++
  "            fi = func_idx.get(fk)\n" ++
  "            if fi is None:\n" ++
  "                fi = len(fn_name); func_idx[fk] = fi\n" ++
  "                fn_name.append(istr(nm)); fn_file.append(istr(fn)); fn_line.append(ln)\n" ++
  "            frk = (fi, ln)\n" ++
  "            fri = frame_idx.get(frk)\n" ++
  "            if fri is None:\n" ++
  "                fri = len(fr_func); frame_idx[frk] = fri\n" ++
  "                fr_func.append(fi); fr_line.append(ln)\n" ++
  "            sk = (pref, fri)\n" ++
  "            si = stack_idx.get(sk)\n" ++
  "            if si is None:\n" ++
  "                si = len(st_frame); stack_idx[sk] = si\n" ++
  "                st_frame.append(fri); st_pref.append(pref)\n" ++
  "            pref = si\n" ++
  "        if pref is not None:\n" ++
  "            s_stack.append(pref); s_weight.append(w)\n" ++
  "    payload = {\n" ++
  "        'meta': {'interval': interval_ms},\n" ++
  "        'threads': [{\n" ++
  "            'stringArray': strs,\n" ++
  "            'funcTable': {'name': fn_name, 'fileName': fn_file, 'lineNumber': fn_line},\n" ++
  "            'frameTable': {'func': fr_func, 'line': fr_line},\n" ++
  "            'stackTable': {'frame': st_frame, 'prefix': st_pref},\n" ++
  "            'samples': {'stack': s_stack, 'weight': s_weight},\n" ++
  "        }],\n" ++
  "    }\n" ++
  "    with open(_out, 'w', encoding='utf-8') as fh:\n" ++
  "        json.dump(payload, fh)\n" ++
  "    if use_steady and _scoped_out:\n" ++
  "        with open(_scoped_out, 'w', encoding='utf-8') as sf:\n" ++
  "            sf.write('1')\n" ++
  "_mode, _target, _args = sys.argv[1], sys.argv[2], sys.argv[3:]\n" ++
  "if sys.path and os.path.abspath(sys.path[0]) == os.path.dirname(_self):\n" ++
  "    sys.path.pop(0)\n" ++
  "_allow_path0 = (not getattr(sys.flags, 'safe_path', False)) and (not sys.flags.isolated)\n" ++
  "atexit.register(_flush)\n" ++
  "signal.signal(signal.SIGPROF, _handler)\n" ++
  "signal.siginterrupt(signal.SIGPROF, False)\n" ++
  "signal.setitimer(signal.ITIMER_PROF, 0.001, 0.001)\n" ++
  "try:\n" ++
  "    if _mode == 'script':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, os.path.dirname(os.path.realpath(_target)))\n" ++
  "        sys.argv = [_target, *_args]\n" ++
  "        runpy.run_path(_target, run_name='__main__')\n" ++
  "    elif _mode == 'module':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, os.getcwd())\n" ++
  "        sys.argv = [_target, *_args]\n" ++
  "        runpy.run_module(_target, run_name='__main__', alter_sys=True)\n" ++
  "    elif _mode == 'code':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, '')\n" ++
  "        sys.argv = ['-c', *_args]\n" ++
  "        _mod = types.ModuleType('__main__')\n" ++
  "        _mod.__dict__['__builtins__'] = __builtins__\n" ++
  "        sys.modules['__main__'] = _mod\n" ++
  "        exec(compile(_target, '<string>', 'exec'), _mod.__dict__, _mod.__dict__)\n" ++
  "finally:\n" ++
  "    _flush()\n"

/-- CPython 3.15 Tachyon steady-state attach wrapper: spawns the target Python command with an
    inheritable `MEL_TIMING_FD` pipe, attaches `SampleProfiler` immediately on startup (before
    `READY` to eliminate post-`READY` attach blind-spots), wraps `GeckoCollector` in a
    non-aggregating `_GatedCollector` whose `running` property and `collect()` gate dynamically
    on `state['active']` (eliminating `collector.running` TOCTOU and cross-window sample leaks),
    scales `collector.last_sample_time` to summed active window duration, and exports Gecko JSON. -/
private def melTachyonAttachScript : String :=
  "import os, subprocess, sys, threading, time\n" ++
  "from profiling.sampling.sample import GeckoCollector, SampleProfiler\n" ++
  "out_path = os.environ.pop('MEL_TACHYON_OUT')\n" ++
  "scoped_path = os.environ.pop('MEL_TACHYON_SCOPED_OUT', '')\n" ++
  "status_path = os.environ.pop('MEL_TACHYON_STATUS_OUT', '')\n" ++
  "def _write_status(msg):\n" ++
  "    if status_path:\n" ++
  "        try:\n" ++
  "            with open(status_path, 'w', encoding='utf-8') as sf:\n" ++
  "                sf.write(msg)\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "cmd = sys.argv[1:]\n" ++
  "r_fd, w_fd = os.pipe()\n" ++
  "os.set_inheritable(w_fd, True)\n" ++
  "child_env = dict(os.environ)\n" ++
  "child_env['MEL_TIMING_FD'] = str(w_fd)\n" ++
  "proc = subprocess.Popen(cmd, env=child_env, pass_fds=(w_fd,))\n" ++
  "os.close(w_fd)\n" ++
  "r_file = os.fdopen(r_fd, 'rb', buffering=0)\n" ++
  "collector = GeckoCollector(200)\n" ++
  "cond = threading.Condition()\n" ++
  "state = {'active': False, 'eof': False, 'saw_ready': False, 'active_ms': 0.0, 'seg_start': 0.0}\n" ++
  "class _GatedCollector:\n" ++
  "    def __init__(self, inner):\n" ++
  "        self._inner = inner\n" ++
  "        self.aggregating = False\n" ++
  "    @property\n" ++
  "    def running(self):\n" ++
  "        return state['active'] and not state['eof']\n" ++
  "    @running.setter\n" ++
  "    def running(self, _val):\n" ++
  "        pass\n" ++
  "    def __getattr__(self, name):\n" ++
  "        return getattr(self._inner, name)\n" ++
  "    def collect(self, stack_frames, timestamps_us=None):\n" ++
  "        if state['active']:\n" ++
  "            if timestamps_us is not None:\n" ++
  "                try:\n" ++
  "                    self._inner.collect(stack_frames, timestamps_us)\n" ++
  "                except TypeError:\n" ++
  "                    self._inner.collect(stack_frames)\n" ++
  "            else:\n" ++
  "                self._inner.collect(stack_frames)\n" ++
  "    def collect_failed_sample(self):\n" ++
  "        if state['active']:\n" ++
  "            self._inner.collect_failed_sample()\n" ++
  "gated = _GatedCollector(collector)\n" ++
  "def _watch():\n" ++
  "    try:\n" ++
  "        for raw in r_file:\n" ++
  "            tok = raw.strip()\n" ++
  "            now_ms = time.monotonic() * 1000.0\n" ++
  "            with cond:\n" ++
  "                if tok == b'READY':\n" ++
  "                    if not state['active']:\n" ++
  "                        state['active'] = True\n" ++
  "                        state['saw_ready'] = True\n" ++
  "                        state['seg_start'] = now_ms\n" ++
  "                        cond.notify_all()\n" ++
  "                elif tok == b'DONE':\n" ++
  "                    if state['active']:\n" ++
  "                        state['active_ms'] += max(0.0, now_ms - state['seg_start'])\n" ++
  "                        state['active'] = False\n" ++
  "                        cond.notify_all()\n" ++
  "    except BaseException:\n" ++
  "        pass\n" ++
  "    finally:\n" ++
  "        now_ms = time.monotonic() * 1000.0\n" ++
  "        with cond:\n" ++
  "            if state['active']:\n" ++
  "                state['active_ms'] += max(0.0, now_ms - state['seg_start'])\n" ++
  "                state['active'] = False\n" ++
  "            state['eof'] = True\n" ++
  "            cond.notify_all()\n" ++
  "        try: r_file.close()\n" ++
  "        except OSError: pass\n" ++
  "t = threading.Thread(target=_watch, daemon=True)\n" ++
  "t.start()\n" ++
  "profiler = None\n" ++
  "rc = 0\n" ++
  "def _child_exiting():\n" ++
  "    if proc.poll() is not None or state['eof']:\n" ++
  "        return True\n" ++
  "    try:\n" ++
  "        proc.wait(timeout=0.15)\n" ++
  "        return True\n" ++
  "    except subprocess.TimeoutExpired:\n" ++
  "        return False\n" ++
  "try:\n" ++
  "    # Attach immediately after spawn (before READY) so _PyRuntime discovery finishes during\n" ++
  "    # child startup/warmup and zero samples are lost at the start of [READY, DONE].\n" ++
  "    attach_deadline = time.monotonic() + 2.0\n" ++
  "    while profiler is None:\n" ++
  "        if proc.poll() is not None or state['eof']:\n" ++
  "            break\n" ++
  "        try:\n" ++
  "            profiler = SampleProfiler(proc.pid, 200, all_threads=True, native=True)\n" ++
  "            break\n" ++
  "        except Exception:\n" ++
  "            if time.monotonic() >= attach_deadline:\n" ++
  "                if _child_exiting():\n" ++
  "                    break\n" ++
  "                _write_status('attach_failed')\n" ++
  "                raise\n" ++
  "            time.sleep(0.005)\n" ++
  "    while profiler is not None:\n" ++
  "        with cond:\n" ++
  "            while not state['active'] and not state['eof']:\n" ++
  "                cond.wait(timeout=0.05)\n" ++
  "                if proc.poll() is not None and not state['active']:\n" ++
  "                    break\n" ++
  "            if not state['active']:\n" ++
  "                if state['eof'] or proc.poll() is not None:\n" ++
  "                    break\n" ++
  "                continue\n" ++
  "        try:\n" ++
  "            profiler.sample(gated, duration_sec=None)\n" ++
  "        except (Exception, SystemExit):\n" ++
  "            if _child_exiting():\n" ++
  "                break\n" ++
  "            _write_status('attach_failed')\n" ++
  "            raise\n" ++
  "except BaseException:\n" ++
  "    if proc.poll() is None:\n" ++
  "        try: proc.terminate()\n" ++
  "        except OSError: pass\n" ++
  "        try: proc.wait(timeout=2.0)\n" ++
  "        except BaseException:\n" ++
  "            try: proc.kill()\n" ++
  "            except OSError: pass\n" ++
  "            try: proc.wait()\n" ++
  "            except BaseException: pass\n" ++
  "    raise\n" ++
  "finally:\n" ++
  "    rc = proc.wait()\n" ++
  "    t.join(timeout=1.0)\n" ++
  "if rc != 0:\n" ++
  "    _write_status(f'child_failed:{rc}')\n" ++
  "    raise SystemExit(rc)\n" ++
  "if not state['saw_ready']:\n" ++
  "    _write_status('no_ready')\n" ++
  "    raise SystemExit(2)\n" ++
  "if collector.sample_count > 0 and state['active_ms'] > 0.0:\n" ++
  "    collector.last_sample_time = state['active_ms']\n" ++
  "collector.export(out_path)\n" ++
  "if scoped_path:\n" ++
  "    with open(scoped_path, 'w', encoding='utf-8') as sf:\n" ++
  "        sf.write('1')\n"

private abbrev LiveCaptureFn :=
  String → Array String → (String → Option String → Bool) → Nat → String →
    Array (String × String) → Array String → Nat →
    IO (Except String (ProfileIR × Option String))

/-- Fast (~40 ms) probe checking whether CPython 3.15 Tachyon (`profiling.sampling`) is both
    installed and permitted by OS memory-access policy (avoiding running a long suite twice on
    unprivileged macOS where `task_for_pid` is denied, and letting us distinguish target crashes
    from profiler unavailability). Runs in the target `cwd` so relative interpreter paths resolve
    identically to the benchmark command. -/
private def probeTachyonPermitted (pyExe : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  let probeScript := (tmpAbs / "tach_probe.py").toString
  let probeOut := (tmpAbs / "tach_probe.json").toString
  IO.FS.writeFile ⟨probeScript⟩ "sum(range(50000))\n"
  let r ← execTimed #[pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a",
                      "-r", "5khz", "-o", probeOut, probeScript] cwd 5000 env unsetEnv
  return r.succeeded && (← System.FilePath.pathExists ⟨probeOut⟩)

/-- Distinguishes target benchmark failures/timeouts (never re-run under fallback backends)
    from profiler unavailability. -/
private inductive PyCaptureOutcome where
  | captured (ir : ProfileIR) (note? : Option String) (usedTachyon : Bool) (wasScoped : Bool)
  | targetFailed (err : String)
  | unavailable (err : String)

/-- `pyLock?`: `none` tries CPython 3.15 Tachyon (`--native --all-threads`, using steady-state
    `[READY, DONE]` attach when `timingScope` is active and OS permissions allow) then falls back
    to in-process `ITIMER_PROF` with repeatable `READY`/`DONE` toggling; `some true` requires
    Tachyon; `some false` runs `ITIMER_PROF` directly so multi-rep and base/cand never mix modes.
    Never silently double-runs a benchmark whose target process itself exited non-zero or timed out. -/
private def captureWithPython (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat) (cwd : String) (env : Array (String × String))
    (pyLock? : Option Bool := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[]) (minStackBytes : Nat := 0) : IO PyCaptureOutcome := do
  let some inv := parsePythonInvocation cmdArgv
    | return .unavailable "python profiler requires a Python command (<python> [flags] <script|-m mod|-c code> ...)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tachPath := (tmpAbs / "tachyon_profile.json").toString
      let itimerPath := (tmpAbs / "itimer_profile.json").toString
      let scopedPath := (tmpAbs / "steady.scoped").toString
      let statusPath := (tmpAbs / "tach.status").toString
      let canTachyon := inv.pyFlags.isEmpty && (inv.mode == "script" || inv.mode == "module")
      let tryTachyon := (pyLock? == some true) || (pyLock? != some false && canTachyon)
      if tryTachyon && canTachyon then
        let permitted ← probeTachyonPermitted inv.pyExe tmpAbs cwd env unsetEnv
        if permitted then
          if timingScope then
            let attachScript := (tmpAbs / "mel_tachyon_attach.py").toString
            IO.FS.writeFile ⟨attachScript⟩ melTachyonAttachScript
            let tachArgv := #[inv.pyExe, attachScript] ++ cmdArgv
            let cleanT := env.filter fun (k, _) =>
              k != "MEL_TACHYON_OUT" && k != "MEL_TACHYON_SCOPED_OUT" && k != "MEL_TACHYON_STATUS_OUT"
            let tEnv := cleanT.push ("MEL_TACHYON_OUT", tachPath)
              |>.push ("MEL_TACHYON_SCOPED_OUT", scopedPath)
              |>.push ("MEL_TACHYON_STATUS_OUT", statusPath)
            let rt ← execTimed tachArgv cwd timeoutMs tEnv unsetEnv (minStackBytes := minStackBytes)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              let wasScoped ← System.FilePath.pathExists ⟨scopedPath⟩
              match ← loadProfileFile tachPath isOwnedFn with
              | .ok ir =>
                let note? :=
                  if totalSelfNs ir.cctNodes == 0 then
                    some "python tachyon captured 0 samples in [READY, DONE] window"
                  else none
                return .captured ir note? true wasScoped
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              if ← System.FilePath.pathExists ⟨scopedPath⟩ then
                try IO.FS.removeFile ⟨scopedPath⟩ catch _ => pure ()
              let statusStr ←
                if ← System.FilePath.pathExists ⟨statusPath⟩ then
                  try IO.FS.readFile ⟨statusPath⟩ catch _ => pure ""
                else pure ""
              let statusTrim := statusStr.trimAscii.toString
              if rt.timedOut || statusTrim.startsWith "child_failed:" then
                return .targetFailed s!"python profile capture failed {rt.errSummary}"
              if statusTrim == "attach_failed" || statusTrim == "no_ready" then
                if pyLock? == some true then
                  return .unavailable s!"python tachyon steady-state attach unavailable ({statusTrim})"
              else
                return .targetFailed s!"python tachyon steady-state attach failed {rt.errSummary}"
          else
            let tachArgv :=
              #[inv.pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a", "-r", "5khz", "-o", tachPath] ++
              (if inv.mode == "module" then #["-m", inv.target] else #[inv.target]) ++ inv.targetArgs
            let rt ← execTimed tachArgv cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              match ← loadProfileFile tachPath isOwnedFn with
              | .ok ir =>
                let note? :=
                  if totalSelfNs ir.cctNodes == 0 then
                    some "python tachyon captured 0 samples (command may have exited faster than the sampling interval)"
                  else none
                return .captured ir note? true false
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              -- Since `probeTachyonPermitted` already verified Tachyon works, a non-zero target
              -- exit or timeout is a real benchmark failure rather than backend unavailability.
              return .targetFailed s!"python profile capture failed {rt.errSummary}"
        else if pyLock? == some true then
          return .unavailable "python tachyon backend is unavailable or lacks OS permissions"
      else if pyLock? == some true then
        return .unavailable "python tachyon backend is unavailable for commands with interpreter flags or -c"
      let scriptPath := (tmpAbs / "mel_py_prof.py").toString
      IO.FS.writeFile ⟨scriptPath⟩ melPyProfScript
      let itimerArgv := #[inv.pyExe] ++ inv.pyFlags ++ #[scriptPath, inv.mode, inv.target] ++ inv.targetArgs
      let cleanEnv := env.filter fun (k, _) =>
        k != "MEL_PY_PROF_OUT" && k != "MEL_PY_PROF_TIMING" && k != "MEL_PY_PROF_SCOPED_OUT"
      let pyEnv :=
        let e1 := cleanEnv.push ("MEL_PY_PROF_OUT", itimerPath)
        if timingScope then
          e1.push ("MEL_PY_PROF_TIMING", "1") |>.push ("MEL_PY_PROF_SCOPED_OUT", scopedPath)
        else e1
      let pyUnset := unsetEnv ++ (if timingScope then #[] else #["MEL_PY_PROF_TIMING", "MEL_PY_PROF_SCOPED_OUT"])
      let r ← execTimed itimerArgv cwd timeoutMs pyEnv pyUnset (minStackBytes := minStackBytes)
      if !r.succeeded then
        return .targetFailed s!"python profile capture failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨itimerPath⟩) then
        return .targetFailed s!"python profiler exited cleanly but did not write '{itimerPath}'"
      let wasScoped ← System.FilePath.pathExists ⟨scopedPath⟩
      match ← loadProfileFile itimerPath isOwnedFn with
      | .ok ir =>
        let note? :=
          if totalSelfNs ir.cctNodes == 0 then
            if wasScoped then
              some "python sampler captured 0 samples in [READY, DONE] window (steady-state window may be shorter than the 1 ms sampling interval)"
            else
              some "python sampler captured 0 samples (command may have exited faster than the sampling interval)"
          else none
        return .captured ir note? false wasScoped
      | .error e => return .targetFailed s!"failed to load python profile: {e}"
  catch e =>
    return .unavailable s!"python profiler workspace error: {e}"

private def captureWithSamply : LiveCaptureFn := fun samplyBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv minStackBytes => do
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let profPath := (tmpAbs / "profile.json.gz").toString
      let argv1 := #[samplyBin, "record", "--save-only", "--unstable-presymbolicate", "-o", profPath, "--"] ++ cmdArgv
      let r1 ← execTimed argv1 cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes)
      let mut usedPresym := true
      let r ←
        if r1.spawnErrno == 0 && !r1.timedOut && r1.exitCode != 0 &&
           r1.stderr.contains "unstable-presymbolicate" then
          usedPresym := false
          execTimed (#[samplyBin, "record", "--save-only", "-o", profPath, "--"] ++ cmdArgv) cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes)
        else pure r1
      if !r.succeeded then
        return .error s!"samply capture failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨profPath⟩) then
        return .error s!"samply exited cleanly but did not write '{profPath}'"
      let note? :=
        if !usedPresym then some "samply lacks --unstable-presymbolicate; native frames may be unsymbolicated"
        else none
      match ← loadProfileFile profPath isOwnedFn with
      | .ok ir   => return .ok (ir, note?)
      | .error e => return .error s!"failed to load samply profile: {e}"
  catch e =>
    return .error s!"samply workspace error: {e}"

private def captureWithPerf : LiveCaptureFn := fun perfBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv minStackBytes => do
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let perfData := (tmpAbs / "perf.data").toString
      let scriptOut := (tmpAbs / "perf.script").toString
      let r ← execTimed (#[perfBin, "record", "-e", "cpu-clock", "-F", "999", "-g", "-o", perfData, "--"] ++ cmdArgv) cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes)
      if !r.succeeded then
        return .error s!"perf record failed {r.errSummary}"
      let scr ← execTimedToFile #[perfBin, "script", "-i", perfData, "-F", "comm,pid,time,period,event,ip,sym,dso"] scriptOut "" timeoutMs
      if !scr.succeeded then
        return .error s!"perf script failed {scr.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨scriptOut⟩
        catch e => return .error s!"failed to read perf script output: {e}"
      return .ok (importPerfScript (String.fromUTF8Lossy raw) 1000000 isOwnedFn, none)
  catch e =>
    return .error s!"perf workspace error: {e}"

private def captureWithXctrace : LiveCaptureFn := fun xctraceBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv minStackBytes => do
  -- Fail fast on older Xcode (< 26) or CLT-only macOS where `xctrace show` is absent.
  let probe ← execTimed #[xctraceBin, "help", "show"] "" 10000
  if !probe.succeeded then
    return .error "xctrace 'show' is unavailable (requires Xcode 26+; install samply or upgrade Xcode)"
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
      let r ← execTimed recArgv cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes)
      if !r.succeeded then
        return .error s!"xctrace record failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨tracePath⟩) then
        return .error s!"xctrace exited cleanly but did not write '{tracePath}'"
      let showArgv := #[xctraceBin, "show", tracePath, "--track", "Time Profiler",
                        "--calltree", "Profile", "--include-source-info", "--format", "json"]
      let sh ← execTimedToFile showArgv jsonPath "" timeoutMs
      if !sh.succeeded then
        return .error s!"xctrace show failed {sh.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨jsonPath⟩
        catch e => return .error s!"failed to read xctrace calltree JSON: {e}"
      match importXctraceShowJson (String.fromUTF8Lossy raw) isOwnedFn with
      | .ok ir =>
        let note? :=
          if totalSelfNs ir.cctNodes == 0 then
            some "xctrace captured 0 samples (command may have exited faster than the 1 ms sampling interval)"
          else none
        return .ok (ir, note?)
      | .error e => return .error s!"failed to parse xctrace calltree JSON: {e}"
  catch e =>
    return .error s!"xctrace workspace error: {e}"

private def liveBackends : List (ProfilerOpt × LiveCaptureFn) := [
  (.samply, captureWithSamply),
  (.perf, captureWithPerf),
  (.xctrace, captureWithXctrace)
]

private def captureNativeAuto (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat) (cwd : String) (env : Array (String × String))
    (unsetEnv : Array String := #[]) (priorErrs : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0) : IO LiveCaptureResult := do
  let mut errs := priorErrs
  for (opt, fn) in liveBackends do
    if let some bin ← findInPath opt.asStr then
      match ← fn bin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv minStackBytes with
      | .ok (ir, note?) => return .captured opt ir note?
      | .error err      => errs := errs.push err
  if !errs.isEmpty then
    let joined := String.intercalate "; " errs.toList
    return .unavailable s!"live capture skipped ({joined}; pass --profiler samply|perf|xctrace|python to fail hard or {offlineFlagHint})"
  return .unavailable s!"neither 'samply', 'perf', nor 'xctrace' found in PATH; install samply or pass {offlineFlagHint}"

/-- Live-profile `cmdArgv` with `python`, `samply`, `perf`, or `xctrace`.
    In `.auto` mode, Python commands prefer the Python profiler (Tachyon `--gecko` with
    unprivileged `ITIMER_PROF` fallback) before native profilers, and missing or
    permission-blocked profilers degrade cleanly to `.unavailable`. -/
def captureLiveProfile (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (timeoutMs : Nat := 120000) (cwd : String := "")
    (env : Array (String × String) := #[]) (pyLock? : Option Bool := none)
    (timingScope : Bool := false) (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0) : IO LiveCaptureResult := do
  if cmdArgv.isEmpty then
    return .failed "cannot profile empty command"
  let runOne (opt : ProfilerOpt) (fn : LiveCaptureFn) : IO LiveCaptureResult := do
    let name := opt.asStr
    match ← findInPath name with
    | none => return .failed s!"profiler '{name}' not found in PATH"
    | some bin =>
      match ← fn bin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv minStackBytes with
      | .ok (ir, note?) => return .captured opt ir note? none false
      | .error err      => return .failed err
  match backend with
  | .none    => return .unavailable "live profiling disabled"
  | .python  =>
    match ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env pyLock? timingScope unsetEnv minStackBytes with
    | .captured ir note? usedTach isScoped => return .captured .python ir note? (some usedTach) isScoped
    | .targetFailed err                    => return .failed err
    | .unavailable err                     =>
      if pyLock? == some true then return .unavailable err
      else return .failed err
  | .samply  => runOne .samply captureWithSamply
  | .perf    => runOne .perf captureWithPerf
  | .xctrace => runOne .xctrace captureWithXctrace
  | .auto =>
    let mut errs : Array String := #[]
    if isPythonCommand cmdArgv then
      match ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env pyLock? timingScope unsetEnv minStackBytes with
      | .captured ir note? usedTach isScoped => return .captured .python ir note? (some usedTach) isScoped
      | .targetFailed err                    => return .failed err
      | .unavailable err                     =>
        if pyLock? == some true then return .unavailable err
        errs := errs.push err
    captureNativeAuto cmdArgv isOwnedFn timeoutMs cwd env unsetEnv errs offlineFlagHint minStackBytes

private def filterMergedNote (merged : ProfileIR) (note? : Option String) : Option String :=
  note?.filter fun msg => totalSelfNs merged.cctNodes == 0 || !msg.contains "captured 0 samples"

/-- Capture `reps` (≥ 1) live profiles with the same backend (and locked Python sub-backend),
    merge their CCTs via `mergeProfileIRs`, and normalize back to per-run nanoseconds. -/
def captureLiveProfileMulti (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (reps : Nat := 1) (timeoutMs : Nat := 120000)
    (cwd : String := "") (env : Array (String × String) := #[])
    (pyLock? : Option Bool := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0) : IO LiveCaptureResult := do
  let n := max 1 reps
  if n == 1 then
    return ← captureLiveProfile cmdArgv isOwnedFn backend timeoutMs cwd env pyLock? timingScope unsetEnv offlineFlagHint minStackBytes
  let tryPyFirst := backend == .python || (backend == .auto && isPythonCommand cmdArgv)
  let mut pyErrs : Array String := #[]
  if tryPyFirst then
    match ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env pyLock? timingScope unsetEnv minStackBytes with
    | .captured ir0 note0 usedTachyon scoped0 =>
      let mut irs : Array ProfileIR := #[ir0]
      let mut lastNote := note0
      let mut allScoped := scoped0
      for _ in [1:n] do
        match ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env (some usedTachyon) timingScope unsetEnv minStackBytes with
        | .captured irK noteK _ scopedK =>
          irs := irs.push irK
          if noteK.isSome then lastNote := noteK
          allScoped := allScoped && scopedK
        | .targetFailed err =>
          return .failed err
        | .unavailable err =>
          if backend == .auto then
            return .captured .python (scaleProfileIR (mergeProfileIRs irs) irs.size)
              (some s!"stopped after {irs.size}/{n} captures: {err}") (some usedTachyon) allScoped
          return .failed err
      let merged := scaleProfileIR (mergeProfileIRs irs) irs.size
      return .captured .python merged (filterMergedNote merged lastNote) (some usedTachyon) allScoped
    | .targetFailed err =>
      return .failed err
    | .unavailable err =>
      if pyLock? == some true then return .unavailable err
      if backend == .python then return .failed err
      pyErrs := pyErrs.push err
  let firstRes ←
    if backend == .auto && tryPyFirst then
      captureNativeAuto cmdArgv isOwnedFn timeoutMs cwd env unsetEnv pyErrs offlineFlagHint minStackBytes
    else
      captureLiveProfile cmdArgv isOwnedFn backend timeoutMs cwd env pyLock? timingScope unsetEnv offlineFlagHint minStackBytes
  match firstRes with
  | .unavailable r => return .unavailable r
  | .failed e      => return .failed e
  | .captured opt ir0 note0 usedTach? scoped0 =>
    let mut irs : Array ProfileIR := #[ir0]
    let mut lastNote := note0
    let mut allScoped := scoped0
    for _ in [1:n] do
      match ← captureLiveProfile cmdArgv isOwnedFn opt timeoutMs cwd env usedTach? timingScope unsetEnv offlineFlagHint minStackBytes with
      | .captured _ irK noteK _ scopedK =>
        irs := irs.push irK
        if noteK.isSome then lastNote := noteK
        allScoped := allScoped && scopedK
      | .failed err =>
        return .failed err
      | .unavailable r =>
        return .captured opt (scaleProfileIR (mergeProfileIRs irs) irs.size)
          (some s!"stopped after {irs.size}/{n} captures: {r}") usedTach? allScoped
    let merged := scaleProfileIR (mergeProfileIRs irs) irs.size
    return .captured opt merged (filterMergedNote merged lastNote) usedTach? allScoped

end Melpomene.Profile
