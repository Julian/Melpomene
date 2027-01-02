module

public import Init.Data.Rat.Basic
public import Std.Data.HashMap
public import Melpomene.Exec

namespace Melpomene.Profile

open Melpomene.Exec

/-!
# Core Profile IR, Owned-Code Attribution, Amdahl Ceilings, McKenney Diffs & CCT Builder

Pure representation of Calling Context Trees (`ProfileIR`), profiling event channels
(`ProfileEvent`), symbol/file ownership predicates (with `*`-glob matching and Rust
`<crate::Type>::method` prefix normalization), exact total-cost conservation attribution
(`computeOwnedAttribution`), exact-`Rat` Amdahl ceilings (on-CPU & wall-time), exact signed-`Int`
McKenney diffs (`diffOwnedProfiles`), scaling emergent-hotspot classification
(`computeEmergentHotspots`), and incremental CCT construction/merging (`CctBuilder`,
`mergeProfileIRs`, `scaleProfileIR`).
-/

public section

/-- Profiling event/sampling channel captured by live or offline profilers. -/
inductive ProfileEvent where
  | cpu
  | wall
  | lock
  | alloc
  deriving BEq, Repr, Inhabited, DecidableEq

def ProfileEvent.asStr : ProfileEvent → String
  | .cpu   => "cpu"
  | .wall  => "wall"
  | .lock  => "lock"
  | .alloc => "alloc"

def ProfileEvent.parse? : String → Option ProfileEvent
  | "cpu"   => some .cpu
  | "wall"  => some .wall
  | "lock"  => some .lock
  | "alloc" => some .alloc
  | _       => none

def ProfileEvent.isBytes : ProfileEvent → Bool
  | .alloc => true
  | _      => false

def ProfileEvent.unitStr : ProfileEvent → String
  | .alloc => "bytes"
  | _      => "ns"

/-- Build a unit-suffixed JSON field key (e.g. `costKey "attributed"` → `"attributed_bytes"` or `"attributed_ns"`). -/
def ProfileEvent.costKey (e : ProfileEvent) (stem : String) : String :=
  s!"{stem}_{e.unitStr}"

/-- Rounded basis-points share `round(num * 10000 / den)` (`0` when `den == 0`). -/
def divRoundBps (num den : Nat) : Nat :=
  if den == 0 then 0 else (num * 10000 + den / 2) / den

/-- Format a basis-points integer as a two-decimal percentage string (e.g. `1234` → `"12.34%"`). -/
def fmtBpsPct (bps : Nat) : String :=
  s!"{bps / 100}.{if bps % 100 < 10 then "0" else ""}{bps % 100}%"

/-- Join non-empty optional notes with `"; "` (`none` when all entries are `none` or empty). -/
def joinNotes? (notes : List (Option String)) : Option String :=
  let xs := notes.filterMap fun s? => s?.filter (!·.isEmpty)
  if xs.isEmpty then none else some (String.intercalate "; " xs)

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

end

def isPyVersionSuffix (s : String) : Bool :=
  let cs := s.toList
  let digits := cs.takeWhile Char.isDigit
  let rest := cs.dropWhile Char.isDigit
  !digits.isEmpty && rest.all (fun c => c == 't' || c == 'd')

/-- True when `cmdArgv[0]` invokes a Python interpreter (`python`, `python3`, `python3.15t`, `pypy3`, ...). -/
public def isPythonCommand (cmdArgv : Array String) : Bool :=
  match cmdArgv[0]? with
  | none => false
  | some exe =>
    let base := (System.FilePath.mk exe).fileName.getD exe
    base == "python" || base == "python3" || base == "python3t" || base == "pypy" || base == "pypy3" ||
    (base.startsWith "python3." && isPyVersionSuffix (base.drop 8).copy) ||
    (base.startsWith "pypy3." && isPyVersionSuffix (base.drop 6).copy)

@[expose] public section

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

/-- Strip Rust demangled `<...>` receiver wrappers (`<`, `<&`, `<&mut `, `<*const `, `<*mut `, `<[`)
    from the front of a symbol name so crate prefixes match inherent and trait impls cleanly. -/
def stripRustReceiverPrefix? (sym : String) : Option String :=
  if !sym.startsWith "<" then none
  else
    let s1 := (sym.drop 1).copy
    let s2 :=
      if s1.startsWith "&mut " then (s1.drop 5).copy
      else if s1.startsWith "&" then (s1.drop 1).copy
      else if s1.startsWith "*const " then (s1.drop 7).copy
      else if s1.startsWith "*mut " then (s1.drop 5).copy
      else if s1.startsWith "[" then (s1.drop 1).copy
      else s1
    some s2

/-- Match symbol prefix `pfx` against `sym`, handling Rust demangled inherent/trait-impl
    self-types (`<crate::Type>::method`, `<&crate::Type as Trait>::method`,
    `<&mut crate::Type as Trait>::method`, `<*const crate::Type>::method`,
    `<*mut crate::Type>::method`, `<[crate::Type]>::method`) when `pfx` contains `"::"` and
    does not itself start with `'<'`. Never matches generic type arguments inside an external
    container (e.g. `<alloc::vec::Vec<crate::Foo>>::retain`). -/
def symMatchesPrefix (pfx sym : String) : Bool :=
  if sym.startsWith pfx then true
  else if pfx.contains "::" && !pfx.startsWith "<" then
    match stripRustReceiverPrefix? sym with
    | some rest => rest.startsWith pfx
    | none      => false
  else false

/-- Extract the trait path after top-level `" as "` inside a Rust demangled
    `<Type as Trait>::method` symbol (angle-bracket depth 1 only). Never matches `" as "`
    nested inside generic type arguments (`depth >= 2`) or outside the outermost `<...>`. -/
def rustTopLevelTraitAfterAs? (sym : String) : Option String :=
  let rec scan (depth : Nat) : List Char → Option String
    | [] => none
    | '-' :: '>' :: rest => scan depth rest
    | '<' :: rest => scan (depth + 1) rest
    | '>' :: rest =>
      if depth <= 1 then none
      else scan (depth - 1) rest
    | ' ' :: 'a' :: 's' :: ' ' :: rest =>
      if depth == 1 then some (String.ofList rest)
      else scan depth rest
    | _ :: rest => scan depth rest
  match sym.toList with
  | '<' :: rest => scan 1 rest
  | _           => none

/-- Match user-configured owned prefix `pfx` against `sym`, handling direct prefixes, Rust
    `<crate::Type>::method` receivers (`symMatchesPrefix`), and depth-1 owned trait impls
    (`<ExternalType as crate::Trait>::method`). -/
def symMatchesOwnedPrefix (pfx sym : String) : Bool :=
  if symMatchesPrefix pfx sym then true
  else if pfx.contains "::" && !pfx.startsWith "<" then
    match rustTopLevelTraitAfterAs? sym with
    | some traitPart => traitPart.startsWith pfx
    | none           => false
  else false

end

/-- True when `path` (or its basename) denotes a native shared library
    (`.dylib`, `.so`, `.so.<digit>*`, `.dll`, `.jnilib`, `.bundle`, and optionally `.tmp`
    for extracted JNI libraries). -/
public def isSharedLibFileName (path : String) (allowTmp : Bool := false) : Bool :=
  if path.isEmpty then false
  else
    let fileBase := ((path.splitOn "/").getLast?.getD path).toLower
    let hasVersionedSo : Bool :=
      match fileBase.splitOn ".so." with
      | stem :: rest :: _ => !stem.isEmpty && rest.toSlice.front?.any Char.isDigit
      | _                 => false
    fileBase.endsWith ".dylib" || fileBase.endsWith ".so" ||
    fileBase.endsWith ".dll" || fileBase.endsWith ".jnilib" ||
    fileBase.endsWith ".bundle" || (allowTmp && fileBase.endsWith ".tmp") ||
    hasVersionedSo

/-- Default ownership heuristic: flags common libc/kernel/allocator/runtime/stdlib/venv frames as external. -/
public def defaultSymbolIsOwned (sym : String) (fileOpt : Option String) : Bool :=
  let externalPrefixes := [
    "libc::", "libsystem", "libSystem", "libpthread", "libdyld", "dyld", "_libxpc_", "_xpc_",
    "_kernelrpc_", "mach_o::", "lsl::", "vm_protect", "malloc", "free", "realloc",
    "calloc", "memcpy", "memmove", "memset",
    "mi_malloc", "mi_free", "mi_realloc", "mi_calloc", "mi_heap_", "mi_page_", "mi_segment_", "_mi_",
    "pthread_", "_platform_", "_tlv_", "OUTLINED_FUNCTION_",
    "std::", "core::", "alloc::", "runtime.", "runtime_", "gc_",
    "java.", "javax.", "jdk.", "sun.", "com.sun.",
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
     externalPrefixes.any (fun p => symMatchesPrefix p sym) then false
  else match fileOpt with
    | some f =>
      let fileBase := ((f.splitOn "/").getLast?.getD f).toLower
      let isSystemRuntimeLib :=
        isSharedLibFileName f &&
        (fileBase.startsWith "libjvm." || fileBase.startsWith "libjava." ||
         fileBase.startsWith "libjimage." || fileBase.startsWith "libnio." ||
         fileBase.startsWith "libzip." || fileBase.startsWith "libnet." ||
         fileBase.startsWith "libasyncprofiler." || fileBase.startsWith "libsystem" ||
         fileBase.startsWith "libdyld" || fileBase.startsWith "libcopyfile" ||
         fileBase.startsWith "libobjc" || fileBase.startsWith "libdispatch" ||
         fileBase.startsWith "libc.so" || fileBase.startsWith "libm.so" ||
         fileBase.startsWith "libpthread" || fileBase.startsWith "libdl.so" ||
         fileBase.startsWith "libstdc++" || fileBase.startsWith "libc++")
      !(isSystemRuntimeLib ||
        f.startsWith "/usr/" || f.startsWith "/System/" || f.startsWith "/Library/" ||
        f.startsWith "/lib/" || f.startsWith "/lib64/" ||
        f.startsWith "/opt/homebrew/" || f.startsWith "/usr/local/Cellar/" ||
        f.startsWith "[kernel" || f == "[vdso]" || f == "[unknown]" ||
        f.startsWith "<frozen " || f.startsWith "<attrs " ||
        f.contains "/site-packages/" || f.contains "/dist-packages/" ||
        f.contains "/.venv/" || f.contains "/lib/python3." ||
        f.contains "/lib/python2." || f.contains "/lib/pypy3.")
    | none => true

def normMacAliasPath (s : String) : String :=
  if s.startsWith "/private/var/" || s.startsWith "/private/tmp/" then (s.drop 8).copy
  else s

@[expose] public section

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

end

structure CompiledOwnershipPat where
  isGlob        : Bool
  isRustNs      : Bool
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
    globs (e.g. `["mypkg/", "!mypkg/benchmarks/"]` or `["pypy_g_*", "!*GC_*"]`).
    Patterns without `*` use backwards-compatible prefix matching (plus Rust `<crate::Type>::method`
    receivers and `<ExternalType as crate::Trait>::method` trait impls via `symMatchesOwnedPrefix`);
    patterns containing `*` use full-string `*`-glob matching (`globMatch`) across symbol names
    (including Rust receiver/trait-impl forms when the pattern contains `"::"` without leading `'<'`),
    raw/normalized paths, and project-root-relative paths. When `ownedPrefixes` contains positive
    entries, at least one positive entry must match and no `!` exclusion entry may match; when only
    `!` exclusions are given, `defaultSymbolIsOwned` is refined by those exclusions. Degenerate
    prefixes (`""`, `"/"`, `"."`, `"./"`) are ignored, and all-wildcard exclusions (`"!*"`, `"!**"`,
    `"!./*"`) are rejected so exclusions cannot silently discard all symbols (while `"*"` is
    permitted as an explicit positive include). Relative file patterns match files inside any
    `projectRoots` even when profiles emit absolute or `/private/var`-aliased source paths. -/
public def makeOwnershipFn (ownedPrefixes : List String) (projectRoots : List String := [])
    (uvSitePackagesRoots : List String := []) (uvInstalledOwnedPrefixes : List String := []) :
    String → Option String → Bool :=
  let isDegeneratePrefix (p : String) : Bool :=
    p.isEmpty || p == "/" || p == "." || p == "./"
  let isAllWildcards (p : String) : Bool :=
    !p.isEmpty && p.all (· == '*')
  let stripDotSlash (s : String) : String :=
    if s.startsWith "./" then (s.drop 2).copy else s
  let cleaned := ownedPrefixes.filterMap fun p =>
    let t := p.trimAscii
    if t.isEmpty then none else some t.copy
  let excludes := cleaned.filterMap fun p =>
    if p.startsWith "!" then
      let restSlice := (p.drop 1).trimAscii
      if restSlice.isEmpty then none
      else
        let rest := restSlice.copy
        if isDegeneratePrefix rest || isAllWildcards rest || isAllWildcards (stripDotSlash rest) then none
        else some rest
    else none
  let includes := cleaned.filter fun p => !p.startsWith "!" && !isDegeneratePrefix p
  let uvSitePrefixes : List String := uvSitePackagesRoots.filterMap fun r =>
    let clean := (normMacAliasPath r).dropEndWhile (· == '/')
    if clean.isEmpty then none else some (clean.copy ++ "/")
  let cleanUvOwned := uvInstalledOwnedPrefixes.filter fun p => !p.isEmpty && !isDegeneratePrefix p
  let defaultOwnedWithUv (sym : String) (fileOpt : Option String) : Bool :=
    if !uvSitePrefixes.isEmpty && !cleanUvOwned.isEmpty then
      match fileOpt.map normMacAliasPath with
      | some f =>
        match uvSitePrefixes.findSome? (fun rp => if f.startsWith rp then some (f.drop rp.length).copy else none) with
        | some uvRel =>
          cleanUvOwned.any fun pfx =>
            if pfx.endsWith "/" then uvRel.startsWith pfx else uvRel == pfx
        | none => defaultSymbolIsOwned sym fileOpt
      | none => defaultSymbolIsOwned sym fileOpt
    else
      defaultSymbolIsOwned sym fileOpt
  if includes.isEmpty && excludes.isEmpty then defaultOwnedWithUv
  else
    let allRoots := projectRoots ++ uvSitePackagesRoots
    let rootPrefixes : List String := allRoots.filterMap fun r =>
      let clean := (normMacAliasPath r).dropEndWhile (· == '/')
      if clean.isEmpty then none else some (clean.copy ++ "/")
    let compilePat (p : String) : CompiledOwnershipPat :=
      let pNorm := normMacAliasPath p
      let pRel := stripDotSlash p
      let isGlob := p.contains '*'
      { isGlob := isGlob,
        isRustNs := p.contains "::" && !p.startsWith "<",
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
            if f.startsWith rp then some (f.drop rp.length).copy else none
        | none => []
      let matchesPat (cp : CompiledOwnershipPat) : Bool :=
        if cp.isGlob then
          matchSegs cp.rawStar cp.rawSegs sym ||
          (cp.isRustNs &&
            (((stripRustReceiverPrefix? sym).map (matchSegs cp.rawStar cp.rawSegs) |>.getD false) ||
             ((rustTopLevelTraitAfterAs? sym).map (matchSegs cp.rawStar cp.rawSegs) |>.getD false))) ||
          (fileOpt.map (matchSegs cp.rawStar cp.rawSegs) |>.getD false) ||
          (normFile?.map (matchSegs cp.normStar cp.normSegs) |>.getD false) ||
          (cp.allowNormRel && (normRelFile?.map (matchSegs cp.relStar cp.relSegs) |>.getD false)) ||
          (cp.allowRelFiles && relFiles.any (matchSegs cp.relStar cp.relSegs))
        else
          symMatchesOwnedPrefix cp.raw sym ||
          (fileOpt.map (·.startsWith cp.raw) |>.getD false) ||
          (normFile?.map (·.startsWith cp.norm) |>.getD false) ||
          (cp.allowNormRel && (normRelFile?.map (·.startsWith cp.rel) |>.getD false)) ||
          (cp.allowRelFiles && relFiles.any (·.startsWith cp.rel))
      let incOk :=
        if compiledIncludes.isEmpty then defaultOwnedWithUv sym fileOpt
        else compiledIncludes.any matchesPat
      incOk && !compiledExcludes.any matchesPat

@[expose] public section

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
    for i in 0...<buckets.size do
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

end

def natArrayLt (a b : Array Nat) : Bool := Id.run do
  let n := min a.size b.size
  for i in 0...<n do
    if a[i]! != b[i]! then return a[i]! < b[i]!
  return a.size < b.size

/-- All non-zero-weight call paths sorted descending by `costNs`, with a deterministic
    tie-breaker on `(ownerSid, frames)`. -/
public def computeHotCallPaths (ir : ProfileIR) : Array HotCallPath :=
  (collectHotCallPaths ir).qsort fun a b =>
    if a.costNs != b.costNs then a.costNs > b.costNs
    else if a.ownerSid != b.ownerSid then a.ownerSid.getD 0 < b.ownerSid.getD 0
    else natArrayLt a.frames b.frames

@[expose] public section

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

def mckenneyDelta (costA costB : Nat) : Int :=
  (costB : Int) - (costA : Int)

end

public section

structure McKenneyEntry where
  symbol : String
  file   : Option String := none
  costA  : Nat
  costB  : Nat
  delta  : Int
  deriving Repr, BEq

def normDiffFileRoots (roots : List String) (file? : Option String) : Option String :=
  file?.bind fun f =>
    let nf := normMacAliasPath f
    -- Pick the longest matching root prefix so nested roots (e.g. `.melpomene/venvs/<k>/.../site-packages`
    -- inside `repoRoot`) win over their enclosing repository root.
    let best? : Option (Nat × String) := roots.foldl (fun acc r =>
      let clean := r.dropEndWhile (· == '/')
      if clean.isEmpty then acc
      else
        let pfx := normMacAliasPath (clean.copy ++ "/")
        if nf.startsWith pfx then
          let pLen := pfx.length
          match acc with
          | some (bestLen, _) => if pLen > bestLen then some (pLen, (nf.drop pLen).copy) else acc
          | none              => some (pLen, (nf.drop pLen).copy)
        else acc) none
    let res := match best? with
      | some (_, rel) => rel
      | none          => nf
    if res.isEmpty then none else some res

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
  let mut out : Array McKenneyEntry := Array.emptyWithCapacity (mapA.size + mapB.size)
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

/-! ### Emergent Hotspot Detection Across Input Scales (`N_min` vs `N_max`) -/

inductive EmergentKind where
  | emergent
  | growing
  deriving BEq, Repr, Inhabited, DecidableEq

def EmergentKind.asStr : EmergentKind → String
  | .emergent => "emergent"
  | .growing  => "growing"

structure EmergentHotspot where
  symbol        : String
  file          : Option String := none
  line          : Option Nat := none
  kind          : EmergentKind
  costMin       : Nat
  costMax       : Nat
  shareMinBps   : Nat
  shareMaxBps   : Nat
  shareDeltaBps : Int
  hotPathMax?   : Option (Array String) := none
  deriving Repr, BEq, Inhabited

end

def buildOwnedEmergentMap (ir : ProfileIR) (a : OwnedAttribution) (root? : Option String)
    (extraRoots : List String := []) :
    Std.HashMap (String × Option String) (Nat × Option Nat) := Id.run do
  let mut m : Std.HashMap (String × Option String) (Nat × Option Nat) := {}
  let roots := root?.toList ++ extraRoots
  -- `a.ownedCosts` is sorted descending by cost, so the first non-none line seen per bucket
  -- belongs to the hottest symbol in that `(symbol, normalizedFile)` bucket.
  for (sid, c) in a.ownedCosts do
    let sym? := ir.symbols[sid]?
    let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
    let f? := normDiffFileRoots roots (sym?.bind Symbol.file)
    let l? := sym?.bind Symbol.line
    let key := (nm, f?)
    match m.get? key with
    | some (prevC, prevL?) => m := m.insert key (prevC + c, prevL? <|> l?)
    | none                 => m := m.insert key (c, l?)
  return m

def buildExtEmergentMap (ir : ProfileIR) (root? : Option String)
    (extraRoots : List String := []) :
    Std.HashMap (String × Option String) (Nat × Option Nat) := Id.run do
  let mut raw : Std.HashMap (String × Option String) (Nat × Nat × Option Nat) := {}
  let roots := root?.toList ++ extraRoots
  for i in 0...<ir.cctNodes.size do
    let nd := ir.cctNodes[i]!
    if nd.selfNs == 0 then continue
    if (deepestOwnedAncestor ir i).isSome then continue
    let sym? := ir.symbols[nd.symbolId]?
    let nm := (sym?.map Symbol.name).getD s!"sym_{nd.symbolId}"
    let f? := normDiffFileRoots roots (sym?.bind Symbol.file)
    let l? := sym?.bind Symbol.line
    let key := (nm, f?)
    match raw.get? key with
    | some (prevC, bestC, bestL?) =>
      let (nextBestC, nextBestL?) :=
        if l?.isSome && (bestL?.isNone || nd.selfNs > bestC) then (nd.selfNs, l?)
        else (bestC, bestL?)
      raw := raw.insert key (prevC + nd.selfNs, nextBestC, nextBestL?)
    | none =>
      raw := raw.insert key (nd.selfNs, if l?.isSome then nd.selfNs else 0, l?)
  let mut out : Std.HashMap (String × Option String) (Nat × Option Nat) := {}
  for (key, (totC, _, bestL?)) in raw do
    out := out.insert key (totC, bestL?)
  return out

def indexTopHotPaths (irMax : ProfileIR) (hotPaths : Array HotCallPath)
    (rootsMax : List String) (selectSid : HotCallPath → Option Nat) :
    Std.HashMap (String × Option String) (Array String) := Id.run do
  let mut topPathByKey : Std.HashMap (String × Option String) (Array String) := {}
  for hp in hotPaths do
    if let some sid := selectSid hp then
      let sym? := irMax.symbols[sid]?
      let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
      let f? := normDiffFileRoots rootsMax (sym?.bind Symbol.file)
      let key := (nm, f?)
      if !topPathByKey.contains key then
        let frames := hp.frames.map fun fid => (irMax.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}"
        topPathByKey := topPathByKey.insert key frames
  return topPathByKey

def classifyEmergentHotspots (totMin totMax : Nat)
    (mapMin mapMax : Std.HashMap (String × Option String) (Nat × Option Nat))
    (topPathByKey : Std.HashMap (String × Option String) (Array String))
    (minShareBps minDeltaBps : Nat) : Array EmergentHotspot := Id.run do
  if totMin == 0 || totMax == 0 then
    return #[]
  let mut out : Array EmergentHotspot := #[]
  for (key, (costMax, lineMax?)) in mapMax do
    let costMin := (mapMin.get? key).map Prod.fst |>.getD 0
    let shareMinBps := divRoundBps costMin totMin
    let shareMaxBps := divRoundBps costMax totMax
    let shareDeltaBps : Int := (shareMaxBps : Int) - (shareMinBps : Int)
    let kind? : Option EmergentKind :=
      if shareMaxBps >= minShareBps && costMin == 0 then
        some .emergent
      else if shareMaxBps >= minShareBps &&
              shareDeltaBps >= (minDeltaBps : Int) &&
              shareMaxBps * 2 >= shareMinBps * 3 then
        some .growing
      else none
    if let some kind := kind? then
      out := out.push {
        symbol := key.1, file := key.2, line := lineMax?, kind,
        costMin, costMax, shareMinBps, shareMaxBps, shareDeltaBps,
        hotPathMax? := topPathByKey.get? key
      }
  return out.qsort fun x y =>
    let xEm := x.kind == .emergent
    let yEm := y.kind == .emergent
    if xEm != yEm then xEm
    else if x.shareDeltaBps != y.shareDeltaBps then x.shareDeltaBps > y.shareDeltaBps
    else if x.shareMaxBps != y.shareMaxBps then x.shareMaxBps > y.shareMaxBps
    else if x.symbol != y.symbol then x.symbol < y.symbol
    else x.file.getD "" < y.file.getD ""

public section

/-- Summarize the top `limit` owned `(symbol, normalizedFile, cost, shareBps)` buckets in `ir`
    using precomputed attribution `a`, merging duplicate normalized-file buckets. -/
def topOwnedSummary (ir : ProfileIR) (a : OwnedAttribution) (root? : Option String := none)
    (limit : Nat := 5) (extraRoots : List String := []) : Array (String × Option String × Nat × Nat) := Id.run do
  let m := buildOwnedEmergentMap ir a root? extraRoots
  let mut rows : Array (String × Option String × Nat × Nat) := Array.emptyWithCapacity m.size
  for ((sym, f?), (cost, _)) in m do
    rows := rows.push (sym, f?, cost, divRoundBps cost a.totalCost)
  let sorted := rows.qsort fun x y =>
    if x.2.2.1 != y.2.2.1 then x.2.2.1 > y.2.2.1
    else if x.1 != y.1 then x.1 < y.1
    else x.2.1.getD "" < y.2.1.getD ""
  return sorted.extract 0 limit

/-- Compute both owned and external emergent hotspots in a single pass, reusing precomputed
    attributions `aMin`/`aMax` and a single `computeHotCallPaths irMax` sort. -/
def computeEmergentHotspotsPair (irMin irMax : ProfileIR)
    (aMin aMax : OwnedAttribution)
    (minShareBps : Nat := 500) (minDeltaBps : Nat := 500)
    (rootMin? : Option String := none) (rootMax? : Option String := none)
    (extraRootsMin : List String := []) (extraRootsMax : List String := []) :
    Array EmergentHotspot × Array EmergentHotspot :=
  if aMin.totalCost == 0 || aMax.totalCost == 0 then
    (#[], #[])
  else
    let hotPaths := computeHotCallPaths irMax
    let rootsMax := rootMax?.toList ++ extraRootsMax
    let ownedMapMin := buildOwnedEmergentMap irMin aMin rootMin? extraRootsMin
    let ownedMapMax := buildOwnedEmergentMap irMax aMax rootMax? extraRootsMax
    let ownedPaths := indexTopHotPaths irMax hotPaths rootsMax (·.ownerSid)
    let owned := classifyEmergentHotspots aMin.totalCost aMax.totalCost
      ownedMapMin ownedMapMax ownedPaths minShareBps minDeltaBps
    let extMapMin := buildExtEmergentMap irMin rootMin? extraRootsMin
    let extMapMax := buildExtEmergentMap irMax rootMax? extraRootsMax
    let extPaths := indexTopHotPaths irMax hotPaths rootsMax fun hp =>
      if hp.ownerSid.isNone && !hp.frames.isEmpty then some hp.frames[hp.frames.size - 1]! else none
    let ext := classifyEmergentHotspots aMin.totalCost aMax.totalCost
      extMapMin extMapMax extPaths minShareBps minDeltaBps
    (owned, ext)

/-- Identify owned symbols whose share grows sharply between `irMin` (`N_min`) and `irMax` (`N_max`):
    - `emergent`: `costMin == 0` at `N_min` and `shareMaxBps ≥ minShareBps` (default 5%) at `N_max`.
    - `growing`: present at `N_min`, `shareMaxBps ≥ minShareBps`, absolute jump
      `shareDeltaBps ≥ minDeltaBps` (default +5%pt), and relative growth ≥ 1.5× (`2 * max ≥ 3 * min`).
    Requires non-empty baselines on both sides (`totalCost > 0`) so an unsampled `N_min` never
    misclassifies every `N_max` symbol as emergent. -/
def computeEmergentHotspots (irMin irMax : ProfileIR)
    (minShareBps : Nat := 500) (minDeltaBps : Nat := 500)
    (rootMin? : Option String := none) (rootMax? : Option String := none) :
    Array EmergentHotspot :=
  let aMin := computeOwnedAttribution irMin
  let aMax := computeOwnedAttribution irMax
  if aMin.totalCost == 0 || aMax.totalCost == 0 then #[]
  else
    let ownedMapMin := buildOwnedEmergentMap irMin aMin rootMin?
    let ownedMapMax := buildOwnedEmergentMap irMax aMax rootMax?
    let ownedPaths := indexTopHotPaths irMax (computeHotCallPaths irMax) rootMax?.toList (·.ownerSid)
    classifyEmergentHotspots aMin.totalCost aMax.totalCost
      ownedMapMin ownedMapMax ownedPaths minShareBps minDeltaBps

/-- Identify leaf symbols of unowned/external call stacks (where `deepestOwnedAncestor == none`,
    e.g. background SQLite/Tokio worker threads or native libraries) whose share of total profile
    cost grows sharply from `irMin` (`N_min`) to `irMax` (`N_max`). Uses the same exact-integer
    `emergent` / `growing` thresholds as `computeEmergentHotspots`. -/
def computeEmergentExternalHotspots (irMin irMax : ProfileIR)
    (minShareBps : Nat := 500) (minDeltaBps : Nat := 500)
    (rootMin? : Option String := none) (rootMax? : Option String := none) :
    Array EmergentHotspot :=
  let totMin := totalSelfNs irMin.cctNodes
  let totMax := totalSelfNs irMax.cctNodes
  if totMin == 0 || totMax == 0 then #[]
  else
    let extMapMin := buildExtEmergentMap irMin rootMin?
    let extMapMax := buildExtEmergentMap irMax rootMax?
    let extPaths := indexTopHotPaths irMax (computeHotCallPaths irMax) rootMax?.toList fun hp =>
      if hp.ownerSid.isNone && !hp.frames.isEmpty then some hp.frames[hp.frames.size - 1]! else none
    classifyEmergentHotspots totMin totMax extMapMin extMapMax extPaths minShareBps minDeltaBps

/-! ### Incremental CCT Builder & Aggregation -/

/-- Resolved frame tuple `(symbolName, sourceFile, sourceLine)`. -/
abbrev ResolvedFrame := String × Option String × Option Nat

/-- Incremental CCT builder interning symbols by function identity `(name, sourceFile, isOwned)`
    so multi-line DWARF samples within one function aggregate under a single attribution bucket. -/
structure CctBuilder where
  symbols : Array Symbol := #[{ name := "<root>", isOwned := false }]
  symMap  : Std.HashMap (String × Option String × Bool) Nat := {}
  nodes   : Array CctNode := #[{ parentId := none, symbolId := 0 }]
  edgeMap : Std.HashMap (Nat × Nat) Nat := {}

def CctBuilder.internSym (b : CctBuilder) (name : String)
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

def CctBuilder.ensureChild (b : CctBuilder) (parentNodeId sid : Nat) : CctBuilder × Nat :=
  match b.edgeMap.get? (parentNodeId, sid) with
  | some nid => (b, nid)
  | none =>
    let nid := b.nodes.size
    let nodes := b.nodes.push { parentId := some parentNodeId, symbolId := sid }
    ({ b with nodes, edgeMap := b.edgeMap.insert (parentNodeId, sid) nid }, nid)

def CctBuilder.addSelfNs (b : CctBuilder) (nodeId weightNs : Nat) : CctBuilder :=
  if weightNs == 0 then b
  else { b with nodes := b.nodes.modify nodeId fun nd => { nd with selfNs := nd.selfNs + weightNs } }

def CctBuilder.addPath (b : CctBuilder)
    (frames : List (String × Option String × Option Nat × Bool)) (weightNs : Nat) : CctBuilder := Id.run do
  let mut st := b
  let mut cur : Nat := 0
  for (name, fileOpt, lineOpt, owned) in frames do
    let (st1, sid) := st.internSym name fileOpt lineOpt owned
    let (st2, nid) := st1.ensureChild cur sid
    st := st2; cur := nid
  return st.addSelfNs cur weightNs

def CctBuilder.toIR (b : CctBuilder) : ProfileIR :=
  { symbols := b.symbols, cctNodes := b.nodes }

/-- Empty `ProfileIR` containing only the synthetic `<root>` sentinel node. -/
def emptyProfileIR : ProfileIR :=
  { symbols := #[{ name := "<root>", isOwned := false }]
    cctNodes := #[{ parentId := none, symbolId := 0 }] }

/-- Merge multiple `ProfileIR` captures into a single CCT, aggregating identical call stacks
    across repeated runs to reduce sampling noise on short-lived workloads. -/
def mergeProfileIRs (irs : Array ProfileIR) : ProfileIR := Id.run do
  let mut b : CctBuilder := {}
  for ir in irs do
    for i in 0...<ir.cctNodes.size do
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

end

/-- Normalize a `div`-run merged profile back to average per-run nanoseconds (`no-op` for `div ≤ 1`). -/
@[expose] public def scaleProfileIR (ir : ProfileIR) (div : Nat) : ProfileIR :=
  if div <= 1 then ir
  else { ir with cctNodes := ir.cctNodes.map fun nd => { nd with selfNs := nd.selfNs / div } }

end Melpomene.Profile
