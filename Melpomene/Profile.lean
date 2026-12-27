import Init.Data.Rat.Basic
import Lean.Data.Json
import Melpomene.Exec

namespace Melpomene.Profile

open Lean Melpomene.Exec

/-!
# Profile Representation, Owned-Code Attribution, Amdahl Ceilings & McKenney Diffs

Supports folded stacks (`a;b;c 42`) and Firefox Profiler / `samply` JSON (via `Lean.Data.Json`).
All attribution runs in `O(N + S)` over an `Array Nat` bucket table with exact conservation,
exact-`Rat` Amdahl ceilings (on-CPU & wall-time), and exact signed-`Int` McKenney diffs.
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

/-- Default ownership heuristic: flags common libc/kernel/allocator/runtime frames as external. -/
def defaultSymbolIsOwned (sym : String) (fileOpt : Option String) : Bool :=
  let externalPrefixes := [
    "libc::", "libsystem", "libpthread", "libdyld", "dyld", "malloc", "free", "realloc",
    "calloc", "memcpy", "memmove", "memset", "pthread_", "__", "_platform_",
    "std::", "core::", "alloc::", "runtime.", "runtime_", "gc_", "PyObject_", "PyEval_",
    "lean_", "[kernel]", "kernel"
  ]
  if externalPrefixes.any (fun p => sym.startsWith p) then false
  else match fileOpt with
    | some f => !(f.startsWith "/usr/" || f.startsWith "/System/" || f.startsWith "/Library/")
    | none   => true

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

structure OwnedAttribution where
  ownedCosts   : Array (Nat × Nat)
  externalCost : Nat
  totalCost    : Nat
  deriving Repr, BEq

def computeOwnedAttribution (ir : ProfileIR) : OwnedAttribution :=
  let (buckets, ext) := aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir)
  let nonZero := Id.run do
    let mut out : Array (Nat × Nat) := #[]
    for i in [0:buckets.size] do
      let c := buckets[i]!
      if c > 0 then out := out.push (i, c)
    return out.qsort (fun a b => a.2 > b.2)
  let tot := buckets.foldl (· + ·) ext
  { ownedCosts := nonZero, externalCost := ext, totalCost := tot }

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

/-! ### Importers: Folded Stacks & Firefox Profiler (`samply`) JSON -/

private def insertCctPath
    (syms : Array Symbol) (symMap : Std.HashMap String Nat)
    (nodes : Array CctNode) (edgeMap : Std.HashMap (Nat × Nat) Nat)
    (frames : List (String × Option String × Option Nat)) (weightNs : Nat)
    (isOwnedFn : String → Option String → Bool)
    : Array Symbol × Std.HashMap String Nat × Array CctNode × Std.HashMap (Nat × Nat) Nat := Id.run do
  let mut s := syms; let mut sm := symMap; let mut nds := nodes; let mut em := edgeMap
  let mut cur : Nat := 0
  for (name, fileOpt, lineOpt) in frames do
    let key := s!"{name}\x00{fileOpt.getD ""}\x00{lineOpt.getD 0}"
    let sid ← match sm.get? key with
      | some id => pure id
      | none =>
        let id := s.size
        s := s.push { symbolId := id, name, file := fileOpt, line := lineOpt, isOwned := isOwnedFn name fileOpt }
        sm := sm.insert key id
        pure id
    cur ← match em.get? (cur, sid) with
      | some nid => pure nid
      | none =>
        let nid := nds.size
        nds := nds.push { nodeId := nid, parentId := some cur, symbolId := sid }
        let pnd := nds[cur]!
        nds := nds.set! cur { pnd with children := pnd.children.push nid }
        em := em.insert (cur, sid) nid
        pure nid
  let leaf := nds[cur]!
  nds := nds.set! cur { leaf with selfNs := leaf.selfNs + weightNs }
  return (s, sm, nds, em)

def importFoldedStacks (text : String) (nsPerSample : Nat := 1000000)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : ProfileIR := Id.run do
  let mut syms : Array Symbol := #[{ symbolId := 0, name := "<root>", isOwned := false }]
  let mut symMap : Std.HashMap String Nat := {}
  let mut nodes : Array CctNode := #[{ nodeId := 0, parentId := none, symbolId := 0 }]
  let mut edgeMap : Std.HashMap (Nat × Nat) Nat := {}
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
        let frames := (stackStr.splitOn ";").filter (fun s => !s.isEmpty) |>.map (fun s => (s, none, none))
        let (s', sm', n', em') := insertCctPath syms symMap nodes edgeMap frames (cnt * nsPerSample) isOwnedFn
        syms := s'; symMap := sm'; nodes := n'; edgeMap := em'
    | _ => pure ()
  return { symbols := syms, cctNodes := nodes }

private def jField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok v => some v | .error _ => none

private def jArr (j : Option Json) : Array Json :=
  match j with | some (.arr a) => a | _ => #[]

private def jNat? (j : Json) : Option Nat :=
  match j.getNat? with | .ok n => some n | .error _ => none

private def jFloat? (j : Json) : Option Float :=
  match j with
  | .num n => some n.toFloat
  | _      => none

def importFirefoxProfilerJson (text : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : Except String ProfileIR := do
  let root ← Json.parse text
  let intervalMs := (jField? root "meta" >>= (jField? · "interval") >>= jFloat?).getD 1.0
  let nsPerUnit := if intervalMs > 0.0 then intervalMs * 1000000.0 else 1000000.0
  let threads := jArr (jField? root "threads")
  if threads.isEmpty then throw "Firefox Profiler JSON has no threads"
  let mut syms : Array Symbol := #[{ symbolId := 0, name := "<root>", isOwned := false }]
  let mut symMap : Std.HashMap String Nat := {}
  let mut nodes : Array CctNode := #[{ nodeId := 0, parentId := none, symbolId := 0 }]
  let mut edgeMap : Std.HashMap (Nat × Nat) Nat := {}
  let sharedStrs := (jArr (jField? root "shared" >>= (jField? · "stringArray"))).map fun v =>
    match v.getStr? with | .ok s => s | _ => ""
  for th in threads do
    let thStrs := (jArr (jField? th "stringArray")).map fun v => match v.getStr? with | .ok s => s | _ => ""
    let strs := if thStrs.isEmpty then sharedStrs else thStrs
    let funcTbl := jField? th "funcTable"
    let funcNames := jArr (funcTbl >>= (jField? · "name"))
    let funcFiles := jArr (funcTbl >>= (jField? · "fileName"))
    let funcLines := jArr (funcTbl >>= (jField? · "lineNumber"))
    let frameTbl := jField? th "frameTable"
    let frameFuncs := jArr (frameTbl >>= (jField? · "func"))
    let frameLines := jArr (frameTbl >>= (jField? · "line"))
    let stackTbl := jField? th "stackTable"
    let stackFrames := jArr (stackTbl >>= (jField? · "frame"))
    let stackPrefixes := jArr (stackTbl >>= (jField? · "prefix"))
    let samples := jField? th "samples"
    let sampleStacks := jArr (samples >>= (jField? · "stack"))
    let sampleWeights := jArr (samples >>= (jField? · "weight"))
    for idx in [0:sampleStacks.size] do
      let some stStart := sampleStacks[idx]? >>= jNat? | continue
      let wUnits := (sampleWeights[idx]? >>= jFloat?).getD 1.0
      if wUnits <= 0.0 then continue
      let wNs := max 1 (wUnits * nsPerUnit + 0.5).toUInt64.toNat
      let mut chain : List (String × Option String × Option Nat) := []
      let mut cur? : Option Nat := some stStart
      let mut fuel : Nat := 256
      while fuel > 0 do
        fuel := fuel - 1
        let some sid := cur? | break
        let fid := (stackFrames[sid]? >>= jNat?).getD 0
        let fnId := (frameFuncs[fid]? >>= jNat?).getD 0
        let nmIdx := (funcNames[fnId]? >>= jNat?).getD 0
        let nm := strs[nmIdx]?.getD s!"frame_{fid}"
        let fileOpt := (funcFiles[fnId]? >>= jNat?).bind fun i => strs[i]?
        let lineOpt := (frameLines[fid]? >>= jNat?).orElse fun _ => (funcLines[fnId]? >>= jNat?)
        chain := (nm, fileOpt, lineOpt) :: chain
        cur? := stackPrefixes[sid]? >>= jNat?
      let (s', sm', n', em') := insertCctPath syms symMap nodes edgeMap chain wNs isOwnedFn
      syms := s'; symMap := sm'; nodes := n'; edgeMap := em'
  return { symbols := syms, cctNodes := nodes }

def loadProfileFile (path : String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned) : IO (Except String ProfileIR) := do
  if !(← System.FilePath.pathExists ⟨path⟩) then
    return .error s!"profile file not found: {path}"
  let text ←
    if path.endsWith ".gz" then
      let res ← execTimed #["gzip", "-dc", path] "" 30000
      if res.spawnErrno != 0 || res.exitCode != 0 then
        return .error s!"failed to decompress '{path}': {res.stderr.trimAscii.toString}"
      if res.stdoutTruncated then
        return .error s!"decompressed profile '{path}' exceeded 4 MiB capture limit"
      pure res.stdout
    else
      try IO.FS.readFile ⟨path⟩
      catch e => return .error s!"failed to read profile '{path}': {e}"
  if path.endsWith ".json" || path.endsWith ".json.gz" || text.trimAsciiStart.startsWith "{" then
    return importFirefoxProfilerJson text isOwnedFn
  else
    return .ok (importFoldedStacks text 1000000 isOwnedFn)

end Melpomene.Profile
