import Lean.Data.Json
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Git

namespace Melpomene.Format

open Lean Melpomene.Stats Melpomene.Profile Melpomene.Git

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

def fmtFixed2 (hundredths : Nat) : String :=
  s!"{hundredths / 100}.{pad2 (hundredths % 100)}"

def fmtMs (ns : Nat) : String :=
  s!"{fmtFixed2 (ns / 10000)} ms"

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

def formatTargetTag (benchId? runtime? : Option String) (isJit : Bool := false) : String :=
  let base? := match benchId?, runtime? with
    | some b, some rt => some s!"{b}@{rt}"
    | some b, none    => some b
    | none, some rt   => some rt
    | none, none      => none
  match base?, isJit with
  | some s, true  => s!" [{s}, jit]"
  | some s, false => s!" [{s}]"
  | none, true    => " [jit]"
  | none, false   => ""

def makePairTags (verb : String) (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) (isJit : Bool := false) : String × String × String :=
  match gitMeta? with
  | none =>
    let tag := formatTargetTag none runtime? isJit
    (s!"{verb}{tag}", "baseline", "candidate")
  | some (pair, benchId?) =>
    let bTag := formatTargetTag benchId? runtime? isJit
    (s!"{verb} {pair.baseLabel} vs {pair.candLabel}{bTag}",
     s!"baseline ({pair.baseLabel})",
     s!"candidate ({pair.candLabel})")

def makeGitJsonFields (gitMeta? : Option (GitRefPair × Option String))
    (runtime? : Option String := none) : List (String × Json) :=
  let base := match gitMeta? with
    | none => []
    | some (pair, benchId?) =>
      [("base_ref", Json.str pair.baseRef), ("cand_ref", Json.str pair.candRef)] ++
      (match pair.baseSha? with | some s => [("base_sha", Json.str s)] | none => []) ++
      (match pair.candSha? with | some s => [("cand_sha", Json.str s)] | none => []) ++
      (match benchId? with | some b => [("benchmark_id", Json.str b)] | none => [])
  base ++ (match runtime? with | some rt => [("runtime", Json.str rt)] | none => [])

def pCoreSkewWarning? (basePCore? candPCore? : Option Nat) : Option String :=
  match basePCore?, candPCore? with
  | some bp, some cp =>
    let diff := if bp >= cp then bp - cp else cp - bp
    if bp < 9000 || cp < 9000 || diff >= 500 then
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

end Melpomene.Format
