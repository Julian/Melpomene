import Zip.Native.Gzip
import Melpomene.Profile

open Melpomene.Profile

/-!
# Melpomene Self-Benchmark Driver (`mel-bench`)

Deterministic workloads over Melpomene's own core hot paths for dogfooding
`mel diagnose` (including `--scale`), `mel probe`, and `mel compare`:
  - `attrib <n>`       : build a deep-chain CCT (`n` chains × depth 40 external frames) and run `computeOwnedAttribution`.
  - `profile-json <n>` : gzip-compress, inflate via `Zip.Native.GzipDecode`, parse a multi-symbol Firefox Profiler JSON +
                         `.syms.json` sidecar (128 RVAs, 64 stacks, `n` samples), and run `computeOwnedAttribution`.
-/

/-- Construct a synthetic CCT with `nChains` owned call sites each followed by a chain of
    `extDepth` external runtime/allocator frames, totaling `1 + nChains * (1 + extDepth)` nodes. -/
private def buildDeepChainProfile (nChains extDepth : Nat) : ProfileIR := Id.run do
  let nOwned := 8
  let mut syms : Array Symbol := Array.emptyWithCapacity (1 + nOwned + extDepth)
  syms := syms.push { name := "<root>", isOwned := false }
  let mut nodes : Array CctNode := Array.emptyWithCapacity (1 + nChains * (1 + extDepth))
  nodes := nodes.push { parentId := none, symbolId := 0 }
  for k in 0...<nOwned do
    syms := syms.push { name := s!"app::stage_{k}", isOwned := true }
  let extStart := syms.size
  for d in 0...<extDepth do
    syms := syms.push { name := s!"libc::frame_{d}", isOwned := false }
  for c in 0...<nChains do
    let ownSid := 1 + (c % nOwned)
    let ownNodeId := nodes.size
    nodes := nodes.push { parentId := some 0, symbolId := ownSid, selfNs := 0 }
    let mut parent := ownNodeId
    for d in 0...<extDepth do
      let nid := nodes.size
      let weight := if d + 1 == extDepth then 1000 + (c % 17) else 0
      nodes := nodes.push { parentId := some parent, symbolId := extStart + d, selfNs := weight }
      parent := nid
  return { symbols := syms, cctNodes := nodes }

private def benchAttrib (n : Nat) : IO UInt32 := do
  let ir := buildDeepChainProfile n 40
  let mut accTot : Nat := 0
  let mut accExt : Nat := 0
  let mut accTop : Nat := 0
  for _ in 0...<25 do
    let attr := computeOwnedAttribution ir
    accTot := accTot + attr.totalCost
    accExt := accExt + attr.externalCost
    accTop := accTop + (attr.ownedCosts[0]?.map Prod.snd).getD 0
  IO.println s!"attrib n={n} nodes={ir.cctNodes.size} total={accTot} ext={accExt} top={accTop}"
  return 0

private def buildSyntheticFirefoxPayload (nSamples : Nat) : String × String := Id.run do
  let nFuncs : Nat := 128
  let nStacks : Nat := 64
  let mut strArr : Array String := Array.emptyWithCapacity nFuncs
  let mut funcNames : Array String := Array.emptyWithCapacity nFuncs
  let mut funcRes : Array String := Array.emptyWithCapacity nFuncs
  let mut frameFuncs : Array String := Array.emptyWithCapacity nFuncs
  let mut frameAddrs : Array String := Array.emptyWithCapacity nFuncs
  let mut symStrs : Array String := Array.emptyWithCapacity (nFuncs + 1)
  symStrs := symStrs.push "\"src/core.lean\""
  let mut symRows : Array String := Array.emptyWithCapacity nFuncs
  let mut knownAddrs : Array String := Array.emptyWithCapacity nFuncs
  for i in 0...<nFuncs do
    let rva := 4096 + i * 64
    strArr := strArr.push s!"\"0x{String.ofList (Nat.toDigits 16 rva)}\""
    funcNames := funcNames.push (toString i)
    funcRes := funcRes.push "0"
    frameFuncs := frameFuncs.push (toString i)
    frameAddrs := frameAddrs.push (toString (rva + 8))
    let symName := if i % 4 == 3 then s!"\"libc::helper_{i}\"" else s!"\"app::fn_{i}\""
    symStrs := symStrs.push symName
    let strIdx := i + 1
    if i % 2 == 0 then
      symRows := symRows.push s!"\{\"rva\":{rva},\"size\":64,\"symbol\":{strIdx},\"frames\":[\{\"function\":{strIdx},\"file\":0,\"line\":{10 + i}}]}"
      knownAddrs := knownAddrs.push s!"[{rva + 8},{i}]"
    else
      symRows := symRows.push s!"\{\"rva\":{rva},\"size\":64,\"symbol\":{strIdx}}"
  let mut stackFrames : Array String := Array.emptyWithCapacity nStacks
  let mut stackPrefixes : Array String := Array.emptyWithCapacity nStacks
  for s in 0...<nStacks do
    stackFrames := stackFrames.push (toString (s % nFuncs))
    stackPrefixes := stackPrefixes.push (if s == 0 then "null" else toString (s / 2))
  let mut sampleStacks : Array String := Array.emptyWithCapacity nSamples
  let mut sampleWeights : Array String := Array.emptyWithCapacity nSamples
  for i in 0...<nSamples do
    sampleStacks := sampleStacks.push (toString (1 + (i % (nStacks - 1))))
    sampleWeights := sampleWeights.push (toString (1 + (i % 5)))
  let profJson :=
    "{\"meta\":{\"interval\":1.0}," ++
    "\"libs\":[{\"name\":\"mel\",\"debugName\":\"mel\",\"breakpadId\":\"00112233445566778899AABBCCDDEEFF0\"}]," ++
    "\"threads\":[{\"stringArray\":[" ++ String.intercalate "," strArr.toList ++ "]," ++
    "\"resourceTable\":{\"lib\":[0]}," ++
    "\"funcTable\":{\"name\":[" ++ String.intercalate "," funcNames.toList ++ "]," ++
    "\"resource\":[" ++ String.intercalate "," funcRes.toList ++ "]}," ++
    "\"frameTable\":{\"func\":[" ++ String.intercalate "," frameFuncs.toList ++ "]," ++
    "\"address\":[" ++ String.intercalate "," frameAddrs.toList ++ "]}," ++
    "\"stackTable\":{\"frame\":[" ++ String.intercalate "," stackFrames.toList ++ "]," ++
    "\"prefix\":[" ++ String.intercalate "," stackPrefixes.toList ++ "]}," ++
    "\"samples\":{\"stack\":[" ++ String.intercalate "," sampleStacks.toList ++ "]," ++
    "\"weight\":[" ++ String.intercalate "," sampleWeights.toList ++ "]}}]}"
  let symsJson :=
    "{\"string_table\":[" ++ String.intercalate "," symStrs.toList ++ "]," ++
    "\"data\":[{\"debug_name\":\"mel\",\"debug_id\":\"00112233-4455-6677-8899-aabbccddeeff-0\"," ++
    "\"symbol_table\":[" ++ String.intercalate "," symRows.toList ++ "]," ++
    "\"known_addresses\":[" ++ String.intercalate "," knownAddrs.toList ++ "]}]}"
  return (profJson, symsJson)

private def benchProfileJson (n : Nat) : IO UInt32 := do
  let (profJson, symsJson) := buildSyntheticFirefoxPayload n
  let gz := Zip.Native.GzipEncode.compress profJson.toUTF8
  let mut tot : Nat := 0
  let mut symSum : Nat := 0
  for _ in 0...<10 do
    let inflated ← match Zip.Native.GzipDecode.decompress gz with
      | .ok bs   => pure (String.fromUTF8Lossy bs)
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let sc ← match parseSymsJson symsJson with
      | .ok s    => pure s
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let ir ← match importFirefoxProfilerJson inflated defaultSymbolIsOwned (some sc) with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let attr := computeOwnedAttribution ir
    tot := tot + attr.totalCost
    symSum := symSum + ir.symbols.size
  IO.println s!"profile-json n={n} total={tot} syms={symSum}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["attrib", nStr] =>
    match nStr.toNat? with
    | some n => benchAttrib n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["profile-json", nStr] =>
    match nStr.toNat? with
    | some n => benchProfileJson n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | _ =>
    IO.eprintln "usage: mel-bench <attrib|profile-json> <n>"
    return 1
