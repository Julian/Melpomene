import Cli
import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Git

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling Melpomene.Git

private def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

private def fmtMs (ns : Nat) : String :=
  let ms100 := ns / 10000
  s!"{ms100 / 100}.{pad2 (ms100 % 100)} ms"

private def fmtSignedMs (ns : Int) : String :=
  let sign := if ns < 0 then "-" else "+"
  s!"{sign}{fmtMs ns.natAbs}"

private def fmtBps (bps : Int) : String :=
  let sign := if bps < 0 then "-" else "+"
  let a := bps.natAbs
  s!"{sign}{a / 100}.{pad2 (a % 100)}%"

private def fmtCeil : AmdahlCeiling → String
  | .bound r =>
    let x100 := (r * 100).ceil.toNat
    s!"<= {x100 / 100}.{pad2 (x100 % 100)}x"
  | .unbounded => "unbounded (100%)"
  | .unavailable reason => s!"n/a ({reason})"

private def jsonFloat (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr jn => Json.num jn
  | .inl _  => Json.null

private def ceilToJson : AmdahlCeiling → Json
  | .bound r       => jsonFloat (ratToFloat r)
  | .unbounded     => Json.str "unbounded"
  | .unavailable _ => Json.null

private inductive OutputFormat where
  | text | json
  deriving BEq, Inhabited

instance : ParseableType OutputFormat where
  name := "text|json"
  parse?
    | "text" => some .text
    | "json" => some .json
    | _      => none

private inductive ProfilerOpt where
  | auto | samply | perf | xctrace | none
  deriving BEq, Inhabited

private def ProfilerOpt.asStr : ProfilerOpt → String
  | .auto    => "auto"
  | .samply  => "samply"
  | .perf    => "perf"
  | .xctrace => "xctrace"
  | .none    => "none"

instance : ParseableType ProfilerOpt where
  name := "auto|samply|perf|xctrace|none"
  parse?
    | "auto"    => some .auto
    | "samply"  => some .samply
    | "perf"    => some .perf
    | "xctrace" => some .xctrace
    | "none"    => some .none
    | _         => Option.none

/-- Decimal percentage string (e.g. `"0.5"`, `"1.5"`, `"3"`) parsed to basis points (`50`, `150`, `300`). -/
private structure PercentBps where
  bps : Nat
  deriving BEq, Inhabited

private def parsePercentToBps (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then none
  else match t.splitOn "." with
    | [whole] => whole.toNat?.map (· * 100)
    | [whole, frac] =>
      match whole.toNat? with
      | none => none
      | some w =>
        if frac.isEmpty || !frac.all Char.isDigit then none
        else
          let padded := (frac ++ "00").take 2
          padded.toString.toNat?.map (fun f => w * 100 + f)
    | _ => none

instance : ParseableType PercentBps where
  name := "Percent"
  parse? s := (parsePercentToBps s).map PercentBps.mk

private def isJsonMode (p : Parsed) : Bool :=
  p.hasFlag "json" || (p.flag? "format" |>.map (·.as! OutputFormat == .json) |>.getD false)

private def loadCfgFor (p : Parsed) : IO (Except String Config) :=
  loadConfig (p.flag? "config" |>.map (·.as! String))

private def medianNat (xs : Array Nat) : Nat :=
  if xs.isEmpty then 0 else (xs.qsort (· < ·))[xs.size / 2]!

private def fmtSymLoc (sym? : Option Symbol) (sid : Nat) : String :=
  match sym? with
  | none => s!"sym_{sid}"
  | some s =>
    match s.file, s.line with
    | some f, some l => s!"{s.name} ({f}:{l})"
    | some f, none   => s!"{s.name} ({f})"
    | none, _        => s.name

private def fmtHotPath (ir : ProfileIR) (frames : Array Nat) (ownerSid? : Option Nat) : String :=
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

private def groupTopHotPaths (ir : ProfileIR) (maxPerOwner : Nat := 3) :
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

private def hotPathToJson (ir : ProfileIR) (totCost : Nat) (hp : HotCallPath) : Json :=
  let frameNames := hp.frames.map fun fid => Json.str ((ir.symbols[fid]?.map Symbol.name).getD s!"sym_{fid}")
  let shareBps := if totCost == 0 then 0 else (hp.costNs * 10000) / totCost
  Json.mkObj [("cost_ns", toJson hp.costNs), ("share_bps", toJson shareBps), ("frames", Json.arr frameNames)]

private def hasValidExe (argv : Array String) : Bool :=
  !argv.isEmpty && !argv[0]!.isEmpty

private def cfgLabelFor (p : Parsed) : String :=
  (p.flag? "config" |>.map (·.as! String)).getD "melpomene.toml"

private def parseOwnedPrefixes (p : Parsed) (cfg : Config) : List String :=
  match p.flag? "owned-prefix" |>.map (·.as! String) with
  | some s => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  | none   => cfg.ownedPrefixes

private def makePairTags (verb : String) (gitMeta? : Option (GitRefPair × Option String)) :
    String × String × String :=
  match gitMeta? with
  | none => (verb, "baseline", "candidate")
  | some (pair, benchId?) =>
    let bTag := match benchId? with | some b => s!" [{b}]" | none => ""
    (s!"{verb} {pair.baseLabel} vs {pair.candLabel}{bTag}",
     s!"baseline ({pair.baseLabel})",
     s!"candidate ({pair.candLabel})")

private def resolveTemplateArgv (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool) : Except String (Array String) := do
  let rawTokens := splitArgv cmdTemplate
  let hasPlaceholder := rawTokens.any (·.contains "{input}")
  let argv ←
    if hasPlaceholder then
      let val? := inputFlag?.orElse fun _ => if allowLastScale then scales.getLast? else none
      match val? with
      | some v => pure (rawTokens.map (·.replace "{input}" v))
      | none =>
        if allowLastScale then
          throw "benchmark command contains '{input}' but neither --input nor scales is set"
        else
          throw "--cmd contains '{input}' but --input was not set"
    else
      if inputFlag?.isSome then
        throw "--input was specified but benchmark command does not contain '{input}'"
      pure rawTokens
  if !hasValidExe argv then
    throw "benchmark command must be non-empty"
  return argv

private def runDoctor (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let osRes ← execTimed #["uname", "-s"]
  let archRes ← execTimed #["uname", "-m"]
  let os := osRes.stdout.trimAscii.toString
  let arch := archRes.stdout.trimAscii.toString
  let tools := ["samply", "perf", "xctrace", "cargo", "python3", "git"]
  let mut found : Array String := #[]
  for t in tools do
    if (← findInPath t).isSome then found := found.push t
  let mut times : Array Nat := #[]
  for _ in [0:7] do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0x9e3779b97f4a7c15
    for i in [0:150000] do acc := (acc ^^^ UInt64.ofNat i) * 0xbf58476d1ce4e5b9
    if acc == 0 then IO.eprint ""
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  let sorted := times.qsort (· < ·)
  let med := sorted[sorted.size / 2]!
  let q1 := sorted[sorted.size / 4]!
  let q3 := sorted[(sorted.size * 3) / 4]!
  let iqrBps := if med == 0 then 0 else ((q3 - q1) * 10000) / med
  if jsonMode then
    IO.println <| (Json.mkObj [
      ("command", "doctor"), ("os", os), ("arch", arch),
      ("tools", toJson found), ("noise_median_ns", med), ("noise_iqr_bps", iqrBps)
    ]).pretty
  else
    IO.println s!"Melpomene Doctor ({os} {arch})"
    IO.println s!"  Tools: {String.intercalate ", " found.toList}"
    IO.println s!"  Compute noise floor: median {fmtMs med}, IQR {iqrBps / 100}.{pad2 (iqrBps % 100)}%"
  return 0

private def runDiagnose (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let profilePath? := p.flag? "profile" |>.map (·.as! String)
  let symsPath? := p.flag? "syms" |>.map (·.as! String)
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profilerOpt := profilerFlag?.getD .auto
  if symsPath?.isSome && profilePath?.isNone then
    IO.eprintln "error: --syms requires --profile <file>"
    return 1
  if profilePath?.isSome && profilerFlag?.isSome then
    IO.eprintln "error: --profiler cannot be combined with --profile"
    return 1
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let repsFlag? := p.flag? "reps" |>.map (·.as! Nat)
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  if repsFlag? == some 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  -- Only fall back to `melpomene.toml` default benchmark when not inspecting an offline `--profile`.
  let cmdArgv ← match cmdFlag? with
    | some c =>
      match resolveTemplateArgv c [] inputFlag? false with
      | .ok a    => pure a
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | none =>
      let benchOpt? ← match benchFlag? with
        | some bid =>
          match cfg.benchmarks.find? (·.id == bid) with
          | some b => pure (some b)
          | none =>
            let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
            IO.eprintln s!"error: benchmark '{bid}' not found in {cfgLabelFor p} (available: {if avail.isEmpty then "none" else avail})"
            return 1
        | none => pure (if profilePath?.isNone then cfg.benchmarks.head? else none)
      match benchOpt? with
      | none =>
        if inputFlag?.isSome then
          IO.eprintln "error: --input requires --cmd or a benchmark with '{input}'"
          return 1
        pure #[]
      | some b =>
        match resolveTemplateArgv b.command b.scales inputFlag? true with
        | .ok a    => pure a
        | .error e => IO.eprintln s!"error: {e}"; return 1
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg)
  if (cmdArgv.isEmpty || cmdArgv[0]!.isEmpty) && profilePath?.isNone then
    IO.eprintln s!"error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in {cfgLabelFor p}"
    return 1
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  if !cmdArgv.isEmpty then
    match repsFlag? with
    | some 1 =>
      let res ← execTimed cmdArgv
      if !res.succeeded then
        IO.eprintln s!"error: command failed {res.errSummary}"
        return 1
      bd := WallTimeBreakdown.fromExec res
      peakMem := res.peakMemBytes
    | some n =>
      let mut runs : Array ExecResult := Array.mkEmpty n
      for i in [0:n] do
        let res ← execTimed cmdArgv
        if !res.succeeded then
          IO.eprintln s!"error: command failed on rep {i + 1}/{n} {res.errSummary}"
          return 1
        runs := runs.push res
      let sorted := runs.qsort (fun a b => a.wallNs < b.wallNs)
      if let some med := sorted[sorted.size / 2]? then
        bd := WallTimeBreakdown.fromExec med
        peakMem := med.peakMemBytes
    | none =>
      -- Warm up once to absorb cold-cache and macOS Gatekeeper stalls, then decide extra reps
      -- from the first post-warmup measurement (`r0`) rather than the cold warmup duration.
      let warm ← execTimed cmdArgv
      if !warm.succeeded then
        IO.eprintln s!"error: command failed during warmup {warm.errSummary}"
        return 1
      let r0 ← execTimed cmdArgv
      if !r0.succeeded then
        IO.eprintln s!"error: command failed on rep 1 {r0.errSummary}"
        return 1
      let mut runs : Array ExecResult := #[r0]
      if r0.wallNs <= 2000000000 then
        for i in [1:3] do
          let res ← execTimed cmdArgv
          if !res.succeeded then
            IO.eprintln s!"error: command failed on rep {i + 1}/3 {res.errSummary}"
            return 1
          runs := runs.push res
      let sorted := runs.qsort (fun a b => a.wallNs < b.wallNs)
      let med := (sorted[sorted.size / 2]?).getD r0
      bd := WallTimeBreakdown.fromExec med
      peakMem := med.peakMemBytes
  let mut prof? : Option ProfileIR := none
  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  match profilePath? with
  | some fp =>
    match ← loadProfileFile fp isOwned symsPath? with
    | .ok ir   => prof? := some ir; profilerUsed := "file"
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | none =>
    if !cmdArgv.isEmpty && profilerOpt != .none then
      match ← captureLiveProfile cmdArgv isOwned profilerOpt.asStr with
      | .captured backend ir note? => prof? := some ir; profilerUsed := backend; profileNote? := note?
      | .unavailable reason        => profileNote? := some reason
      | .failed err                => IO.eprintln s!"error: {err}"; return 1
  let cpuTotal := bd.userNs + bd.sysNs
  let attr? := prof?.map fun ir =>
    let attr := computeOwnedAttribution ir
    let (pathsByOwner, extPaths) := groupTopHotPaths ir 3
    (ir, attr, pathsByOwner, extPaths)
  if jsonMode then
    let mut targetsJson : Array Json := #[]
    let mut extPathsJson : Array Json := #[]
    let mut extCost : Nat := 0
    let mut totCost : Nat := 0
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      extCost := attr.externalCost; totCost := attr.totalCost
      extPathsJson := extPaths.map (hotPathToJson ir attr.totalCost)
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let sym? := ir.symbols[sid]?
        let nm := (sym?.map Symbol.name).getD s!"sym_{sid}"
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallTimeAmdahlCeiling bd.wallNs cpuTotal attr.totalCost cost
        let shareBps := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
        let hps := (pathsByOwner.getD sid #[]).map (hotPathToJson ir attr.totalCost)
        let mut fields : List (String × Json) := [
          ("symbol", nm), ("attributed_ns", cost), ("share_bps", shareBps),
          ("on_cpu_amdahl", ceilToJson onCpu), ("wall_amdahl", ceilToJson wallC),
          ("hot_paths", Json.arr hps)
        ]
        if let some f := sym?.bind Symbol.file then fields := fields ++ [("file", Json.str f)]
        if let some l := sym?.bind Symbol.line then fields := fields ++ [("line", toJson l)]
        targetsJson := targetsJson.push (Json.mkObj fields)
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("profiler", profilerUsed),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem),
      ("owned_targets", Json.arr targetsJson), ("external_ns", extCost), ("total_profile_ns", totCost)
    ]
    if !extPathsJson.isEmpty then fields := fields ++ [("external_hot_paths", Json.arr extPathsJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    IO.println <| (Json.mkObj fields).pretty
  else
    IO.println "Melpomene Diagnose"
    if bd.wallNs > 0 then
      IO.println s!"  Wall: {fmtMs bd.wallNs} (user {fmtMs bd.userNs}, sys {fmtMs bd.sysNs}, off-CPU >= {fmtMs bd.offCpuWaitNs}) | Peak RSS: {peakMem / 1024} KiB"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      let srcTag := if profilerUsed == "file" then "" else s!" [{profilerUsed}]"
      IO.println s!"  Top Owned Hotspots{srcTag} (external={if attr.totalCost == 0 then 0 else (attr.externalCost * 100) / attr.totalCost}%):"
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallTimeAmdahlCeiling bd.wallNs cpuTotal attr.totalCost cost
        let pct := if attr.totalCost == 0 then 0 else (cost * 10000) / attr.totalCost
        IO.println s!"    {fmtSymLoc ir.symbols[sid]? sid}: {pct / 100}.{pad2 (pct % 100)}% (wall {fmtCeil wallC}, on-CPU {fmtCeil onCpu})"
        for hp in (pathsByOwner.getD sid #[]).extract 0 2 do
          let pPct := if attr.totalCost == 0 then 0 else (hp.costNs * 10000) / attr.totalCost
          IO.println s!"      path ({pPct / 100}.{pad2 (pPct % 100)}%): {fmtHotPath ir hp.frames (some sid)}"
      if attr.ownedCosts.isEmpty && !extPaths.isEmpty then
        IO.println "  Top External Call Paths (check owned_prefixes if unexpected):"
        for hp in extPaths.extract 0 3 do
          let pPct := if attr.totalCost == 0 then 0 else (hp.costNs * 10000) / attr.totalCost
          IO.println s!"    path ({pPct / 100}.{pad2 (pPct % 100)}%): {fmtHotPath ir hp.frames none}"
  return 0

/-- Resolve `(config, projectAnchorDir, configLabel, buildAtRepoRoot)` for git-ref comparison:
    - With `--config <p>`: anchor to `<p>`'s parent dir when inside a git repo, else CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo, fall back to
      `<repoRoot>/melpomene.toml` anchored to `repoRoot`, or detect language/build at `repoRoot`
      while keeping command execution in CWD (`buildAtRepoRoot = true`). -/
private def loadCompareConfig (cfgOpt : Option String) : IO (Except String (Config × String × String × Bool)) := do
  match cfgOpt with
  | some p =>
    let parentDir := (System.FilePath.mk p).parent.map (·.toString) |>.getD "."
    let anchorDir ← match ← resolveRepo parentDir with
      | .ok _    => pure parentDir
      | .error _ => pure "."
    match ← loadConfig (some p) anchorDir with
    | .ok cfg  => return .ok (cfg, anchorDir, p, false)
    | .error e => return .error e
  | none =>
    if ← System.FilePath.pathExists ⟨"melpomene.toml"⟩ then
      match ← loadConfig none "." with
      | .ok cfg  => return .ok (cfg, ".", "melpomene.toml", false)
      | .error e => return .error e
    match ← resolveRepo "." with
    | .ok (repoRoot, _) =>
      let rootCfg := System.FilePath.mk repoRoot / "melpomene.toml"
      if ← rootCfg.pathExists then
        match ← loadConfig (some rootCfg.toString) repoRoot with
        | .ok cfg  => return .ok (cfg, repoRoot, rootCfg.toString, false)
        | .error e => return .error e
      match ← loadConfig none "." with
      | .error e => return .error e
      | .ok localCfg =>
        if localCfg.language != "unknown" then return .ok (localCfg, ".", "melpomene.toml", false)
        else
          match ← loadConfig none repoRoot with
          | .ok rootDefaults => return .ok (rootDefaults, ".", "melpomene.toml", true)
          | .error e         => return .error e
    | .error _ =>
      match ← loadConfig none "." with
      | .ok cfg  => return .ok (cfg, ".", "melpomene.toml", false)
      | .error e => return .error e

private def makeGitJsonFields (gitMeta? : Option (GitRefPair × Option String)) : List (String × Json) :=
  match gitMeta? with
  | none => []
  | some (pair, benchId?) =>
    [("base_ref", Json.str pair.baseRef), ("cand_ref", Json.str pair.candRef)] ++
    (match pair.baseSha? with | some s => [("base_sha", Json.str s)] | none => []) ++
    (match pair.candSha? with | some s => [("cand_sha", Json.str s)] | none => []) ++
    (match benchId? with | some b => [("benchmark_id", Json.str b)] | none => [])

private def checkStdoutParity (resB resC : ExecResult) : Except String Unit :=
  if !resB.stdoutTruncated && !resC.stdoutTruncated && resB.stdoutBytes == resC.stdoutBytes then
    .ok ()
  else if resB.stdoutTruncated || resC.stdoutTruncated then
    .error "stdout truncated (>4 MiB)"
  else
    .error "stdout differs between baseline and candidate"

/-- Run one randomized, discarded warmup pair so both refs start with symmetric warm page caches
    and macOS Gatekeeper verification (crucial when `HEAD` was freshly compiled in a worktree). -/
private def runWarmupPair (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (baseTag candTag : String) : IO (Except String (ExecResult × ExecResult)) := do
  let warmFlip := (← IO.rand 0 1) == 1
  if warmFlip then
    let c ← execTimed argvC cwdC
    if !c.succeeded then return .error s!"{candTag} command failed during warmup {c.errSummary}"
    let b ← execTimed argvB cwdB
    if !b.succeeded then return .error s!"{baseTag} command failed during warmup {b.errSummary}"
    return .ok (b, c)
  else
    let b ← execTimed argvB cwdB
    if !b.succeeded then return .error s!"{baseTag} command failed during warmup {b.errSummary}"
    let c ← execTimed argvC cwdC
    if !c.succeeded then return .error s!"{candTag} command failed during warmup {c.errSummary}"
    return .ok (b, c)

private def buildGitPair (buildArgv? : Option (Array String)) (pair : GitRefPair) (buildAtRoot : Bool) :
    IO (Except String Unit) := do
  if let some bArgv := buildArgv? then
    let baseBuildCwd := if buildAtRoot then pair.baseRoot else pair.baseCwd
    let candBuildCwd := if buildAtRoot then pair.candRoot else pair.candCwd
    let bRes ← execTimed bArgv baseBuildCwd 300000
    if !bRes.succeeded then
      return .error s!"baseline ({pair.baseLabel}) build failed {bRes.errSummary}"
    if candBuildCwd != baseBuildCwd then
      let cRes ← execTimed bArgv candBuildCwd 300000
      if !cRes.succeeded then
        return .error s!"candidate ({pair.candLabel}) build failed {cRes.errSummary}"
  return .ok ()

private def resolveBuildArgv (cfg : Config) (noBuild : Bool) : Except String (Option (Array String)) := do
  if noBuild then return none
  match cfg.buildCmd with
  | none => return none
  | some bCmd =>
    let bArgv := splitArgv bCmd
    if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
    return some bArgv

private structure CompareOutcome where
  verdict          : Verdict
  blocksUsed       : Nat
  looksEvaluated   : Nat
  speedupBps       : Int
  basePeakMemBytes : Nat
  candPeakMemBytes : Nat
  memDeltaBps      : Int
  reason?          : Option String
  headerPrefix     : String
  jsonObj          : Json

private def printCompareOutcome (o : CompareOutcome) : IO Unit := do
  match o.verdict with
  | .parityMismatch =>
    let r := o.reason?.getD "stdout differs between baseline and candidate"
    IO.println s!"{o.headerPrefix} — Verdict: PARITY_MISMATCH ({r})"
  | _ =>
    let vLabel := match o.reason? with | some r => s!"{o.verdict.name} ({r})" | none => o.verdict.name
    IO.println s!"{o.headerPrefix} ({o.blocksUsed} blocks, {o.looksEvaluated} looks) — Verdict: {vLabel}"
    IO.println s!"  Speedup: {fmtBps o.speedupBps} | Peak RSS: {o.basePeakMemBytes / 1024} KiB -> {o.candPeakMemBytes / 1024} KiB ({fmtBps o.memDeltaBps})"

private def resolveSingleGitTarget (p : Parsed) (cfg : Config) (cfgLabel subcmd : String) :
    Except String (Option String × Array String) := do
  let (benchId?, cmdTemplate, scales) ←
    match p.flag? "cmd" |>.map (·.as! String) with
    | some c => pure (none, c, ([] : List String))
    | none =>
      match p.flag? "bench" |>.map (·.as! String) with
      | some bid =>
        match cfg.benchmarks.find? (·.id == bid) with
        | some b => pure (some b.id, b.command, b.scales)
        | none =>
          let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
          throw s!"benchmark '{bid}' not found in {cfgLabel} (available: {if avail.isEmpty then "none" else avail})"
      | none =>
        match cfg.benchmarks.head? with
        | some b => pure (some b.id, b.command, b.scales)
        | none =>
          throw s!"{subcmd} requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let argv ← resolveTemplateArgv cmdTemplate scales inputFlag? (benchId?.isSome)
  return (benchId?, argv)

private def runPairedCompare (cfg : Config) (p : Parsed) (uMax minWin : Nat)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (batchK : PosNat := PosNat.one) :
    IO (Except String CompareOutcome) := do
  let ropeBps := (p.flag? "rope" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.ropeBps
  let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
  let gitJsonFields := makeGitJsonFields gitMeta?
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" gitMeta?

  let mkParityOutcome (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields
    { verdict := .parityMismatch, blocksUsed, looksEvaluated := 0, speedupBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, headerPrefix, jsonObj := Json.mkObj fields }

  let plans := (buildLookPlan uMax minWin (batchK := batchK)).toArray
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastEv : LookEval := {
    blocksUsed := 0, speedupBps := 0, rhoCorr := 0, dfEff := none,
    driftBlocked := false, speedCert := false, regCert := false, equivCert := false
  }
  let mut baseNs : List Nat := []
  let mut candNs : List Nat := []
  let mut baseMems : Array Nat := #[]
  let mut candMems : Array Nat := #[]

  let (warmB, warmC) ← match ← runWarmupPair argvB cwdB argvC cwdC baseTag candTag with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB warmC then
    return .ok (mkParityOutcome reason 0)

  for _ in [0:uMax] do
    let flip := (← IO.rand 0 1) == 1
    let (resB, resC) ←
      if flip then do let c ← execTimed argvC cwdC; let b ← execTimed argvB cwdB; pure (b, c)
      else do let b ← execTimed argvB cwdB; let c ← execTimed argvC cwdC; pure (b, c)
    if !resB.succeeded then
      return .error s!"{baseTag} command failed {resB.errSummary}"
    if !resC.succeeded then
      return .error s!"{candTag} command failed {resC.errSummary}"
    if let .error reason := checkStdoutParity resB resC then
      return .ok (mkParityOutcome reason (baseNs.length + 1))
    baseNs := baseNs ++ [resB.wallNs]
    candNs := candNs ++ [resC.wallNs]
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if baseNs.length >= plan.u then
        let ev := evalLook baseNs candNs plan ropeBps cfg.regBps
        lastEv := ev
        lookIdx := lookIdx + 1
        if let some v := earlyStopVerdict ev minWin floorBps then
          earlyDec? := some {
            verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := lookIdx,
            speedupBps := ev.speedupBps, rhoCorr := ev.rhoCorr,
            dfEff := ev.dfEff, driftBlocked := ev.driftBlocked
          }
          break

  let dec0 := match earlyDec? with
    | some d => d
    | none   => finalizeDecision lastEv lookIdx minWin
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let memDeltaBps : Int :=
    if medBMem == 0 then 0 else (((mkRat medCMem medBMem) - 1) * 10000).floor
  let verdict :=
    if (dec0.verdict == .dominantWin || dec0.verdict == .provisionalWin || dec0.verdict == .equivalent) &&
       memDeltaBps > (cfg.maxMemRegBps : Int) then .memRegression memDeltaBps
    else dec0.verdict
  let reasonOpt : Option String := match verdict with
    | .inconclusive r  => some r
    | .memRegression _ => some s!"peak RSS increased by {fmtBps memDeltaBps}"
    | _                => none
  let baseFields : List (String × Json) := [
    ("command", "compare"), ("verdict", verdict.name),
    ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
    ("speedup_bps", dec0.speedupBps), ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
    ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
    ("drift_blocked", dec0.driftBlocked),
    ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps)
  ]
  let fields := baseFields ++ gitJsonFields ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    speedupBps := dec0.speedupBps, basePeakMemBytes := medBMem, candPeakMemBytes := medCMem,
    memDeltaBps, reason? := reasonOpt, headerPrefix, jsonObj := Json.mkObj fields
  }

private def runCompare (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let cmdB? := p.flag? "cmd-base" |>.map (·.as! String)
  let cmdC? := p.flag? "cmd-cand" |>.map (·.as! String)
  let allMode := p.hasFlag "all"
  let hasGitFlags :=
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" ||
    p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "no-build" || allMode
  if cmdB?.isSome || cmdC?.isSome then
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let blocks := (p.flag? "blocks" |>.map (·.as! Nat)).getD cfg.blocks
    let uMax := max 4 blocks
    let minWin := (p.flag? "min-win-blocks" |>.map (·.as! Nat)).getD (min uMax 32)
    if minWin > uMax then
      IO.eprintln s!"error: --min-win-blocks ({minWin}) cannot exceed --blocks ({uMax})"
      return 1
    if hasGitFlags then
      IO.eprintln "error: --cmd-base/--cmd-cand cannot be combined with git-ref flags (--base, --cand, --bench, --all, --cmd, --input, --no-build)"
      return 1
    let (some cmdB, some cmdC) := (cmdB?, cmdC?)
      | do IO.eprintln "error: --cmd-base and --cmd-cand must be provided together"; return 1
    let argvB := splitArgv cmdB
    let argvC := splitArgv cmdC
    if !hasValidExe argvB || !hasValidExe argvC then
      IO.eprintln "error: --cmd-base and --cmd-cand must be non-empty commands"
      return 1
    match ← runPairedCompare cfg p uMax minWin argvB "" argvC "" none with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o =>
      if jsonMode then IO.println o.jsonObj.pretty else printCompareOutcome o
      return o.verdict.exitCode

  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let blocks := (p.flag? "blocks" |>.map (·.as! Nat)).getD cfg.blocks
  let uMax := max 4 blocks
  let minWin := (p.flag? "min-win-blocks" |>.map (·.as! Nat)).getD (min uMax 32)
  if minWin > uMax then
    IO.eprintln s!"error: --min-win-blocks ({minWin}) cannot exceed --blocks ({uMax})"
    return 1
  if allMode && (p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input") then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, or --input"
    return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  if allMode then
    if cfg.benchmarks.isEmpty then
      IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
      return 1
    let mut targets : Array (String × Array String) := Array.mkEmpty cfg.benchmarks.length
    for b in cfg.benchmarks do
      match resolveTemplateArgv b.command b.scales none true with
      | .ok argv => targets := targets.push (b.id, argv)
      | .error e => IO.eprintln s!"error: benchmark '{b.id}': {e}"; return 1
    match ← withGitRefPair baseRef candRef anchorDir fun pair => do
      if let .error e := ← buildGitPair buildArgv? pair buildAtRoot then
        return .error e
      let batchK : PosNat := ⟨max 1 targets.size, by omega⟩
      let mut outcomes : Array CompareOutcome := Array.mkEmpty targets.size
      for (bid, argv) in targets do
        match ← runPairedCompare cfg p uMax minWin argv pair.baseCwd argv pair.candCwd (some (pair, some bid)) batchK with
        | .ok o    => outcomes := outcomes.push o
        | .error e => return .error s!"benchmark '{bid}': {e}"
      let suiteVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
      let suiteReason? : Option String := match suiteVerdict with
        | .inconclusive r  => some r
        | .memRegression b => some s!"max peak RSS increased by {fmtBps b}"
        | .parityMismatch  => some "one or more benchmarks failed stdout parity"
        | _                => none
      if jsonMode then
        let extra : List (String × Json) :=
          (match suiteVerdict with | .memRegression b => [("mem_delta_bps", toJson b)] | _ => []) ++
          (match suiteReason? with | some r => [("reason", Json.str r)] | none => [])
        let fields := [
          ("command", Json.str "compare"), ("suite", Json.bool true),
          ("verdict", Json.str suiteVerdict.name),
          ("benchmarks", Json.arr (outcomes.map CompareOutcome.jsonObj))
        ] ++ makeGitJsonFields (some (pair, none)) ++ extra
        IO.println <| (Json.mkObj fields).pretty
      else
        for o in outcomes do printCompareOutcome o
        let reasonStr := match suiteReason? with | some r => s!" ({r})" | none => ""
        IO.println s!"Suite Verdict ({outcomes.size} benchmarks): {suiteVerdict.name}{reasonStr}"
      return .ok suiteVerdict.exitCode
    with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let (benchId?, benchArgv) ← match resolveSingleGitTarget p cfg cfgLabel "compare" with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match ← withGitRefPair baseRef candRef anchorDir fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot then
      return .error e
    match ← runPairedCompare cfg p uMax minWin benchArgv pair.baseCwd benchArgv pair.candCwd (some (pair, benchId?)) with
    | .error e => return .error e
    | .ok o =>
      if jsonMode then IO.println o.jsonObj.pretty else printCompareOutcome o
      return .ok o.verdict.exitCode
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def runPairedProbe (cfg : Config) (p : Parsed) (reps : Nat) (profilerOpt : ProfilerOpt)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) : IO (Except String UInt32) := do
  let jsonMode := isJsonMode p
  let gitJsonFields := makeGitJsonFields gitMeta?
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta?
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg)

  let emitParityMismatch (reason : String) : IO UInt32 := do
    if jsonMode then
      let fields := [("command", Json.str "probe"), ("verdict", Json.str Verdict.parityMismatch.name),
                     ("reason", Json.str reason)] ++ gitJsonFields
      IO.println <| (Json.mkObj fields).pretty
    else
      IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})"
    return Verdict.parityMismatch.exitCode

  let (warmB, warmC) ← match ← runWarmupPair argvB cwdB argvC cwdC baseTag candTag with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB warmC then
    return .ok (← emitParityMismatch reason)

  let mut baseWalls : Array Nat := Array.mkEmpty reps
  let mut candWalls : Array Nat := Array.mkEmpty reps
  let mut baseMems : Array Nat := Array.mkEmpty reps
  let mut candMems : Array Nat := Array.mkEmpty reps
  for _ in [0:reps] do
    let flip := (← IO.rand 0 1) == 1
    let (resB, resC) ←
      if flip then do let c ← execTimed argvC cwdC; let b ← execTimed argvB cwdB; pure (b, c)
      else do let b ← execTimed argvB cwdB; let c ← execTimed argvC cwdC; pure (b, c)
    if !resB.succeeded then return .error s!"{baseTag} command failed {resB.errSummary}"
    if !resC.succeeded then return .error s!"{candTag} command failed {resC.errSummary}"
    if let .error reason := checkStdoutParity resB resC then
      return .ok (← emitParityMismatch reason)
    baseWalls := baseWalls.push resB.wallNs
    candWalls := candWalls.push resC.wallNs
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes

  let medBWall := medianNat baseWalls
  let medCWall := medianNat candWalls
  let speedupBps : Int :=
    if medBWall == 0 then 0 else ((1 - mkRat medCWall medBWall) * 10000).floor
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let memDeltaBps : Int :=
    if medBMem == 0 then 0 else (((mkRat medCMem medBMem) - 1) * 10000).floor

  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut diffs? : Option (Array McKenneyEntry × Int) := none
  if profilerOpt != .none then
    match ← captureLiveProfile argvB isOwned profilerOpt.asStr 120000 cwdB with
    | .unavailable reason => profileNote? := some reason
    | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
    | .captured pB irB nB =>
      -- Lock candidate capture to the same backend `pB` so both profiles are directly comparable.
      -- In `auto` mode, degrade candidate capture failures to a note rather than discarding timings.
      match ← captureLiveProfile argvC isOwned pB 120000 cwdC with
      | .unavailable reason => profileNote? := some s!"{candTag} profile unavailable: {reason}"
      | .failed err =>
        if profilerOpt == .auto then
          profileNote? := some s!"{candTag} profile capture skipped ({pB}): {err}"
        else
          return .error s!"{candTag} profile capture failed: {err}"
      | .captured _ irC nC  =>
        profilerUsed := pB
        let notes := [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·)].filterMap id
        if !notes.isEmpty then profileNote? := some (String.intercalate "; " notes)
        diffs? := some (diffOwnedProfiles irB irC)

  if jsonMode then
    let baseFields : List (String × Json) := [
      ("command", "probe"), ("reps", reps),
      ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall), ("speedup_bps", speedupBps),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("profiler", profilerUsed)
    ]
    let mut fields : List (String × Json) := baseFields ++ gitJsonFields
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    if let some (diffs, totDelta) := diffs? then
      let arr := diffs.map fun e => Json.mkObj [
        ("symbol", e.symbol), ("cost_a", e.costA), ("cost_b", e.costB), ("delta", e.delta)
      ]
      fields := fields ++ [("total_delta_ns", toJson totDelta), ("diffs", Json.arr arr)]
    IO.println <| (Json.mkObj fields).pretty
  else
    IO.println s!"{headerPrefix} ({reps} reps)"
    IO.println s!"  Wall: {fmtMs medBWall} -> {fmtMs medCWall} ({fmtBps speedupBps}) | Peak RSS: {medBMem / 1024} KiB -> {medCMem / 1024} KiB ({fmtBps memDeltaBps})"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (diffs, totDelta) := diffs? then
      IO.println s!"  Owned-Code McKenney Diff [{profilerUsed}] (total delta = {fmtSignedMs totDelta}):"
      for e in diffs.extract 0 15 do
        IO.println s!"    {e.symbol}: {fmtSignedMs e.delta} ({fmtMs e.costA} -> {fmtMs e.costB})"
  return .ok 0

private def runProbe (p : Parsed) : IO UInt32 := do
  let reps := (p.flag? "reps" |>.map (·.as! Nat)).getD 3
  if reps == 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  let profilerOpt := (p.flag? "profiler" |>.map (·.as! ProfilerOpt)).getD .auto
  let cmdB? := p.flag? "cmd-base" |>.map (·.as! String)
  let cmdC? := p.flag? "cmd-cand" |>.map (·.as! String)
  let hasGitFlags :=
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" ||
    p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "no-build"
  if cmdB?.isSome || cmdC?.isSome then
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if hasGitFlags then
      IO.eprintln "error: --cmd-base/--cmd-cand cannot be combined with git-ref flags (--base, --cand, --bench, --cmd, --input, --no-build)"
      return 1
    let (some cmdB, some cmdC) := (cmdB?, cmdC?)
      | do IO.eprintln "error: --cmd-base and --cmd-cand must be provided together"; return 1
    let argvB := splitArgv cmdB
    let argvC := splitArgv cmdC
    if !hasValidExe argvB || !hasValidExe argvC then
      IO.eprintln "error: --cmd-base and --cmd-cand must be non-empty commands"
      return 1
    match ← runPairedProbe cfg p reps profilerOpt argvB "" argvC "" none with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let (benchId?, benchArgv) ← match resolveSingleGitTarget p cfg cfgLabel "probe" with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match ← withGitRefPair baseRef candRef anchorDir fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot then
      return .error e
    runPairedProbe cfg p reps profilerOpt benchArgv pair.baseCwd benchArgv pair.candCwd (some (pair, benchId?))
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def runDiffProfiles (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg)
  let pA := (p.positionalArg! "profileA").as! String
  let pB := (p.positionalArg! "profileB").as! String
  let irA ← match ← loadProfileFile pA isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
  let irB ← match ← loadProfileFile pB isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
  let (diffs, totDelta) := diffOwnedProfiles irA irB
  if jsonMode then
    let arr := diffs.map fun e => Json.mkObj [("symbol", e.symbol), ("cost_a", e.costA), ("cost_b", e.costB), ("delta", e.delta)]
    IO.println <| (Json.mkObj [("command", "diff-profiles"), ("total_delta", totDelta), ("diffs", Json.arr arr)]).pretty
  else
    IO.println s!"Owned-Code McKenney Profile Diff (total delta = {totDelta} ns):"
    for e in diffs.extract 0 15 do
      IO.println s!"  {e.symbol}: {e.delta} ns ({e.costA} -> {e.costB})"
  return 0

private def runScale (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let jsonMode := isJsonMode p
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  let (benchId?, cmd, defaultScales) ← match cmdFlag? with
    | some c => pure (none, c, ([] : List String))
    | none =>
      match benchFlag? with
      | some bid =>
        match cfg.benchmarks.find? (·.id == bid) with
        | some b => pure (some b.id, b.command, b.scales)
        | none =>
          let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
          IO.eprintln s!"error: benchmark '{bid}' not found in {cfgLabelFor p} (available: {if avail.isEmpty then "none" else avail})"
          return 1
      | none =>
        match cfg.benchmarks.head? with
        | some b => pure (some b.id, b.command, b.scales)
        | none   => pure (none, "", ([] : List String))
  let scales : List String := match p.flag? "scales" |>.map (·.as! String) with
    | some (s : String) => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    | none              => defaultScales
  let rawToks := splitArgv cmd
  if !hasValidExe rawToks || !rawToks.any (·.contains "{input}") || scales.length < 3 then
    IO.eprintln "error: scale requires --cmd <template with {input}> (or --bench) and --scales n1,n2,n3,... (at least 3)"
    return 1
  let mut parsedScales : Array (Nat × String) := Array.mkEmpty scales.length
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    parsedScales := parsedScales.push (n, s)
  -- Discard one warmup run at the first scale so freshly built binaries start warm.
  if let some (n0, s0) := parsedScales[0]? then
    let warmRes ← execTimed (rawToks.map (·.replace "{input}" s0))
    if !warmRes.succeeded then
      IO.eprintln s!"error: scale command failed during warmup at N={n0} {warmRes.errSummary}"
      return 1
  let mut pts : List (Nat × Rat) := []
  let mut obsJson : Array Json := #[]
  for (n, s) in parsedScales do
    let argv := rawToks.map (·.replace "{input}" s)
    let mut reps : Array Nat := #[]
    for _ in [0:3] do
      let res ← execTimed argv
      if !res.succeeded then
        IO.eprintln s!"error: scale command failed at N={n} {res.errSummary}"
        return 1
      reps := reps.push res.wallNs
    let med := medianNat reps
    pts := pts ++ [(n, (med : Rat))]
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let diag := classifyScaling pts
  if jsonMode then
    let mut fields : List (String × Json) := [
      ("command", "scale"), ("classification", diag.cls.toString),
      ("quad_share_bps", diag.quadShareBps), ("observations", Json.arr obsJson)
    ]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    IO.println <| (Json.mkObj fields).pretty
  else
    let tag := match benchId? with | some bid => s!" [{bid}]" | none => ""
    IO.println s!"Scaling Diagnosis{tag}: {diag.cls.toString}"
    for (n, t) in pts do IO.println s!"  N={n}: {fmtMs t.floor.toNat}"
  return 0

private def doctorCmd : Cmd := `[Cli|
  doctor VIA runDoctor;
  "Inspect system environment, installed profilers, and compute noise floor."
  FLAGS:
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
]

private def diagnoseCmd : Cmd := `[Cli|
  diagnose VIA runDiagnose;
  "Measure wall-time breakdown and attribute hotspots to owned code with Amdahl ceilings."
  FLAGS:
    cmd : String;            "Command to execute and profile."
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    input : String;          "Value to substitute for {input} in benchmark command."
    reps : Nat;              "Timing repetitions (default: warmup + 3; pass 1 for single-shot)."
    profile : String;        "Offline profile file (.folded, .json, .json.gz, or perf script)."
    syms : String;           "Explicit .syms.json sidecar for a Firefox Profiler JSON profile."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def compareCmd : Cmd := `[Cli|
  compare VIA runCompare;
  "Compare baseline vs candidate (defaults to git HEAD vs WORKTREE via melpomene.toml, or explicit --cmd-base/--cmd-cand)."
  FLAGS:
    base : String;               "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;               "Candidate git ref (default: WORKTREE)."
    bench : String;              "Benchmark id from melpomene.toml (default: first entry)."
    all;                         "Compare every [[benchmarks]] entry from melpomene.toml."
    cmd : String;                "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;              "Value to substitute for {input} in benchmark command."
    "no-build";                  "Skip build_cmd in git-ref comparison mode."
    "cmd-base" : String;         "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;         "Explicit candidate command (bypasses git-ref mode)."
    blocks : Nat;                "Maximum number of paired blocks."
    "min-win-blocks" : Nat;      "Minimum blocks before certifying a win."
    rope : PercentBps;           "Region of practical equivalence (percent, e.g. 1.0)."
    "layout-floor" : PercentBps; "Minimum speedup floor for DOMINANT_WIN (percent)."
    format : OutputFormat;       "Output format (text or json)."
    json;                        "Shorthand for --format json."
    config : String;             "Path to melpomene.toml."
]

private def probeCmd : Cmd := `[Cli|
  probe VIA runProbe;
  "Fast timing + live owned-code McKenney profile diff (HEAD vs WORKTREE or explicit commands)."
  FLAGS:
    base : String;           "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;           "Candidate git ref (default: WORKTREE)."
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    cmd : String;            "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;          "Value to substitute for {input} in benchmark command."
    "no-build";              "Skip build_cmd in git-ref mode."
    "cmd-base" : String;     "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;     "Explicit candidate command (bypasses git-ref mode)."
    reps : Nat;              "Paired timing repetitions after warmup (default: 3)."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def diffProfilesCmd : Cmd := `[Cli|
  "diff-profiles" VIA runDiffProfiles;
  "Compute exact owned-code McKenney delta between two profiles."
  FLAGS:
    "owned-prefix" : String; "Comma-separated symbol/file prefixes treated as owned code."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
  ARGS:
    profileA : String; "Baseline profile path."
    profileB : String; "Candidate profile path."
]

private def scaleCmd : Cmd := `[Cli|
  scale VIA runScale;
  "Classify empirical runtime scaling across input sizes (offset-invariant)."
  FLAGS:
    cmd : String;          "Command template containing {input}."
    bench : String;        "Benchmark id from melpomene.toml (default: first entry)."
    scales : String;       "Comma-separated natural-number input sizes (at least 3)."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
]

private def runRoot (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 0

private def shortVersionFlag : Extension := {
  extend := fun cmd =>
    cmd.update (flags := cmd.flags.map fun f =>
      if f.longName == "version" then { f with shortName? := some "V" } else f)
}

def melCmd : Cmd := `[Cli|
  mel VIA runRoot; ["0.1.0"]
  "Formally grounded performance advisor & verification CLI."
  SUBCOMMANDS:
    doctorCmd;
    diagnoseCmd;
    probeCmd;
    compareCmd;
    diffProfilesCmd;
    scaleCmd
  EXTENSIONS:
    shortVersionFlag;
    helpSubCommand
]

def runCli (args : List String) : IO UInt32 :=
  melCmd.validate args

end Melpomene.Cli
