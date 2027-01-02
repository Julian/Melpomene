import Cli
import Lean.Data.Json
import Melpomene.Version
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime
import Melpomene.Doctor

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling Melpomene.Git
open Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor

/-- Extra arguments forwarded after `--` in `runCli` for suite benchmarks. -/
private initialize suitePassArgsRef : IO.Ref (Array String) ← IO.mkRef #[]
/-- Lossless repeatable `--base-args`, `--cand-args`, `--base-env`, and `--cand-env` values
    captured in `runCli` before `Cli.Cmd.validate` (which enforces unique flags). -/
private initialize baseArgsFlagRef : IO.Ref (Array String) ← IO.mkRef #[]
private initialize candArgsFlagRef : IO.Ref (Array String) ← IO.mkRef #[]
private initialize baseEnvFlagRef  : IO.Ref (Array String) ← IO.mkRef #[]
private initialize candEnvFlagRef  : IO.Ref (Array String) ← IO.mkRef #[]

private def getSuitePassArgs : IO (Array String) :=
  suitePassArgsRef.get

private inductive OutputFormat where
  | text | json
  deriving BEq, Inhabited

instance : ParseableType OutputFormat where
  name := "text|json"
  parse?
    | "text" => some .text
    | "json" => some .json
    | _      => none

instance : ParseableType ProfilerOpt where
  name := "auto|samply|perf|xctrace|python|jvm|jfr|asprof|none"
  parse?
    | "auto"    => some .auto
    | "samply"  => some .samply
    | "perf"    => some .perf
    | "xctrace" => some .xctrace
    | "python"  => some .python
    | "jvm"     => some .jvm
    | "jfr"     => some .jfr
    | "asprof"  => some .asprof
    | "none"    => some .none
    | _         => Option.none

instance : ParseableType ProfileEvent where
  name := "cpu|wall|lock|alloc"
  parse? := ProfileEvent.parse?

/-- Decimal percentage string (e.g. `"0.5"`, `"1.5"`, `"3"`) parsed to basis points (`50`, `150`, `300`). -/
private structure PercentBps where
  bps : Nat
  deriving BEq, Inhabited

private def parsePercentToBps (s : String) : Option Nat :=
  let t := s.trimAscii
  if t.isEmpty then none
  else match t.copy.splitOn "." with
    | [whole] => whole.toNat?.map (· * 100)
    | [whole, frac] =>
      match whole.toNat? with
      | none => none
      | some w =>
        if frac.isEmpty || !frac.all Char.isDigit then none
        else
          let padded := (frac ++ "00").take 2
          padded.toNat?.map (fun f => w * 100 + f)
    | _ => none

instance : ParseableType PercentBps where
  name := "Percent"
  parse? s := (parsePercentToBps s).map PercentBps.mk

/-- Non-negative MiB value (e.g. `"16"`, `"0.5"`, `"1.25"`) parsed cleanly to exact bytes. -/
private structure MbBytes where
  bytes : Nat
  deriving BEq, Inhabited

private def parseMbToBytes (s : String) : Option Nat :=
  let t := s.trimAscii
  if t.isEmpty then none
  else match t.copy.splitOn "." with
    | [whole] =>
      match whole.toNat? with
      | some w => if w <= 1000000000 then some (w * 1048576) else none
      | none   => none
    | [whole, frac] =>
      match whole.toNat? with
      | none => none
      | some w =>
        if w > 1000000000 || frac.isEmpty || !frac.all Char.isDigit then none
        else if w == 1000000000 && frac.any (· != '0') then none
        else
          let padded := (frac ++ "000000").take 6
          padded.toNat?.map fun f6 => w * 1048576 + (f6 * 1048576 + 500000) / 1000000
    | _ => none

instance : ParseableType MbBytes where
  name := "MiB"
  parse? s := (parseMbToBytes s).map MbBytes.mk

private def parseCliObjectives (p : Parsed) : CellObjectives := {
  ropeBps?        := p.flag? "rope" |>.map (fun f => (f.as! PercentBps).bps)
  regBps?         := p.flag? "max-regression" |>.map (fun f => (f.as! PercentBps).bps)
  layoutFloorBps? := p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)
  maxMemRegBps?   := p.flag? "max-memory-regression" |>.map (fun f => (f.as! PercentBps).bps)
  memFloorBytes?  := p.flag? "memory-floor-mb" |>.map (fun f => (f.as! MbBytes).bytes)
}

private def isCliEnvVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    (c.isAlpha || c == '_') && rest.all (fun x => x.isAlphanum || x == '_')

private def parseSideEnvEntry (flagName raw : String) : Except String (String × String) := do
  if raw.contains '\x00' then
    throw s!"invalid {flagName}: cannot contain NUL"
  match raw.splitOn "=" with
  | key :: vFirst :: vRest =>
    let val := String.intercalate "=" (vFirst :: vRest)
    if !isCliEnvVarName key then
      throw s!"invalid {flagName} '{raw}': variable name '{key}' must match [A-Za-z_][A-Za-z0-9_]*"
    if key.startsWith "MEL_SUITE_" || key == "MEL_TIMING_FD" then
      throw s!"invalid {flagName} '{raw}': cannot set Melpomene-managed key '{key}'"
    return (key, val)
  | _ =>
    throw s!"invalid {flagName} '{raw}': expected KEY=VALUE"

private def readRepeatableFlag (p : Parsed) (ref : IO.Ref (Array String)) (flagName : String) :
    IO (Array String) := do
  let captured ← ref.get
  if !captured.isEmpty then return captured
  match p.flag? flagName |>.map (·.as! String) with
  | some v => return #[v]
  | none   => return #[]

private def canonicalizeCliEnv (env : Array (String × String)) : Array (String × String) := Id.run do
  let mut dedup : Array (String × String) := Array.emptyWithCapacity env.size
  for (k, v) in env do
    match dedup.findIdx? (·.1 == k) with
    | some idx => dedup := dedup.set! idx (k, v)
    | none     => dedup := dedup.push (k, v)
  return dedup.qsort fun a b => a.1 < b.1

/-- Parse repeatable `--base-args`, `--cand-args`, `--base-env`, and `--cand-env` flags into
    `(hasAnySideOverride, SideOverrides, baseArgsToks, candArgsToks)`. -/
private def parseSideOverrides (p : Parsed) :
    IO (Except String (Bool × SideOverrides × Array String × Array String)) := do
  let hasAny :=
    p.hasFlag "base-args" || p.hasFlag "cand-args" ||
    p.hasFlag "base-env" || p.hasFlag "cand-env"
  if !hasAny then return .ok (false, {}, #[], #[])
  let rawBaseArgs ← readRepeatableFlag p baseArgsFlagRef "base-args"
  let rawCandArgs ← readRepeatableFlag p candArgsFlagRef "cand-args"
  let rawBaseEnv ← readRepeatableFlag p baseEnvFlagRef "base-env"
  let rawCandEnv ← readRepeatableFlag p candEnvFlagRef "cand-env"
  let parseArgsArr (flagName : String) (xs : Array String) : Except String (Array String × Option String) := do
    let mut toks : Array String := #[]
    let mut dispParts : Array String := #[]
    for raw in xs do
      if raw.contains '\x00' then
        throw s!"invalid {flagName}: cannot contain NUL"
      let t := raw.trimAscii.copy
      if !t.isEmpty then
        dispParts := dispParts.push t
        toks := toks ++ splitArgv t
    let disp? := if dispParts.isEmpty then none else some (String.intercalate " " dispParts.toList)
    return (toks, disp?)
  let parseEnvArr (flagName : String) (xs : Array String) : Except String (Array (String × String)) := do
    let mut out : Array (String × String) := Array.emptyWithCapacity xs.size
    for raw in xs do
      let kv ← parseSideEnvEntry flagName raw
      out := out.push kv
    return canonicalizeCliEnv out
  match parseArgsArr "--base-args" rawBaseArgs, parseArgsArr "--cand-args" rawCandArgs,
        parseEnvArr "--base-env" rawBaseEnv, parseEnvArr "--cand-env" rawCandEnv with
  | .error e, _, _, _ => return .error e
  | _, .error e, _, _ => return .error e
  | _, _, .error e, _ => return .error e
  | _, _, _, .error e => return .error e
  | .ok (baseToks, baseDisp?), .ok (candToks, candDisp?), .ok bEnv, .ok cEnv =>
    return .ok (true, {
      baseArgs? := baseDisp?, candArgs? := candDisp?, baseEnv := bEnv, candEnv := cEnv
    }, baseToks, candToks)

private inductive HarnessFrom where
  | base | cand
  deriving BEq, Inhabited

instance : ParseableType HarnessFrom where
  name := "base|cand"
  parse?
    | "base" => some .base
    | "cand" => some .cand
    | _      => none

instance : ParseableType CompareMetric where
  name := "wall|instructions|cycles|user|minor-faults"
  parse? := CompareMetric.parse?

private def parseMinStackMbFlag (p : Parsed) : Except String (Option Nat) :=
  match p.flag? "min-stack-mb" |>.map (·.as! Nat) with
  | none   => .ok none
  | some 0 => .error "--min-stack-mb must be a positive integer"
  | some n => .ok (some n)

private def extractMetricSample (m : CompareMetric) (r : ExecResult) : Option Nat :=
  match m with
  | .wall         => some r.effectiveWallNs
  | .instructions => r.usage.instructions
  | .cycles       => r.usage.cycles
  | .user         => some r.usage.userNs
  | .minorFaults  => r.usage.minorFaults

private def metricUnavailableError (m : CompareMetric) : String :=
  match m with
  | .minorFaults => "metric 'minor-faults' requires wait4 rusage counters, which are unavailable on this host"
  | _            => s!"metric '{m.asStr}' requires hardware performance counters, which are unavailable on this host or for this executable"

private def isJsonMode (p : Parsed) : Bool :=
  p.hasFlag "json" || (p.flag? "format" |>.map (·.as! OutputFormat == .json) |>.getD false)

private def cfgAnchorAndPathForIO (p : Parsed) : IO (String × Option String) := do
  let (anchor, cfgPath?, _) ← resolveConfigAnchorAndPath (p.flag? "config" |>.map (·.as! String))
  return (anchor, cfgPath?)

private def cfgAnchorForIO (p : Parsed) : IO String := do
  return (← cfgAnchorAndPathForIO p).1

private def loadCfgFor (p : Parsed) : IO (Except String Config) := do
  let (anchor, cfgPath?) ← cfgAnchorAndPathForIO p
  loadConfig cfgPath? anchor

private def checkExplicitConfigExists (p : Parsed) : IO (Except String Unit) := do
  match p.flag? "config" |>.map (·.as! String) with
  | none => return .ok ()
  | some cp =>
    if !(← System.FilePath.pathExists ⟨cp⟩) then
      return .error s!"config file '{cp}' not found"
    return .ok ()

private def cfgLabelFor (p : Parsed) : String :=
  (p.flag? "config" |>.map (·.as! String)).getD "melpomene.toml"

/-- Expand late-bound `{harness_root}` across `(argvB, envB)` and `(argvC, envC)` according to
    `hf?` (`base` / `cand` / per-side default). -/
private def applyHarnessFrom (hf? : Option HarnessFrom) (argvB : Array String) (cwdB : String)
    (envB : Array (String × String)) (argvC : Array String) (cwdC : String)
    (envC : Array (String × String)) :
    Array String × Array (String × String) × Array String × Array (String × String) :=
  let harnessRootB := match hf? with
    | some .cand => cwdC
    | _          => cwdB
  let harnessRootC := match hf? with
    | some .base => cwdB
    | _          => cwdC
  let (argvB1, envB1) := expandHarnessRootArgvEnv argvB envB harnessRootB
  let (argvC1, envC1) := expandHarnessRootArgvEnv argvC envC harnessRootC
  (argvB1, envB1, argvC1, envC1)

private def suiteListObjFields (label : String) (cases : Array SuiteWorkerCaseMeta) :
    List (String × Json) :=
  let activeCount := cases.countP (·.skipped.isNone)
  let skippedCount := cases.countP (·.skipped.isSome)
  let cJson := cases.map fun c =>
    let fs : List (String × Json) := [
      ("id", Json.str c.id), ("group", Json.str c.group), ("active", Json.bool c.skipped.isNone)
    ] ++ (match c.skipped with | some r => [("skipped", Json.str r)] | none => [])
    Json.mkObj fs
  [("target", Json.str label), ("active_cases", toJson activeCount),
   ("skipped_cases", toJson skippedCount), ("cases", Json.arr cJson)]

private def printListedSuiteCases (cmdName : String) (jsonMode : Bool) (label : String)
    (cases : Array SuiteWorkerCaseMeta) : IO Unit := do
  if jsonMode then
    IO.println <| (Json.mkObj ([("command", Json.str cmdName), ("list", Json.bool true)] ++
      suiteListObjFields label cases)).pretty
  else
    let activeCount := cases.countP (·.skipped.isNone)
    let skippedCount := cases.countP (·.skipped.isSome)
    IO.println s!"Suite Cases [{label}] ({activeCount} active, {skippedCount} skipped):"
    for c in cases do
      match c.skipped with
      | none   => IO.println s!"  {c.id}"
      | some r => IO.println s!"  {c.id} [SKIPPED: {r}]"

private def printListedSuites (cmdName : String) (jsonMode : Bool)
    (listed : Array (String × Array SuiteWorkerCaseMeta)) : IO Unit := do
  if jsonMode then
    match listed.toList with
    | [(label, cs)] => printListedSuiteCases cmdName true label cs
    | _ =>
      let arr := listed.map fun (label, cs) => Json.mkObj (suiteListObjFields label cs)
      IO.println <| (Json.mkObj [("command", Json.str cmdName), ("list", Json.bool true),
                                 ("suites", Json.arr arr)]).pretty
  else
    for (label, cs) in listed do
      printListedSuiteCases cmdName false label cs

/-- Materialize `(argv, cwd, env, unset)` for one side (`fromBase = true` -> baseline, `false` -> candidate)
    of a git-ref pair, shared by `listSuiteCellsInRef` and `narrowGitSuiteCells`. -/
private def materializeGitSide (cfg : Config) (pair : GitRefPair) (cell : CompareCell)
    (anchorDir : String) (shareCaches jsonMode fromBase : Bool)
    (harnessFrom? : Option HarnessFrom)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) :
    IO (Except String (Array String × String × Array (String × String) × Array String)) := do
  let (tCwd, tRoot, tSha?, tSubStamps) :=
    if fromBase then (pair.baseCwd, pair.baseRoot, pair.baseSha?, pair.baseSubmoduleStamps)
    else (pair.candCwd, pair.candRoot, pair.candSha?, pair.candSubmoduleStamps)
  let (argvUv, newExe?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? tCwd anchorDir jsonMode tRoot pair.liveRoot tSha? tSubStamps with
    | .ok x    => pure x
    | .error e => return .error e
  let argv0 ← resolveWorktreeVenvArgv argvUv tCwd anchorDir shareCaches tRoot pair.liveRoot
  let baseRawEnv := cfg.env.toArray ++ cell.env
  let (argvB0, envB0, argvC0, envC0) := applyHarnessFrom harnessFrom? argv0 pair.baseCwd baseRawEnv argv0 pair.candCwd baseRawEnv
  let argvB := argvB0 ++ baseArgsToks
  let argvC := argvC0 ++ candArgsToks
  let cellEnvB := envB0 ++ sideOv.baseEnv
  let cellEnvC := envC0 ++ sideOv.candEnv
  let effExe? := newExe? <|> cell.runtimeExe?
  let pe ← resolvePairEnvs cfg argvB argvC (some (pair, cell.benchId?)) cellEnvB (some cellEnvC)
    (if fromBase then effExe? else none) (if fromBase then none else effExe?)
  return .ok (if fromBase then (argvB, tCwd, pe.envB, pe.unsetB) else (argvC, tCwd, pe.envC, pe.unsetC))

/-- List worker-suite cases for `compare --list` and `probe --list`, honoring `--base`/`--cand`/
    `--harness-from` (materializing non-`WORKTREE` refs via `withGitRefPair` when requested, while
    keeping the common `WORKTREE` listing fast without creating worktrees). -/
private def listSuiteCellsInRef (cmdName : String) (cfg : Config) (anchorDir : String) (shareCaches : Bool)
    (noBuild buildAtRoot : Bool) (baseRef candRef : String)
    (explicitBase : Bool) (harnessFrom? : Option HarnessFrom) (cells : Array CompareCell)
    (jsonMode : Bool) (cliStackMb? : Option Nat := none) (warmWorktrees : Bool := false)
    (forceBuild : Bool := false)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) : IO UInt32 := do
  let suiteCells := cells.filter (·.isSuite)
  if suiteCells.isEmpty then
    IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
    return 1
  let mut uniqueCells : Array ((String × Option String × Option String) × CompareCell) := #[]
  for cell in suiteCells do
    let key := (cell.benchId?.getD "suite", cell.runtime?, cell.extras?.map MatrixExtrasOpt.tag)
    if !uniqueCells.any (·.1 == key) then
      uniqueCells := uniqueCells.push (key, cell)
  let labelFor (bid : String) (rt? : Option String) (ex? : Option MatrixExtrasOpt) : String :=
    let hasMultiRt := uniqueCells.countP (·.1.1 == bid) > 1
    let effRt? := if hasMultiRt then rt? else none
    (formatCellLabel (some bid) effRt? ex?).getD bid
  let targetFromBase := harnessFrom? == some .base
  let targetRef := if targetFromBase then baseRef else candRef
  let needGit := targetRef != worktreeRef || (explicitBase && baseRef != worktreeRef)
  if !needGit then
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.emptyWithCapacity uniqueCells.size
    let listCwd := if anchorDir != "." then anchorDir else ""
    let effProjDir := if listCwd.isEmpty then anchorDir else listCwd
    let effHarnessRoot := if cfg.repoRoot.isEmpty then effProjDir else cfg.repoRoot
    let sideToks := if targetFromBase then baseArgsToks else candArgsToks
    let sideEnv := if targetFromBase then sideOv.baseEnv else sideOv.candEnv
    for ((bid, rt?, _), cell) in uniqueCells do
      let lbl := labelFor bid rt? cell.extras?
      let (argvUv, newExe?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? effProjDir anchorDir jsonMode cfg.repoRoot cfg.repoRoot with
        | .ok x    => pure x
        | .error e => IO.eprintln s!"error: benchmark '{lbl}': {e}"; return 1
      let (argvH, rawEnvH0) := expandHarnessRootArgvEnv argvUv (cfg.env.toArray ++ cell.env) effHarnessRoot
      let rawEnvH := rawEnvH0 ++ sideEnv
      let argv0 ← resolveAnchorVenvArgv (argvH ++ sideToks) anchorDir true
      let (listEnv, listUnset) ← applyUvProjectEnv rawEnvH argv0 (newExe? <|> cell.runtimeExe?)
      let res ← listSuiteWorkerCases argv0 listCwd cell.filter? listEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes cell.seedEnv? listUnset
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok cs   => listed := listed.push (lbl, cs)
    printListedSuites cmdName jsonMode listed
    return 0
  let listedCells := uniqueCells.map Prod.snd
  let buildTasks ← match resolveBuildTasks cfg listedCells noBuild buildAtRoot cliStackMb? with
    | .ok ts   => pure ts
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let effSharePaths := cfg.effectiveSharePaths (listedCells.toList.map (·.sharePaths))
  match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
      (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
    if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
      return .error e
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.emptyWithCapacity uniqueCells.size
    for ((bid, rt?, _), cell) in uniqueCells do
      let lbl := labelFor bid rt? cell.extras?
      let (tArgv, tCwd, tEnv, tUnset) ← match ← materializeGitSide cfg pair cell anchorDir shareCaches jsonMode targetFromBase harnessFrom? baseArgsToks candArgsToks sideOv with
        | .ok x    => pure x
        | .error e => return .error s!"benchmark '{lbl}': {e}"
      let res ← listSuiteWorkerCases tArgv tCwd cell.filter? tEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes cell.seedEnv? tUnset
      match res with
      | .error e => return .error s!"benchmark '{lbl}': {e}"
      | .ok cs   => listed := listed.push (lbl, cs)
    printListedSuites cmdName jsonMode listed
    return .ok (0 : UInt32)
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def parseOwnedPrefixes (p : Parsed) (cfg : Config)
    (benchOwned? : Option (List String) := none) : List String :=
  match p.flag? "owned-prefix" |>.map (·.as! String) with
  | some s => s.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  | none   => match benchOwned? with
    | some ps => ps
    | none    => cfg.ownedPrefixes

private def resolveWarmWorktreesFlag (p : Parsed) (cfg : Config) : Except String Bool := do
  if p.hasFlag "warm-worktrees" && p.hasFlag "no-warm-worktrees" then
    throw "--warm-worktrees and --no-warm-worktrees cannot be combined"
  return (cfg.warmWorktrees || p.hasFlag "warm-worktrees") && !p.hasFlag "no-warm-worktrees"

private structure ResolvedBlockParams where
  uMax           : Nat
  minWin         : Nat
  uMaxExplicit   : Bool
  minWinExplicit : Bool

private def validateCliBlockFlags (p : Parsed) : Except String Unit := do
  let cliBlocks? := p.flag? "blocks" |>.map (·.as! Nat)
  let cliMinWin? := p.flag? "min-win-blocks" |>.map (·.as! Nat)
  if cliBlocks? == some 0 then
    throw "--blocks must be at least 1"
  if cliMinWin? == some 0 then
    throw "--min-win-blocks must be at least 1"
  if let (some b, some m) := (cliBlocks?, cliMinWin?) then
    let uMax := max 4 b
    if m > uMax then
      throw s!"--min-win-blocks ({m}) cannot exceed --blocks ({uMax})"

private def resolveBlockParams (p : Parsed) (cfg : Config)
    (cellBlocks? : Option Nat := none) (cellLabel? : Option String := none) :
    Except String ResolvedBlockParams := do
  validateCliBlockFlags p
  let cliBlocks? := p.flag? "blocks" |>.map (·.as! Nat)
  let cliMinWin? := p.flag? "min-win-blocks" |>.map (·.as! Nat)
  let (rawBlocks, uMaxExplicit) :=
    cfg.effectiveBlocks (cellBlocks?.map fun n => { id := "", command := "", blocks := some n }) cliBlocks?
  let uMax := max 4 rawBlocks
  let (minWin, minWinExplicit) := match cliMinWin? with
    | some m => (m, true)
    | none   => (min uMax 16, false)
  if minWin > uMax then
    match cellLabel?, cliBlocks? with
    | some lbl, none =>
      throw s!"--min-win-blocks ({minWin}) cannot exceed benchmark '{lbl}' blocks ({uMax})"
    | _, _ =>
      throw s!"--min-win-blocks ({minWin}) cannot exceed --blocks ({uMax})"
  return { uMax, minWin, uMaxExplicit, minWinExplicit }

private def parseExtrasSpecFromFlags (p : Parsed) (extraFlag allFlag noFlag : String) :
    Except String (Option MatrixExtrasOpt) := do
  let rawEx? := p.flag? extraFlag |>.map (·.as! String)
  let allEx := p.hasFlag allFlag
  let noEx := p.hasFlag noFlag
  if (if rawEx?.isSome then 1 else 0) + (if allEx then 1 else 0) + (if noEx then 1 else 0) > 1 then
    throw s!"cannot combine --{extraFlag}, --{allFlag}, and --{noFlag}"
  if allEx then return some { extras := [], allExtras := true }
  if noEx then return some { extras := [], allExtras := false }
  match rawEx? with
  | none => return none
  | some raw =>
    if raw.contains '\x00' then
      throw s!"invalid --{extraFlag}: cannot contain NUL"
    let mut exs : Array String := #[]
    for part in raw.splitOn "," do
      let ex := part.trimAscii.copy
      if ex.isEmpty then
        throw s!"invalid --{extraFlag}: empty extra name"
      if ex.startsWith "-" || ex.any (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '*' || c == '[' || c == ']') then
        throw s!"invalid --{extraFlag}: invalid extra name '{ex}'"
      if !exs.contains ex then exs := exs.push ex
    return some ({ extras := exs.toList, allExtras := false } : MatrixExtrasOpt).canonical

private def parseSharedExtrasFlags (p : Parsed) : Except String (Option MatrixExtrasOpt) :=
  parseExtrasSpecFromFlags p "extra" "all-extras" "no-extras"

private def hasAnySharedExtrasFlag (p : Parsed) : Bool :=
  p.hasFlag "extra" || p.hasFlag "all-extras" || p.hasFlag "no-extras"

private def hasSideExtrasFlag (p : Parsed) : Bool :=
  p.hasFlag "base-extra" || p.hasFlag "base-all-extras" || p.hasFlag "base-no-extras" ||
  p.hasFlag "cand-extra" || p.hasFlag "cand-all-extras" || p.hasFlag "cand-no-extras"

private def savedExtrasFields (uvSpec? : Option UvRuntimeSpec) (extrasOverride? : Option MatrixExtrasOpt) :
    Option (Array String) × Option Bool :=
  match uvSpec? with
  | some sp =>
    if sp.allExtras then (none, some true)
    else if !sp.extras.isEmpty then (some (sp.extras.toArray.qsort (· < ·)), none)
    else if extrasOverride?.isSome then (some #[], none)
    else (none, none)
  | none => (none, none)

private structure RuntimePairFlags where
  baseRt?      : Option String := none
  candRt?      : Option String := none
  explicitRt   : Bool := false
  baseExtras?  : Option MatrixExtrasOpt := none
  candExtras?  : Option MatrixExtrasOpt := none
  baseArgsToks : Array String := #[]
  candArgsToks : Array String := #[]
  sideOv       : SideOverrides := {}

private def parseExplicitCmdPair (p : Parsed) (hasCompareFlags : Bool := false) :
    Except String (Option (Array String × Array String)) := do
  let cmdB? := p.flag? "cmd-base" |>.map (·.as! String)
  let cmdC? := p.flag? "cmd-cand" |>.map (·.as! String)
  if cmdB?.isNone && cmdC?.isNone then return none
  let allMode := p.hasFlag "all"
  let noVerify := hasCompareFlags && p.hasFlag "no-verify"
  let forceVerify := hasCompareFlags && p.hasFlag "verify"
  let hasGitFlags :=
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" || p.hasFlag "runtime" ||
    p.hasFlag "base-runtime" || p.hasFlag "cand-runtime" ||
    p.hasFlag "base-args" || p.hasFlag "cand-args" ||
    p.hasFlag "base-env" || p.hasFlag "cand-env" ||
    hasAnySharedExtrasFlag p || hasSideExtrasFlag p ||
    p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "no-build" || p.hasFlag "force-build" ||
    p.hasFlag "no-share-caches" || p.hasFlag "warm-worktrees" || p.hasFlag "no-warm-worktrees" ||
    p.hasFlag "harness-from" || allMode || noVerify || forceVerify
  if hasGitFlags then
    let flagList := if hasCompareFlags then "--base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --base-args/--cand-args, --base-env/--cand-env, --all, --cmd, --input, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees, --harness-from, --verify, --no-verify"
                    else "--base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --base-args/--cand-args, --base-env/--cand-env, --all, --cmd, --input, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees, --harness-from"
    throw s!"--cmd-base/--cmd-cand cannot be combined with git-ref/runtime flags ({flagList})"
  let (some cmdB, some cmdC) := (cmdB?, cmdC?)
    | throw "--cmd-base and --cmd-cand must be provided together"
  let argvB := splitArgv cmdB
  let argvC := splitArgv cmdC
  if !hasValidExe argvB || !hasValidExe argvC then
    throw "--cmd-base and --cmd-cand must be non-empty commands"
  return some (argvB, argvC)

private def parseOfflineProfilePair (p : Parsed) (suiteArgs : Array String) :
    Except String (Option (String × String)) := do
  let pA? := p.flag? "profile-base" |>.map (·.as! String)
  let pB? := p.flag? "profile-cand" |>.map (·.as! String)
  if pA?.isNone && pB?.isNone then return none
  let hasConflict :=
    p.hasFlag "all" ||
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" || p.hasFlag "runtime" ||
    p.hasFlag "base-runtime" || p.hasFlag "cand-runtime" ||
    p.hasFlag "base-args" || p.hasFlag "cand-args" ||
    p.hasFlag "base-env" || p.hasFlag "cand-env" ||
    hasAnySharedExtrasFlag p || hasSideExtrasFlag p ||
    p.hasFlag "suite" || p.hasFlag "filter" || p.hasFlag "list" || p.hasFlag "harness-from" ||
    p.hasFlag "cmd" || p.hasFlag "cmd-base" || p.hasFlag "cmd-cand" || p.hasFlag "input" ||
    p.hasFlag "no-build" || p.hasFlag "force-build" || p.hasFlag "no-share-caches" ||
    p.hasFlag "warm-worktrees" || p.hasFlag "no-warm-worktrees" ||
    p.hasFlag "reps" || p.hasFlag "metric" || p.hasFlag "no-warmup" ||
    p.hasFlag "profiler" || p.hasFlag "profile-cases" || p.hasFlag "min-stack-mb" || p.hasFlag "verbose"
  if hasConflict then
    throw "--profile-base/--profile-cand cannot be combined with execution, git-ref, runtime, suite, or timing flags (--all, --base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --base-args/--cand-args, --base-env/--cand-env, --suite, --filter, --list, --harness-from, --cmd, --cmd-base, --cmd-cand, --input, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees, --reps, --metric, --no-warmup, --profiler, --profile-cases, --min-stack-mb, --verbose)"
  if !suiteArgs.isEmpty then
    throw "extra arguments after '--' cannot be combined with --profile-base/--profile-cand"
  let (some pA, some pB) := (pA?, pB?)
    | throw "--profile-base and --profile-cand must be provided together"
  if pA.isEmpty || pB.isEmpty then
    throw "--profile-base and --profile-cand must be non-empty paths"
  return some (pA, pB)

private def parseRuntimeFlag (p : Parsed) : Option String :=
  p.flag? "runtime" |>.map fun f => (f.as! String).trimAscii.copy

/-- Parse local non-git runtime/extras/args/env A/B flags (`--base-runtime`/`--cand-runtime`,
    `--base-extra`/`--cand-extra`, and `--base-args`/`--cand-args`/`--base-env`/`--cand-env`
    when neither `--base` nor `--cand` is set). Returns `none` when standard git-ref mode applies
    (including `--base`/`--cand` combined with `--base-args`/`--cand-args`/`--base-env`/`--cand-env`). -/
private def parseRuntimePairFlags (p : Parsed)
    (hasSideOv : Bool := false) (sideOv : SideOverrides := {})
    (baseArgsToks candArgsToks : Array String := #[]) :
    Except String (Option RuntimePairFlags) := do
  let b? := p.flag? "base-runtime" |>.map fun f => (f.as! String).trimAscii.copy
  let c? := p.flag? "cand-runtime" |>.map fun f => (f.as! String).trimAscii.copy
  let sideEx := hasSideExtrasFlag p
  let hasPairRt := b?.isSome || c?.isSome
  let hasGitRef := p.hasFlag "base" || p.hasFlag "cand"
  if !hasPairRt && !sideEx && (!hasSideOv || hasGitRef) then return none
  let hasGitOnlyFlags :=
    p.hasFlag "harness-from" || p.hasFlag "no-build" || p.hasFlag "force-build" ||
    p.hasFlag "no-share-caches" || p.hasFlag "warm-worktrees" || p.hasFlag "no-warm-worktrees"
  if hasPairRt || sideEx then
    if hasGitRef || hasGitOnlyFlags || (hasPairRt && p.hasFlag "runtime") then
      let conflicts :=
        if hasPairRt then
          "--runtime, --base, --cand, --harness-from, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees"
        else
          "--base, --cand, --harness-from, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees"
      let subj := if hasPairRt then "--base-runtime/--cand-runtime" else "--base-extra/--cand-extra"
      throw s!"{subj} cannot be combined with {conflicts}"
  else if hasGitOnlyFlags then
    throw "--base-args/--cand-args/--base-env/--cand-env run in local non-git A/B mode unless --base or --cand is set (cannot combine with --harness-from, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees)"
  let (baseRt?, candRt?, explicitRt) ←
    if hasPairRt then
      let (some br, some cr) := (b?, c?)
        | throw "--base-runtime and --cand-runtime must be provided together"
      if br.isEmpty || cr.isEmpty then
        throw "--base-runtime and --cand-runtime must be non-empty"
      pure (some br, some cr, true)
    else if sideEx then
      match parseRuntimeFlag p with
      | some rt =>
        if rt.isEmpty then throw "--runtime must be non-empty"
        pure (some rt, some rt, true)
      | none =>
        throw "--base-extra/--cand-extra (or --base-all-extras/--cand-all-extras/--base-no-extras/--cand-no-extras) requires --runtime <rt> or --base-runtime/--cand-runtime"
    else
      match parseRuntimeFlag p with
      | some rt =>
        if rt.isEmpty then throw "--runtime must be non-empty"
        pure (some rt, some rt, true)
      | none =>
        pure (none, none, false)
  let sharedEx? ← parseSharedExtrasFlags p
  let baseEx? ← parseExtrasSpecFromFlags p "base-extra" "base-all-extras" "base-no-extras"
  let candEx? ← parseExtrasSpecFromFlags p "cand-extra" "cand-all-extras" "cand-no-extras"
  if sharedEx?.isSome && (baseEx?.isSome || candEx?.isSome) then
    throw "cannot combine --extra/--all-extras/--no-extras with --base-extra/--cand-extra/--base-all-extras/--cand-all-extras/--base-no-extras/--cand-no-extras"
  let (effBaseEx?, effCandEx?) :=
    if sharedEx?.isSome then (sharedEx?, sharedEx?) else (baseEx?, candEx?)
  return some {
    baseRt?, candRt?, explicitRt,
    baseExtras? := effBaseEx?, candExtras? := effCandEx?,
    baseArgsToks, candArgsToks, sideOv
  }

private def parseSaveFlags (p : Parsed) : Except String (Option String × Bool) := do
  let saveName? := p.flag? "save" |>.map fun f => (f.as! String).trimAscii.copy
  let overwrite := p.hasFlag "overwrite"
  if overwrite && saveName?.isNone then
    throw "--overwrite requires --save <name>"
  if let some nm := saveName? then
    validateBaselineName nm
  return (saveName?, overwrite)

private def printSmokeSingleResult (jsonMode : Bool) (label : String) (sr : SuiteRunResult) : IO Unit := do
  let active := sr.cases.filter (·.isActive)
  let skipped := sr.cases.filter (!·.isActive)
  if jsonMode then
    let cJson := active.map fun c =>
      Json.mkObj [("id", Json.str c.id), ("group", Json.str c.group), ("iters", toJson c.iters)]
    let sJson := skipped.map fun c => suiteSkippedToJson c.id c.group (c.skipped.getD "skipped")
    let fields : List (String × Json) := [
      ("command", Json.str "diagnose"), ("smoke", Json.bool true), ("status", Json.str "PASS"),
      ("target", Json.str label), ("active_cases", toJson active.size),
      ("skipped_cases", toJson skipped.size), ("cases", Json.arr cJson)
    ] ++ (if !sJson.isEmpty then [("skipped", Json.arr sJson)] else [])
    IO.println <| (Json.mkObj fields).pretty
  else
    IO.println s!"Smoke Check [{label}]: PASS ({active.size} active, {skipped.size} skipped)"
    if !skipped.isEmpty then
      IO.println s!"  Skipped ({skipped.size}): {fmtTruncatedList (skipped.map (·.id)) 5}"

private def printSmokePairedResult (jsonMode : Bool) (headerPrefix : String)
    (extraJson : List (String × Json))
    (res : Except String (Array SuiteCaseSample × Array SuiteCaseSample)) : IO UInt32 := do
  match res with
  | .ok (active, skipped) =>
    if jsonMode then
      let fields := [
        ("command", Json.str "compare"), ("smoke", Json.bool true), ("verdict", Json.str "PARITY_OK"),
        ("active_cases", toJson active.size), ("skipped_cases", toJson skipped.size)
      ] ++ extraJson
      IO.println <| (Json.mkObj fields).pretty
    else
      IO.println s!"{headerPrefix} (smoke) — Verdict: PARITY_OK ({active.size} active, {skipped.size} skipped)"
    return 0
  | .error rsn =>
    if jsonMode then
      let fields := [
        ("command", Json.str "compare"), ("smoke", Json.bool true),
        ("verdict", Json.str Verdict.parityMismatch.name), ("reason", Json.str rsn)
      ] ++ extraJson
      IO.println <| (Json.mkObj fields).pretty
    else
      IO.println s!"{headerPrefix} (smoke) — Verdict: PARITY_MISMATCH ({rsn})"
    return Verdict.parityMismatch.exitCode

private def parseFilterFlag (p : Parsed) : Except String (Option String) :=
  match p.flag? "filter" |>.map (·.as! String) with
  | none => .ok none
  | some raw =>
    let t := raw.trimAscii.copy
    if t.isEmpty || !hasEffectiveFilterTerms t then
      .error "--filter must contain at least one non-empty include or !exclude term"
    else .ok (some t)

/-- Prevent macOS idle/system sleep during long comparisons using `caffeinate -i -s -w <pid>`.
    Automatically exits if `mel` crashes, and is explicitly cleaned up in `finally`. -/
private def withCaffeinate (k : IO α) : IO α := do
  if !System.Platform.isOSX then
    return ← k
  let pid ← IO.Process.getPID
  let caff? ← try
    let child ← IO.Process.spawn {
      cmd := "/usr/bin/caffeinate"
      args := #["-i", "-s", "-w", toString pid]
      stdin := .null
      stdout := .null
      stderr := .null
    }
    pure (some child)
  catch _ => pure none
  try
    k
  finally
    if let some child := caff? then
      try child.kill catch _ => pure ()
      try let _ ← child.wait catch _ => pure ()

private def fmtEtaSec (ns : Nat) : String :=
  let secs := ns / 1000000000
  if secs >= 3600 then s!"{secs / 3600}h{(secs % 3600) / 60}m"
  else if secs >= 60 then s!"{secs / 60}m{secs % 60}s"
  else s!"{secs}s"

private structure ProgressReporter where
  enabled       : Bool
  isTty         : Bool
  labelRef      : IO.Ref String
  startNs       : IO.Ref Nat
  blockStartNs  : IO.Ref Nat
  lastPrintNs   : IO.Ref Nat
  printedNonTty : IO.Ref Bool
  shownTty      : IO.Ref Bool

private def ProgressReporter.create (jsonMode : Bool) (label : String) : IO ProgressReporter := do
  let enabled := !jsonMode
  let isTty ← if enabled then (← IO.getStderr).isTty else pure false
  let now ← IO.monoNanosNow
  let labelRef ← IO.mkRef label
  let startRef ← IO.mkRef now
  let blkStartRef ← IO.mkRef now
  let lastRef ← IO.mkRef now
  let printedRef ← IO.mkRef false
  let shownRef ← IO.mkRef false
  return { enabled, isTty, labelRef, startNs := startRef, blockStartNs := blkStartRef,
           lastPrintNs := lastRef, printedNonTty := printedRef, shownTty := shownRef }

private def ProgressReporter.setLabel (pr : ProgressReporter) (label : String) : IO Unit :=
  pr.labelRef.set label

private def ProgressReporter.resetBlockClock (pr : ProgressReporter) : IO Unit := do
  pr.blockStartNs.set (← IO.monoNanosNow)

private def ProgressReporter.note (pr : ProgressReporter) (msg : String) : IO Unit := do
  if !pr.enabled || !pr.isTty then return
  let now ← IO.monoNanosNow
  let elapsed := now - (← pr.startNs.get)
  let lbl ← pr.labelRef.get
  IO.eprint s!"\r[mel] {lbl}: {msg} (elapsed {fmtEtaSec elapsed})\x1b[K"
  (← IO.getStderr).flush
  pr.shownTty.set true

private def ProgressReporter.block (pr : ProgressReporter) (done total : Nat) : IO Unit := do
  if !pr.enabled || done == 0 then return
  let now ← IO.monoNanosNow
  let elapsed := now - (← pr.startNs.get)
  let blkElapsed := now - (← pr.blockStartNs.get)
  let eta := if done >= total then 0 else (blkElapsed / done) * (total - done)
  let lbl ← pr.labelRef.get
  if pr.isTty then
    let already ← pr.shownTty.get
    if already || elapsed >= 1500000000 then
      IO.eprint s!"\r[mel] {lbl}: block {done}/{total} (elapsed {fmtEtaSec elapsed}, ETA ~{fmtEtaSec eta})\x1b[K"
      (← IO.getStderr).flush
      pr.shownTty.set true
  else
    let printed ← pr.printedNonTty.get
    let last ← pr.lastPrintNs.get
    if (!printed && elapsed >= 5000000000) || (printed && now - last >= 15000000000) then
      IO.eprintln s!"[mel] {lbl}: block {done}/{total} (elapsed {fmtEtaSec elapsed}, ETA ~{fmtEtaSec eta})"
      (← IO.getStderr).flush
      pr.printedNonTty.set true
      pr.lastPrintNs.set now

private def ProgressReporter.finish (pr : ProgressReporter) : IO Unit := do
  if pr.enabled && pr.isTty && (← pr.shownTty.get) then
    IO.eprint "\r\x1b[K"
    (← IO.getStderr).flush
    pr.shownTty.set false

private def chooseProfileReps (wallNs : Nat) (singleShot : Bool) (profilerOpt : ProfilerOpt)
    (isPy : Bool) : Nat :=
  if singleShot || wallNs == 0 || wallNs >= 400000000 then 1
  else if profilerOpt == .python || (profilerOpt == .auto && isPy) then
    min 5 (max 1 (800000000 / wallNs))
  else if wallNs < 150000000 then 3
  else if wallNs < 300000000 then 2
  else 1

private def resolveCwdReal? : IO (Option String) := do
  try pure (some (← IO.FS.realPath (← IO.currentDir)).toString)
  catch _ => pure none

private def resolveOptRealDir (d : String) : IO (Option String) := do
  if d.isEmpty then return none
  try return some (← IO.FS.realPath ⟨d⟩).toString catch _ => return some d

/-- Resolve `(isOwned, normRoot?, normExtras)` for local commands (`diagnose`, `diagnose --scale`,
    and offline `probe`) from `cfg.repoRoot`, optional execution `cwd`, and current working directory. -/
private def resolveLocalOwnership (p : Parsed) (cfg : Config) (cwd : String)
    (benchOwned? : Option (List String) := none)
    (argv : Array String := #[]) (rtExe? : Option String := none)
    (env : Array (String × String) := #[]) :
    IO ((String → Option String → Bool) × Option String × List String) := do
  let cwdDirReal? ← resolveOptRealDir cwd
  let repoRoot? : Option String := if cfg.repoRoot.isEmpty then none else some cfg.repoRoot
  let cwdReal? ← resolveCwdReal?
  let ownedRoots : List String :=
    (repoRoot?.toList ++ cwdDirReal?.toList ++ cwdReal?.toList).foldl
      (fun acc r => if acc.contains r then acc else acc ++ [r]) []
  let (uvSites, uvOwned) ← uvVenvOwnershipInfo argv rtExe? env
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg benchOwned?) ownedRoots uvSites uvOwned
  let normRoot? := repoRoot? <|> cwdDirReal? <|> cwdReal?
  let normExtras : List String :=
    (ownedRoots ++ uvSites).foldl
      (fun acc r => if normRoot? == some r || acc.contains r then acc else acc ++ [r]) []
  return (isOwned, normRoot?, normExtras)

/-- Write a Worker Protocol v1 profile replay script for `cases` into `dir / fileName` and return its path. -/
private def writeProfileReplayFile (dir : System.FilePath) (fileName : String)
    (cases : Array SuiteProfileCase) (filter? : Option String)
    (effIsJit hasGc : Bool) (seed : Nat)
    (maxCycleNs? : Option (Array Nat) := none) (allCold? : Option Bool := none) : IO String := do
  let cycleNs := maxCycleNs?.getD (cases.map (·.estCycleNs))
  let allCold := allCold?.getD (cases.all (·.cold))
  let measRounds := chooseReplayMeasureRounds cycleNs allCold
  let path := (dir / fileName).toString
  IO.FS.writeFile ⟨path⟩ (buildProfileReplayScript cases filter? effIsJit hasGc seed measRounds)
  return path

private inductive SaveOutcome where
  | saved (name path : String)
  | refused (name reason : String)

private def saveOutcomeJsonFields (res? : Option SaveOutcome) : List (String × Json) :=
  match res? with
  | none => []
  | some (.saved nm dst) =>
    [("baseline_saved", Json.bool true), ("baseline_name", Json.str nm), ("baseline_path", Json.str dst)]
  | some (.refused nm rsn) =>
    [("baseline_saved", Json.bool false), ("baseline_name", Json.str nm), ("baseline_save_refused_reason", Json.str rsn)]

private def pickFirstMatrixPoint (b : BenchmarkSpec) (pts : Array ExpandedBenchPoint)
    (quiet : Bool) (fallbackRt? fallbackInput? : Option String)
    (fallbackExtras? : Option MatrixExtrasOpt := none)
    (allowInput : Bool := true) (allowExtras : Bool := true) : IO ExpandedBenchPoint := do
  let pt := pts[0]?.getD { displayId := b.id, runtime? := fallbackRt?, extras? := fallbackExtras?, inputOverride? := fallbackInput?, env := b.env }
  if pts.size > 1 && !quiet then
    let cellLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
    let mut flagParts : Array String := #["--runtime"]
    if allowExtras then flagParts := flagParts ++ #["--extra", "--no-extras"]
    if allowInput then flagParts := flagParts.push "--input"
    let selFlags := String.intercalate " / " flagParts.toList
    IO.eprintln s!"[mel] Note: benchmark '{b.id}' expands to {pts.size} matrix cells; using first cell '{cellLbl}' (pass {selFlags} to select another, or use 'mel compare --all' for the full matrix)."
  return pt

/-- True when a paired block/wave experienced a transient E-core dip (< 80% P-core share on
    either side, excluding symmetric 0% Low Power Mode) OR asymmetric P-core skew
    (`|basePCore - candPCore| ≥ eCoreSkewThresholdBps`), warranting a retry. -/
private def isECoreDip (bp cp : Option Nat) : Bool :=
  hasPersistentECoreSkew bp cp ||
  match bp, cp with
  | some b, some c => (b < 8000 || c < 8000) && (b > 500 || c > 500)
  | some b, none   => b < 8000 && b > 500
  | none, some c   => c < 8000 && c > 500
  | none, none     => false

/-- True when retry P-core shares `(b2, c2)` strictly improve over `(b1, c1)`.
    Never lets missing telemetry (`none`) replace valid telemetry, and prioritizes keeping pair
    asymmetry `|b - c|` below `eCoreSkewThresholdBps` (300 bps) over raw minimum P-core share
    so a symmetric `(75%, 75%)` pair is never replaced by a skewed `(76%, 100%)` pair. -/
def isBetterPCorePair (b1 c1 b2 c2 : Option Nat) : Bool :=
  match b1, c1, b2, c2 with
  | some a1, some d1, some a2, some d2 =>
    let diff1 := if a1 >= d1 then a1 - d1 else d1 - a1
    let diff2 := if a2 >= d2 then a2 - d2 else d2 - a2
    let skew1 := diff1 >= eCoreSkewThresholdBps
    let skew2 := diff2 >= eCoreSkewThresholdBps
    if skew1 != skew2 then !skew2
    else if skew1 then diff2 < diff1 || (diff2 == diff1 && min a2 d2 > min a1 d1)
    else
      let min1 := min a1 d1; let min2 := min a2 d2
      min2 > min1 || (min2 == min1 && diff2 < diff1)
  | some a1, none, some a2, none => a2 > a1
  | none, some d1, none, some d2 => d2 > d1
  | some a1, none, some a2, some d2 =>
    let diff2 := if a2 >= d2 then a2 - d2 else d2 - a2
    diff2 < eCoreSkewThresholdBps && min a2 d2 >= a1
  | none, some d1, some a2, some d2 =>
    let diff2 := if a2 >= d2 then a2 - d2 else d2 - a2
    diff2 < eCoreSkewThresholdBps && min a2 d2 >= d1
  | none, none, some _, some _ => true
  | none, none, some _, none   => true
  | none, none, none, some _   => true
  | _, _, _, _                 => false

/-- Count per-case E-core dips inside a paired suite wave. When `wavePCoreActive = true`
    (whole-wave P-core share > 5%, i.e. NOT Low Power Mode), even a symmetric `(0%, 0%)` case
    counts as a dip so it triggers a retry and can never beat a `(75%, 75%)` wave. -/
def waveCaseDipCount (bDeltas cDeltas : Array (Option (Nat × Nat)))
    (wavePCoreActive : Bool) : Nat := Id.run do
  let mut dips : Nat := 0
  for i in 0...<(max bDeltas.size cDeltas.size) do
    let bp? : Option Nat := match bDeltas[i]?.join with
      | some (bC, bP) => if bC >= 2000000 then some (min 10000 ((bP * 10000) / bC)) else none
      | none          => none
    let cp? : Option Nat := match cDeltas[i]?.join with
      | some (cC, cP) => if cC >= 2000000 then some (min 10000 ((cP * 10000) / cC)) else none
      | none          => none
    let dip := isECoreDip bp? cp? ||
      (wavePCoreActive && (bp?.any (· < 8000) || cp?.any (· < 8000)))
    if dip then dips := dips + 1
  return dips

/-- Count cases with ≥ 2M cycles on both sides whose baseline vs candidate P-core share exhibits
    asymmetric skew (`|bp - cp| ≥ eCoreSkewThresholdBps`). -/
def waveCaseSkewCount (bDeltas cDeltas : Array (Option (Nat × Nat))) : Nat := Id.run do
  let mut skewed : Nat := 0
  for i in 0...<(max bDeltas.size cDeltas.size) do
    match bDeltas[i]?.join, cDeltas[i]?.join with
    | some (bC, bP), some (cC, cP) =>
      if bC >= 2000000 && cC >= 2000000 then
        let bp := min 10000 ((bP * 10000) / bC)
        let cp := min 10000 ((cP * 10000) / cC)
        if hasPersistentECoreSkew (some bp) (some cp) then
          skewed := skewed + 1
    | _, _ => pure ()
  return skewed

/-- Minimum per-case P-core share across all cases with ≥ 2M cycles on either side. -/
private def minMeasuredCasePCore? (bDeltas cDeltas : Array (Option (Nat × Nat))) : Option Nat := Id.run do
  let mut worst? : Option Nat := none
  let upd (d? : Option (Nat × Nat)) (cur : Option Nat) : Option Nat :=
    match d? with
    | some (c, p) =>
      if c >= 2000000 then
        let share := min 10000 ((p * 10000) / c)
        match cur with | some w => some (min w share) | none => some share
      else cur
    | none => cur
  for i in 0...<(max bDeltas.size cDeltas.size) do
    worst? := upd (bDeltas[i]?.join) worst?
    worst? := upd (cDeltas[i]?.join) worst?
  return worst?

/-- Decide whether a retried suite wave `(bP2, cP2, bD2, cD2)` strictly improves P-core cleanliness
    over `(bP1, cP1, bD1, cD1)`. Never lets missing telemetry replace valid telemetry, never
    worsens whole-wave or per-case asymmetry, evaluates both waves under `anyActive` so dropping a
    `(75%, 75%)` wave to `(0%, 0%)` never looks cleaner, allows eliminating severe whole-wave skew
    (e.g. `(76%, 100%) → (75%, 75%)`), and prevents trading a higher-share case dip for a `(0%, 0%)`
    case dip. -/
def shouldAcceptRetryWave (bP1 cP1 : Option Nat) (bD1 cD1 : Array (Option (Nat × Nat)))
    (bP2 cP2 : Option Nat) (bD2 cD2 : Array (Option (Nat × Nat))) : Bool :=
  if (bP1.isSome && bP2.isNone) || (cP1.isSome && cP2.isNone) then false
  else
    let lostCaseTelemetry := (List.range (max bD1.size cD1.size)).any fun i =>
      let bLost := match bD1[i]?.join, bD2[i]?.join with
        | some (c1, _), none => c1 >= 2000000
        | _, _               => false
      let cLost := match cD1[i]?.join, cD2[i]?.join with
        | some (c1, _), none => c1 >= 2000000
        | _, _               => false
      bLost || cLost
    if lostCaseTelemetry then false
    else
      let waveActive1 := bP1.any (· > 500) || cP1.any (· > 500)
      let waveActive2 := bP2.any (· > 500) || cP2.any (· > 500)
      if waveActive1 && !waveActive2 then false
      else
        let caseSkew1 := waveCaseSkewCount bD1 cD1
        let caseSkew2 := waveCaseSkewCount bD2 cD2
        if caseSkew2 > caseSkew1 then false
        else
          let anyActive := waveActive1 || waveActive2
          let dips1 := waveCaseDipCount bD1 cD1 anyActive
          let dips2 := waveCaseDipCount bD2 cD2 anyActive
          let pairDiff (a? b? : Option Nat) : Nat := match a?, b? with
            | some a, some b => if a >= b then a - b else b - a
            | _, _           => 0
          let skew1 := hasPersistentECoreSkew bP1 cP1
          let skew2 := hasPersistentECoreSkew bP2 cP2
          let waveSkewOk := !skew2 || (skew1 && pairDiff bP2 cP2 <= pairDiff bP1 cP1)
          let waveFloorOk :=
            (!(bP1.any (· >= 8000)) || bP2.any (· >= 8000)) &&
            (!(cP1.any (· >= 8000)) || cP2.any (· >= 8000))
          let m1? := minMeasuredCasePCore? bD1 cD1
          let m2? := minMeasuredCasePCore? bD2 cD2
          let noZeroCollapse := match m1?, m2? with
            | some m1, some m2 => !(m1 > 500 && m2 <= 500)
            | some _, none     => false
            | _, _             => true
          if skew1 && !skew2 then
            dips2 <= dips1 && noZeroCollapse
          else if caseSkew2 < caseSkew1 && waveSkewOk && waveFloorOk then
            dips2 <= dips1 && noZeroCollapse
          else if dips2 < dips1 && waveSkewOk && waveFloorOk then true
          else if dips2 == dips1 then
            let caseFloorOk := match m1?, m2? with
              | some m1, some m2 => m2 >= m1
              | some _, none     => false
              | _, _             => true
            caseFloorOk && isBetterPCorePair bP1 cP1 bP2 cP2
          else false

/-- Find the worst case with ≥ `minCyc` cycles whose P-core share fell below 90% (9000 bps). -/
def findWorstLowPCoreCase (ids : Array String) (deltas : Array (Option (Nat × Nat)))
    (minCyc : Nat := 2000000) : Option (String × Nat) := Id.run do
  let mut worst? : Option (String × Nat) := none
  for i in 0...<(min ids.size deltas.size) do
    if let some (c, p) := deltas[i]! then
      if c >= minCyc then
        let share := min 10000 ((p * 10000) / c)
        if share < 9000 then
          match worst? with
          | some (_, w) => if share < w then worst? := some (ids[i]!, share)
          | none        => worst? := some (ids[i]!, share)
  return worst?

/-- Summarize per-case P-core skew and symmetric low-share (< 90%) warnings for paired suite probe. -/
def summarizeProbeCasePCore (ids : Array String)
    (baseDeltas candDeltas : Array (Option (Nat × Nat))) :
    Array (String × Nat × Nat) × Option (String × Nat × String) := Id.run do
  let mut skewed : Array (String × Nat × Nat) := #[]
  for i in 0...<(min ids.size (min baseDeltas.size candDeltas.size)) do
    match baseDeltas[i]!, candDeltas[i]! with
    | some (bC, bP), some (cC, cP) =>
      if bC >= 2000000 && cC >= 2000000 then
        let bp := min 10000 ((bP * 10000) / bC)
        let cp := min 10000 ((cP * 10000) / cC)
        if hasPersistentECoreSkew (some bp) (some cp) then
          skewed := skewed.push (ids[i]!, bp, cp)
    | _, _ => pure ()
  let bLow? := findWorstLowPCoreCase ids baseDeltas 2000000
  let cLow? := findWorstLowPCoreCase ids candDeltas 2000000
  let low? : Option (String × Nat × String) := match bLow?, cLow? with
    | some (bid, bp), some (cid, cp) =>
      if bp <= cp then some (bid, bp, "baseline") else some (cid, cp, "candidate")
    | some (bid, bp), none => some (bid, bp, "baseline")
    | none, some (cid, cp) => some (cid, cp, "candidate")
    | none, none           => none
  return (skewed, low?)

private structure DiagnoseOutcome where
  jsonObj    : Json
  summaryRow : DiagnoseSummaryRow
  renderText : IO Unit

private def buildDiagnoseOutcome (diagBenchId? diagRuntime? : Option String)
    (bd : WallTimeBreakdown) (peakMem : Nat) (medExec? : Option ExecResult)
    (steadyWallNs? startupWallNs? : Option Nat) (prof? : Option ProfileIR)
    (profilerUsed : String) (profileNote? : Option String) (profileSteadyScoped : Bool)
    (suiteCases? : Option (Array (String × String × Nat × Nat × Nat × Option DiagnosticsEntries) × Array SuiteCaseSample) := none)
    (verbose : Bool := false) (saveOutcome? : Option SaveOutcome := none)
    (diagExtras? : Option MatrixExtrasOpt := none)
    (minCasePCore? : Option (String × Nat) := none)
    (profileEvent : ProfileEvent := .cpu)
    (caseProfiles : Array CaseProfileSummary := #[]) :
    DiagnoseOutcome :=
  let wallCeilFor := wallAmdahlForEvent profileEvent bd profileSteadyScoped steadyWallNs?
  let attr? := prof?.map fun ir =>
    let attr := computeOwnedAttribution ir
    let (pathsByOwner, extPaths) := groupTopHotPaths ir 3
    (ir, attr, pathsByOwner, extPaths)
  let jsonObj : Json := Id.run do
    let mut targetsJson : Array Json := #[]
    let mut extPathsJson : Array Json := #[]
    let mut extCost : Nat := 0
    let mut totCost : Nat := 0
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      extCost := attr.externalCost; totCost := attr.totalCost
      extPathsJson := extPaths.map (hotPathToJson ir attr.totalCost · profileEvent)
      targetsJson := profileTargetsToJson ir attr pathsByOwner profileEvent wallCeilFor 10
    let extKey := profileEvent.costKey "external"
    let totKey := profileEvent.costKey "total_profile"
    let baseFields : List (String × Json) := [
      ("command", "diagnose"), ("profiler", profilerUsed),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem)
    ]
    let topProfFields : List (String × Json) :=
      if !caseProfiles.isEmpty then
        [("profile_mode", Json.str "per_case")]
      else
        [("owned_targets", Json.arr targetsJson), (extKey, toJson extCost), (totKey, toJson totCost)]
    let mut fields : List (String × Json) :=
      baseFields ++ topProfFields ++ profileEventJsonFields profileEvent (profilerUsed != "none")
    if !caseProfiles.isEmpty then
      let cpArr := caseProfiles.map fun cp =>
        let baseF : List (String × Json) := [
          ("id", Json.str cp.caseId),
          ("ns_per_iter", toJson cp.perIterNs),
          ("profiler", Json.str cp.profilerUsed),
          ("steady_scoped", Json.bool cp.steadyScoped)
        ]
        let evF := profileEventJsonFields profileEvent (cp.profilerUsed != "none")
        let bodyF : List (String × Json) := match cp.ir? with
          | some cir =>
            let cattr := computeOwnedAttribution cir
            let (cPaths, cExtPaths) := groupTopHotPaths cir 3
            let cTargets := profileTargetsToJson cir cattr cPaths profileEvent
              (fun _ _ => .unavailable "per-case suite profile") 10
            let cExtJson := cExtPaths.map (hotPathToJson cir cattr.totalCost · profileEvent)
            [("owned_targets", Json.arr cTargets),
             (extKey, toJson cattr.externalCost),
             (totKey, toJson cattr.totalCost)] ++
            (if !cExtJson.isEmpty then [("external_hot_paths", Json.arr cExtJson)] else [])
          | none =>
            [("owned_targets", Json.arr #[]), (extKey, toJson (0 : Nat)), (totKey, toJson (0 : Nat))]
        let noteF : List (String × Json) := match cp.note? with
          | some cn => [("profile_note", Json.str cn)]
          | none    => []
        Json.mkObj (baseF ++ evF ++ bodyF ++ noteF)
      fields := fields ++ [("case_profiles", Json.arr cpArr)]
    if let some (sortedCases, skippedCases) := suiteCases? then
      let casesJson := sortedCases.map fun (cid, grp, iters, medTot, perIter, diag?) =>
        let diagField : List (String × Json) := match diag? with
          | some d => [("diagnostics", diagnosticsToJson d)]
          | none   => []
        Json.mkObj ([("id", Json.str cid), ("group", Json.str grp), ("iters", toJson iters),
                     ("median_total_ns", toJson medTot), ("ns_per_iter", toJson perIter)] ++ diagField)
      let skippedJson := skippedCases.map fun s =>
        suiteSkippedToJson s.id s.group (s.skipped.getD "skipped")
      fields := fields ++ [
        ("suite_mode", Json.bool true), ("active_cases", toJson sortedCases.size),
        ("cases", Json.arr casesJson)
      ] ++ (if !skippedJson.isEmpty then [("skipped", Json.arr skippedJson)] else [])
    if let some sNs := steadyWallNs? then
      fields := fields ++ [("timing_mode", Json.str "steady_state"), ("steady_wall_ns", toJson sNs)]
    if let some stNs := startupWallNs? then fields := fields ++ [("startup_wall_ns", toJson stNs)]
    let aggPCore? := medExec?.bind (·.pCoreShareBps)
    let diagPCoreWarn? : Option String :=
      (aggPCore?.bind fun pBps =>
        if pBps < 9000 then
          some s!"P-core share {fmtFixed2 pBps}% (macOS may have scheduled run on E-cores)"
        else none) <|>
      (minCasePCore?.map fun (cid, cp) =>
        s!"case '{cid}' P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)")
    if let some med := medExec? then
      if let some inst := med.usage.instructions then fields := fields ++ [("instructions", toJson inst)]
      if let some cyc := med.usage.cycles then fields := fields ++ [("cycles", toJson cyc)]
      if let some ipc := med.ipcX100 then fields := fields ++ [("ipc", Json.num ⟨(ipc : Int), 2⟩)]
      if let some pBps := med.pCoreShareBps then
        fields := fields ++ [("p_core_share_bps", toJson pBps)]
      if let some v := med.usage.minorFaults then fields := fields ++ [("minor_faults", toJson v)]
      if let some v := med.usage.majorFaults then fields := fields ++ [("major_faults", toJson v)]
      if let some v := med.usage.volCtxSwitches then fields := fields ++ [("vol_ctx_switches", toJson v)]
      if let some v := med.usage.involCtxSwitches then fields := fields ++ [("invol_ctx_switches", toJson v)]
    if let some w := diagPCoreWarn? then
      fields := fields ++ [("p_core_warning", Json.str w)]
    if let some bid := diagBenchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := diagRuntime? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" diagExtras?
    if !extPathsJson.isEmpty then fields := fields ++ [("external_hot_paths", Json.arr extPathsJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    fields := fields ++ saveOutcomeJsonFields saveOutcome?
    return Json.mkObj fields
  let renderText : IO Unit := do
    let suiteTag := match suiteCases? with
      | some (cs, _) => s!" (suite: {cs.size} {plural cs.size "case" "cases"})"
      | none         => ""
    IO.println s!"Melpomene Diagnose{formatTargetTag diagBenchId? diagRuntime? false diagExtras?}{suiteTag}"
    let lblW := if steadyWallNs?.isSome then 13 else 9
    if bd.wallNs > 0 then
      IO.println s!"  {padRight "Wall:" lblW} {fmtDurationNs bd.wallNs} (user {fmtDurationNs bd.userNs}, sys {fmtDurationNs bd.sysNs}, off-CPU >= {fmtDurationNs bd.offCpuWaitNs})"
    if let some sNs := steadyWallNs? then
      let stPart := match startupWallNs? with | some st => s!" (startup {fmtDurationNs st})" | none => ""
      IO.println s!"  {padRight "Steady-state:" lblW} {fmtDurationNs sNs}{stPart}"
    if bd.wallNs > 0 || peakMem > 0 then
      let rStr := if peakMem > 0 then fmtBytes peakMem else "n/a"
      IO.println s!"  {padRight "Peak RSS:" lblW} {rStr}"
    if let some med := medExec? then
      match med.usage.instructions, med.usage.cycles, med.ipcX100 with
      | some inst, some cyc, some ipc =>
        let pPart := match med.pCoreShareBps with
          | some pBps =>
            let warn := if pBps < 9000 then " [E-core scheduling detected]" else ""
            s!" | P-core {fmtFixed2 pBps}%{warn}"
          | none => ""
        IO.println s!"  {padRight "CPU:" lblW} IPC {fmtFixed2 ipc}{pPart} ({fmtCountShort inst} inst, {fmtCountShort cyc} cyc)"
      | _, _, _ =>
        let instPart := match med.usage.instructions with | some n => s!"{fmtCountShort n} inst" | none => ""
        let cycPart := match med.usage.cycles with | some n => s!"{fmtCountShort n} cyc" | none => ""
        let pPart := match med.pCoreShareBps with
          | some pBps =>
            let warn := if pBps < 9000 then " [E-core scheduling detected]" else ""
            s!"P-core {fmtFixed2 pBps}%{warn}"
          | none => ""
        let cpuParts := [pPart, instPart, cycPart].filter (!·.isEmpty)
        if !cpuParts.isEmpty then
          IO.println s!"  {padRight "CPU:" lblW} {String.intercalate " | " cpuParts}"
      if let some osLine := fmtSingleRusageLine? med.usage.minorFaults med.usage.majorFaults med.usage.volCtxSwitches med.usage.involCtxSwitches then
        IO.println s!"  {padRight "OS:" lblW} {osLine}"
    if let some (cid, cp) := minCasePCore? then
      IO.println s!"  Warning: case '{cid}' P-core share {fmtFixed2 cp}% [E-core scheduling detected]"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (ir, attr, pathsByOwner, extPaths) := attr? then
      printProfileHotspotsText "  " ir attr pathsByOwner extPaths profilerUsed profileEvent
        profileSteadyScoped bd steadyWallNs? 10 2
    if !caseProfiles.isEmpty then
      let evTag := if profileEvent == .cpu then "" else s!", {profileEvent.asStr}"
      IO.println s!"  Per-Case Profiles (top {caseProfiles.size} slowest{evTag}):"
      for cp in caseProfiles do
        let scopeLbl := if cp.steadyScoped then "steady-scoped [READY, DONE]" else "whole-process"
        IO.println s!"    [{cp.caseId}] ({fmtDurationNs cp.perIterNs}/iter, {scopeLbl}):"
        if let some cn := cp.note? then
          IO.println s!"      Note: {cn}"
        if let some cir := cp.ir? then
          let cattr := computeOwnedAttribution cir
          let (cPaths, cExtPaths) := groupTopHotPaths cir 3
          printProfileHotspotsText "      " cir cattr cPaths cExtPaths cp.profilerUsed profileEvent
            cp.steadyScoped { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 } none 5 1
    if let some (sortedCases, skippedCases) := suiteCases? then
      IO.println s!"  Suite Cases ({sortedCases.size} active, slowest per-iter first):"
      if sortedCases.isEmpty then
        IO.println "    (none)"
      else
        let shownCases := if verbose then sortedCases else sortedCases.extract 0 15
        let showDiagInline := verbose || sortedCases.size <= 5
        for (cid, _, iters, _, perIter, diag?) in shownCases do
          IO.println s!"    {cid}: {fmtDurationNs perIter}/iter (iters={iters})"
          if showDiagInline then
            if let some d := diag? then
              IO.println s!"      diag: {fmtDiagnosticsInline d verbose}"
        if !verbose && sortedCases.size > 15 then
          IO.println s!"    ... and {sortedCases.size - 15} more"
      printSkippedCases (skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped")) verbose
    if let some (.saved sn dst) := saveOutcome? then
      IO.println s!"  Saved baseline '{sn}' -> {dst}"
  let cellLbl := (formatCellLabel diagBenchId? diagRuntime? diagExtras?).getD "diagnose"
  let summaryRow : DiagnoseSummaryRow := {
    label := cellLbl
    wallNs := steadyWallNs?.getD bd.wallNs
    steadyState := steadyWallNs?.isSome
    userNs? := medExec?.map (·.usage.userNs)
    inst? := medExec?.bind (·.usage.instructions)
    cyc? := medExec?.bind (·.usage.cycles)
    ipcX100? := medExec?.bind (·.ipcX100)
    minFaults? := medExec?.bind (·.usage.minorFaults)
    peakMem
  }
  { jsonObj, summaryRow, renderText }

private def emitSingleDiagnoseOutcome (o : DiagnoseOutcome) (jsonMode : Bool) : IO Unit := do
  if jsonMode then IO.println o.jsonObj.pretty else o.renderText

private def emitMultiCellDiagnoseOutcomes (outcomes : Array DiagnoseOutcome) (jsonMode : Bool) : IO Unit := do
  if jsonMode then
    let fields : List (String × Json) := [
      ("command", Json.str "diagnose"),
      ("suite", Json.bool true),
      ("benchmarks", Json.arr (outcomes.map DiagnoseOutcome.jsonObj))
    ]
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      o.renderText
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellDiagnoseTable (outcomes.map DiagnoseOutcome.summaryRow)

private def isScalingAlert : ScalingClass → Bool
  | .mixedQuadratic _ | .superlinear _ | .exponential => true
  | _ => false

private inductive SuiteScaleCell where
  | active (n medTot iters : Nat)
  | skipped (n : Nat) (reason : String)
  | absent (n : Nat)
  deriving Inhabited

private structure SuiteScaleCaseSummary where
  id    : String
  group : String
  diag  : ScalingDiagnosis
  cells : Array SuiteScaleCell

private structure ScaleProfileEndpoint where
  n        : Nat
  argv     : Array String
  env      : Array (String × String)
  unset    : Array String := #[]
  stdin?   : Option String := none
  reps     : Nat := 1

private structure ScaleProfileConfig where
  profilerOpt?   : Option ProfilerOpt := none
  event          : ProfileEvent := .cpu
  isOwned        : String → Option String → Bool := defaultSymbolIsOwned
  profileCasesN? : Option Nat := none
  root?          : Option String := none
  extraRoots     : List String := []

/-- Capture paired profiles at `epMin` (`N_min`) and `epMax` (`N_max`) with locked backend/sub-backend
    and compute emergent/growing owned & external hotspots in a single pass. Guards against comparing
    mismatched `[READY, DONE]` vs whole-process scopes across endpoints. -/
private def captureScalePairProfile
    (profilerOpt : ProfilerOpt) (event : ProfileEvent)
    (timeoutMs minStackBytes : Nat)
    (epMin epMax : ScaleProfileEndpoint)
    (cwd : String) (isOwned : String → Option String → Bool) (timingScope : Bool)
    (targetId? : Option String := none) (root? : Option String := none)
    (extraRoots : List String := []) :
    IO (Except String ScaleEmergentReport) := do
  let failOnUnavail := profilerOpt != .auto
  match ← captureLiveProfileMulti epMax.argv isOwned profilerOpt epMax.reps timeoutMs cwd epMax.env none timingScope epMax.unset
      (minStackBytes := minStackBytes) (stdinFile? := epMax.stdin?) (failOnUnavailable := failOnUnavail) (event := event) with
  | .unavailable r =>
    return .ok { targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := "none", event, note? := some r }
  | .failed e =>
    return .error s!"N={epMax.n} profile capture failed: {e}"
  | .captured pMax irMax nMaxNote? sub? scopedMax =>
    let aMax := computeOwnedAttribution irMax
    let extMaxBps := divRoundBps aMax.externalCost aMax.totalCost
    let topMax := topOwnedSummary irMax aMax root? 5 extraRoots
    let minOpt := profilerOpt.lockAfterCapture pMax sub?
    match ← captureLiveProfileMulti epMin.argv isOwned minOpt epMin.reps timeoutMs cwd epMin.env sub? timingScope epMin.unset
        (minStackBytes := minStackBytes) (stdinFile? := epMin.stdin?) (failOnUnavailable := false) (event := event) with
    | .failed e =>
      return .error s!"N={epMin.n} profile capture failed: {e}"
    | .unavailable r =>
      let note? := joinNotes? [
        nMaxNote?.map (s!"N={epMax.n}: " ++ ·),
        some s!"N={epMin.n} profile unavailable: {r}"
      ]
      return .ok {
        targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
        steadyScoped := scopedMax, note?,
        totalMin := 0, totalMax := aMax.totalCost, extMaxBps,
        hotspots := #[], externalHotspots := #[], topMaxOwned := topMax
      }
    | .captured _ irMin nMinNote? _ scopedMin =>
      let aMin := computeOwnedAttribution irMin
      if scopedMin != scopedMax then
        let sMinLbl := if scopedMin then "steady" else "whole-process"
        let sMaxLbl := if scopedMax then "steady" else "whole-process"
        let mismatchNote :=
          s!"[READY, DONE] scoping differed between N={epMin.n} ({sMinLbl}) and N={epMax.n} ({sMaxLbl}); emergent hotspot diff skipped"
        let note? := joinNotes? [
          nMinNote?.map (s!"N={epMin.n}: " ++ ·),
          nMaxNote?.map (s!"N={epMax.n}: " ++ ·),
          some mismatchNote
        ]
        return .ok {
          targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
          steadyScoped := false, note?,
          totalMin := aMin.totalCost, totalMax := aMax.totalCost, extMaxBps,
          hotspots := #[], externalHotspots := #[], topMaxOwned := topMax
        }
      let (hotspots, externalHotspots) :=
        computeEmergentHotspotsPair irMin irMax aMin aMax 500 500 root? root? extraRoots extraRoots
      let note? := joinNotes? [
        nMinNote?.map (s!"N={epMin.n}: " ++ ·),
        nMaxNote?.map (s!"N={epMax.n}: " ++ ·)
      ]
      return .ok {
        targetId?, nMin := epMin.n, nMax := epMax.n, profilerUsed := pMax.asStr, event,
        steadyScoped := scopedMin && scopedMax, note?,
        totalMin := aMin.totalCost, totalMax := aMax.totalCost, extMaxBps,
        hotspots, externalHotspots, topMaxOwned := topMax
      }

private def runDiagnoseScaleSuite (parsedScales : Array (Nat × String))
    (buildScaleArgv : String → IO (Array String)) (suiteArgs : Array String)
    (scaleCwd : String) (filter? : Option String) (scaleEnv : Array (String × String))
    (scaleReps scaleTimeoutMs : Nat) (scaleIsJit : Bool) (scaleStackBytes : Nat)
    (scaleExplicitJit? : Option Bool) (scaleSeedEnv? : Option (Array String))
    (benchId? resolvedRt? : Option String) (scaleExtras? : Option MatrixExtrasOpt)
    (jsonMode verbose : Bool)
    (profCfg : ScaleProfileConfig := {}) (scaleUnset : Array String := #[]) : IO UInt32 := do
  let mut scaleRuns : Array (Nat × SuiteSingleResult) := Array.emptyWithCapacity parsedScales.size
  for (n, s) in parsedScales do
    let argv := (← buildScaleArgv s) ++ suiteArgs
    match ← runSingleSuiteWorker argv scaleCwd filter? scaleEnv scaleReps scaleTimeoutMs
        scaleIsJit scaleStackBytes scaleExplicitJit? scaleSeedEnv? scaleUnset with
    | .error e =>
      IO.eprintln s!"error: scale suite failed at N={n}: {e}"
      return 1
    | .ok sr =>
      scaleRuns := scaleRuns.push (n, sr)
  -- Index active and skipped cases per scale and preserve canonical case order from earliest scale seen.
  let mut activeMaps : Array (Std.HashMap String (Nat × SuiteCaseSample)) := Array.emptyWithCapacity scaleRuns.size
  let mut skippedMaps : Array (Std.HashMap String String) := Array.emptyWithCapacity scaleRuns.size
  let mut orderedCases : Array (String × String) := #[]
  let mut seenActive : Std.HashSet String := {}
  let mut skippedById : Std.HashMap String (String × String) := {}
  let mut skippedOrder : Array String := #[]
  let mut worstPCore? : Option (Nat × String) := none
  for (n, sr) in scaleRuns do
    let mut actMp : Std.HashMap String (Nat × SuiteCaseSample) := {}
    let mut skMp : Std.HashMap String String := {}
    for idx in 0...<sr.active.size do
      let c := sr.active[idx]!
      actMp := actMp.insert c.id (idx, c)
      if !seenActive.contains c.id then
        seenActive := seenActive.insert c.id
        orderedCases := orderedCases.push (c.id, c.group)
    for sk in sr.skipped do
      let rsn := sk.skipped.getD "skipped"
      skMp := skMp.insert sk.id rsn
      if !skippedById.contains sk.id then
        skippedById := skippedById.insert sk.id (sk.group, rsn)
        skippedOrder := skippedOrder.push sk.id
    if let (some cyc, some pCyc) := (sr.cycles?, sr.pCoreCycles?) then
      if cyc >= 2000000 then
        let share := min 10000 ((pCyc * 10000) / cyc)
        if share < 9000 then
          let msg := s!"scale N={n} P-core share {fmtFixed2 share}% (macOS may have scheduled run on E-cores)"
          match worstPCore? with
          | some (w, _) => if share < w then worstPCore? := some (share, msg)
          | none        => worstPCore? := some (share, msg)
    if let some (cid, cp) := findWorstLowPCoreCase (sr.active.map (·.id)) sr.casePCoreDeltas then
      let msg := s!"case '{cid}' at N={n} P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)"
      match worstPCore? with
      | some (w, _) => if cp < w then worstPCore? := some (cp, msg)
      | none        => worstPCore? := some (cp, msg)
    activeMaps := activeMaps.push actMp
    skippedMaps := skippedMaps.push skMp
  let skippedTriples : Array (String × String × String) :=
    skippedOrder.filterMap fun sid =>
      if seenActive.contains sid then none
      else skippedById.get? sid |>.map fun (grp, rsn) => (sid, grp, rsn)
  let scalePerMaps := activeMaps.zip skippedMaps
  let scaleRunMaps := scaleRuns.zip scalePerMaps
  let mut summaries : Array SuiteScaleCaseSummary := Array.emptyWithCapacity orderedCases.size
  for (cid, grp) in orderedCases do
    let mut pts : Array (Nat × Rat) := Array.emptyWithCapacity scaleRuns.size
    let mut cells : Array SuiteScaleCell := Array.emptyWithCapacity scaleRuns.size
    for ((n, sr), (actMp, skMp)) in scaleRunMaps do
      if let some (idx, c) := actMp.get? cid then
        let iters := max 1 c.iters
        let medTot := medianNat sr.caseTotals[idx]!
        pts := pts.push (n, mkRat medTot iters)
        cells := cells.push (.active n medTot iters)
      else if let some rsn := skMp.get? cid then
        cells := cells.push (.skipped n rsn)
      else
        cells := cells.push (.absent n)
    summaries := summaries.push { id := cid, group := grp, diag := classifyScaling pts.toList, cells }
  let alerts := summaries.filter fun s => isScalingAlert s.diag.cls
  let mut scaleProfiles : Array ScaleEmergentReport := #[]
  if let some pOpt := profCfg.profilerOpt? then
    if pOpt != .none && parsedScales.size >= 2 then
      -- Sort by N ascending to identify true `N_min` and `N_max` endpoints regardless of input order.
      let indexed := (parsedScales.zip scaleRuns).qsort (fun a b => a.1.1 < b.1.1)
      if let (some ((nMin, sMin), (_, srMin)), some ((nMax, sMax), (_, srMax))) :=
          (indexed[0]?, indexed[indexed.size - 1]?) then
        if !srMin.profileCases.isEmpty && !srMax.profileCases.isEmpty then
          let argvMin := (← buildScaleArgv sMin) ++ suiteArgs
          let argvMax := (← buildScaleArgv sMax) ++ suiteArgs
          let timingScope := srMin.hasTimingFd && srMax.hasTimingFd
          let (pEnvMin, pUnsetMin) ← buildWorkerEnv scaleEnv srMin.seed (effectiveSeedEnvKeys argvMin scaleSeedEnv?) filter? srMin.effIsJit "bench" (keepTimingFd := timingScope) scaleUnset
          let (pEnvMax, pUnsetMax) ← buildWorkerEnv scaleEnv srMax.seed (effectiveSeedEnvKeys argvMax scaleSeedEnv?) filter? srMax.effIsJit "bench" (keepTimingFd := timingScope) scaleUnset
          let minProfMap : Std.HashMap String SuiteProfileCase :=
            srMin.profileCases.foldl (fun m c => m.insert c.id c) {}
          let maxProfMap : Std.HashMap String SuiteProfileCase :=
            srMax.profileCases.foldl (fun m c => m.insert c.id c) {}
          let nsAtMax (sm : SuiteScaleCaseSummary) : Nat :=
            (sm.cells.findSome? fun
              | SuiteScaleCell.active n mt it => if n == nMax then some (divRound mt (max 1 it)) else none
              | _ => none).getD 0
          -- Choose target cases: alert cases sorted by (quadShareBps desc, nsAtMax desc) up to
          -- `--profile-cases` or 3; if no alerts and `--profile-cases N` was requested, profile
          -- top N slowest at N_max; else profile single case or whole suite.
          let alertScored := alerts.filterMap fun a =>
            if minProfMap.contains a.id && maxProfMap.contains a.id then
              some (a.id, a.diag.quadShareBps, nsAtMax a)
            else none
          let sortedAlertIds := (alertScored.qsort fun x y =>
            if x.2.1 != y.2.1 then x.2.1 > y.2.1
            else if x.2.2 != y.2.2 then x.2.2 > y.2.2
            else x.1 < y.1).map Prod.fst
          let singleId? : Option String :=
            if summaries.size == 1 then
              summaries[0]?.bind fun s0 =>
                if minProfMap.contains s0.id && maxProfMap.contains s0.id then some s0.id else none
            else none
          let targetCaseIds : Array String :=
            if !sortedAlertIds.isEmpty then
              sortedAlertIds.extract 0 (profCfg.profileCasesN?.getD 3)
            else if let some cap := profCfg.profileCasesN? then
              let scored := summaries.filterMap fun s =>
                if minProfMap.contains s.id && maxProfMap.contains s.id then some (s.id, nsAtMax s)
                else none
              let byMaxSlowest := scored.qsort fun x y =>
                if x.2 != y.2 then x.2 > y.2 else x.1 < y.1
              (byMaxSlowest.map Prod.fst).extract 0 cap
            else match singleId? with
              | some sid => #[sid]
              | none     => #[]
          let profRes : Except String (Array ScaleEmergentReport) ← IO.FS.withTempDir fun tmpDir => do
            let mut repsOut : Array ScaleEmergentReport := #[]
            if !targetCaseIds.isEmpty then
              for i in 0...<targetCaseIds.size do
                let some cid := targetCaseIds[i]? | continue
                if let (some pcMin, some pcMax) := (minProfMap.get? cid, maxProfMap.get? cid) then
                  let pMin ← writeProfileReplayFile tmpDir s!"scale_min_{i}.jsonl" #[pcMin] filter? srMin.effIsJit srMin.hasGc srMin.seed
                  let pMax ← writeProfileReplayFile tmpDir s!"scale_max_{i}.jsonl" #[pcMax] filter? srMax.effIsJit srMax.hasGc srMax.seed
                  let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := pEnvMin, unset := pUnsetMin, stdin? := some pMin }
                  let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := pEnvMax, unset := pUnsetMax, stdin? := some pMax }
                  match ← captureScalePairProfile pOpt profCfg.event scaleTimeoutMs scaleStackBytes
                      epMin epMax scaleCwd profCfg.isOwned timingScope (some cid) profCfg.root? profCfg.extraRoots with
                  | .ok rep  => repsOut := repsOut.push rep
                  | .error e => return .error e
            else
              let pMin ← writeProfileReplayFile tmpDir "scale_min_all.jsonl" srMin.profileCases filter? srMin.effIsJit srMin.hasGc srMin.seed
              let pMax ← writeProfileReplayFile tmpDir "scale_max_all.jsonl" srMax.profileCases filter? srMax.effIsJit srMax.hasGc srMax.seed
              let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := pEnvMin, unset := pUnsetMin, stdin? := some pMin }
              let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := pEnvMax, unset := pUnsetMax, stdin? := some pMax }
              match ← captureScalePairProfile pOpt profCfg.event scaleTimeoutMs scaleStackBytes
                  epMin epMax scaleCwd profCfg.isOwned timingScope none profCfg.root? profCfg.extraRoots with
              | .ok rep  => repsOut := repsOut.push rep
              | .error e => return .error e
            return .ok repsOut
          match profRes with
          | .ok rs   => scaleProfiles := rs
          | .error e => IO.eprintln s!"error: {e}"; return 1
  if jsonMode then
    let casesJson := summaries.map fun s =>
      let obsJson := s.cells.filterMap fun
        | .active n medTot iters =>
          some <| Json.mkObj [
            ("n", toJson n),
            ("ns_per_iter", toJson (divRound medTot iters)),
            ("median_total_ns", toJson medTot),
            ("iters", toJson iters)
          ]
        | .skipped n rsn =>
          some <| Json.mkObj [("n", toJson n), ("skipped", Json.str rsn)]
        | .absent _ => none
      Json.mkObj [
        ("id", Json.str s.id),
        ("group", Json.str s.group),
        ("classification", Json.str s.diag.cls.jsonName),
        ("quad_share_bps", toJson s.diag.quadShareBps),
        ("observations", Json.arr obsJson)
      ]
    let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("scale", Json.bool true), ("suite_mode", Json.bool true),
      ("scales", Json.arr (parsedScales.map fun (n, _) => toJson n)),
      ("active_cases", toJson summaries.size),
      ("alerts", Json.arr (alerts.map fun s => Json.str s.id)),
      ("cases", Json.arr casesJson)
    ]
    if !skippedJson.isEmpty then fields := fields ++ [("skipped", Json.arr skippedJson)]
    if let some (_, w) := worstPCore? then fields := fields ++ [("p_core_warning", Json.str w)]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := resolvedRt? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" scaleExtras?
    if !scaleProfiles.isEmpty then
      fields := fields ++ [("scale_profiles", Json.arr (scaleProfiles.map scaleEmergentReportToJson))]
    IO.println <| (Json.mkObj fields).pretty
  else
    let scaleLabels := String.intercalate ", " (parsedScales.toList.map fun (n, _) => toString n)
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt? false scaleExtras?} (suite: {summaries.size} {plural summaries.size "case" "cases"}, scales: {scaleLabels}):"
    if let some (_, w) := worstPCore? then
      IO.println s!"  Warning: {w}"
    let shown := if verbose || summaries.size <= 30 then summaries else summaries.extract 0 30
    let idW := min 44 (colWidth 12 (shown.map (·.id)))
    let colHdrs := parsedScales.map fun (n, _) => s!"N={n}"
    let mut colCells : Array (Array String) := Array.emptyWithCapacity shown.size
    for s in shown do
      let row := s.cells.map fun
        | .active _ medTot iters => fmtPerIterNs medTot iters
        | .skipped _ _           => "skip"
        | .absent _              => "-"
      colCells := colCells.push row
    let mut colWs : Array Nat := Array.emptyWithCapacity parsedScales.size
    for ci in 0...<parsedScales.size do
      let mut w := colHdrs[ci]!.length
      for row in colCells do
        w := max w row[ci]!.length
      colWs := colWs.push w
    let mut hdr := s!"  {padRight "Case" idW}"
    for ci in 0...<parsedScales.size do
      hdr := hdr ++ s!"  {padLeft colHdrs[ci]! colWs[ci]!}"
    hdr := hdr ++ "  Scaling"
    IO.println hdr
    for (s, row) in shown.zip colCells do
      let mut line := s!"  {truncRight s.id idW}"
      for ci in 0...<parsedScales.size do
        line := line ++ s!"  {padLeft row[ci]! colWs[ci]!}"
      line := line ++ s!"  {s.diag.cls.toString}"
      IO.println line
    if !verbose && summaries.size > shown.size then
      IO.println s!"  ... and {summaries.size - shown.size} more (pass -v for all)"
    if !alerts.isEmpty then
      let alertStrs := alerts.map fun s => s!"{s.id} ({s.diag.cls.toString})"
      IO.println s!"  Scaling alerts ({alerts.size}): {fmtTruncatedList alertStrs (if verbose then alerts.size else 5)}"
    let mut partialSkips : Array String := #[]
    for s in summaries do
      for cell in s.cells do
        if let .skipped n rsn := cell then
          partialSkips := partialSkips.push s!"{s.id}@N={n} ({rsn})"
    if !partialSkips.isEmpty then
      IO.println s!"  Partial skips ({partialSkips.size}): {fmtTruncatedList partialSkips (if verbose then partialSkips.size else 5)}"
    printSkippedCases skippedTriples verbose
    for sp in scaleProfiles do
      printScaleEmergentReportText sp "  "
  return 0

/-- Resolve and execute deduplicated local `build_cmd` tasks for `diagnose --build` (including
    `--all --build` and `--scale --build`). Falls back to repo-root language detection when
    invoked zero-config from a subdirectory, deduplicates identical `(argv, env)` builds while
    preserving the maximum timeout and stack floor across sharing benchmarks, skips `build_cmd = false`
    entries when other selected benchmarks define a build, and fails closed if zero builds resolve. -/
private def runDiagnoseLocalBuildsFor (p : Parsed) (cfg : Config)
    (benches : Array (Option BenchmarkSpec)) (anchor : String) (cliStackMb? : Option Nat) :
    IO (Except String Unit) := do
  if benches.isEmpty then return .ok ()
  let (effCfg, effCwd) ←
    if benches.any (·.isNone) && cfg.buildCmd.isNone then
      let (_, cfgPath?, fallbackRepoRoot?) ←
        resolveConfigAnchorAndPath (p.flag? "config" |>.map (·.as! String))
      match cfgPath?, fallbackRepoRoot? with
      | none, some repoRoot =>
        match ← loadConfig none repoRoot with
        | .ok rootCfg =>
          if rootCfg.buildCmd.isSome then pure (rootCfg, repoRoot)
          else pure (cfg, if anchor != "." then anchor else "")
        | .error e => return .error e
      | _, _ => pure (cfg, if anchor != "." then anchor else "")
    else
      pure (cfg, if anchor != "." then anchor else "")
  let mut tasks : Array BuildTask := #[]
  for bench? in benches do
    match resolveBuildTaskFor effCfg bench? false false cliStackMb? with
    | .error e => return .error e
    | .ok none => pure ()
    | .ok (some task) =>
      match tasks.findIdx? (fun t => t.argv == task.argv && t.env == task.env) with
      | some idx =>
        let prev := tasks[idx]!
        tasks := tasks.set! idx {
          prev with
          timeoutMs := max prev.timeoutMs task.timeoutMs,
          minStackBytes := max prev.minStackBytes task.minStackBytes
        }
      | none =>
        tasks := tasks.push task
  if tasks.isEmpty then
    return .error "--build requested, but no build_cmd is configured (or build_cmd = false)"
  let harnessBase :=
    if !effCfg.repoRoot.isEmpty then effCfg.repoRoot
    else if !effCwd.isEmpty then effCwd
    else anchor
  for task in tasks do
    if let .error e := ← runLocalBuildTask task effCwd harnessBase then
      return .error e
  return .ok ()

private def runDiagnoseLocalBuild (p : Parsed) (cfg : Config) (bench? : Option BenchmarkSpec)
    (anchor : String) (cliStackMb? : Option Nat) : IO (Except String Unit) :=
  runDiagnoseLocalBuildsFor p cfg #[bench?] anchor cliStackMb?

private def runDiagnoseScale (p : Parsed) (cfg : Config) (repsFlag? : Option Nat)
    (suiteArgs : Array String := #[]) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let verbose := p.hasFlag "verbose"
  let suiteFlag := p.hasFlag "suite"
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profileEventFlag? := p.flag? "profile-event" |>.map (·.as! ProfileEvent)
  let profileEvent := profileEventFlag?.getD .cpu
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if profileEventFlag?.isSome && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --profile-event with --scale requires --profiler <backend> (other than 'none')"
    return 1
  if profileCasesN?.isSome && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --profile-cases with --scale requires --profiler <backend> (other than 'none')"
    return 1
  if p.hasFlag "owned-prefix" && (profilerFlag?.isNone || profilerFlag? == some .none) then
    IO.eprintln "error: --owned-prefix with --scale requires --profiler <backend> (other than 'none')"
    return 1
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  let scaleAnchor ← cfgAnchorForIO p
  let bOpt? ← match cmdFlag? with
    | some _ => pure none
    | none =>
      match benchFlag? with
      | some bid =>
        match findBenchmark cfg (cfgLabelFor p) bid with
        | .ok b    => pure (some b)
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        if cfg.benchmarks.isEmpty then pure none
        else match cfg.primaryBenchmark? with
          | some b => pure (some b)
          | none   =>
            IO.eprintln s!"error: no default benchmark in {cfgLabelFor p} (all benchmarks have default = false; pass --bench <id>)"
            return 1
  let cmd := match cmdFlag?, bOpt? with
    | some c, _      => c
    | none, some b   => b.command
    | none, none     => ""
  let defaultScales := bOpt?.map (·.scales) |>.getD []
  let scaleIsSuite := (bOpt?.map (·.suite) |>.getD false) || suiteFlag
  if !scaleIsSuite then
    if filter?.isSome then
      IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
      return 1
    if profileCasesN?.isSome then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if verbose then
      IO.eprintln "error: --verbose cannot be combined with non-suite --scale/--scales"
      return 1
    if !suiteArgs.isEmpty then
      IO.eprintln "error: extra arguments after '--' require a suite benchmark (suite = true or --suite)"
      return 1
  let scales : List String := match p.flag? "scales" |>.map (·.as! String) with
    | some (s : String) => s.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    | none              => defaultScales
  let rawTemplateToks := splitArgv cmd
  if !hasValidExe rawTemplateToks then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  if !rawTemplateToks.any (containsPlaceholder · "input") then
    IO.eprintln "error: diagnose --scale requires a command containing '{input}'"
    return 1
  if scales.length < 3 then
    IO.eprintln "error: diagnose --scale requires at least 3 input sizes (via --scales n1,n2,n3,... or benchmark 'scales')"
    return 1
  let mut seenScales : Std.HashSet Nat := {}
  let mut parsedScales : Array (Nat × String) := Array.emptyWithCapacity scales.length
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    if seenScales.contains n then
      IO.eprintln s!"error: duplicate scale '{n}' (use --reps for repeated runs at the same scale)"
      return 1
    seenScales := seenScales.insert n
    parsedScales := parsedScales.push (n, s)
  let (benchId?, defaultRt?, scaleExtras?, scalePt?, scaleTimeoutMs, scaleStackBytes, scaleVarSubsts, scaleExtraArgs, scaleBenchJit?, scaleSeedEnv) ← match bOpt? with
    | some b =>
      let pt ← match expandBenchmarkMatrix cfg b none runtimeFlag? extrasFlag? (ignoreInputAxis := true) with
        | .ok pts  => pickFirstMatrixPoint b pts jsonMode runtimeFlag? none extrasFlag? (allowInput := false)
        | .error e => IO.eprintln s!"error: {e}"; return 1
      let defSec := if scaleIsSuite then 300 else 120
      pure (some pt.displayId, pt.runtime?, pt.extras?, some (b, pt), (b.timeoutSeconds.getD defSec) * 1000, cfg.effectiveMinStackBytes (some b) cliStackMb?, pt.varSubsts, pt.extraArgs, b.jit, b.seedEnv?.map List.toArray)
    | none =>
      let defMs := if scaleIsSuite then 300000 else 120000
      pure (none, none, extrasFlag?, none, defMs, cfg.effectiveMinStackBytes none cliStackMb?, ([] : List (String × String)), "", none, (none : Option (Array String)))
  let chosenRt? := runtimeFlag? <|> defaultRt?
  let scaleRt ←
    match ← resolveTemplateRuntimeSpecWithUvIO rawTemplateToks chosenRt? runtimeFlag?.isSome
        cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot scaleAnchor scaleAnchor
        jsonMode false cfg.uvDefaults scaleExtras? "diagnose --scale command" "--runtime" with
    | .ok res  => pure res
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let resolvedRt? := scaleRt.label?
  let resolvedExe? := scaleRt.exe?
  let scaleUvSpec? := scaleRt.uvSpec?
  let scaleEnv0 : Array (String × String) := match scalePt? with
    | some (b, pt) => (cfg.env ++ pt.mergeRuntimeEnv b scaleRt.env.toList).toArray
    | none         => cfg.env.toArray ++ scaleRt.env
  let baseBindings : List (String × String) :=
    (if cfg.repoRoot.isEmpty then [] else [("repo_root", cfg.repoRoot)]) ++
    cfg.vars ++
    scaleVarSubsts ++
    (match resolvedExe? with | some exe => [("runtime", exe)] | none => [])
  let extraToks :=
    let t := scaleExtraArgs.trimAscii
    if t.isEmpty then #[] else splitArgv t.copy
  let scaleHarnessRoot := if cfg.repoRoot.isEmpty then scaleAnchor else cfg.repoRoot
  -- Validate runtime args splicing upfront before optional `--build`.
  if let .error e := expandTokensWithRuntime rawTemplateToks (baseBindings ++ [("input", "1")]) resolvedExe? scaleRt.args (resolvedRt?.getD "") then
    IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "build" then
    if let .error e := ← runDiagnoseLocalBuild p cfg bOpt? scaleAnchor cliStackMb? then
      IO.eprintln s!"error: {e}"; return 1
  let buildScaleArgv (s : String) : IO (Array String) := do
    let expanded0 := match expandTokensWithRuntime rawTemplateToks (baseBindings ++ [("input", s)]) resolvedExe? scaleRt.args (resolvedRt?.getD "") with
      | .ok a    => a
      | .error _ => rawTemplateToks.map (expandBracedPlaceholders · (baseBindings ++ [("input", s)]))
    let expanded := expanded0 ++ extraToks
    let (expandedH, _) := expandHarnessRootArgvEnv expanded #[] scaleHarnessRoot
    resolveAnchorVenvArgv expandedH scaleAnchor benchId?.isSome
  let probeArgv ← buildScaleArgv (parsedScales[0]?.map Prod.snd |>.getD "1")
  if !hasValidExe probeArgv then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  let scaleCwd := if benchId?.isSome && scaleAnchor != "." then scaleAnchor else ""
  let (_, scaleEnvH) := expandHarnessRootArgvEnv #[] scaleEnv0 scaleHarnessRoot
  let (scaleEnv, scaleUnset) ← applyUvProjectEnv scaleEnvH probeArgv resolvedExe?
  let (scaleOwned, normRoot?, normExtras) ← resolveLocalOwnership p cfg scaleCwd (bOpt?.bind (·.ownedPrefixes?)) probeArgv resolvedExe? scaleEnv
  let scaleReps : Nat := repsFlag?.getD 3
  if scaleIsSuite then
    let (scaleExplicitJit?, scaleIsJit) ←
      detectUvRuntimeIsJit scaleBenchJit? scaleUvSpec? resolvedRt? resolvedExe? probeArgv scaleAnchor scaleRt.jit?
    let profCfg : ScaleProfileConfig := {
      profilerOpt? := profilerFlag?, event := profileEvent, isOwned := scaleOwned,
      profileCasesN?, root? := normRoot?, extraRoots := normExtras
    }
    return ← runDiagnoseScaleSuite parsedScales buildScaleArgv suiteArgs scaleCwd filter?
      scaleEnv scaleReps scaleTimeoutMs scaleIsJit scaleStackBytes scaleExplicitJit?
      scaleSeedEnv benchId? resolvedRt? scaleExtras? jsonMode verbose profCfg scaleUnset
  let doWarmup : Bool := repsFlag? != some 1
  -- Discard one warmup run at the first scale so freshly built binaries start warm
  -- (skipped for single-shot `--reps 1`).
  let mut expectedSteady? : Option Bool := none
  if doWarmup then
    if let some (n0, s0) := parsedScales[0]? then
      let warmArgv ← buildScaleArgv s0
      let warmRes ← execTimed warmArgv scaleCwd scaleTimeoutMs scaleEnv scaleUnset (timingPipe := true) (minStackBytes := scaleStackBytes)
      if !warmRes.succeeded then
        IO.eprintln s!"error: scale command failed during warmup at N={n0} {warmRes.errSummary}"
        return 1
      expectedSteady? := some warmRes.phaseTiming.isSome
  let mut pts : Array (Nat × Rat) := Array.emptyWithCapacity parsedScales.size
  let mut wallByScale : Array (Nat × String × Nat) := Array.emptyWithCapacity parsedScales.size
  let mut obsJson : Array Json := Array.emptyWithCapacity parsedScales.size
  for (n, s) in parsedScales do
    let argv ← buildScaleArgv s
    let mut reps : Array Nat := Array.emptyWithCapacity scaleReps
    for _ in 0...<scaleReps do
      let res ← execTimed argv scaleCwd scaleTimeoutMs scaleEnv scaleUnset (timingPipe := true) (minStackBytes := scaleStackBytes)
      if !res.succeeded then
        IO.eprintln s!"error: scale command failed at N={n} {res.errSummary}"
        return 1
      let curSteady := res.phaseTiming.isSome
      match expectedSteady? with
      | some exp =>
        if curSteady != exp then
          IO.eprintln s!"error: scale timing protocol mismatch at N={n}: READY signal was inconsistent across runs"
          return 1
      | none => expectedSteady? := some curSteady
      reps := reps.push res.effectiveWallNs
    let med := medianNat reps
    pts := pts.push (n, (med : Rat))
    wallByScale := wallByScale.push (n, s, med)
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let useSteady := expectedSteady? == some true
  let diag := classifyScaling pts.toList
  let mut scaleProfile? : Option ScaleEmergentReport := none
  if let some pOpt := profilerFlag? then
    if pOpt != .none && wallByScale.size >= 2 then
      let sortedW := wallByScale.qsort (fun a b => a.1 < b.1)
      let (nMin, sMin, wMin) := sortedW[0]!
      let (nMax, sMax, wMax) := sortedW[sortedW.size - 1]!
      let argvMin ← buildScaleArgv sMin
      let argvMax ← buildScaleArgv sMax
      let repsMin := chooseProfileReps wMin false pOpt (isPythonCommand argvMin)
      let repsMax := chooseProfileReps wMax false pOpt (isPythonCommand argvMax)
      let epMin : ScaleProfileEndpoint := { n := nMin, argv := argvMin, env := scaleEnv, unset := scaleUnset, reps := repsMin }
      let epMax : ScaleProfileEndpoint := { n := nMax, argv := argvMax, env := scaleEnv, unset := scaleUnset, reps := repsMax }
      match ← captureScalePairProfile pOpt profileEvent scaleTimeoutMs scaleStackBytes
          epMin epMax scaleCwd scaleOwned useSteady none normRoot? normExtras with
      | .ok rep  => scaleProfile? := some rep
      | .error e => IO.eprintln s!"error: {e}"; return 1
  if jsonMode then
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("scale", Json.bool true),
      ("classification", diag.cls.jsonName),
      ("quad_share_bps", diag.quadShareBps), ("observations", Json.arr obsJson)
    ]
    if useSteady then fields := fields ++ [("timing_mode", Json.str "steady_state")]
    if let some bid := benchId? then fields := fields ++ [("benchmark_id", Json.str bid)]
    if let some rt := resolvedRt? then fields := fields ++ [("runtime", Json.str rt)]
    fields := fields ++ extrasJsonFields "" scaleExtras?
    if let some sp := scaleProfile? then
      fields := fields ++ [("scale_profile", scaleEmergentReportToJson sp)]
    IO.println <| (Json.mkObj fields).pretty
  else
    let stTag := if useSteady then " (steady-state)" else ""
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt? false scaleExtras?}{stTag}: {diag.cls.toString}"
    let nStrs := pts.map fun (n, _) => toString n
    let tStrs := pts.map fun (_, t) => fmtDurationNs t.floor.toNat
    let nW := colWidth 1 nStrs
    let tW := colWidth 1 tStrs
    for i in 0...<pts.size do
      IO.println s!"  N={padLeft nStrs[i]! nW}: {padLeft tStrs[i]! tW}"
    if let some sp := scaleProfile? then
      printScaleEmergentReportText sp "  "
  return 0

private def saveDiagnoseBaseline (anchor : String) (saveName? : Option String) (overwrite : Bool)
    (medExec? : Option ExecResult) (benchId? runtime? runtimeSpec? input? cmd? : Option String)
    (savedEx? : Option (Array String)) (savedAllEx? : Option Bool)
    (timingMode : String) (suiteMode : Bool) (filter? : Option String) (suiteArgs : Array String)
    (wallNs : Nat) (wallSamples : Array Nat) (peakMem : Nat)
    (cases : Array SavedCaseStat := #[]) (skippedCases : Array (String × String × String) := #[])
    (minCasePCore? : Option (String × Nat) := none) : IO (Except String (Option SaveOutcome)) := do
  let some sn := saveName? | return .ok none
  let diagPCore? := medExec?.bind (·.pCoreShareBps)
  let refuseWhy? : Option String :=
    (diagPCore?.bind fun pBps =>
      if pBps < 9000 then
        some s!"P-core share was {fmtFixed2 pBps}% (< 90%; E-core contaminated)"
      else none) <|>
    (minCasePCore?.map fun (cid, cp) =>
      s!"case '{cid}' P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)")
  if let some why := refuseWhy? then
    IO.eprintln s!"warning: baseline '{sn}' not saved because {why}"
    return .ok (some (.refused sn why))
  let (osStr, archStr) ← captureHostMeta
  let (gitSha?, gitDirty?) ← captureGitSnapshotMeta anchor
  let epochS ← currentEpochSeconds
  let medW := if wallSamples.isEmpty then wallNs else medianNat wallSamples
  let snap : SavedBaseline := {
    name := sn, createdEpochS := epochS, gitSha?, gitDirty?,
    os := osStr, arch := archStr, benchmarkId? := benchId?, runtime?,
    extras? := savedEx?, allExtras? := savedAllEx?,
    runtimeSpec?, input?, cmd?,
    timingMode? := some timingMode, suiteMode,
    filter?, suiteArgs,
    wallNs := if suiteMode then medW else wallNs,
    medianWallNs? := some medW,
    minWallNs? := if wallSamples.isEmpty then none else some (minNat wallSamples),
    iqrWallNs? := if wallSamples.isEmpty then none else some (iqrNat wallSamples),
    userNs? := medExec?.map (·.usage.userNs),
    sysNs? := medExec?.map (·.usage.sysNs),
    peakMemBytes := peakMem,
    instructions? := medExec?.bind (·.usage.instructions),
    cycles? := medExec?.bind (·.usage.cycles),
    pCoreShareBps? := diagPCore?,
    ipcX100? := medExec?.bind (·.ipcX100),
    minorFaults? := medExec?.bind (·.usage.minorFaults),
    majorFaults? := medExec?.bind (·.usage.majorFaults),
    volCtxSwitches? := medExec?.bind (·.usage.volCtxSwitches),
    involCtxSwitches? := medExec?.bind (·.usage.involCtxSwitches),
    cases, skippedCases
  }
  match ← saveBaseline anchor snap overwrite with
  | .ok dst  => return .ok (some (.saved sn dst.toString))
  | .error e => return .error e

private structure DiagnoseCell where
  cmdArgvRaw     : Array String
  benchSpec?     : Option BenchmarkSpec := none
  benchId?       : Option String := none
  runtime?       : Option String := none
  rtExe?         : Option String := none
  rtJit?         : Option Bool := none
  extras?        : Option MatrixExtrasOpt := none
  input?         : Option String := none
  uvSpec?        : Option UvRuntimeSpec := none
  envRaw         : Array (String × String) := #[]
  isSuite        : Bool := false
  seedEnv?       : Option (Array String) := none
  benchJit?      : Option Bool := none
  timeoutMs      : Nat := 120000
  stackBytes     : Nat := 0
  useAnchor      : Bool := false
  ownedPrefixes? : Option (List String) := none
  filter?        : Option String := none

private def runDiagnoseLocalBuilds (p : Parsed) (cfg : Config) (cells : Array DiagnoseCell)
    (anchor : String) (cliStackMb? : Option Nat) : IO (Except String Unit) :=
  let benches := cells.filter (fun c => hasValidExe c.cmdArgvRaw) |>.map (·.benchSpec?)
  runDiagnoseLocalBuildsFor p cfg benches anchor cliStackMb?

private def prepareDiagnoseCellRuntime (cfg : Config) (diagAnchor : String) (suiteArgs : Array String)
    (cell : DiagnoseCell) :
    IO (Array String × String × Array (String × String) × Array String × Option Bool × Bool) := do
  let cmdArgv0 ← if hasValidExe cell.cmdArgvRaw then resolveAnchorVenvArgv cell.cmdArgvRaw diagAnchor cell.useAnchor else pure cell.cmdArgvRaw
  let (diagExplicitJit?, diagIsJit) ←
    if hasValidExe cmdArgv0 then
      detectUvRuntimeIsJit cell.benchJit? cell.uvSpec? cell.runtime? cell.rtExe? cmdArgv0 diagAnchor cell.rtJit?
    else pure (none, false)
  let diagHarnessRoot := if cfg.repoRoot.isEmpty then diagAnchor else cfg.repoRoot
  let (cmdArgvH, diagEnv0) := expandHarnessRootArgvEnv cmdArgv0 cell.envRaw diagHarnessRoot
  let cmdArgv := if cell.isSuite then cmdArgvH ++ suiteArgs else cmdArgvH
  let diagCwd := if cell.benchId?.isSome && diagAnchor != "." then diagAnchor else ""
  let (diagEnv, diagUnset) ← applyUvProjectEnv diagEnv0 cmdArgv cell.rtExe?
  return (cmdArgv, diagCwd, diagEnv, diagUnset, diagExplicitJit?, diagIsJit)

private def runDiagnoseCell (p : Parsed) (cfg : Config) (diagAnchor : String)
    (repsFlag? : Option Nat) (profilePath? symsPath? : Option String)
    (profilerOpt : ProfilerOpt) (profileEvent : ProfileEvent) (profileCasesN? : Option Nat)
    (saveName? : Option String) (saveOverwrite : Bool)
    (cmdFlag? : Option String) (suiteArgs : Array String) (cell : DiagnoseCell) :
    IO (Except String DiagnoseOutcome) := do
  let (cmdArgv, diagCwd, diagEnv, diagUnset, diagExplicitJit?, diagIsJit) ←
    prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
  let (diagSavedEx?, diagSavedAllEx?) := savedExtrasFields cell.uvSpec? cell.extras?
  let diagRuntimeSpec? := cell.uvSpec?.map UvRuntimeSpec.summary
  let diagCmdMeta? := if cell.benchId?.isNone then cmdFlag? else none
  let diagSeedKeys := cell.seedEnv?
  let (isOwned, _, _) ← resolveLocalOwnership p cfg diagCwd cell.ownedPrefixes? cmdArgv cell.rtExe? diagEnv
  if cell.isSuite && !cmdArgv.isEmpty then
    return ← IO.FS.withTempDir fun tmpDir => do
      let targetReps := repsFlag?.getD 3
      let sr ← match ← runSingleSuiteWorker cmdArgv diagCwd cell.filter? diagEnv targetReps cell.timeoutMs diagIsJit cell.stackBytes diagExplicitJit? diagSeedKeys diagUnset with
        | .error e => return .error e
        | .ok sr   => pure sr
      let refActive := sr.active
      let skippedCases := sr.skipped
      let caseTotals := sr.caseTotals
      let diagCasePCoreDeltas := sr.casePCoreDeltas
      let diagRepWalls := sr.repWallNs
      let medExec : ExecResult := {
        status := .exited 0, timedOut := false, wallNs := sr.wallNs,
        usage := {
          userNs := sr.userNs, sysNs := sr.sysNs, peakMemBytes := sr.peakMemBytes,
          instructions := sr.instructions?, cycles := sr.cycles?,
          pCoreInstructions := sr.pCoreInstructions?, pCoreCycles := sr.pCoreCycles?
        },
        stdoutTruncated := false, stderrTruncated := false,
        stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty
      }
      let medExec? : Option ExecResult := some medExec
      let bd := WallTimeBreakdown.fromExec medExec
      let peakMem := medExec.peakMemBytes
      let mut caseSummaries : Array (String × String × Nat × Nat × Nat × Option DiagnosticsEntries) := Array.emptyWithCapacity refActive.size
      let mut savedCases : Array SavedCaseStat := Array.emptyWithCapacity refActive.size
      for idx in 0...<refActive.size do
        let c := refActive[idx]!
        let iters := max 1 c.iters
        let tots := caseTotals[idx]!
        let medTot := medianNat tots
        let perIter := medTot / iters
        let minPerIter := minNat tots / iters
        let iqrPerIter := iqrNat tots / iters
        caseSummaries := caseSummaries.push (c.id, c.group, c.iters, medTot, perIter, c.diagnostics?)
        savedCases := savedCases.push {
          id := c.id, group := c.group, iters, perIterNs := perIter,
          medianPerIterNs? := some perIter, minPerIterNs? := some minPerIter,
          iqrPerIterNs? := some iqrPerIter, parity? := c.parity, extraInfo? := c.extraInfo,
          diagnostics? := c.diagnostics?
        }
      let sortedCases := caseSummaries.qsort (fun a b => a.2.2.2.2.1 > b.2.2.2.2.1)
      let mut prof? : Option ProfileIR := none
      let mut profilerUsed : String := "none"
      let mut profileNote? : Option String := none
      let mut profileSteadyScoped : Bool := false
      let mut caseProfiles : Array CaseProfileSummary := #[]
      match profilePath? with
      | some fp =>
        match ← loadProfileFile fp isOwned symsPath? (event := profileEvent) with
        | .ok ir   => prof? := some ir; profilerUsed := "file"
        | .error e => return .error e
      | none =>
        if profilerOpt != .none then
          let (profEnv, profUnset) ← buildWorkerEnv diagEnv sr.seed (effectiveSeedEnvKeys cmdArgv diagSeedKeys) cell.filter? sr.effIsJit "bench" (keepTimingFd := sr.hasTimingFd) diagUnset
          match profileCasesN? with
          | some topN =>
            let targets := sortedCases.extract 0 topN
            let profCaseMap : Std.HashMap String SuiteProfileCase :=
              sr.profileCases.foldl (fun m c => m.insert c.id c) {}
            let mut lockedOpt := profilerOpt
            let mut lockedSub? : Option ProfilerSubBackend := none
            let mut firstCaptured := false
            for ti in 0...<targets.size do
              let some (cid, _, _, _, perIter, _) := targets[ti]? | continue
              if let some pc := profCaseMap.get? cid then
                let replayPath ← writeProfileReplayFile tmpDir s!"diag_replay_case_{ti}.jsonl"
                  #[pc] cell.filter? sr.effIsJit sr.hasGc sr.seed
                let capRes ← captureLiveProfileMulti cmdArgv isOwned lockedOpt 1 cell.timeoutMs diagCwd profEnv
                  lockedSub? sr.hasTimingFd profUnset (minStackBytes := cell.stackBytes)
                  (stdinFile? := some replayPath) (failOnUnavailable := !firstCaptured && profilerOpt != .auto)
                  (event := profileEvent)
                match capRes with
                | .captured backend ir note? sub? steadyScoped =>
                  if !firstCaptured then
                    firstCaptured := true
                    profilerUsed := backend.asStr
                    profileSteadyScoped := steadyScoped
                    lockedSub? := sub?
                    lockedOpt := profilerOpt.lockAfterCapture backend sub?
                  caseProfiles := caseProfiles.push {
                    caseId := cid, perIterNs := perIter, profilerUsed := backend.asStr,
                    steadyScoped, note?, ir? := some ir
                  }
                | .unavailable reason =>
                  if !firstCaptured then
                    profileNote? := some reason
                    break
                  caseProfiles := caseProfiles.push {
                    caseId := cid, perIterNs := perIter, profilerUsed := "none",
                    steadyScoped := false, note? := some reason, ir? := none
                  }
                | .failed err =>
                  return .error err
          | none =>
            let replayPath ← writeProfileReplayFile tmpDir "diag_replay.jsonl"
              sr.profileCases cell.filter? sr.effIsJit sr.hasGc sr.seed
            let capRes ← captureLiveProfileMulti cmdArgv isOwned profilerOpt 1 cell.timeoutMs diagCwd profEnv none sr.hasTimingFd profUnset (minStackBytes := cell.stackBytes) (stdinFile? := some replayPath) (event := profileEvent)
            match capRes with
            | .captured backend ir note? _ steadyScoped =>
              prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
              let steadyNote? :=
                if steadyScoped then some "live profile scoped to suite window [READY, DONE]"
                else some "live profile captures whole-process suite execution"
              profileNote? := joinNotes? [note?, steadyNote?]
            | .unavailable reason => profileNote? := some reason
            | .failed err         => return .error err
      let diagMinCasePCore? : Option (String × Nat) :=
        findWorstLowPCoreCase (refActive.map (·.id)) diagCasePCoreDeltas 2000000
      -- Save BEFORE emitting JSON/stdout so a save failure exits 1 without printing partial output.
      let saveOut? ← match ← saveDiagnoseBaseline diagAnchor saveName? saveOverwrite medExec?
          cell.benchId? cell.runtime? diagRuntimeSpec? cell.input? diagCmdMeta?
          diagSavedEx? diagSavedAllEx? "wall" true cell.filter? suiteArgs
          bd.wallNs diagRepWalls peakMem savedCases
          (skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped"))
          diagMinCasePCore? with
        | .ok so   => pure so
        | .error e => return .error e
      return .ok (buildDiagnoseOutcome cell.benchId? cell.runtime? bd peakMem medExec? none none
        prof? profilerUsed profileNote? profileSteadyScoped (some (sortedCases, skippedCases))
        (verbose := p.hasFlag "verbose") (saveOutcome? := saveOut?) (diagExtras? := cell.extras?)
        (minCasePCore? := diagMinCasePCore?) (profileEvent := profileEvent)
        (caseProfiles := caseProfiles))
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  let mut steadyWallNs? : Option Nat := none
  let mut startupWallNs? : Option Nat := none
  let mut medExec? : Option ExecResult := none
  let mut diagWallSamples : Array Nat := #[]
  if !cmdArgv.isEmpty then
    let runDiagOne (phaseLbl : String) (expectedSteady? : Option Bool) :
        IO (Except String (ExecResult × Option Bool)) := do
      let res ← execTimed cmdArgv diagCwd cell.timeoutMs diagEnv diagUnset (timingPipe := true) (minStackBytes := cell.stackBytes)
      if !res.succeeded then
        return .error s!"command failed{phaseLbl} {res.errSummary}"
      match expectedSteady? with
      | none     => return .ok (res, some res.phaseTiming.isSome)
      | some exp =>
        if res.phaseTiming.isSome != exp then
          return .error "inconsistent READY timing protocol across diagnose reps"
        return .ok (res, some exp)
    let mut runs : Array ExecResult := #[]
    let mut expectedSteady? : Option Bool := none
    match repsFlag? with
    | some n =>
      for i in 0...<n do
        let lbl := if n == 1 then "" else s!" on rep {i + 1}/{n}"
        match ← runDiagOne lbl expectedSteady? with
        | .error e => return .error e
        | .ok (res, exp') => expectedSteady? := exp'; runs := runs.push res
    | none =>
      -- Warm up once to absorb cold-cache and macOS Gatekeeper stalls, then decide extra reps
      -- from the first post-warmup measurement (`r0`) rather than the cold warmup duration.
      let exp0 ← match ← runDiagOne " during warmup" none with
        | .error e => return .error e
        | .ok (_, exp') => pure exp'
      expectedSteady? := exp0
      let r0 ← match ← runDiagOne " on rep 1" expectedSteady? with
        | .error e => return .error e
        | .ok (res, _) => pure res
      runs := runs.push r0
      if r0.wallNs <= 2000000000 then
        for i in 1...<3 do
          match ← runDiagOne s!" on rep {i + 1}/3" expectedSteady? with
          | .error e => return .error e
          | .ok (res, _) => runs := runs.push res
    let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
    medExec? := sorted[sorted.size / 2]?
    diagWallSamples := runs.map (·.effectiveWallNs)
  if let some med := medExec? then
    bd := WallTimeBreakdown.fromExec med
    peakMem := med.peakMemBytes
    steadyWallNs? := med.phaseTiming.map (·.steadyNs)
    startupWallNs? := med.phaseTiming.map (·.startupNs)
  let mut prof? : Option ProfileIR := none
  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut profileSteadyScoped : Bool := false
  match profilePath? with
  | some fp =>
    match ← loadProfileFile fp isOwned symsPath? (event := profileEvent) with
    | .ok ir   => prof? := some ir; profilerUsed := "file"
    | .error e => return .error e
  | none =>
    if !cmdArgv.isEmpty && profilerOpt != .none then
      let profReps := chooseProfileReps bd.wallNs (repsFlag? == some 1) profilerOpt (isPythonCommand cmdArgv)
      match ← captureLiveProfileMulti cmdArgv isOwned profilerOpt profReps cell.timeoutMs diagCwd diagEnv none steadyWallNs?.isSome diagUnset (minStackBytes := cell.stackBytes) (event := profileEvent) with
      | .captured backend ir note? _ steadyScoped =>
        prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
        let steadyNote? :=
          if steadyWallNs?.isSome then
            if steadyScoped then
              some "live profile scoped to steady-state [READY, DONE]"
            else
              some "live profile captures whole-process execution (startup/teardown included)"
          else none
        profileNote? := joinNotes? [note?, steadyNote?]
      | .unavailable reason          => profileNote? := some reason
      | .failed err                  => return .error err
  let saveOut? ← match ← saveDiagnoseBaseline diagAnchor saveName? saveOverwrite medExec?
      cell.benchId? cell.runtime? diagRuntimeSpec? cell.input? diagCmdMeta?
      diagSavedEx? diagSavedAllEx?
      (if steadyWallNs?.isSome then "steady_state" else "wall") false none suiteArgs
      (steadyWallNs?.getD bd.wallNs) diagWallSamples peakMem with
    | .ok so   => pure so
    | .error e => return .error e
  return .ok (buildDiagnoseOutcome cell.benchId? cell.runtime? bd peakMem medExec? steadyWallNs? startupWallNs?
    prof? profilerUsed profileNote? profileSteadyScoped none (saveOutcome? := saveOut?) (diagExtras? := cell.extras?)
    (profileEvent := profileEvent))

private def resolveDiagnoseBenchPoint (cfg : Config) (diagAnchor : String) (jsonMode : Bool)
    (b : BenchmarkSpec) (pt : ExpandedBenchPoint) (suiteFlag explicitRt : Bool)
    (filter? : Option String) (cliStackMb? : Option Nat) :
    IO (Except String DiagnoseCell) := do
  match ← resolveTemplateArgvSpecWithUvIO b.command b.scales pt.inputOverride? true pt.runtime? explicitRt
      cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults pt.varSubsts pt.extraArgs pt.extras? cfg.vars with
  | .error e => return .error e
  | .ok (a, rt) =>
    let isSuite := b.suite || suiteFlag
    let defSec := if isSuite then 300 else 120
    let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
    let mergedEnv := (cfg.env ++ pt.mergeRuntimeEnv b rt.env.toList).toArray
    return .ok {
      cmdArgvRaw := a, benchSpec? := some b, benchId? := some pt.displayId,
      runtime? := rt.label?, rtExe? := rt.exe?, rtJit? := rt.jit?,
      extras? := pt.extras?, input? := resolvedInput?, uvSpec? := rt.uvSpec?,
      envRaw := mergedEnv, isSuite, seedEnv? := b.seedEnv?.map List.toArray,
      benchJit? := b.jit, timeoutMs := (b.timeoutSeconds.getD defSec) * 1000,
      stackBytes := cfg.effectiveMinStackBytes (some b) cliStackMb?,
      useAnchor := true, ownedPrefixes? := b.ownedPrefixes?,
      filter? := if isSuite then filter? else none
    }

private def runDiagnose (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let suiteArgs ← getSuitePassArgs
  let repsFlag? := p.flag? "reps" |>.map (·.as! Nat)
  let allMode := p.hasFlag "all"
  let scaleMode := p.hasFlag "scale" || p.hasFlag "scales"
  if allMode && scaleMode then
    IO.eprintln "error: --all cannot be combined with --scale/--scales"
    return 1
  if scaleMode then
    let hasScaleConflict :=
      p.hasFlag "profile" || p.hasFlag "syms" ||
      p.hasFlag "input" || p.hasFlag "list" || p.hasFlag "smoke" ||
      p.hasFlag "save" || p.hasFlag "overwrite"
    if hasScaleConflict then
      IO.eprintln "error: --scale/--scales cannot be combined with --profile, --syms, --input, --list, --smoke, --save, or --overwrite"
      return 1
    if repsFlag? == some 0 then
      IO.eprintln "error: --reps must be at least 1"
      return 1
    return ← runDiagnoseScale p cfg repsFlag? suiteArgs
  let jsonMode := isJsonMode p
  let profilePath? := p.flag? "profile" |>.map (·.as! String)
  let symsPath? := p.flag? "syms" |>.map (·.as! String)
  let profilerFlag? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profilerOpt := profilerFlag?.getD .auto
  let profileEventFlag? := p.flag? "profile-event" |>.map (·.as! ProfileEvent)
  let profileEvent := profileEventFlag?.getD .cpu
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if symsPath?.isSome && profilePath?.isNone then
    IO.eprintln "error: --syms requires --profile <file>"
    return 1
  if profilePath?.isSome && profilerFlag?.isSome then
    IO.eprintln "error: --profiler cannot be combined with --profile"
    return 1
  if profileEventFlag?.isSome && profilerOpt == .none then
    IO.eprintln "error: --profile-event cannot be combined with --profiler none"
    return 1
  if profileCasesN?.isSome && (profilePath?.isSome || profilerOpt == .none) then
    IO.eprintln "error: --profile-cases cannot be combined with --profile or --profiler none"
    return 1
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  let smokeMode := p.hasFlag "smoke"
  let (saveName?, saveOverwrite) ← match parseSaveFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if allMode && (cmdFlag?.isSome || benchFlag?.isSome || inputFlag?.isSome || runtimeFlag?.isSome ||
      extrasFlag?.isSome || suiteFlag || profilePath?.isSome || saveName?.isSome || smokeMode) then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, --input, --runtime, --extra/--all-extras/--no-extras, --suite, --profile, --save, or --smoke"
    return 1
  if profilePath?.isSome && (suiteFlag || (filter?.isSome && benchFlag?.isNone) || listMode || smokeMode || saveName?.isSome || extrasFlag?.isSome) then
    IO.eprintln "error: --suite, --filter, --list, --smoke, --save, and --extra/--all-extras/--no-extras cannot be combined with --profile"
    return 1
  if profilePath?.isSome && !suiteArgs.isEmpty then
    IO.eprintln "error: extra arguments after '--' cannot be combined with --profile"
    return 1
  if profilePath?.isSome && cliStackMb?.isSome && cmdFlag?.isNone && benchFlag?.isNone then
    IO.eprintln "error: --min-stack-mb cannot be combined with offline --profile (requires --cmd or --bench)"
    return 1
  if p.hasFlag "build" && profilePath?.isSome && cmdFlag?.isNone && benchFlag?.isNone then
    IO.eprintln "error: --build cannot be combined with offline --profile (requires --cmd or --bench)"
    return 1
  if listMode && (smokeMode || saveName?.isSome) then
    IO.eprintln "error: --list cannot be combined with --smoke or --save"
    return 1
  if smokeMode && saveName?.isSome then
    IO.eprintln "error: --smoke cannot be combined with --save"
    return 1
  if cmdFlag?.isSome && benchFlag?.isSome then
    IO.eprintln "error: --cmd and --bench cannot be combined"
    return 1
  if repsFlag? == some 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  let diagAnchor ← cfgAnchorForIO p
  let cfgLabel := cfgLabelFor p
  let (isMultiCell, cells) : Bool × Array DiagnoseCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
        return 1
      let defBenches := cfg.defaultBenchmarks
      if defBenches.isEmpty then
        IO.eprintln s!"error: --all matched 0 default benchmarks in {cfgLabel} (pass --bench <id> to select an opt-in benchmark)"
        return 1
      let mut out : Array DiagnoseCell := #[]
      for b in defBenches do
        let pts ← match expandBenchmarkMatrix cfg b none none none with
          | .ok xs   => pure xs
          | .error e => IO.eprintln s!"error: {e}"; return 1
        for pt in pts do
          let keep := match filter? with
            | none     => true
            | some pat =>
              if !b.suite then
                let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                matchesFilter pat ptLbl
              else true
          if !keep then continue
          match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt false false filter? cliStackMb? with
          | .ok c    => out := out.push c
          | .error e => IO.eprintln s!"error: benchmark '{pt.displayId}': {e}"; return 1
      if out.isEmpty then
        match filter? with
        | some pat => IO.eprintln s!"error: --filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"; return 1
        | none     => IO.eprintln s!"error: --all matched 0 benchmarks in {cfgLabel}"; return 1
      pure (true, out)
    else
      match cmdFlag? with
      | some c =>
        match ← resolveTemplateArgvSpecWithUvIO c [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
            cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults [] "" extrasFlag? cfg.vars with
        | .ok (a, rt) =>
          let isSuite := suiteFlag
          if filter?.isSome && !isSuite then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{
            cmdArgvRaw := a, runtime? := rt.label?, rtExe? := rt.exe?, rtJit? := rt.jit?,
            extras? := extrasFlag?, input? := inputFlag?, uvSpec? := rt.uvSpec?,
            envRaw := cfg.env.toArray ++ rt.env, isSuite,
            timeoutMs := if isSuite then 300000 else 120000,
            stackBytes := cfg.effectiveMinStackBytes none cliStackMb?,
            useAnchor := false, filter? := if isSuite then filter? else none
          }])
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        -- Only fall back to `melpomene.toml` default benchmark when not inspecting an offline `--profile`.
        let benchOpt? ← match benchFlag? with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok b    => pure (some b)
            | .error e => IO.eprintln s!"error: {e}"; return 1
          | none =>
            if profilePath?.isSome || cfg.benchmarks.isEmpty then pure none
            else match cfg.primaryBenchmark? with
              | some b => pure (some b)
              | none   =>
                IO.eprintln s!"error: no default benchmark in {cfgLabel} (all benchmarks have default = false; pass --bench <id>)"
                return 1
        match benchOpt? with
        | none =>
          if inputFlag?.isSome then
            IO.eprintln "error: --input requires --cmd or a benchmark with '{input}'"
            return 1
          if runtimeFlag?.isSome then
            IO.eprintln "error: --runtime requires --cmd or a benchmark with '{runtime}'"
            return 1
          if extrasFlag?.isSome then
            IO.eprintln "error: --extra/--all-extras/--no-extras requires --cmd or a benchmark with '{runtime}'"
            return 1
          if filter?.isSome then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{ cmdArgvRaw := #[], envRaw := cfg.env.toArray }])
        | some b =>
          let pts ← match expandBenchmarkMatrix cfg b inputFlag? runtimeFlag? extrasFlag? with
            | .ok xs   => pure xs
            | .error e => IO.eprintln s!"error: {e}"; return 1
          let bIsSuite := b.suite || suiteFlag
          let hasMatrix := cfg.hasMultiCellMatrix b
          if profilePath?.isSome then
            let pt ← match filter? with
              | some pat =>
                if !bIsSuite then
                  if !hasMatrix then
                    IO.eprintln "error: --filter requires a suite or multi-cell matrix benchmark"
                    return 1
                  let kept := pts.filter fun pt =>
                    let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                    matchesFilter pat ptLbl
                  if kept.isEmpty then
                    IO.eprintln s!"error: --filter '{pat}' matched 0 matrix cells for benchmark '{b.id}'"
                    return 1
                  if kept.size > 1 then
                    IO.eprintln s!"error: --profile requires a single benchmark cell (--filter '{pat}' matched {kept.size} cells for benchmark '{b.id}')"
                    return 1
                  pure kept[0]!
                else
                  pickFirstMatrixPoint b pts jsonMode runtimeFlag? inputFlag? extrasFlag? (allowExtras := false)
              | none =>
                pickFirstMatrixPoint b pts jsonMode runtimeFlag? inputFlag? extrasFlag? (allowExtras := false)
            match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt suiteFlag runtimeFlag?.isSome filter? cliStackMb? with
            | .ok c    => pure (false, #[c])
            | .error e => IO.eprintln s!"error: {e}"; return 1
          else
            let keptPts ← match filter? with
              | some pat =>
                if !bIsSuite then
                  if !hasMatrix then
                    IO.eprintln "error: --filter requires a suite or multi-cell matrix benchmark"
                    return 1
                  let kept := pts.filter fun pt =>
                    let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                    matchesFilter pat ptLbl
                  if kept.isEmpty then
                    IO.eprintln s!"error: --filter '{pat}' matched 0 matrix cells for benchmark '{b.id}'"
                    return 1
                  pure kept
                else pure pts
              | none => pure pts
            let mut out : Array DiagnoseCell := Array.emptyWithCapacity keptPts.size
            for pt in keptPts do
              match ← resolveDiagnoseBenchPoint cfg diagAnchor jsonMode b pt suiteFlag runtimeFlag?.isSome filter? cliStackMb? with
              | .ok c    => out := out.push c
              | .error e => IO.eprintln s!"error: {e}"; return 1
            pure (out.size > 1, out)
  if !suiteArgs.isEmpty && !cells.any (·.isSuite) then
    IO.eprintln "error: extra arguments after '--' require a suite benchmark (suite = true or --suite)"
    return 1
  if profileCasesN?.isSome && (listMode || smokeMode) then
    IO.eprintln "error: --profile-cases cannot be combined with --list or --smoke"
    return 1
  if profileEventFlag?.isSome && (listMode || smokeMode) then
    IO.eprintln "error: --profile-event cannot be combined with --list or --smoke"
    return 1
  if !cells.any (fun c => hasValidExe c.cmdArgvRaw) && profilePath?.isNone then
    IO.eprintln s!"error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in {cfgLabel}"
    return 1
  if isMultiCell && saveName?.isSome then
    IO.eprintln "error: --save requires a single benchmark cell (pass --runtime / --extra / --input / -k to select one cell)"
    return 1
  if isMultiCell && smokeMode then
    IO.eprintln "error: --smoke requires a single suite benchmark cell"
    return 1
  if listMode && !cells.any (·.isSuite) then
    IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
    return 1
  if smokeMode && (cells.isEmpty || !cells.all (·.isSuite)) then
    IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
    return 1
  if profileCasesN?.isSome && cells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if let some sn := saveName? then
    if let .error e := ← checkSaveBaselinePrecondition diagAnchor sn saveOverwrite then
      IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "build" && cells.any (fun c => hasValidExe c.cmdArgvRaw) then
    if let .error e := ← runDiagnoseLocalBuilds p cfg cells diagAnchor cliStackMb? then
      IO.eprintln s!"error: {e}"; return 1
  if listMode then
    let suiteCells := cells.filter (·.isSuite)
    if suiteCells.isEmpty then
      IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
      return 1
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.emptyWithCapacity suiteCells.size
    for cell in suiteCells do
      let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
      let diagLbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
      match ← listSuiteWorkerCases cmdArgv diagCwd cell.filter? diagEnv cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok cs   => listed := listed.push (diagLbl, cs)
    printListedSuites "diagnose" jsonMode listed
    return 0
  if smokeMode then
    let some cell := cells[0]? | do IO.eprintln "error: no benchmark cell to smoke-test"; return 1
    if !cell.isSuite then
      IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
      return 1
    let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
    let diagLbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
    match ← runSuiteSmokeSingle cmdArgv diagCwd cell.filter? diagEnv diagLbl cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok sm   => printSmokeSingleResult jsonMode diagLbl sm.suite; return 0
  -- Under `--all -k` with mixed suite/non-suite cells, drop suite cells that matched 0 active cases.
  let activeCells ←
    if allMode && filter?.isSome && cells.any (·.isSuite) then do
      let mut kept : Array DiagnoseCell := Array.emptyWithCapacity cells.size
      for cell in cells do
        if cell.isSuite then
          let (cmdArgv, diagCwd, diagEnv, diagUnset, _, _) ← prepareDiagnoseCellRuntime cfg diagAnchor suiteArgs cell
          match ← listSuiteWorkerCases cmdArgv diagCwd cell.filter? diagEnv cell.timeoutMs cell.stackBytes cell.seedEnv? diagUnset with
          | .error e =>
            let lbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "suite"
            IO.eprintln s!"error: benchmark '{lbl}': {e}"; return 1
          | .ok cs =>
            if cs.any (·.skipped.isNone) then kept := kept.push cell
        else
          kept := kept.push cell
      if kept.isEmpty then
        IO.eprintln s!"error: --filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
        return 1
      pure kept
    else pure cells
  if profileCasesN?.isSome && activeCells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if isMultiCell then
    let res : Except String (Array DiagnoseOutcome) ← withCaffeinate do
      let mut outcomes : Array DiagnoseOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runDiagnoseCell p cfg diagAnchor repsFlag? profilePath? symsPath? profilerOpt profileEvent profileCasesN? none false cmdFlag? suiteArgs cell with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let lbl := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{lbl}': {e}"
      return .ok outcomes
    match res with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok outcomes =>
      emitMultiCellDiagnoseOutcomes outcomes jsonMode
      return 0
  else
    let some cell := activeCells[0]? | do IO.eprintln "error: no benchmark cell to diagnose"; return 1
    match ← runDiagnoseCell p cfg diagAnchor repsFlag? profilePath? symsPath? profilerOpt profileEvent profileCasesN? saveName? saveOverwrite cmdFlag? suiteArgs cell with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o    => emitSingleDiagnoseOutcome o jsonMode; return 0

private structure CompareOutcome where
  verdict           : Verdict
  metric            : CompareMetric := .wall
  blocksUsed        : Nat
  looksEvaluated    : Nat
  deltaBps          : Int
  factor            : Float := 0.0
  layoutFloorBps    : Nat := 0
  baseMeanNs        : Nat := 0
  candMeanNs        : Nat := 0
  baseMetricMean    : Nat := 0
  candMetricMean    : Nat := 0
  baseMetricSum     : Nat := 0
  candMetricSum     : Nat := 0
  candMedianWallNs? : Option Nat := none
  candMinWallNs?    : Option Nat := none
  candIqrWallNs?    : Option Nat := none
  baseUserMeanNs?   : Option Nat := none
  candUserMeanNs?   : Option Nat := none
  baseSysMeanNs?    : Option Nat := none
  candSysMeanNs?    : Option Nat := none
  baseInstMean?     : Option Nat := none
  candInstMean?     : Option Nat := none
  baseCycMean?      : Option Nat := none
  candCycMean?      : Option Nat := none
  baseIpcX100?      : Option Nat := none
  candIpcX100?      : Option Nat := none
  baseMinFaults?    : Option Nat := none
  candMinFaults?    : Option Nat := none
  baseMajFaults?    : Option Nat := none
  candMajFaults?    : Option Nat := none
  baseVolCtx?       : Option Nat := none
  candVolCtx?       : Option Nat := none
  baseInvolCtx?     : Option Nat := none
  candInvolCtx?     : Option Nat := none
  candPCoreBps?     : Option Nat := none
  candMinCasePCore? : Option (String × Nat) := none
  driftBlocked      : Bool := false
  insufficientDf    : Bool := false
  deltaCi?          : Option (Int × Int) := none
  basePeakMemBytes  : Nat
  candPeakMemBytes  : Nat
  memDeltaBps       : Int
  steadyState       : Bool := false
  baseStartupNs     : Nat := 0
  candStartupNs     : Nat := 0
  pCoreWarning?     : Option String := none
  involCtxWarning?  : Option String := none
  pmuGapWarning?    : Option String := none
  jitBlocksNote?    : Option String := none
  suiteSummary?     : Option SuiteSummaryDisplay := none
  reason?           : Option String
  benchGroup?       : Option String := none
  cellLabel         : String := ""
  headerPrefix      : String
  jsonFields        : List (String × Json)

private def saveCompareCandidateBaseline (anchor name : String) (overwrite : Bool)
    (o : CompareOutcome) (finalVerdict : Verdict) (finalReason? : Option String)
    (benchId? runtime? runtimeSpec? filter? : Option String) (suiteArgs : Array String)
    (gitSha? : Option String) (gitDirty? : Option Bool)
    (input? : Option String := none) (cmd? : Option String := none)
    (extras? : Option (Array String) := none) (allExtras? : Option Bool := none)
    (extraArgs : Array String := #[]) (extraEnv : Array (String × String) := #[]) : IO (Except String SaveOutcome) := do
  let refuse? : Option String :=
    match finalVerdict with
    | .parityMismatch | .verifyFailed _ =>
      some s!"verdict was {finalVerdict.name}"
    | .inconclusive r =>
      if r == "differential_drift" || r == "insufficient_df_eff" || r == "e_core_skew" then
        some s!"verdict was INCONCLUSIVE ({fmtVerdictReason r})"
      else none
    | _ => none
  let refuse? := refuse? <|>
    (if o.driftBlocked then some "measurement exhibited differential drift"
     else if o.insufficientDf then some "measurement had insufficient effective degrees of freedom"
     else none)
  let refuse? := refuse? <|>
    (o.candPCoreBps?.bind fun cp =>
      if cp < 9000 then
        some s!"candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)"
      else none)
  let refuse? := refuse? <|>
    (o.candMinCasePCore?.map fun (cid, cp) =>
      s!"case '{cid}' candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)")
  if let some why := refuse? then
    IO.eprintln s!"warning: baseline '{name}' not saved because {why}"
    return .ok (.refused name why)
  let (osStr, archStr) ← captureHostMeta
  let epochS ← currentEpochSeconds
  let timingMode? := some (if o.steadyState then "steady_state" else "wall")
  let snap : SavedBaseline := match o.suiteSummary? with
    | some ss =>
      let cases := ss.cases.map fun c =>
        let singleIt := c.singleRoundIters?.getD c.iters
        { id := c.id, group := c.group, iters := singleIt,
          perIterNs := c.candPerIterNs,
          medianPerIterNs? := c.candMedianPerIterNs?,
          minPerIterNs? := c.candMinPerIterNs?,
          iqrPerIterNs? := c.candIqrPerIterNs?,
          parity? := c.parity?, extraInfo? := c.extraInfo?,
          diagnostics? := c.candDiagnostics? }
      let approxWall := cases.foldl (fun acc c => acc + c.perIterNs * c.iters) 0
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := true, filter? := filter?, suiteArgs := suiteArgs,
        extraArgs := extraArgs, extraEnv := extraEnv,
        verdict? := some finalVerdict.name, verdictReason? := finalReason?,
        wallNs := approxWall, peakMemBytes := o.candPeakMemBytes,
        pCoreShareBps? := o.candPCoreBps?, cases, skippedCases := ss.skippedCases }
    | none =>
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := false, suiteArgs := suiteArgs,
        extraArgs := extraArgs, extraEnv := extraEnv,
        verdict? := some finalVerdict.name, verdictReason? := finalReason?,
        metric? := if o.metric == .wall then none else some o.metric.asStr,
        wallNs := o.candMeanNs,
        medianWallNs? := o.candMedianWallNs?, minWallNs? := o.candMinWallNs?, iqrWallNs? := o.candIqrWallNs?,
        userNs? := o.candUserMeanNs?, sysNs? := o.candSysMeanNs?,
        peakMemBytes := o.candPeakMemBytes,
        instructions? := o.candInstMean?, cycles? := o.candCycMean?,
        pCoreShareBps? := o.candPCoreBps?, ipcX100? := o.candIpcX100?,
        minorFaults? := o.candMinFaults?, majorFaults? := o.candMajFaults?,
        volCtxSwitches? := o.candVolCtx?, involCtxSwitches? := o.candInvolCtx? }
  match ← saveBaseline anchor snap overwrite with
  | .ok dst  => return .ok (.saved name dst.toString)
  | .error e => return .error e

private def CompareOutcome.jsonObj (o : CompareOutcome) : Json :=
  Json.mkObj o.jsonFields

private def printCompareOutcome (o : CompareOutcome) (verbose : Bool := false) : IO Unit := do
  match o.verdict with
  | .parityMismatch =>
    let r := o.reason?.getD "stdout differs between baseline and candidate"
    IO.println s!"{o.headerPrefix} — Verdict: PARITY_MISMATCH ({r})"
  | _ =>
    let vLabel := match o.reason? with
      | some r => s!"{o.verdict.name} ({fmtVerdictReason r o.layoutFloorBps})"
      | none   => o.verdict.name
    IO.println s!"{o.headerPrefix} ({o.blocksUsed} {plural o.blocksUsed "block" "blocks"}, {o.looksEvaluated} {plural o.looksEvaluated "look" "looks"}) — Verdict: {vLabel}"
    match o.suiteSummary? with
    | some ss =>
      printSuiteSummary ss o.deltaCi? (showCerts := true) (verbose := verbose)
      IO.println s!"  Peak RSS: {fmtBytes o.basePeakMemBytes} -> {fmtBytes o.candPeakMemBytes} ({fmtPeakRssDelta o.basePeakMemBytes o.memDeltaBps})"
    | none =>
      let ciPart := match o.deltaCi? with
        | some (lo, hi) => s!"; 95% CI [{fmtDeltaBps lo}, {fmtDeltaBps hi}]"
        | none          => ""
      let userSysLine? := fmtPairUserSysLine? o.baseUserMeanNs? o.candUserMeanNs? o.baseSysMeanNs? o.candSysMeanNs?
      let lblW := if o.metric != .wall then 22 else if o.steadyState then 20 else if userSysLine?.isSome then 17 else 12
      if o.metric == .wall then
        let metricLbl := padRight (if o.steadyState then "Steady-state (mean):" else "Time (mean):") lblW
        IO.println s!"  {metricLbl} {fmtDurationNs o.baseMeanNs} -> {fmtDurationNs o.candMeanNs} ({fmtTimeDeltaWithFactor o.baseMeanNs o.deltaBps o.factor}{ciPart})"
      else
        let testedLbl := padRight s!"{o.metric.displayName} (mean):" lblW
        let baseRef := if o.baseMetricMean > 0 then o.baseMetricMean else o.baseMetricSum
        IO.println s!"  {testedLbl} {fmtMetricVal o.metric o.baseMetricMean} -> {fmtMetricVal o.metric o.candMetricMean} ({fmtMetricDeltaWithFactor o.metric baseRef o.deltaBps o.factor}{ciPart})"
        let wallLbl := padRight (if o.steadyState then "Steady-state (mean):" else "Time (mean):") lblW
        let wallDelta := relDeltaBps o.baseMeanNs o.candMeanNs
        let wallFac := speedupRatio o.baseMeanNs o.candMeanNs
        IO.println s!"  {wallLbl} {fmtDurationNs o.baseMeanNs} -> {fmtDurationNs o.candMeanNs} ({fmtTimeDeltaWithFactor o.baseMeanNs wallDelta wallFac})"
      if o.steadyState then
        IO.println s!"  {padRight "Startup (median):" lblW} {fmtDurationNs o.baseStartupNs} -> {fmtDurationNs o.candStartupNs}"
      IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes o.basePeakMemBytes} -> {fmtBytes o.candPeakMemBytes} ({fmtPeakRssDelta o.basePeakMemBytes o.memDeltaBps})"
      if let some usLine := userSysLine? then
        IO.println s!"  {padRight "User/Sys (mean):" lblW} {usLine}"
      if let some cpuLine := fmtPairCpuLine? o.baseInstMean? o.candInstMean? o.baseCycMean? o.candCycMean? o.baseIpcX100? o.candIpcX100? then
        IO.println s!"  {padRight "CPU (mean):" lblW} {cpuLine}"
      if let some osLine := fmtPairRusageLine? o.baseMinFaults? o.candMinFaults? o.baseMajFaults? o.candMajFaults? o.baseVolCtx? o.candVolCtx? o.baseInvolCtx? o.candInvolCtx? then
        IO.println s!"  {padRight "OS (median):" lblW} {osLine}"
      if o.steadyState && o.metric != .wall then
        IO.println s!"  Note: primary metric '{o.metric.asStr}' measures whole-process execution (not scoped to READY..DONE)"
    if let some note := o.jitBlocksNote? then
      IO.println s!"  Note: {note}"
    if let some w := o.pCoreWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := o.involCtxWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := o.pmuGapWarning? then
      IO.println s!"  Warning: {w}"

private def emitSingleCompareResult (o : CompareOutcome) (finalVerdict : Verdict)
    (finalReason? : Option String) (verifyOutcomes : Array VerifyOutcome)
    (saveOut? : Option SaveOutcome) (jsonMode verbose : Bool) : IO Unit := do
  if jsonMode then
    let body := o.jsonFields.filter fun (k, _) => k != "command" && k != "verdict" && k != "reason"
    let updatedFields :=
      [("command", Json.str "compare"), ("verdict", Json.str finalVerdict.name)] ++
      (if finalVerdict != o.verdict then [("perf_verdict", Json.str o.verdict.name)] else []) ++
      body ++
      (match finalReason? with | some r => [("reason", Json.str r)] | none => []) ++
      (if !verifyOutcomes.isEmpty then [("verify", Json.arr (verifyOutcomes.map verifyOutcomeToJson))] else []) ++
      saveOutcomeJsonFields saveOut?
    IO.println <| (Json.mkObj updatedFields).pretty
  else
    printCompareOutcome { o with verdict := finalVerdict, reason? := finalReason? } verbose
    printVerifyOutcomes verifyOutcomes
    if let some (.saved sn dst) := saveOut? then
      IO.println s!"  Saved baseline '{sn}' -> {dst}"

private def compareOutcomeToSummaryRow (o : CompareOutcome) : MultiCellSummaryRow :=
  let lbl := if o.cellLabel.isEmpty then o.headerPrefix else o.cellLabel
  let basePrim :=
    if o.metric == .wall then o.baseMeanNs
    else if o.baseMetricMean > 0 then o.baseMetricMean
    else o.baseMetricSum
  let candPrim :=
    if o.metric == .wall then o.candMeanNs
    else if o.candMetricMean > 0 then o.candMetricMean
    else o.candMetricSum
  { label := lbl
    group := o.benchGroup?.getD (deriveBenchGroup lbl)
    metric := o.metric
    isSuite := o.suiteSummary?.isSome
    verdict? := some o.verdict.name
    parityMismatch := o.verdict == .parityMismatch
    basePrimary := basePrim
    candPrimary := candPrim
    deltaBps := o.deltaBps
    factor := o.factor
    baseWallNs := o.baseMeanNs
    candWallNs := o.candMeanNs
    baseUserNs? := o.baseUserMeanNs?
    candUserNs? := o.candUserMeanNs?
    baseInst? := o.baseInstMean?
    candInst? := o.candInstMean?
    baseCyc? := o.baseCycMean?
    candCyc? := o.candCycMean?
    baseMinFaults? := o.baseMinFaults?
    candMinFaults? := o.candMinFaults?
    basePeakMem := o.basePeakMemBytes
    candPeakMem := o.candPeakMemBytes
    memDeltaBps := o.memDeltaBps }

private def resolveSingleCmdGitTarget (p : Parsed) (cfg : Config) (cmdStr : String)
    (anchorDir : String := ".") (quiet : Bool := false) (deferUvProvision : Bool := false)
    (extrasFlag? : Option MatrixExtrasOpt := none)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none) :
    IO (Except String CompareCell) := do
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let suiteFlag := p.hasFlag "suite"
  match ← resolveTemplateArgvSpecWithUvIO cmdStr [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
      cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir quiet deferUvProvision cfg.uvDefaults [] "" extrasFlag? cfg.vars with
  | .error e => return .error e
  | .ok (argv, rt) =>
    let (explicitJit?, isJit) ← detectUvRuntimeIsJit none rt.uvSpec? rt.label? rt.exe? argv anchorDir rt.jit?
    return .ok {
      benchId? := none, runtime? := rt.label?, extras? := extrasFlag?,
      input? := inputFlag?, runtimeExe? := rt.exe?, runtimeArgs := rt.args, runtimeEnv := rt.env,
      uvSpec? := rt.uvSpec?,
      argv, isJit, explicitJit?, suite := suiteFlag,
      minStackBytes := cfg.effectiveMinStackBytes none cliMinStackMb?,
      metric := cfg.effectiveMetric none cliMetric? (isSuite := suiteFlag),
      buildCmd? := cfg.buildCmd,
      buildTimeoutMs := cfg.effectiveBuildTimeoutMs none,
      buildEnv := cfg.env.toArray,
      env := rt.env
    }

private structure PairTelemetryAcc where
  count         : Nat := 0
  baseUsers     : Array Nat := #[]
  candUsers     : Array Nat := #[]
  baseSyss      : Array Nat := #[]
  candSyss      : Array Nat := #[]
  baseInsts     : Array Nat := #[]
  candInsts     : Array Nat := #[]
  baseCycs      : Array Nat := #[]
  candCycs      : Array Nat := #[]
  baseMinFlts   : Array Nat := #[]
  candMinFlts   : Array Nat := #[]
  baseMajFlts   : Array Nat := #[]
  candMajFlts   : Array Nat := #[]
  baseVolCsws   : Array Nat := #[]
  candVolCsws   : Array Nat := #[]
  baseInvolCsws : Array Nat := #[]
  candInvolCsws : Array Nat := #[]
  baseMems      : Array Nat := #[]
  candMems      : Array Nat := #[]
  baseStartups  : Array Nat := #[]
  candStartups  : Array Nat := #[]
  basePCores    : Array Nat := #[]
  candPCores    : Array Nat := #[]

private def PairTelemetryAcc.emptyWithCapacity (cap : Nat) : PairTelemetryAcc := {
  baseUsers := Array.emptyWithCapacity cap, candUsers := Array.emptyWithCapacity cap,
  baseSyss := Array.emptyWithCapacity cap, candSyss := Array.emptyWithCapacity cap,
  baseInsts := Array.emptyWithCapacity cap, candInsts := Array.emptyWithCapacity cap,
  baseCycs := Array.emptyWithCapacity cap, candCycs := Array.emptyWithCapacity cap,
  baseMinFlts := Array.emptyWithCapacity cap, candMinFlts := Array.emptyWithCapacity cap,
  baseMajFlts := Array.emptyWithCapacity cap, candMajFlts := Array.emptyWithCapacity cap,
  baseVolCsws := Array.emptyWithCapacity cap, candVolCsws := Array.emptyWithCapacity cap,
  baseInvolCsws := Array.emptyWithCapacity cap, candInvolCsws := Array.emptyWithCapacity cap,
  baseMems := Array.emptyWithCapacity cap, candMems := Array.emptyWithCapacity cap,
  baseStartups := Array.emptyWithCapacity cap, candStartups := Array.emptyWithCapacity cap,
  basePCores := Array.emptyWithCapacity cap, candPCores := Array.emptyWithCapacity cap
}

private def PairTelemetryAcc.push (a : PairTelemetryAcc) (resB resC : ExecResult)
    (useSteady : Bool) : PairTelemetryAcc :=
  let pushOpt (arr : Array Nat) (v? : Option Nat) : Array Nat :=
    match v? with | some v => arr.push v | none => arr
  { count := a.count + 1
    baseUsers := a.baseUsers.push resB.usage.userNs
    candUsers := a.candUsers.push resC.usage.userNs
    baseSyss := a.baseSyss.push resB.usage.sysNs
    candSyss := a.candSyss.push resC.usage.sysNs
    baseInsts := pushOpt a.baseInsts resB.usage.instructions
    candInsts := pushOpt a.candInsts resC.usage.instructions
    baseCycs := pushOpt a.baseCycs resB.usage.cycles
    candCycs := pushOpt a.candCycs resC.usage.cycles
    baseMinFlts := pushOpt a.baseMinFlts resB.usage.minorFaults
    candMinFlts := pushOpt a.candMinFlts resC.usage.minorFaults
    baseMajFlts := pushOpt a.baseMajFlts resB.usage.majorFaults
    candMajFlts := pushOpt a.candMajFlts resC.usage.majorFaults
    baseVolCsws := pushOpt a.baseVolCsws resB.usage.volCtxSwitches
    candVolCsws := pushOpt a.candVolCsws resC.usage.volCtxSwitches
    baseInvolCsws := pushOpt a.baseInvolCsws resB.usage.involCtxSwitches
    candInvolCsws := pushOpt a.candInvolCsws resC.usage.involCtxSwitches
    baseMems := a.baseMems.push resB.peakMemBytes
    candMems := a.candMems.push resC.peakMemBytes
    baseStartups := if useSteady then a.baseStartups.push ((resB.phaseTiming.map (·.startupNs)).getD 0) else a.baseStartups
    candStartups := if useSteady then a.candStartups.push ((resC.phaseTiming.map (·.startupNs)).getD 0) else a.candStartups
    basePCores := pushOpt a.basePCores resB.pCoreShareBps
    candPCores := pushOpt a.candPCores resC.pCoreShareBps }

private def PairTelemetryAcc.curPCores (a : PairTelemetryAcc) : Option Nat × Option Nat :=
  (if a.basePCores.isEmpty then none else some (meanNat a.basePCores),
   if a.candPCores.isEmpty then none else some (meanNat a.candPCores))

private structure PairTelemetryStats where
  baseUser?       : Option Nat
  candUser?       : Option Nat
  baseSys?        : Option Nat
  candSys?        : Option Nat
  baseInst?       : Option Nat
  candInst?       : Option Nat
  baseCyc?        : Option Nat
  candCyc?        : Option Nat
  baseIpcX100?    : Option Nat
  candIpcX100?    : Option Nat
  baseMinFaults?  : Option Nat
  candMinFaults?  : Option Nat
  baseMajFaults?  : Option Nat
  candMajFaults?  : Option Nat
  baseVolCtx?     : Option Nat
  candVolCtx?     : Option Nat
  baseInvolCtx?   : Option Nat
  candInvolCtx?   : Option Nat
  basePeakMem     : Nat
  candPeakMem     : Nat
  memDeltaBps     : Int
  baseStartupNs   : Nat
  candStartupNs   : Nat
  basePCore?      : Option Nat
  candPCore?      : Option Nat
  pCoreWarning?   : Option String
  involCtxWarn?   : Option String

private def PairTelemetryAcc.summarize (a : PairTelemetryAcc) (useMeanForCpu : Bool) : PairTelemetryStats :=
  let n := a.count
  let cpuAgg := if useMeanForCpu then meanNat else medianNat
  let optAll (agg : Array Nat → Nat) (xs : Array Nat) : Option Nat :=
    if n > 0 && xs.size == n then some (agg xs) else none
  let ratioIpc (insts cycs : Array Nat) : Option Nat :=
    if n > 0 && insts.size == n && cycs.size == n then
      let si := insts.foldl (· + ·) 0
      let sc := cycs.foldl (· + ·) 0
      if si > 0 && sc > 0 then some ((si * 100) / sc) else none
    else none
  let baseInvolCtx? := optAll medianNat a.baseInvolCsws
  let candInvolCtx? := optAll medianNat a.candInvolCsws
  let basePeakMem := medianNat a.baseMems
  let candPeakMem := medianNat a.candMems
  let (basePCore?, candPCore?) := a.curPCores
  { baseUser? := optAll cpuAgg a.baseUsers
    candUser? := optAll cpuAgg a.candUsers
    baseSys? := optAll cpuAgg a.baseSyss
    candSys? := optAll cpuAgg a.candSyss
    baseInst? := optAll cpuAgg a.baseInsts
    candInst? := optAll cpuAgg a.candInsts
    baseCyc? := optAll cpuAgg a.baseCycs
    candCyc? := optAll cpuAgg a.candCycs
    baseIpcX100? := ratioIpc a.baseInsts a.baseCycs
    candIpcX100? := ratioIpc a.candInsts a.candCycs
    baseMinFaults? := optAll medianNat a.baseMinFlts
    candMinFaults? := optAll medianNat a.candMinFlts
    baseMajFaults? := optAll medianNat a.baseMajFlts
    candMajFaults? := optAll medianNat a.candMajFlts
    baseVolCtx? := optAll medianNat a.baseVolCsws
    candVolCtx? := optAll medianNat a.candVolCsws
    baseInvolCtx?, candInvolCtx?, basePeakMem, candPeakMem,
    memDeltaBps := relDeltaBps basePeakMem candPeakMem,
    baseStartupNs := medianNat a.baseStartups,
    candStartupNs := medianNat a.candStartups,
    basePCore?, candPCore?,
    pCoreWarning? := pCoreSkewWarning? basePCore? candPCore?,
    involCtxWarn? := involCtxSkewWarning? baseInvolCtx? candInvolCtx? }

private def PairTelemetryStats.jsonFields (t : PairTelemetryStats) : List (String × Json) :=
  pairTelemetryJsonFields
    t.baseUser? t.candUser? t.baseSys? t.candSys?
    t.baseInst? t.candInst? t.baseCyc? t.candCyc? t.baseIpcX100? t.candIpcX100?
    t.baseMinFaults? t.candMinFaults? t.baseMajFaults? t.candMajFaults?
    t.baseVolCtx? t.candVolCtx? t.baseInvolCtx? t.candInvolCtx? t.involCtxWarn?

private def formatSuiteCasePCoreWarning? (basePCore? candPCore? : Option Nat)
    (skewedCases : Array (String × Nat × Nat)) (lowCase? : Option (String × Nat × String)) :
    Option String :=
  let baseWarn? := pCoreSkewWarning? basePCore? candPCore?
  let appendNote (note : String) : Option String :=
    match baseWarn? with
    | some w => some s!"{w}; {note}"
    | none   => some note
  if !skewedCases.isEmpty then
    let (scId, scB, scC) := skewedCases[0]!
    appendNote s!"per-case P-core skew on {skewedCases.size} {plural skewedCases.size "case" "cases"} (e.g. '{scId}': {fmtFixed2 scB}% -> {fmtFixed2 scC}%)"
  else match lowCase? with
    | some (cid, cp, side) =>
      appendNote s!"per-case E-core scheduling on '{cid}' ({side} P-core share {fmtFixed2 cp}%)"
    | none => baseWarn?

/-- Resolve effective `(uMax, minWin, jitBlocksNote?, jitJsonFields)` shared by plain and suite
    `compare` runs (including dynamic Wave-0 JIT upgrades). -/
private def resolveJitComparePlan (uMax0 minWin0 : Nat) (isJit uMaxExplicit minWinExplicit : Bool)
    (batchK : PosNat) : Nat × Nat × Option String × List (String × Json) :=
  let (uMax, minWin) := effectiveBlockParamsWithOverrides uMax0 minWin0 isJit uMaxExplicit minWinExplicit
  let note? : Option String :=
    if isJit && minWin < 32 then
      some s!"JIT benchmark using {uMax} blocks / min-win {minWin} (< 32 default JIT floor)"
    else none
  let fields : List (String × Json) :=
    (if isJit then [("jit", Json.bool true), ("min_win_blocks", toJson minWin)] else []) ++
    (match note? with | some note => [("jit_blocks_note", Json.str note)] | none => []) ++
    (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else [])
  (uMax, minWin, note?, fields)

/-- Aggregate per-case `(group, baseNs, candNs)` ratios into overall geomean, min/max factor,
    and per-group rollups (shared by `runPairedSuiteCompare` and `runPairedSuiteProbe`). -/
private structure SuiteRatioRollup where
  geoCount   : Nat
  overallGeo : Option Float
  minFac?    : Option Float
  maxFac?    : Option Float
  groups     : Array SuiteGroupSummary

private def computeSuiteRatioRollup (items : Array (String × Nat × Nat)) : SuiteRatioRollup := Id.run do
  let mut gmPairs : Array (Nat × Nat) := Array.emptyWithCapacity items.size
  let mut grpItems : Array (String × Nat × Nat) := Array.emptyWithCapacity items.size
  let mut minFac? : Option Float := none
  let mut maxFac? : Option Float := none
  for (grp, b, c) in items do
    if b > 0 && c > 0 then
      let fac := speedupRatio b c
      gmPairs := gmPairs.push (b, c)
      grpItems := grpItems.push (grp, b, c)
      minFac? := some (match minFac? with | some cur => min cur fac | none => fac)
      maxFac? := some (match maxFac? with | some cur => max cur fac | none => fac)
  return {
    geoCount := gmPairs.size,
    overallGeo := geoMeanFactor gmPairs.toList,
    minFac?, maxFac?,
    groups := computeGroupRollups grpItems
  }

private def runPairedCompare (cfg : Config) (p : Parsed) (uMax0 minWin0 : Nat)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (batchK : PosNat := PosNat.one)
    (runtime? : Option String := none) (isJit : Bool := false)
    (extraEnv : Array (String × String) := #[]) (timeoutMs : Nat := 120000)
    (runtimePair? : Option RuntimePairMeta := none)
    (extraEnvC? : Option (Array (String × String)) := none)
    (extras? : Option MatrixExtrasOpt := none)
    (minStackBytes : Nat := 0)
    (metric : CompareMetric := .wall)
    (uMaxExplicit : Bool := false) (minWinExplicit : Bool := false)
    (benchGroup? : Option String := none)
    (cellObj : CellObjectives := {})
    (sideOv : SideOverrides := {})
    (rtExeB? : Option String := none) (rtExeC? : Option String := none) :
    IO (Except String CompareOutcome) := do
  let (uMax, minWin, jitBlocksNote?, jitJsonFields) :=
    resolveJitComparePlan uMax0 minWin0 isJit uMaxExplicit minWinExplicit batchK
  let cliObj := parseCliObjectives p
  let ropeBps := (cliObj.ropeBps? <|> cellObj.ropeBps?).getD cfg.ropeBps
  let regBps := (cliObj.regBps? <|> cellObj.regBps?).getD cfg.regBps
  let floorBps := (cliObj.layoutFloorBps? <|> cellObj.layoutFloorBps?).getD cfg.layoutFloorBps
  let maxMemBps := (cliObj.maxMemRegBps? <|> cellObj.maxMemRegBps?).getD cfg.maxMemRegBps
  let memFloorBytes := (cliObj.memFloorBytes? <|> cellObj.memFloorBytes?).getD cfg.memFloorBytes
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras? sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" gitMeta? runtime? isJit runtimePair? extras? sideOv
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix

  let mkParityOutcome (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("metric", Json.str metric.asStr),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jitJsonFields
    { verdict := .parityMismatch, metric, blocksUsed, looksEvaluated := 0, deltaBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, benchGroup?, cellLabel, headerPrefix, jsonFields := fields }

  let progress ← ProgressReporter.create (isJsonMode p) headerPrefix
  try
  let plans := (buildLookPlan uMax minWin (batchK := batchK)).toArray
  let mut lookIdx : Nat := 0
  let mut earlyDec? : Option CompareDecision := none
  let mut lastEv : LookEval := default
  let mut basePrimary : Array Nat := Array.emptyWithCapacity uMax
  let mut candPrimary : Array Nat := Array.emptyWithCapacity uMax
  let mut baseNs : Array Nat := Array.emptyWithCapacity uMax
  let mut candNs : Array Nat := Array.emptyWithCapacity uMax
  let mut tel : PairTelemetryAcc := PairTelemetryAcc.emptyWithCapacity uMax

  let pe ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC? rtExeB? rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  -- Discard randomized warmup pair(s) so OS page cache, .pyc bytecode cache, Gatekeeper, and CPU
  -- boost state stabilize symmetrically. Cross-invocation JIT variance is guarded by `minWin >= 32`;
  -- extra process-level warmup pairs run only on fast (< 500 ms) full-process JIT workloads.
  let (warmB0, warmC0) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes unsetB unsetC with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB0 warmC0 then
    return .ok (mkParityOutcome reason 0)
  let useSteady ← match checkTimingModeParity none warmB0 warmC0 with
    | .ok s         => pure s
    | .error reason => return .ok (mkParityOutcome reason 0)
  if (extractMetricSample metric warmB0).isNone || (extractMetricSample metric warmC0).isNone then
    return .error (metricUnavailableError metric)
  if isJit && !useSteady && max warmB0.wallNs warmC0.wallNs < 500000000 then
    for _ in 0...<2 do
      let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes unsetB unsetC with
        | .ok pair => pure pair
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmB warmC then
        return .ok (mkParityOutcome reason 0)
      if let .error reason := checkTimingModeParity (some useSteady) warmB warmC then
        return .ok (mkParityOutcome reason 0)

  let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
  for blk in 0...<uMax do
    let runOneBlock : IO (Except String (Except String (ExecResult × ExecResult))) := do
      match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC timeoutMs minStackBytes unsetB unsetC with
      | .error e => return .error e
      | .ok (resB, resC) =>
        if let .error reason := checkStdoutParity resB resC then
          return .ok (.error reason)
        if let .error reason := checkTimingModeParity (some useSteady) resB resC then
          return .ok (.error reason)
        return .ok (.ok (resB, resC))
    let mut pairRes ← match ← runOneBlock with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn (baseNs.size + 1))
      | .ok (.ok pr)     => pure pr
    if metric.isECoreSensitive && eCoreRetriesLeft > 0 && isECoreDip pairRes.1.pCoreShareBps pairRes.2.pCoreShareBps then
      eCoreRetriesLeft := eCoreRetriesLeft - 1
      progress.note s!"block {blk + 1}/{uMax} (retrying E-core dip)..."
      match ← runOneBlock with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn (baseNs.size + 1))
      | .ok (.ok pr2)    =>
        if isBetterPCorePair pairRes.1.pCoreShareBps pairRes.2.pCoreShareBps pr2.1.pCoreShareBps pr2.2.pCoreShareBps then
          pairRes := pr2
    let (resB, resC) := pairRes
    let (some bPrim, some cPrim) := (extractMetricSample metric resB, extractMetricSample metric resC)
      | return .error (metricUnavailableError metric)
    basePrimary := basePrimary.push bPrim
    candPrimary := candPrimary.push cPrim
    baseNs := baseNs.push resB.effectiveWallNs
    candNs := candNs.push resC.effectiveWallNs
    tel := tel.push resB resC useSteady
    progress.block (blk + 1) uMax

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if basePrimary.size >= plan.u then
        let ev := evalLook basePrimary.toList candPrimary.toList plan ropeBps regBps
        lastEv := ev
        lookIdx := lookIdx + 1
        let (curBasePCore?, curCandPCore?) := tel.curPCores
        if !metric.isECoreSensitive || !hasPersistentECoreSkew curBasePCore? curCandPCore? then
          if let some v := earlyStopVerdict ev minWin floorBps then
            earlyDec? := some {
              verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := lookIdx,
              deltaBps := ev.deltaBps, rhoCorr := ev.rhoCorr,
              dfEff := ev.dfEff, driftBlocked := ev.driftBlocked
            }
            break

  let dec0 := match earlyDec? with
    | some d => d
    | none   => finalizeDecision lastEv lookIdx minWin floorBps
  let basePrimSum : Nat := basePrimary.foldl (· + ·) 0
  let candPrimSum : Nat := candPrimary.foldl (· + ·) 0
  let baseMeanNs := meanNat baseNs
  let candMeanNs := meanNat candNs
  let baseMetricMean := meanNat basePrimary
  let candMetricMean := meanNat candPrimary
  let factor : Float := speedupRatio basePrimSum candPrimSum
  let deltaCi? :=
    if dec0.driftBlocked || dec0.dfEff.isNone then none
    else deltaCi95Bps basePrimary.toList candPrimary.toList
  let ts := tel.summarize (useMeanForCpu := true)
  let pmuGapWarn? := taskScopedPmuWarning? metric ts.baseUser? ts.candUser? ts.baseCyc? ts.candCyc?
  let eCoreChecked := applyECoreGateForMetric metric dec0.verdict ts.basePCore? ts.candPCore?
  let verdict := applyMemoryGate eCoreChecked ts.basePeakMem ts.candPeakMem maxMemBps memFloorBytes
  let reasonOpt : Option String := verdictReason? verdict
  let steadyJsonFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", Json.str "steady_state"),
       ("base_startup_ns", toJson ts.baseStartupNs), ("cand_startup_ns", toJson ts.candStartupNs)]
    else []
  let pCoreFields := pCoreJsonFields ts.basePCore? ts.candPCore? ts.pCoreWarning?
  let pmuWarnFields : List (String × Json) := match pmuGapWarn? with
    | some w => [("pmu_warning", Json.str w)]
    | none   => []
  let metricJsonFields : List (String × Json) :=
    [("metric", Json.str metric.asStr)] ++
    (if metric != .wall then
       [("base_metric_mean", toJson baseMetricMean), ("cand_metric_mean", toJson candMetricMean)] ++
       (if useSteady then [("metric_scope", Json.str "whole_process")] else [])
     else [])
  let ciJsonFields : List (String × Json) := match deltaCi? with
    | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
    | none          => []
  let baseFields : List (String × Json) := [
    ("command", "compare"), ("verdict", verdict.name),
    ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
    ("base_mean_ns", baseMeanNs), ("cand_mean_ns", candMeanNs),
    ("delta_bps", dec0.deltaBps), ("factor", jsonFloat factor),
    ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
    ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
    ("drift_blocked", dec0.driftBlocked),
    ("base_peak_mem_bytes", ts.basePeakMem), ("cand_peak_mem_bytes", ts.candPeakMem), ("mem_delta_bps", ts.memDeltaBps)
  ]
  let fields := baseFields ++ metricJsonFields ++ ciJsonFields ++ ts.jsonFields ++ pmuWarnFields ++ pCoreFields ++ gitJsonFields ++ jitJsonFields ++ steadyJsonFields ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, metric, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    deltaBps := dec0.deltaBps, factor, layoutFloorBps := floorBps, baseMeanNs, candMeanNs,
    baseMetricMean, candMetricMean, baseMetricSum := basePrimSum, candMetricSum := candPrimSum,
    candMedianWallNs? := some (medianNat candNs), candMinWallNs? := some (minNat candNs),
    candIqrWallNs? := some (iqrNat candNs),
    baseUserMeanNs? := ts.baseUser?, candUserMeanNs? := ts.candUser?,
    baseSysMeanNs? := ts.baseSys?, candSysMeanNs? := ts.candSys?,
    baseInstMean? := ts.baseInst?, candInstMean? := ts.candInst?,
    baseCycMean? := ts.baseCyc?, candCycMean? := ts.candCyc?,
    baseIpcX100? := ts.baseIpcX100?, candIpcX100? := ts.candIpcX100?,
    baseMinFaults? := ts.baseMinFaults?, candMinFaults? := ts.candMinFaults?,
    baseMajFaults? := ts.baseMajFaults?, candMajFaults? := ts.candMajFaults?,
    baseVolCtx? := ts.baseVolCtx?, candVolCtx? := ts.candVolCtx?,
    baseInvolCtx? := ts.baseInvolCtx?, candInvolCtx? := ts.candInvolCtx?,
    candPCoreBps? := ts.candPCore?,
    driftBlocked := dec0.driftBlocked, insufficientDf := dec0.dfEff.isNone,
    deltaCi?,
    basePeakMemBytes := ts.basePeakMem, candPeakMemBytes := ts.candPeakMem,
    memDeltaBps := ts.memDeltaBps, steadyState := useSteady,
    baseStartupNs := ts.baseStartupNs, candStartupNs := ts.candStartupNs,
    pCoreWarning? := ts.pCoreWarning?, involCtxWarning? := ts.involCtxWarn?,
    pmuGapWarning? := pmuGapWarn?, jitBlocksNote?,
    reason? := reasonOpt, benchGroup?, cellLabel, headerPrefix, jsonFields := fields
  }
  finally
    progress.finish

/-- Paired A/B comparison for a multi-case suite (`suite = true` / `--suite`). Each paired block runs
    as an independent fresh `(base, cand)` Worker Protocol v1 wave with shared random `MEL_SUITE_SEED`,
    concurrent per-case warmup, optional pre-measurement `gc`, and randomized interleaved hot rounds. -/
private structure SuiteWaveSample where
  baseActive          : Array SuiteCaseSample
  candActive          : Array SuiteCaseSample
  baseMem             : Nat
  candMem             : Nat
  basePCore?          : Option Nat
  candPCore?          : Option Nat
  baseCasePCoreDeltas : Array (Option (Nat × Nat))
  candCasePCoreDeltas : Array (Option (Nat × Nat))

private def runPairedSuiteCompare (cfg : Config) (p : Parsed) (uMax0 minWin0 : Nat)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (batchK : PosNat := PosNat.one)
    (runtime? : Option String := none) (isJitB : Bool := false)
    (extraEnv : Array (String × String) := #[]) (filter? : Option String := none)
    (timeoutMs : Nat := 300000)
    (runtimePair? : Option RuntimePairMeta := none)
    (isJitC : Bool := isJitB)
    (extraEnvC? : Option (Array (String × String)) := none)
    (extras? : Option MatrixExtrasOpt := none)
    (minStackBytes : Nat := 0)
    (uMaxExplicit : Bool := false) (minWinExplicit : Bool := false)
    (benchGroup? : Option String := none)
    (explicitJitB? : Option Bool := none) (explicitJitC? : Option Bool := explicitJitB?)
    (seedEnvKeys? : Option (Array String) := none)
    (cellObj : CellObjectives := {})
    (sideOv : SideOverrides := {})
    (rtExeB? : Option String := none) (rtExeC? : Option String := none) :
    IO (Except String CompareOutcome) := do
  let isJit0 := isJitB || isJitC
  let cliObj := parseCliObjectives p
  let ropeBps := (cliObj.ropeBps? <|> cellObj.ropeBps?).getD cfg.ropeBps
  let regBps := (cliObj.regBps? <|> cellObj.regBps?).getD cfg.regBps
  let floorBps := (cliObj.layoutFloorBps? <|> cellObj.layoutFloorBps?).getD cfg.layoutFloorBps
  let maxMemBps := (cliObj.maxMemRegBps? <|> cellObj.maxMemRegBps?).getD cfg.maxMemRegBps
  let memFloorBytes := (cliObj.memFloorBytes? <|> cellObj.memFloorBytes?).getD cfg.memFloorBytes
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras? sideOv
  let (hp0, bt0, ct0) := makePairTags "Compare" gitMeta? runtime? isJit0 runtimePair? extras? sideOv
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD hp0

  let mkParityOutcome (hdr : String) (jFields : List (String × Json)) (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jFields
    { verdict := .parityMismatch, blocksUsed, looksEvaluated := 0, deltaBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, benchGroup?, cellLabel, headerPrefix := hdr, jsonFields := fields }

  let allowSkipInt := runtimePair?.isSome
  let progress ← ProgressReporter.create (isJsonMode p) hp0
  try
  let pe ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC? rtExeB? rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  do
    let mut effIsJitB := isJitB
    let mut effIsJitC := isJitC
    let mut isJit := isJit0
    let (uInit, mwInit, noteInit, jFieldsInit) :=
      resolveJitComparePlan uMax0 minWin0 isJit uMaxExplicit minWinExplicit batchK
    let mut uMax := uInit
    let mut minWin := mwInit
    let mut jitBlocksNote? := noteInit
    let mut jitJsonFields := jFieldsInit
    let mut headerPrefix := hp0
    let mut baseTag := bt0
    let mut candTag := ct0
    -- Initialize calibration, template, and independent aggregate weights in a separate Wave 0
    -- so all `uMax` measured waves run with symmetric parallel warmup and independent weights.
    progress.note "calibrating..."
    let calSubProg (done tot : Nat) : IO Unit :=
      if tot >= 10 then progress.note s!"calibrating (case {done}/{tot})" else pure ()
    let cal ← match ← calibratePairedSuiteWave argvB cwdB envB baseTag argvC cwdC envC candTag
        filter? timeoutMs effIsJitB calSubProg effIsJitC allowSkipInt minStackBytes
        explicitJitB? explicitJitC? seedEnvKeys? seedEnvKeys? unsetB unsetC with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn 0)
      | .ok (.ok cal)    => pure cal
    let waveCal? : Option SuiteWaveCal := some cal
    let warmSuiteB : SuiteRunResult := cal.template
    let baseAct0 : Array SuiteCaseSample := cal.template.cases.filter (·.isActive)
    let skipped0 : Array SuiteCaseSample := cal.skipped
    let weightBaseNs : Array Nat := cal.weightBaseNs
    -- Upgrade JIT block/look plans dynamically when a worker self-reports `runtime.jit = true`.
    effIsJitB := cal.effIsJitB
    effIsJitC := cal.effIsJitC
    let newIsJit := effIsJitB || effIsJitC
    if newIsJit != isJit then
      isJit := newIsJit
      let (u2, mw2, note2, jFields2) :=
        resolveJitComparePlan uMax0 minWin0 isJit uMaxExplicit minWinExplicit batchK
      uMax := u2; minWin := mw2; jitBlocksNote? := note2; jitJsonFields := jFields2
      let (hp2, bt2, ct2) := makePairTags "Compare" gitMeta? runtime? isJit runtimePair? extras? sideOv
      headerPrefix := hp2; baseTag := bt2; candTag := ct2
      progress.setLabel hp2

    let m := baseAct0.size
    let weights := suiteCaseWeights weightBaseNs
    let (aggPlans, casePlans) : Array LookPlan × Array LookPlan :=
      if m <= 1 then
        let ps := (buildLookPlan uMax minWin (batchK := batchK)).toArray
        (ps, ps)
      else
        let (aPs, cPs) := buildSuiteLookPlan uMax minWin (batchK := batchK)
        (aPs.toArray, cPs.toArray)

    let mut baseCaseNs : Array (Array Nat) := Array.replicate m (Array.emptyWithCapacity uMax)
    let mut candCaseNs : Array (Array Nat) := Array.replicate m (Array.emptyWithCapacity uMax)
    let mut lastBaseDiag : Array (Option DiagnosticsEntries) := baseAct0.map (·.diagnostics?)
    let mut lastCandDiag : Array (Option DiagnosticsEntries) := Array.replicate m none
    let mut baseCaseCyc : Array Nat := Array.replicate m 0
    let mut baseCasePCyc : Array Nat := Array.replicate m 0
    let mut candCaseCyc : Array Nat := Array.replicate m 0
    let mut candCasePCyc : Array Nat := Array.replicate m 0
    let mut aggBaseNs : Array Nat := Array.emptyWithCapacity uMax
    let mut aggCandNs : Array Nat := Array.emptyWithCapacity uMax
    let mut baseMems : Array Nat := Array.emptyWithCapacity uMax
    let mut candMems : Array Nat := Array.emptyWithCapacity uMax
    let mut basePCores : Array Nat := Array.emptyWithCapacity uMax
    let mut candPCores : Array Nat := Array.emptyWithCapacity uMax
    let mut lookIdx : Nat := 0
    let mut earlyDec? : Option CompareDecision := none
    let mut lastAggEv : LookEval := default
    let mut lastCaseEvals : Array SuiteCaseEval := #[]

    -- Accumulate raw per-case (cycles, pCoreCycles) deltas across waves before dividing so fast
    -- P-core waves are never dropped while slower E-core waves are kept (zero selection bias).
    let findSkewedCases (bCycArr bPCycArr cCycArr cPCycArr : Array Nat) : Array (String × Nat × Nat) := Id.run do
      let mut out : Array (String × Nat × Nat) := #[]
      for i in 0...<m do
        let bC := bCycArr[i]!; let cC := cCycArr[i]!
        if bC >= 20000000 && cC >= 20000000 then
          let bp := min 10000 ((bPCycArr[i]! * 10000) / bC)
          let cp := min 10000 ((cPCycArr[i]! * 10000) / cC)
          if hasPersistentECoreSkew (some bp) (some cp) then
            out := out.push (baseAct0[i]!.id, bp, cp)
      return out

    progress.resetBlockClock
    let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
    for blk in 0...<uMax do
      let runOneWave : IO (Except String (Except String SuiteWaveSample)) := do
        let subProg (done tot : Nat) : IO Unit :=
          if tot >= 10 then progress.note s!"block {blk + 1}/{uMax} (case {done}/{tot})" else pure ()
        match ← runPairedSuiteWave argvB cwdB envB baseTag argvC cwdC envC candTag
            filter? timeoutMs effIsJitB waveCal? none subProg effIsJitC allowSkipInt minStackBytes
            explicitJitB? explicitJitC? seedEnvKeys? seedEnvKeys? unsetB unsetC with
        | .error e         => return .error e
        | .ok (.error rsn) => return .ok (.error rsn)
        | .ok (.ok w)      =>
          match checkSuitePairParity w.baseSuite w.candSuite (some warmSuiteB) allowSkipInt with
          | .error rsn          => return .ok (.error rsn)
          | .ok (bAct, cAct, _) =>
            return .ok (.ok {
              baseActive := bAct, candActive := cAct,
              baseMem := w.baseMem, candMem := w.candMem,
              basePCore? := w.basePCore, candPCore? := w.candPCore,
              baseCasePCoreDeltas := w.baseCasePCoreDeltas, candCasePCoreDeltas := w.candCasePCoreDeltas
            })
      let mut wave ← match ← runOneWave with
        | .error e         => return .error e
        | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn (blk + 1))
        | .ok (.ok w)      => pure w
      -- Retry transiently E-core-contaminated or asymmetric waves (whole-wave OR single-case dip,
      -- including `(0%, 0%)` cases inside a normal P-core-active wave, up to `max 2 (uMax / 4)`
      -- retries), keeping the retry ONLY if it strictly improves P-core cleanliness without
      -- dropping telemetry or introducing asymmetry.
      let wavePCoreActive := wave.basePCore?.any (· > 500) || wave.candPCore?.any (· > 500)
      let dips1 := waveCaseDipCount wave.baseCasePCoreDeltas wave.candCasePCoreDeltas wavePCoreActive
      if eCoreRetriesLeft > 0 && (isECoreDip wave.basePCore? wave.candPCore? || dips1 > 0) then
        eCoreRetriesLeft := eCoreRetriesLeft - 1
        progress.note s!"block {blk + 1}/{uMax} (retrying E-core dip)..."
        match ← runOneWave with
        | .error e         => return .error e
        | .ok (.error rsn) => return .ok (mkParityOutcome headerPrefix jitJsonFields rsn (blk + 1))
        | .ok (.ok w2)     =>
          if shouldAcceptRetryWave wave.basePCore? wave.candPCore? wave.baseCasePCoreDeltas wave.candCasePCoreDeltas
              w2.basePCore? w2.candPCore? w2.baseCasePCoreDeltas w2.candCasePCoreDeltas then
            wave := w2
      let bAct := wave.baseActive
      let cAct := wave.candActive
      let bMem := wave.baseMem
      let cMem := wave.candMem
      let bPCore := wave.basePCore?
      let cPCore := wave.candPCore?
      let bCaseDeltas := wave.baseCasePCoreDeltas
      let cCaseDeltas := wave.candCasePCoreDeltas
      let bRow := bAct.map (·.totalNs)
      let cRow := cAct.map (·.totalNs)
      for i in 0...<m do
        baseCaseNs := baseCaseNs.modify i (·.push bRow[i]!)
        candCaseNs := candCaseNs.modify i (·.push cRow[i]!)
        lastBaseDiag := lastBaseDiag.set! i bAct[i]!.diagnostics?
        lastCandDiag := lastCandDiag.set! i cAct[i]!.diagnostics?
        if let some (dC, dP) := bCaseDeltas[i]?.join then
          baseCaseCyc := baseCaseCyc.modify i (· + dC)
          baseCasePCyc := baseCasePCyc.modify i (· + dP)
        if let some (dC, dP) := cCaseDeltas[i]?.join then
          candCaseCyc := candCaseCyc.modify i (· + dC)
          candCasePCyc := candCasePCyc.modify i (· + dP)
      let (bAgg, cAgg) := if m == 1 then (bRow[0]!, cRow[0]!) else normalizeSuiteBlock bRow cRow weights
      aggBaseNs := aggBaseNs.push bAgg
      aggCandNs := aggCandNs.push cAgg
      baseMems := baseMems.push bMem
      candMems := candMems.push cMem
      if let some bp := bPCore then basePCores := basePCores.push bp
      if let some cp := cPCore then candPCores := candPCores.push cp
      progress.block (blk + 1) uMax

      if lookIdx < aggPlans.size then
        let aPlan := aggPlans[lookIdx]!
        if aggBaseNs.size >= aPlan.u then
          let aggEv := evalLook aggBaseNs.toList aggCandNs.toList aPlan ropeBps regBps
          lastAggEv := aggEv
          let curBasePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
          let curCandPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
          let skewedNow :=
            hasPersistentECoreSkew curBasePCore? curCandPCore? ||
            !(findSkewedCases baseCaseCyc baseCasePCyc candCaseCyc candCasePCyc).isEmpty
          if m == 1 then
            lookIdx := lookIdx + 1
            if !skewedNow then
              if let some v := earlyStopVerdict aggEv minWin floorBps then
                earlyDec? := some {
                  verdict := v, blocksUsed := aggEv.blocksUsed, looksEvaluated := lookIdx,
                  deltaBps := aggEv.deltaBps, rhoCorr := aggEv.rhoCorr,
                  dfEff := aggEv.dfEff, driftBlocked := aggEv.driftBlocked
                }
                break
          else
            let cPlan := casePlans[lookIdx]!
            let cEvals := evalSuiteCasesHolm (baseCaseNs.map Array.toList) (candCaseNs.map Array.toList)
              cPlan ropeBps regBps
            lastCaseEvals := cEvals
            lookIdx := lookIdx + 1
            if !skewedNow then
              if let some v := suiteEarlyStopVerdict aggEv cEvals minWin regBps floorBps then
                earlyDec? := some {
                  verdict := v, blocksUsed := aggEv.blocksUsed, looksEvaluated := lookIdx,
                  deltaBps := aggEv.deltaBps, rhoCorr := aggEv.rhoCorr,
                  dfEff := aggEv.dfEff, driftBlocked := suiteHasDrift aggEv cEvals
                }
                break

    let dec0 := match earlyDec? with
      | some d => d
      | none   =>
        if m == 1 then finalizeDecision lastAggEv lookIdx minWin floorBps
        else finalizeSuiteDecision lastAggEv lastCaseEvals lookIdx minWin ropeBps floorBps
    let aggCi? :=
      if lastAggEv.driftBlocked || lastAggEv.dfEff.isNone then none
      else deltaCi95Bps aggBaseNs.toList aggCandNs.toList
    let aggBaseSum : Nat := aggBaseNs.foldl (· + ·) 0
    let aggCandSum : Nat := aggCandNs.foldl (· + ·) 0
    let aggFactor? : Option Float :=
      let f := speedupRatio aggBaseSum aggCandSum
      if f > 0.0 then some f else none

    let mut caseReports : Array SuiteCaseReport := Array.emptyWithCapacity m
    let mut ratioItems : Array (String × Nat × Nat) := Array.emptyWithCapacity m
    for i in 0...<m do
      let metaCase := baseAct0[i]!
      let bArr := baseCaseNs[i]!
      let cArr := candCaseNs[i]!
      let bSum : Nat := bArr.foldl (· + ·) 0
      let cSum : Nat := cArr.foldl (· + ·) 0
      let iters := max 1 metaCase.iters
      let denom := max 1 (bArr.size * iters)
      let bPerIter := bSum / denom
      let cPerIter := cSum / denom
      let bMedPerIter := medianNat bArr / iters
      let cMedPerIter := medianNat cArr / iters
      let bIqrPerIter := iqrNat bArr / iters
      let cIqrPerIter := iqrNat cArr / iters
      let bMinPerIter := minNat bArr / iters
      let cMinPerIter := minNat cArr / iters
      let fac := speedupRatio bSum cSum
      ratioItems := ratioItems.push (metaCase.group, bSum, cSum)
      let (dBps, rhoCorr?, dfEff?, winCert, regCert, regWarn, cDrift) :=
        if m == 1 then
          (dec0.deltaBps, some (ratToFloat dec0.rhoCorr), dec0.dfEff,
           dec0.verdict == .dominantWin || dec0.verdict == .provisionalWin,
           dec0.verdict == .regression, false, dec0.driftBlocked)
        else
          let ce := lastCaseEvals[i]!
          (ce.deltaBps, some (ratToFloat ce.rhoCorr), ce.dfEff,
           ce.winCert, ce.regCert, ce.regWarn, ce.driftBlocked)
      let cCi? := if cDrift || dfEff?.isNone then none else deltaCi95Bps bArr.toList cArr.toList
      let singleIters? := waveCal?.bind fun wc => wc.singleRoundActive[i]?.map (·.iters)
      caseReports := caseReports.push {
        id := metaCase.id, group := metaCase.group, iters, singleRoundIters? := singleIters?,
        parity? := metaCase.parity, extraInfo? := metaCase.extraInfo,
        baseDiagnostics? := lastBaseDiag[i]!, candDiagnostics? := lastCandDiag[i]!,
        basePerIterNs := bPerIter, candPerIterNs := cPerIter,
        baseMedianPerIterNs? := some bMedPerIter, candMedianPerIterNs? := some cMedPerIter,
        baseIqrPerIterNs? := some bIqrPerIter, candIqrPerIterNs? := some cIqrPerIter,
        baseMinPerIterNs? := some bMinPerIter, candMinPerIterNs? := some cMinPerIter,
        deltaBps := dBps, factor := fac, ci95? := cCi?,
        rhoCorr? := rhoCorr?, dfEff? := dfEff?,
        winCert, regCert, regWarn, driftBlocked := cDrift
      }

    let rollup := computeSuiteRatioRollup ratioItems
    let overallGeo? := rollup.overallGeo
    let groups := rollup.groups
    let minFac? := rollup.minFac?
    let maxFac? := rollup.maxFac?
    let skippedTriples := skipped0.map fun s => (s.id, s.group, s.skipped.getD "skipped")
    let medBMem := medianNat baseMems
    let medCMem := medianNat candMems
    let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
    let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
    let skewedCases := findSkewedCases baseCaseCyc baseCasePCyc candCaseCyc candCasePCyc
    let candCaseDeltas : Array (Option (Nat × Nat)) :=
      (Array.range m).map fun i => some (candCaseCyc[i]!, candCasePCyc[i]!)
    let candMinCasePCore? : Option (String × Nat) :=
      findWorstLowPCoreCase (baseAct0.map (·.id)) candCaseDeltas 2000000
    let pCoreWarn? := formatSuiteCasePCoreWarning? basePCore? candPCore? skewedCases
      (candMinCasePCore?.map fun (cid, cp) => (cid, cp, "candidate"))
    let memDeltaBps : Int := relDeltaBps medBMem medCMem
    -- Do not let an unrelated skewed case silence a clean per-case Holm-certified REGRESSION.
    let hasCleanCaseReg : Bool :=
      m >= 2 && (List.range m).any fun i =>
        match lastCaseEvals[i]? with
        | some ce =>
          if !ce.regCert then false
          else
            let bC := baseCaseCyc[i]!; let cC := candCaseCyc[i]!
            if bC >= 20000000 && cC >= 20000000 then
              let bp := min 10000 ((baseCasePCyc[i]! * 10000) / bC)
              let cp := min 10000 ((candCasePCyc[i]! * 10000) / cC)
              !hasCandDisadvantagedECoreSkew (some bp) (some cp)
            else !hasCandDisadvantagedECoreSkew basePCore? candPCore?
        | none => false
    let verdict0 :=
      if dec0.verdict == .regression && hasCleanCaseReg then .regression
      else applyECoreGate dec0.verdict basePCore? candPCore?
    let eCoreVerdict :=
      if verdict0 == .regression && hasCleanCaseReg then .regression
      else skewedCases.foldl (fun acc (_, scB, scC) => applyECoreGate acc (some scB) (some scC)) verdict0
    let verdict := applyMemoryGate eCoreVerdict medBMem medCMem maxMemBps memFloorBytes
    let suiteUntest? := if m == 1 then none else suiteUntestableReason? lastAggEv lastCaseEvals
    let suiteDriftFlag := dec0.driftBlocked || suiteUntest? == some "differential_drift"
    let suiteInsuffDf := (if m == 1 then dec0.dfEff.isNone else suiteUntest? == some "insufficient_df_eff")
    let earlyWinStop := m >= 2 && earlyDec?.isSome && dec0.verdict == .dominantWin && dec0.blocksUsed < uMax
    let aggBaseMeanNs := if aggBaseSum > 0 then max 1 (meanNat aggBaseNs) else 0
    let aggCandMeanNs := if aggCandSum > 0 then max 1 (meanNat aggCandNs) else 0
    let suiteSummary : SuiteSummaryDisplay := {
      activeCount := m, geoCount := rollup.geoCount, skippedCases := skippedTriples,
      overallGeoFactor := overallGeo?, minFactor := minFac?, maxFactor := maxFac?,
      groups, cases := caseReports, aggBaseNs := aggBaseMeanNs,
      aggDeltaBps? := some dec0.deltaBps, aggFactor?, earlyWinStop
    }
    let reasonOpt : Option String := verdictReason? verdict
    let ciJsonFields : List (String × Json) := match aggCi? with
      | some (lo, hi) => [("delta_ci_low_bps", toJson lo), ("delta_ci_high_bps", toJson hi)]
      | none          => []
    let geoJsonFields : List (String × Json) := match overallGeo? with
      | some gm =>
        let geoDelta := if m == 1 then dec0.deltaBps else factorToDeltaBps gm
        [("overall_geo_mean_factor", jsonFloat gm),
         ("overall_geo_mean_delta_bps", toJson geoDelta)]
      | none    => []
    let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
    let baseFields : List (String × Json) := [
      ("command", "compare"), ("suite_mode", Json.bool true), ("verdict", verdict.name),
      ("blocks_used", dec0.blocksUsed), ("looks_evaluated", dec0.looksEvaluated),
      ("early_win_stop", Json.bool earlyWinStop),
      ("active_cases", toJson m), ("delta_bps", dec0.deltaBps),
      ("factor", jsonFloat (aggFactor?.getD 0.0)),
      ("rho_corr", jsonFloat (ratToFloat dec0.rhoCorr)),
      ("df_eff", match dec0.dfEff with | some d => toJson d | none => Json.null),
      ("drift_blocked", dec0.driftBlocked),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("groups", Json.arr (groups.map suiteGroupToJson)),
      ("cases", Json.arr (caseReports.map (suiteCaseReportToJson · true)))
    ]
    let fields := baseFields ++ geoJsonFields ++ ciJsonFields ++
      pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields ++ jitJsonFields ++
      (if !skippedJson.isEmpty then [("skipped", Json.arr skippedJson)] else []) ++
      (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
    return .ok {
      verdict, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
      deltaBps := dec0.deltaBps, factor := aggFactor?.getD 0.0, layoutFloorBps := floorBps,
      baseMeanNs := aggBaseMeanNs, candMeanNs := aggCandMeanNs, deltaCi? := aggCi?,
      candPCoreBps? := candPCore?, candMinCasePCore?,
      driftBlocked := suiteDriftFlag, insufficientDf := suiteInsuffDf,
      basePeakMemBytes := medBMem, candPeakMemBytes := medCMem,
      memDeltaBps, pCoreWarning? := pCoreWarn?, jitBlocksNote?, suiteSummary? := some suiteSummary,
      reason? := reasonOpt, benchGroup?, cellLabel, headerPrefix, jsonFields := fields
    }
  finally
    progress.finish

private structure ResolvedRuntimePair where
  cfg                  : Config
  anchorDir            : String
  cwd                  : String
  preflightDir         : String := "."
  benchId?             : Option String
  benchGroup?          : Option String := none
  input?               : Option String := none
  baseRt?              : Option String := none
  candRt?              : Option String := none
  baseExtras?          : Option MatrixExtrasOpt := none
  candExtras?          : Option MatrixExtrasOpt := none
  baseExe?             : Option String := none
  baseRawExe?          : Option String := none
  baseUvSpec?          : Option UvRuntimeSpec := none
  candExe?             : Option String := none
  candRawExe?          : Option String := none
  candUvSpec?          : Option UvRuntimeSpec := none
  candRuntimeArgs      : Array String := #[]
  candRuntimeEnv       : Array (String × String) := #[]
  candRuntimeSpec?     : Option String := none
  argvB                : Array String
  argvC                : Array String
  baseArgsToks         : Array String := #[]
  candArgsToks         : Array String := #[]
  sideOv               : SideOverrides := {}
  suite                : Bool := false
  seedEnv?             : Option (Array String) := none
  filter?              : Option String := none
  isJitB               : Bool
  isJitC               : Bool
  explicitJitB?        : Option Bool := none
  explicitJitC?        : Option Bool := none
  envB                 : Array (String × String)
  unsetB               : Array String := #[]
  envC                 : Array (String × String)
  unsetC               : Array String := #[]
  timeoutMs            : Nat
  minStackBytes        : Nat := 0
  blocks?              : Option Nat := none
  metric               : CompareMetric := .wall
  ownedPrefixes?       : Option (List String) := none
  objectives           : CellObjectives := {}

private def ResolvedRuntimePair.isSuite (rp : ResolvedRuntimePair) : Bool :=
  rp.suite

private def ResolvedRuntimePair.toMeta (rp : ResolvedRuntimePair) : RuntimePairMeta := {
  baseRt := rp.baseRt?.getD "", candRt := rp.candRt?.getD "", benchId? := rp.benchId?,
  baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?,
  baseArgs? := rp.sideOv.baseArgs?, candArgs? := rp.sideOv.candArgs?,
  baseEnv := rp.sideOv.baseEnv, candEnv := rp.sideOv.candEnv
}

private def RuntimePairFlags.toTopMeta (rpf : RuntimePairFlags) : RuntimePairMeta := {
  baseRt := rpf.baseRt?.getD "", candRt := rpf.candRt?.getD "", benchId? := none,
  baseExtras? := rpf.baseExtras?, candExtras? := rpf.candExtras?,
  baseArgs? := rpf.sideOv.baseArgs?, candArgs? := rpf.sideOv.candArgs?,
  baseEnv := rpf.sideOv.baseEnv, candEnv := rpf.sideOv.candEnv
}

private def rtIsUvManaged (cfg : Config) (rt : String) : Bool :=
  rt.trimAscii.startsWith "uv:" || (cfg.lookupUvRuntime rt).isSome

/-- Resolve a single `(benchmark, matrixPoint)` or ad-hoc `--cmd` into a `ResolvedRuntimePair`
    for local non-git runtime/extras/args/env A/B execution, validating executables upfront so
    missing relative binaries fail immediately rather than after baseline warmup. -/
private def resolveRuntimePairPoint (cfg : Config) (anchorDir : String) (quiet : Bool)
    (rpf : RuntimePairFlags) (suiteFlag : Bool)
    (benchSpec? : Option BenchmarkSpec) (benchId? : Option String) (cmdTemplate : String)
    (scales : List String) (effInput? benchResolvedInput? : Option String)
    (benchSuite : Bool) (benchSeedEnv? : Option (Array String)) (jitOv : Option Bool)
    (benchEnv : List (String × String)) (timeoutSec? : Option Nat) (useAnchor : Bool)
    (varSubsts : List (String × String)) (extraArgs : String)
    (ptRuntime? : Option String := none)
    (ptExtras? : Option MatrixExtrasOpt := none) (ptMatrixEnv : List (String × String) := [])
    (cellFilter? : Option String := none)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none) :
    IO (Except String ResolvedRuntimePair) := do
  let effBaseRt? := rpf.baseRt? <|> ptRuntime?
  let effCandRt? := rpf.candRt? <|> ptRuntime?
  let hasExplicitSideExtras := rpf.baseExtras?.isSome || rpf.candExtras?.isSome
  let inheritExtrasFor (rt? : Option String) : Option MatrixExtrasOpt :=
    match rt? with
    | none => none
    | some rt =>
      if hasExplicitSideExtras || ptExtras?.isSome || !rtIsUvManaged cfg rt then none
      else match benchSpec?.bind (cfg.effectiveMatrixFor ·) with
        | some mat =>
          if mat.extras.isEmpty then none
          else
            let argOpt? := if mat.args.isEmpty then none else some extraArgs
            let matchVars := match effInput? with
              | some inp => ("input", inp) :: varSubsts
              | none     => varSubsts
            mat.extras.findSome? fun ex =>
              let cex := ex.canonical
              let excluded := mat.exclude.any fun r =>
                matrixRuleMatches r (some rt) (some cex) argOpt? ptMatrixEnv matchVars
              if excluded then none else some cex
        | none => none
  let effBaseExtras? := rpf.baseExtras? <|> ptExtras? <|> inheritExtrasFor effBaseRt?
  let effCandExtras? := rpf.candExtras? <|> ptExtras? <|> inheritExtrasFor effCandRt?
  let (rawB, rtB) ← match ← resolveTemplateArgvSpecWithUvIO cmdTemplate scales effInput? useAnchor
      effBaseRt? rpf.explicitRt cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir quiet false cfg.uvDefaults varSubsts extraArgs effBaseExtras? cfg.vars with
    | .ok x    => pure x
    | .error e => return .error e
  let (rawC, rtC) ← match ← resolveTemplateArgvSpecWithUvIO cmdTemplate scales effInput? useAnchor
      effCandRt? rpf.explicitRt cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir quiet false cfg.uvDefaults varSubsts extraArgs effCandExtras? cfg.vars with
    | .ok x    => pure x
    | .error e => return .error e
  let exeB? := rtB.exe?
  let exeC? := rtC.exe?
  let uvSpecB? := rtB.uvSpec?
  let uvSpecC? := rtC.uvSpec?
  let extraEnvB0 : Array (String × String) :=
    (cfg.env ++ benchEnv ++ rtB.env.toList ++ ptMatrixEnv).toArray
  let extraEnvC0 : Array (String × String) :=
    (cfg.env ++ benchEnv ++ rtC.env.toList ++ ptMatrixEnv).toArray
  let harnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
  let (rawBH, extraEnvBH0) := expandHarnessRootArgvEnv rawB extraEnvB0 harnessRoot
  let (rawCH, extraEnvCH0) := expandHarnessRootArgvEnv rawC extraEnvC0 harnessRoot
  let extraEnvBH := extraEnvBH0 ++ rpf.sideOv.baseEnv
  let extraEnvCH := extraEnvCH0 ++ rpf.sideOv.candEnv
  let argvB ← resolveAnchorVenvArgv rawBH anchorDir useAnchor
  let argvC ← resolveAnchorVenvArgv rawCH anchorDir useAnchor
  let exeBH? := exeB?.map (expandBracedPlaceholders · [("harness_root", harnessRoot)])
  let exeCH? := exeC?.map (expandBracedPlaceholders · [("harness_root", harnessRoot)])
  let resolvedBaseExe? ← match exeBH? with
    | none => pure none
    | some e =>
      let resolved ← resolveAnchorVenvArgv #[e] anchorDir useAnchor
      pure (resolved[0]?)
  let resolvedCandExe? ← match exeCH? with
    | none => pure none
    | some e =>
      let resolved ← resolveAnchorVenvArgv #[e] anchorDir useAnchor
      pure (resolved[0]?)
  let cwd := if benchId?.isSome && anchorDir != "." then anchorDir else ""
  let effProjDir := if cwd.isEmpty then anchorDir else cwd
  let preflightDir := if useAnchor then effProjDir else "."
  let baseLbl := match rtB.label? with | some r => s!"baseline runtime ('{r}')" | none => "baseline command"
  let candLbl := match rtC.label? with | some r => s!"candidate runtime ('{r}')" | none => "candidate command"
  if let .error e := ← checkExePreflight baseLbl argvB preflightDir true then
    return .error e
  if let .error e := ← checkExePreflight candLbl argvC preflightDir true then
    return .error e
  if let some eB := resolvedBaseExe? then
    if argvB[0]? != some eB then
      if let .error e := ← checkExePreflight baseLbl #[eB] preflightDir true then
        return .error e
  if let some eC := resolvedCandExe? then
    if argvC[0]? != some eC then
      if let .error e := ← checkExePreflight candLbl #[eC] preflightDir true then
        return .error e
  let isSuite := benchSuite || suiteFlag
  let (explicitJitB?, isJitB) ← detectUvRuntimeIsJit jitOv uvSpecB? rtB.label? resolvedBaseExe? argvB anchorDir rtB.jit?
  let (explicitJitC?, isJitC) ← detectUvRuntimeIsJit jitOv uvSpecC? rtC.label? resolvedCandExe? argvC anchorDir rtC.jit?
  let (envB, unsetB) ← applyUvProjectEnv extraEnvBH argvB resolvedBaseExe?
  let (envC, unsetC) ← applyUvProjectEnv extraEnvCH argvC resolvedCandExe?
  let defSec := if isSuite then 300 else 120
  return .ok {
    cfg, anchorDir, cwd, preflightDir, benchId?, benchGroup? := benchSpec?.map (·.id),
    input? := benchResolvedInput?, baseRt? := rtB.label?, candRt? := rtC.label?,
    baseExtras? := effBaseExtras?, candExtras? := effCandExtras?,
    baseExe? := resolvedBaseExe?, baseRawExe? := exeBH?, baseUvSpec? := uvSpecB?,
    candExe? := resolvedCandExe?, candRawExe? := exeCH?, candUvSpec? := uvSpecC?,
    candRuntimeArgs := rtC.args, candRuntimeEnv := rtC.env,
    candRuntimeSpec? := uvSpecC?.map UvRuntimeSpec.summary,
    argvB, argvC, baseArgsToks := rpf.baseArgsToks, candArgsToks := rpf.candArgsToks,
    sideOv := rpf.sideOv,
    suite := isSuite, seedEnv? := benchSeedEnv?,
    filter? := if isSuite then cellFilter? else none,
    isJitB, isJitC, explicitJitB?, explicitJitC?, envB, unsetB, envC, unsetC,
    timeoutMs := (timeoutSec?.getD defSec) * 1000,
    minStackBytes := cfg.effectiveMinStackBytes benchSpec? cliMinStackMb?,
    blocks? := benchSpec?.bind (·.blocks),
    metric := cfg.effectiveMetric benchSpec? cliMetric? (isSuite := isSuite),
    ownedPrefixes? := benchSpec?.bind (·.ownedPrefixes?),
    objectives := benchSpec?.map BenchmarkSpec.cellObjectives |>.getD {}
  }

private def maybeWarnIdenticalRuntimePair (pairs : Array ResolvedRuntimePair) : IO Unit := do
  for rp in pairs do
    if rp.baseUvSpec?.isNone && rp.candUvSpec?.isNone &&
       rp.baseExtras? == rp.candExtras? &&
       canonicalizeCliEnv rp.envB == canonicalizeCliEnv rp.envC then
      if let (some baseExe, some candExe) :=
          (rp.baseExe? <|> rp.argvB[0]?, rp.candExe? <|> rp.argvC[0]?) then
        let argvMatchesResolved :=
          !baseExe.isEmpty && !candExe.isEmpty &&
          rp.argvB.map (·.replace baseExe candExe) == rp.argvC
        let argvMatchesRaw :=
          match rp.baseRawExe?, rp.candRawExe? with
          | some rawB, some rawC =>
            !rawB.isEmpty && !rawC.isEmpty &&
            rp.argvB.map (·.replace rawB rawC) == rp.argvC
          | _, _ => false
        if argvMatchesResolved || argvMatchesRaw then
          if let some msg ← warnIdenticalExecutables baseExe candExe rp.preflightDir then
            IO.eprintln s!"warning: {msg}"
            return

private def attachSuiteArgsToPairs (pairs : Array ResolvedRuntimePair) (suiteArgs : Array String) :
    Except String (Array ResolvedRuntimePair) := do
  if !suiteArgs.isEmpty && !pairs.any (·.isSuite) then
    throw "extra arguments after '--' require a suite benchmark (suite = true or --suite)"
  return pairs.map fun rp =>
    let bWithSuite := if rp.isSuite then rp.argvB ++ suiteArgs else rp.argvB
    let cWithSuite := if rp.isSuite then rp.argvC ++ suiteArgs else rp.argvC
    { rp with
      argvB := bWithSuite ++ rp.baseArgsToks
      argvC := cWithSuite ++ rp.candArgsToks }

/-- Resolve one or more non-git runtime/extras/args/env A/B comparison/probe cells
    (supporting `--all`, `--all -k`, and multi-point `[benchmarks.matrix]` expansion symmetrically). -/
private def resolveRuntimePairCells (p : Parsed) (rpf : RuntimePairFlags) (subcmd : String)
    (allMode : Bool) (suiteFlag : Bool) (filter? : Option String) (suiteArgs : Array String)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none) :
    IO (Except String (Config × String × String × Bool × Array ResolvedRuntimePair)) := do
  let anchorDir ← cfgAnchorForIO p
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => return .error e
  let cfgLabel := cfgLabelFor p
  let quiet := isJsonMode p
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let ignoreExtrasAxis :=
    rpf.baseExtras?.isSome || rpf.candExtras?.isSome ||
    match rpf.baseRt?, rpf.candRt? with
    | some br, some cr => !(rtIsUvManaged cfg br && rtIsUvManaged cfg cr)
    | _, _             => false
  let symRt? := if rpf.baseRt? == rpf.candRt? then rpf.baseRt? else none
  let symEx? := if rpf.baseExtras? == rpf.candExtras? then rpf.baseExtras? else none
  let pointFilterLabel (b : BenchmarkSpec) (pt : ExpandedBenchPoint) : String :=
    let hasRt := containsPlaceholder b.command "runtime"
    let effRt? := pt.runtime? <|> (if hasRt then symRt? else none)
    let effEx? := pt.extras? <|> (if hasRt then symEx? else none)
    (formatCellLabel (some pt.displayId) effRt? effEx?).getD pt.displayId
  let expandPtsFor (b : BenchmarkSpec) (inp? : Option String) (allowEmpty : Bool) :
      Except String (Array ExpandedBenchPoint) :=
    match rpf.baseRt?, rpf.candRt? with
    | some br, some cr =>
      expandBenchmarkMatrixPair cfg b br cr inp? rpf.baseExtras? rpf.candExtras? ignoreExtrasAxis allowEmpty
    | _, _ =>
      expandBenchmarkMatrix cfg b inp? none rpf.baseExtras?
  if allMode then
    if p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || suiteFlag then
      return .error "--all cannot be combined with --bench, --cmd, --input, or --suite"
    if cfg.benchmarks.isEmpty then
      return .error s!"--all requires at least one [[benchmarks]] entry in {cfgLabel}"
    let defBenches := cfg.defaultBenchmarks
    if defBenches.isEmpty then
      return .error s!"--all matched 0 default benchmarks in {cfgLabel} (pass --bench <id> to select an opt-in benchmark)"
    let mut pairs : Array ResolvedRuntimePair := #[]
    for b in defBenches do
      let bIsSuite := b.suite
      -- Under `--all -k` with explicit runtime or extras flags, skip unrelated suite benchmarks that
      -- lack `{runtime}` so filtering to plain `{runtime}` benchmarks succeeds.
      if (rpf.explicitRt || rpf.baseExtras?.isSome || rpf.candExtras?.isSome) && filter?.isSome && bIsSuite && !containsPlaceholder b.command "runtime" then
        continue
      let pts ← match expandPtsFor b none true with
        | .ok xs   => pure xs
        | .error e => return .error e
      for pt in pts do
        let keep := match filter? with
          | none     => true
          | some pat =>
            if !bIsSuite then matchesFilter pat (pointFilterLabel b pt)
            else true
        if !keep then continue
        let cellFilt? := if bIsSuite then filter? else none
        let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
        let rp ← match ← resolveRuntimePairPoint cfg anchorDir quiet rpf false
            (some b) (some pt.displayId) b.command b.scales pt.inputOverride? resolvedInput?
            b.suite (b.seedEnv?.map List.toArray) b.jit b.env b.timeoutSeconds true
            pt.varSubsts pt.extraArgs pt.runtime? pt.extras? pt.matrixEnv cellFilt? cliMinStackMb? cliMetric? with
          | .ok x    => pure x
          | .error e => return .error s!"benchmark '{pt.displayId}': {e}"
        pairs := pairs.push rp
    if pairs.isEmpty then
      match filter? with
      | some pat => return .error s!"--filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"
      | none     => return .error s!"--all matched 0 benchmarks in {cfgLabel}"
    match attachSuiteArgsToPairs pairs suiteArgs with
    | .ok ps   => return .ok (cfg, anchorDir, cfgLabel, true, ps)
    | .error e => return .error e
  else
    if p.hasFlag "bench" && p.hasFlag "cmd" then
      return .error "--bench and --cmd cannot be combined"
    match p.flag? "cmd" |>.map (·.as! String) with
    | some c =>
      let rp ← match ← resolveRuntimePairPoint cfg anchorDir quiet rpf suiteFlag
          none none c [] inputFlag? inputFlag? false none none [] none false [] "" none none []
          filter? cliMinStackMb? cliMetric? with
        | .ok x    => pure x
        | .error e => return .error e
      if filter?.isSome && !rp.isSuite then
        return .error "--filter requires a suite benchmark (suite = true or --suite)"
      match attachSuiteArgsToPairs #[rp] suiteArgs with
      | .ok ps   => return .ok (cfg, anchorDir, cfgLabel, false, ps)
      | .error e => return .error e
    | none =>
      let b ← match p.flag? "bench" |>.map (·.as! String) with
        | some bid =>
          match findBenchmark cfg cfgLabel bid with
          | .ok x    => pure x
          | .error e => return .error e
        | none =>
          match cfg.primaryBenchmark? with
          | some x => pure x
          | none   =>
            if !cfg.benchmarks.isEmpty then
              return .error s!"no default benchmark in {cfgLabel} (all benchmarks have default = false; pass --bench <id>)"
            else
              return .error s!"{subcmd} with local A/B flags requires --cmd <template> or a [[benchmarks]] entry in {cfgLabel}"
      let pts ← match expandPtsFor b inputFlag? false with
        | .ok xs   => pure xs
        | .error e => return .error e
      let bIsSuite := b.suite || suiteFlag
      let ignoreRtAxis := rpf.baseRt?.isSome && rpf.candRt?.isSome
      let hasMatrix := cfg.hasMultiCellMatrix b (ignoreRuntimes := ignoreRtAxis) (ignoreExtras := ignoreExtrasAxis)
      let keptPts ← match filter? with
        | some pat =>
          if !bIsSuite then
            if !hasMatrix then
              return .error "--filter requires a suite or multi-cell matrix benchmark"
            let kept := pts.filter fun pt => matchesFilter pat (pointFilterLabel b pt)
            if kept.isEmpty then
              return .error s!"--filter '{pat}' matched 0 matrix cells for benchmark '{b.id}'"
            pure kept
          else pure pts
        | none => pure pts
      let mut pairs : Array ResolvedRuntimePair := Array.emptyWithCapacity keptPts.size
      for pt in keptPts do
        let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
        let rp ← match ← resolveRuntimePairPoint cfg anchorDir quiet rpf suiteFlag
            (some b) (some pt.displayId) b.command b.scales pt.inputOverride? resolvedInput?
            b.suite (b.seedEnv?.map List.toArray) b.jit b.env b.timeoutSeconds true
            pt.varSubsts pt.extraArgs pt.runtime? pt.extras? pt.matrixEnv (if bIsSuite then filter? else none) cliMinStackMb? cliMetric? with
          | .ok x    => pure x
          | .error e => return .error s!"benchmark '{pt.displayId}': {e}"
        pairs := pairs.push rp
      match attachSuiteArgsToPairs pairs suiteArgs with
      | .ok ps   => return .ok (cfg, anchorDir, cfgLabel, ps.size > 1, ps)
      | .error e => return .error e

/-- Narrow provisional suite cells under local runtime-pair `--all -k` by intersecting
    active cases across both baseline and candidate runtimes (matching `allowSkipIntersection := true`). -/
private def narrowRuntimePairSuites (pairs : Array ResolvedRuntimePair) (allMode : Bool)
    (filter? : Option String) (cfgLabel : String) :
    IO (Except String (Array ResolvedRuntimePair)) := do
  if !(allMode && filter?.isSome && pairs.any (·.isSuite)) then
    return .ok pairs
  let mut kept : Array ResolvedRuntimePair := Array.emptyWithCapacity pairs.size
  for rp in pairs do
    if rp.isSuite then
      let lbl := rp.benchId?.getD "suite"
      let listB ← match ← listSuiteWorkerCases rp.argvB rp.cwd rp.filter? rp.envB rp.timeoutMs rp.minStackBytes rp.seedEnv? rp.unsetB with
        | .ok xs   => pure xs
        | .error e => return .error s!"benchmark '{lbl}': {e}"
      let listC ← match ← listSuiteWorkerCases rp.argvC rp.cwd rp.filter? rp.envC rp.timeoutMs rp.minStackBytes rp.seedEnv? rp.unsetC with
        | .ok xs   => pure xs
        | .error e => return .error s!"benchmark '{lbl}': {e}"
      let activeCIds : Std.HashMap String Unit :=
        listC.foldl (fun m c => if c.skipped.isNone then m.insert c.id () else m) {}
      if listB.any fun c => c.skipped.isNone && activeCIds.contains c.id then
        kept := kept.push rp
    else
      kept := kept.push rp
  if kept.isEmpty then
    return .error s!"--filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
  return .ok kept

/-- Narrow provisional suite cells under git-ref `--all -k` per `(benchId, runtime?, extras?)`
    against the built target ref so runtimes with extra dependencies keep matching cases while real
    import/syntax errors propagate immediately. -/
private def narrowGitSuiteCells (cfg : Config) (pair : GitRefPair) (anchorDir cfgLabel : String)
    (shareCaches jsonMode allMode : Bool) (filter? : Option String)
    (harnessFrom? : Option HarnessFrom) (cells : Array CompareCell)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) :
    IO (Except String (Array CompareCell)) := do
  if !(allMode && filter?.isSome && cells.any (·.isSuite)) then
    return .ok cells
  let probeFromBase := harnessFrom? == some .base
  let mut probed : Std.HashMap (String × Option String × Option String) Bool := {}
  for cell in cells do
    if cell.isSuite then
      let key := (cell.benchId?.getD "suite", cell.runtime?, cell.extras?.map MatrixExtrasOpt.tag)
      if !probed.contains key then
        let lbl := (formatCellLabel (some key.1) key.2.1 cell.extras?).getD key.1
        let (pArgv, pCwd, pEnv, pUnset) ← match ← materializeGitSide cfg pair cell anchorDir shareCaches jsonMode probeFromBase harnessFrom? baseArgsToks candArgsToks sideOv with
          | .ok x    => pure x
          | .error e => return .error s!"benchmark '{lbl}': {e}"
        match ← listSuiteWorkerCases pArgv pCwd cell.filter? pEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes cell.seedEnv? pUnset with
        | .error e => return .error s!"benchmark '{lbl}': {e}"
        | .ok list => probed := probed.insert key (list.any (·.skipped.isNone))
  let filtered := cells.filter fun c =>
    if c.isSuite then probed.getD (c.benchId?.getD "suite", c.runtime?, c.extras?.map MatrixExtrasOpt.tag) false else true
  if filtered.isEmpty then
    return .error s!"--filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
  return .ok filtered

private structure PreparedCmdPair where
  cfg           : Config
  argvB         : Array String
  argvC         : Array String
  envB          : Array (String × String)
  unsetB        : Array String := #[]
  envC          : Array (String × String)
  unsetC        : Array String := #[]
  isSuite       : Bool
  effStackBytes : Nat

private def prepareCmdPairTarget (p : Parsed) (argvB0Raw argvC0Raw : Array String)
    (suiteFlag : Bool) (filter? : Option String) (suiteArgs : Array String)
    (cliStackMb? : Option Nat) : IO (Except String PreparedCmdPair) := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => return .error e
  let argvBExp := expandCommandTokens argvB0Raw cfg.repoRoot cfg.vars
  let argvCExp := expandCommandTokens argvC0Raw cfg.repoRoot cfg.vars
  let hRoot := if cfg.repoRoot.isEmpty then "." else cfg.repoRoot
  let (argvB0, envB0) := expandHarnessRootArgvEnv argvBExp cfg.env.toArray hRoot
  let (argvC0, envC0) := expandHarnessRootArgvEnv argvCExp cfg.env.toArray hRoot
  let isSuite := suiteFlag
  if !suiteArgs.isEmpty && !isSuite then
    return .error "extra arguments after '--' require a suite command (--suite)"
  let argvB := if isSuite then argvB0 ++ suiteArgs else argvB0
  let argvC := if isSuite then argvC0 ++ suiteArgs else argvC0
  if filter?.isSome && !isSuite then
    return .error "--filter requires --suite with --cmd-base/--cmd-cand"
  let (envB, unsetB) ← applyUvProjectEnv envB0 argvB
  let (envC, unsetC) ← applyUvProjectEnv envC0 argvC
  return .ok { cfg, argvB, argvC, envB, unsetB, envC, unsetC, isSuite, effStackBytes := cfg.effectiveMinStackBytes none cliStackMb? }

private def listCmdBaseSuite (cmdName : String) (cp : PreparedCmdPair) (filter? : Option String)
    (jsonMode : Bool) : IO UInt32 := do
  if !cp.isSuite then
    IO.eprintln "error: --list requires a suite command (--suite)"
    return 1
  match ← listSuiteWorkerCases cp.argvB "" filter? cp.envB 300000 cp.effStackBytes none cp.unsetB with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok cs   => printListedSuiteCases cmdName jsonMode "cmd-base" cs; return 0

private def listRuntimePairSuites (cmdName : String) (pairs : Array ResolvedRuntimePair)
    (jsonMode : Bool) : IO UInt32 := do
  let suitePairs := pairs.filter (·.isSuite)
  if suitePairs.isEmpty then
    IO.eprintln "error: --list requires a suite benchmark (suite = true or --suite)"
    return 1
  let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.emptyWithCapacity suitePairs.size
  for rp in suitePairs do
    let lbl := (formatCellLabel rp.benchId? rp.baseRt? rp.baseExtras?).getD (rp.baseRt?.getD "suite")
    match ← listSuiteWorkerCases rp.argvB rp.cwd rp.filter? rp.envB rp.timeoutMs rp.minStackBytes rp.seedEnv? rp.unsetB with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok cs   => listed := listed.push (lbl, cs)
  printListedSuites cmdName jsonMode listed
  return 0

private def validateCompareCellConfig (p : Parsed) (cfg : Config) (blocks? : Option Nat)
    (isSuite : Bool) (metric : CompareMetric) (lbl? : Option String) : Except String Unit := do
  let _ ← resolveBlockParams p cfg blocks? lbl?
  if isSuite && metric != .wall then
    let lbl := lbl?.getD "suite"
    throw s!"benchmark '{lbl}': metric '{metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"

private structure SmokeCellTask where
  headerPrefix          : String
  baseTag               : String
  candTag               : String
  extraJson             : List (String × Json)
  argvB                 : Array String
  cwdB                  : String
  envB                  : Array (String × String)
  unsetB                : Array String := #[]
  argvC                 : Array String
  cwdC                  : String
  envC                  : Array (String × String)
  unsetC                : Array String := #[]
  filter?               : Option String
  timeoutMs             : Nat
  allowSkipIntersection : Bool
  minStackBytes         : Nat
  seedEnvKeysB?         : Option (Array String) := none
  seedEnvKeysC?         : Option (Array String) := none

private def runSmokeCellItems (items : Array α) (prepare : α → IO (Except String SmokeCellTask))
    (topExtraJson : List (String × Json)) (jsonMode : Bool) : IO (Except String UInt32) := do
  if items.isEmpty then return .error "no benchmark cell to smoke-check"
  let runOne (item : α) : IO (Except String (SmokeCellTask × Except String (Array SuiteCaseSample × Array SuiteCaseSample))) := do
    let t ← match ← prepare item with | .ok x => pure x | .error e => return .error e
    match ← runSuiteSmokePaired t.argvB t.cwdB t.envB t.baseTag t.argvC t.cwdC t.envC t.candTag
        t.filter? t.timeoutMs t.allowSkipIntersection t.minStackBytes t.seedEnvKeysB? t.seedEnvKeysC?
        t.unsetB t.unsetC with
    | .error e => return .error e
    | .ok res  => return .ok (t, res)
  match items.toList with
  | [] => return .error "no benchmark cell to smoke-check"
  | [first] =>
    let (t, res) ← match ← runOne first with | .ok x => pure x | .error e => return .error e
    return .ok (← printSmokePairedResult jsonMode t.headerPrefix t.extraJson res)
  | _ =>
  let mut cellObjs : Array Json := Array.emptyWithCapacity items.size
  let mut anyMismatch := false
  for item in items do
    let (t, res) ← match ← runOne item with | .ok x => pure x | .error e => return .error e
    match res with
    | .ok (active, skipped) =>
      if jsonMode then
        cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str "PARITY_OK"),
          ("active_cases", toJson active.size), ("skipped_cases", toJson skipped.size)] ++ t.extraJson))
      else
        IO.println s!"{t.headerPrefix} (smoke) — Verdict: PARITY_OK ({active.size} active, {skipped.size} skipped)"
    | .error rsn =>
      anyMismatch := true
      if jsonMode then
        cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str Verdict.parityMismatch.name),
          ("reason", Json.str rsn)] ++ t.extraJson))
      else
        IO.println s!"{t.headerPrefix} (smoke) — Verdict: PARITY_MISMATCH ({rsn})"
  let vStr := if anyMismatch then Verdict.parityMismatch.name else "PARITY_OK"
  if jsonMode then
    let fields := [("command", Json.str "compare"), ("smoke", Json.bool true), ("suite", Json.bool true),
                   ("verdict", Json.str vStr), ("benchmarks", Json.arr cellObjs)] ++ topExtraJson
    IO.println <| (Json.mkObj fields).pretty
  return .ok (if anyMismatch then Verdict.parityMismatch.exitCode else 0)

private def sharedOutcomeFloorBps (outcomes : Array CompareOutcome) (fallback : Nat) : Nat :=
  match outcomes[0]? with
  | none => fallback
  | some first =>
    if outcomes.all (·.layoutFloorBps == first.layoutFloorBps) then first.layoutFloorBps else 0

private def emitMultiCellCompareOutcomes (outcomes : Array CompareOutcome)
    (perfVerdict suiteVerdict : Verdict) (verifyOutcomes : Array VerifyOutcome)
    (batchK : PosNat) (floorBps : Nat) (gitOrRtFields : List (String × Json))
    (jsonMode verbose : Bool) : IO UInt32 := do
  let suiteReason? : Option String := verdictReason? suiteVerdict (multiCell := true)
  let summaryRows := outcomes.map compareOutcomeToSummaryRow
  if jsonMode then
    let extra : List (String × Json) :=
      (if suiteVerdict != perfVerdict then [("perf_verdict", Json.str perfVerdict.name)] else []) ++
      (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else []) ++
      (match suiteVerdict with | .memRegression b => [("mem_delta_bps", toJson b)] | _ => []) ++
      (match suiteReason? with | some r => [("reason", Json.str r)] | none => []) ++
      (if !verifyOutcomes.isEmpty then [("verify", Json.arr (verifyOutcomes.map verifyOutcomeToJson))] else [])
    let fields := [
      ("command", Json.str "compare"), ("suite", Json.bool true),
      ("verdict", Json.str suiteVerdict.name),
      ("benchmarks", Json.arr (outcomes.map CompareOutcome.jsonObj))
    ] ++ gitOrRtFields ++ multiCellRollupJsonFields summaryRows ++ extra
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      printCompareOutcome o verbose
    if !verifyOutcomes.isEmpty then
      IO.println ""
      IO.println "Verification:"
      printVerifyOutcomes verifyOutcomes
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellTable summaryRows (isProbe := false)
    IO.println ""
    let reasonStr := match suiteReason? with | some r => s!" ({fmtVerdictReason r floorBps})" | none => ""
    IO.println s!"Suite Verdict ({outcomes.size} {plural outcomes.size "cell" "cells"}): {suiteVerdict.name}{reasonStr}"
  return suiteVerdict.exitCode

private def resolveGitCells (p : Parsed) (cfg : Config) (anchorDir cfgLabel missingBenchHint : String)
    (allMode suiteFlag jsonMode : Bool) (filter? : Option String)
    (extrasFlag? : Option MatrixExtrasOpt) (suiteArgs : Array String)
    (harnessFrom? : Option HarnessFrom) (cliStackMb? : Option Nat)
    (cliMetric? : Option CompareMetric := none) :
    IO (Except String (Bool × Array CompareCell)) := do
  if allMode && (p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "runtime" || extrasFlag?.isSome || suiteFlag) then
    return .error "--all cannot be combined with --bench, --cmd, --input, --runtime, --extra/--all-extras/--no-extras, or --suite"
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    return .error "--bench and --cmd cannot be combined"
  let (isMultiCell, rawCells) : Bool × Array CompareCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        return .error s!"--all requires at least one [[benchmarks]] entry in {cfgLabel}"
      let defBenches := cfg.defaultBenchmarks
      if defBenches.isEmpty then
        return .error s!"--all matched 0 default benchmarks in {cfgLabel} (pass --bench <id> to select an opt-in benchmark)"
      let mut allCells : Array CompareCell := #[]
      for b in defBenches do
        let bIsSuite := b.suite
        let ptFilt? : Option (ExpandedBenchPoint → Bool) :=
          match filter? with
          | some pat =>
            if !bIsSuite then
              some fun pt =>
                let lbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                matchesFilter pat lbl
            else none
          | none => none
        match ← expandBenchmarkCells cfg b none none anchorDir jsonMode (deferUvProvision := true) none cliStackMb? cliMetric? ptFilt? with
        | .ok cs =>
          for c in cs do
            allCells := allCells.push { c with filter? := if c.isSuite then filter? else none }
        | .error e => return .error e
      if allCells.isEmpty then
        match filter? with
        | some pat => return .error s!"--filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"
        | none     => return .error s!"--all matched 0 benchmarks in {cfgLabel}"
      pure (true, allCells)
    else
      match p.flag? "cmd" |>.map (·.as! String) with
      | some cmdStr =>
        match ← resolveSingleCmdGitTarget p cfg cmdStr anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? cliMetric? with
        | .ok c =>
          if filter?.isSome && !c.isSuite then
            return .error "--filter requires a suite benchmark (suite = true or --suite)"
          pure (false, #[{ c with filter? := if c.isSuite then filter? else none }])
        | .error e => return .error e
      | none =>
        let b ← match p.flag? "bench" |>.map (·.as! String) with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok x    => pure x
            | .error e => return .error e
          | none =>
            match cfg.primaryBenchmark? with
            | some x => pure x
            | none   =>
              if !cfg.benchmarks.isEmpty then
                return .error s!"no default benchmark in {cfgLabel} (all benchmarks have default = false; pass --bench <id>)"
              else
                return .error missingBenchHint
        let inputFlag? := p.flag? "input" |>.map (·.as! String)
        let runtimeFlag? := parseRuntimeFlag p
        let bIsSuite := b.suite || suiteFlag
        let hasMatrix := cfg.hasMultiCellMatrix b
        let ptFilt? : Option (ExpandedBenchPoint → Bool) ← match filter? with
          | some pat =>
            if !bIsSuite then
              if !hasMatrix then
                return .error "--filter requires a suite or multi-cell matrix benchmark"
              pure <| some fun pt =>
                let ptLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                matchesFilter pat ptLbl
            else pure none
          | none => pure none
        match ← expandBenchmarkCells cfg b inputFlag? runtimeFlag? anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? cliMetric? ptFilt? with
        | .ok cs =>
          if cs.isEmpty && ptFilt?.isSome then
            return .error s!"--filter '{filter?.getD ""}' matched 0 matrix cells for benchmark '{b.id}'"
          let cs' := cs.map fun c =>
            let isSuite := c.suite || suiteFlag
            let met := if isSuite && !c.isSuite then cfg.effectiveMetric (some b) cliMetric? (isSuite := true) else c.metric
            { c with suite := isSuite, metric := met, filter? := if isSuite then filter? else none }
          pure (cs'.size > 1, cs')
        | .error e => return .error e
  if !suiteArgs.isEmpty && !rawCells.any (·.isSuite) then
    return .error "extra arguments after '--' require a suite benchmark (suite = true or --suite)"
  let cells := rawCells.map fun c =>
    if c.isSuite then { c with argv := c.argv ++ suiteArgs } else c
  if harnessFrom?.isSome && !cells.any (fun c => usesHarnessRoot c.argv (cfg.env.toArray ++ c.env)) then
    return .error "--harness-from requires '{harness_root}' in benchmark command or env"
  return .ok (isMultiCell, cells)

private structure MaterializedGitCell where
  argvB    : Array String
  argvC    : Array String
  envB     : Array (String × String)
  envC     : Array (String × String)
  newExeB? : Option String
  newExeC? : Option String
  isJitB   : Bool
  isJitC   : Bool

private def materializeGitCell (cfg : Config) (pair : GitRefPair) (cell : CompareCell)
    (anchorDir : String) (shareCaches jsonMode : Bool) (harnessFrom? : Option HarnessFrom)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) :
    IO (Except String MaterializedGitCell) := do
  let (argvBUv, newExeB?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot pair.baseSha? pair.baseSubmoduleStamps with
    | .ok x    => pure x
    | .error e => return .error e
  let (argvCUv, newExeC?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot pair.candSha? pair.candSubmoduleStamps with
    | .ok x    => pure x
    | .error e => return .error e
  let argvB0 ← resolveWorktreeVenvArgv argvBUv pair.baseCwd anchorDir shareCaches pair.baseRoot pair.liveRoot
  let argvC0 ← resolveWorktreeVenvArgv argvCUv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
  let baseRawEnv := cfg.env.toArray ++ cell.env
  let (argvB1, envB1, argvC1, envC1) := applyHarnessFrom harnessFrom? argvB0 pair.baseCwd baseRawEnv argvC0 pair.candCwd baseRawEnv
  let argvB := argvB1 ++ baseArgsToks
  let argvC := argvC1 ++ candArgsToks
  let envB := envB1 ++ sideOv.baseEnv
  let envC := envC1 ++ sideOv.candEnv
  -- Recompute JIT classification from materialized `uv` venv executables so `pyvenv.cfg`
  -- inspection runs even when provisioning was deferred until worktree creation.
  let (isJitB, isJitC) ←
    if cell.uvSpec?.isSome then
      let (_, jB) ← detectUvRuntimeIsJit cell.explicitJit? cell.uvSpec? cell.runtime? newExeB? argvB pair.baseCwd
      let (_, jC) ← detectUvRuntimeIsJit cell.explicitJit? cell.uvSpec? cell.runtime? newExeC? argvC pair.candCwd
      pure (jB, jC)
    else
      pure (cell.isJit, cell.isJit)
  return .ok { argvB, argvC, envB, envC, newExeB?, newExeC?, isJitB, isJitC }

private def runCompare (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let verbose := p.hasFlag "verbose"
  let allMode := p.hasFlag "all"
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  let smokeMode := p.hasFlag "smoke"
  let suiteArgs ← getSuitePassArgs
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if let .error e := validateCliBlockFlags p then
    IO.eprintln s!"error: {e}"; return 1
  let cliMetric? := p.flag? "metric" |>.map (·.as! CompareMetric)
  let (saveName?, saveOverwrite) ← match parseSaveFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let harnessFrom? := p.flag? "harness-from" |>.map (·.as! HarnessFrom)
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if p.hasFlag "verify" && p.hasFlag "no-verify" then
    IO.eprintln "error: --verify and --no-verify cannot be combined"
    return 1
  if p.hasFlag "warm-worktrees" && p.hasFlag "no-warm-worktrees" then
    IO.eprintln "error: --warm-worktrees and --no-warm-worktrees cannot be combined"
    return 1
  if p.hasFlag "no-build" && p.hasFlag "force-build" then
    IO.eprintln "error: --no-build and --force-build cannot be combined"
    return 1
  let (hasSideOv, sideOv, baseArgsToks, candArgsToks) ← match ← parseSideOverrides p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if listMode && (smokeMode || saveName?.isSome) then
    IO.eprintln "error: --list cannot be combined with --smoke or --save"
    return 1
  if smokeMode && saveName?.isSome then
    IO.eprintln "error: --smoke cannot be combined with --save"
    return 1
  if allMode && saveName?.isSome then
    IO.eprintln "error: --save cannot be combined with --all (specify --bench / --runtime to save a single baseline)"
    return 1
  if allMode && smokeMode then
    IO.eprintln "error: --smoke cannot be combined with --all (specify a single suite benchmark)"
    return 1
  match parseExplicitCmdPair p (hasCompareFlags := true) with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cp ← match ← prepareCmdPairTarget p argvB0Raw argvC0Raw suiteFlag filter? suiteArgs cliStackMb? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let anchorDir ← cfgAnchorForIO p
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listCmdBaseSuite "compare" cp filter? jsonMode
    if smokeMode then
      if !cp.isSuite then
        IO.eprintln "error: --smoke requires a suite command (--suite)"
        return 1
      match ← runSuiteSmokePaired cp.argvB "" cp.envB "baseline" cp.argvC "" cp.envC "candidate" filter? 300000 false cp.effStackBytes none none cp.unsetB cp.unsetC with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok res  => return ← printSmokePairedResult jsonMode "Compare" [] res
    let bp ← match resolveBlockParams p cp.cfg with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let isJitB ← detectRuntimeIsJit none none cp.argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none cp.argvC[0]? "."
    let effMetric := cp.cfg.effectiveMetric none cliMetric? (isSuite := cp.isSuite)
    if cp.isSuite && effMetric != .wall then
      IO.eprintln s!"error: metric '{effMetric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
      return 1
    let res ← withCaffeinate do
      if cp.isSuite then
        runPairedSuiteCompare cp.cfg p bp.uMax bp.minWin cp.argvB "" cp.argvC "" none PosNat.one none isJitB cp.envB filter? 300000 none isJitC (some cp.envC) none cp.effStackBytes bp.uMaxExplicit bp.minWinExplicit none
      else
        runPairedCompare cp.cfg p bp.uMax bp.minWin cp.argvB "" cp.argvC "" none (isJit := isJitB || isJitC) (extraEnv := cp.envB) (extraEnvC? := some cp.envC) (minStackBytes := cp.effStackBytes) (metric := effMetric) (uMaxExplicit := bp.uMaxExplicit) (minWinExplicit := bp.minWinExplicit)
    match res with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o =>
      let saveOut? ← match saveName? with
        | none => pure none
        | some sn =>
          let (gitSha?, gitDirty?) ← captureGitSnapshotMeta anchorDir
          let candCmd? := p.flag? "cmd-cand" |>.map (·.as! String)
          match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o o.verdict o.reason?
              none none none (if cp.isSuite then filter? else none) suiteArgs gitSha? gitDirty? none candCmd? with
          | .ok so   => pure (some so)
          | .error e => IO.eprintln s!"error: {e}"; return 1
      emitSingleCompareResult o o.verdict o.reason? #[] saveOut? jsonMode verbose
      return o.verdict.exitCode
  | .ok none => pure ()

  -- Non-git runtime/extras/args/env A/B comparison
  -- (supporting single-cell, multi-point `[benchmarks.matrix]`, and `--all` / `--all -k`)
  match parseRuntimePairFlags p hasSideOv sideOv baseArgsToks candArgsToks with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (cfg, anchorDir, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "compare" allMode suiteFlag filter? suiteArgs cliStackMb? cliMetric? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if isMultiCell && saveName?.isSome then
      IO.eprintln "error: --save requires a single benchmark cell (pass --bench / --input / --extra / -k to select one cell)"
      return 1
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    if !listMode && !smokeMode && !(allMode && filter?.isSome) then
      for rp in pairs do
        if let .error e := validateCompareCellConfig p rp.cfg rp.blocks? rp.isSuite rp.metric rp.benchId? then
          IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listRuntimePairSuites "compare" pairs jsonMode
    if smokeMode then
      if pairs.any (fun rp => !rp.isSuite) then
        IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
        return 1
      let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
      let prepPair (rp : ResolvedRuntimePair) : IO (Except String SmokeCellTask) := do
        let rtPair : Option RuntimePairMeta := some rp.toMeta
        let (hdr, tagB, tagC) := makePairTags "Compare" none none (rp.isJitB || rp.isJitC) rtPair
        return .ok {
          headerPrefix := hdr, baseTag := tagB, candTag := tagC,
          extraJson := makeGitJsonFields none none rtPair,
          argvB := rp.argvB, cwdB := rp.cwd, envB := rp.envB, unsetB := rp.unsetB,
          argvC := rp.argvC, cwdC := rp.cwd, envC := rp.envC, unsetC := rp.unsetC,
          filter? := rp.filter?, timeoutMs := rp.timeoutMs,
          allowSkipIntersection := true, minStackBytes := rp.minStackBytes,
          seedEnvKeysB? := rp.seedEnv?,
          seedEnvKeysC? := rp.seedEnv?
        }
      match ← runSmokeCellItems pairs prepPair (makeGitJsonFields none none topRtPair) jsonMode with
      | .ok rc   => return rc
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    for rp in activePairs do
      if let .error e := validateCompareCellConfig p rp.cfg rp.blocks? rp.isSuite rp.metric rp.benchId? then
        IO.eprintln s!"error: {e}"; return 1
    -- In local A/B mode code is unchanged, so `[[verify]]` is opt-in via `--verify`.
    let runVerify := p.hasFlag "verify" && !cfg.verify.isEmpty
    let verifyGates ←
      if runVerify then
        let candCells : Array CompareCell := activePairs.map fun rp => {
          benchId? := rp.benchId?, benchGroup? := rp.benchGroup?, runtime? := rp.candRt?, extras? := rp.candExtras?,
          runtimeExe? := rp.candExe?, runtimeArgs := rp.candRuntimeArgs, runtimeEnv := rp.candRuntimeEnv,
          uvSpec? := rp.candUvSpec?, argv := rp.argvC,
          isJit := rp.isJitC, explicitJit? := rp.explicitJitC?, suite := rp.suite, seedEnv? := rp.seedEnv?, timeoutSeconds := none, env := rp.envC
        }
        match ← expandVerifyGates cfg candCells anchorDir true cliStackMb? with
        | .ok gs   => pure gs
        | .error e => IO.eprintln s!"error: {e}"; return 1
      else pure #[]
    maybeWarnIdenticalRuntimePair activePairs
    let runPairCell (rp : ResolvedRuntimePair) (batchK : PosNat) : IO (Except String CompareOutcome) := do
      let bp ← match resolveBlockParams p rp.cfg rp.blocks? rp.benchId? with
        | .ok x    => pure x
        | .error e => return .error e
      let rtPair : Option RuntimePairMeta := some rp.toMeta
      let symRt? := if rp.baseRt? == rp.candRt? then rp.baseRt? else none
      let symEx? := if rp.baseExtras? == rp.candExtras? then rp.baseExtras? else none
      if rp.isSuite then
        runPairedSuiteCompare rp.cfg p bp.uMax bp.minWin rp.argvB rp.cwd rp.argvC rp.cwd
          none batchK symRt? rp.isJitB rp.envB rp.filter? rp.timeoutMs rtPair rp.isJitC (some rp.envC) symEx? rp.minStackBytes bp.uMaxExplicit bp.minWinExplicit rp.benchGroup? rp.explicitJitB? rp.explicitJitC? rp.seedEnv? rp.objectives
          (rtExeB? := rp.baseExe?) (rtExeC? := rp.candExe?)
      else
        runPairedCompare rp.cfg p bp.uMax bp.minWin rp.argvB rp.cwd rp.argvC rp.cwd
          none batchK symRt? (rp.isJitB || rp.isJitC) rp.envB rp.timeoutMs rtPair (some rp.envC) symEx? rp.minStackBytes rp.metric bp.uMaxExplicit bp.minWinExplicit rp.benchGroup? rp.objectives
          (rtExeB? := rp.baseExe?) (rtExeC? := rp.candExe?)
    if isMultiCell then
      let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
      let batchK : PosNat := ⟨max 1 activePairs.size, by omega⟩
      let res : Except String (Array CompareOutcome) ← withCaffeinate do
        let mut outcomes : Array CompareOutcome := Array.emptyWithCapacity activePairs.size
        for rp in activePairs do
          match ← runPairCell rp batchK with
          | .ok o    => outcomes := outcomes.push o
          | .error e =>
            let lbl := rp.benchId?.getD "benchmark"
            return .error s!"benchmark '{lbl}': {e}"
        return .ok outcomes
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok outcomes =>
        let perfVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
        let verifyCwd := if anchorDir != "." then anchorDir else ""
        let (verifyOutcomes, failedGate?) ←
          if runVerify && perfVerdict.exitCode == 0 then
            runVerifyGatesLocal cfg verifyGates verifyCwd anchorDir
          else pure (#[], none)
        let suiteVerdict := applyVerifyGate perfVerdict failedGate?
        let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
        return ← emitMultiCellCompareOutcomes outcomes perfVerdict suiteVerdict verifyOutcomes
          batchK (sharedOutcomeFloorBps outcomes floorBps) (makeGitJsonFields none none topRtPair) jsonMode verbose
    else
      let some rp := activePairs[0]? | do IO.eprintln "error: no benchmark cell to compare"; return 1
      let res ← withCaffeinate <| runPairCell rp PosNat.one
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then
            runVerifyGatesLocal rp.cfg verifyGates rp.cwd rp.anchorDir
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        let saveOut? ← match saveName? with
          | none => pure none
          | some sn =>
            let (gitSha?, gitDirty?) ← captureGitSnapshotMeta rp.anchorDir
            let inputMeta? := rp.input? <|> (p.flag? "input" |>.map (·.as! String))
            let cmdMeta? := if rp.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (candSavedEx?, candSavedAllEx?) := savedExtrasFields rp.candUvSpec? rp.candExtras?
            let savedSuiteArgs := if rp.isSuite then suiteArgs ++ rp.candArgsToks else suiteArgs
            let savedExtraArgs := if rp.isSuite then #[] else rp.candArgsToks
            match ← saveCompareCandidateBaseline rp.anchorDir sn saveOverwrite o finalVerdict finalReason?
                rp.benchId? rp.candRt? rp.candRuntimeSpec? rp.filter? savedSuiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? candSavedEx? candSavedAllEx? savedExtraArgs rp.sideOv.candEnv with
            | .ok so   => pure (some so)
            | .error e => IO.eprintln s!"error: {e}"; return 1
        emitSingleCompareResult o finalVerdict finalReason? verifyOutcomes saveOut? jsonMode verbose
        return finalVerdict.exitCode
  | .ok none => pure ()

  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  if let some sn := saveName? then
    if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
      IO.eprintln s!"error: {e}"; return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let warmWorktrees ← match resolveWarmWorktreesFlag p cfg with
    | .ok w    => pure w
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let runVerify := !p.hasFlag "no-verify" && !cfg.verify.isEmpty

  -- Expand all benchmark × runtime cells, build tasks, and `[[verify]]` gates up front so config
  -- or missing-tool errors fail closed before git worktree creation.
  let (isMultiCell, cells) ←
    match ← resolveGitCells p cfg anchorDir cfgLabel
        s!"compare requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
        allMode suiteFlag jsonMode filter? extrasFlag? suiteArgs harnessFrom? cliStackMb? cliMetric? with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1

  if isMultiCell && saveName?.isSome then
    IO.eprintln "error: --save requires a single benchmark × runtime cell (pass --runtime <rt> / --extra ... / --no-extras / --input / -k)"
    return 1

  if !listMode && !smokeMode && !(allMode && filter?.isSome) then
    for cell in cells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := validateCompareCellConfig p cfg cell.blocks? cell.isSuite cell.metric lbl? then
        IO.eprintln s!"error: {e}"; return 1

  let forceBuild := p.hasFlag "force-build"
  if listMode then
    return ← listSuiteCellsInRef "compare" cfg anchorDir shareCaches (p.hasFlag "no-build") buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? cells jsonMode cliStackMb? warmWorktrees
      forceBuild baseArgsToks candArgsToks sideOv

  let buildTasks ← match resolveBuildTasks cfg cells (p.hasFlag "no-build") buildAtRoot cliStackMb? with
    | .ok ts   => pure ts
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let effSharePaths := cfg.effectiveSharePaths (cells.toList.map (·.sharePaths))

  if smokeMode then
    if cells.any (fun c => !c.isSuite) then
      IO.eprintln "error: --smoke requires a suite benchmark (suite = true or --suite)"
      return 1
    match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
        (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
      if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
        return .error e
      let prepGitCell (cell : CompareCell) : IO (Except String SmokeCellTask) := do
        let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
          | .ok x    => pure x
          | .error e => return .error e
        let pe ← resolvePairEnvs cfg m.argvB m.argvC (some (pair, cell.benchId?)) m.envB (some m.envC) (m.newExeB? <|> cell.runtimeExe?) (m.newExeC? <|> cell.runtimeExe?)
        let (hdr, tagB, tagC) := makePairTags "Compare" (some (pair, cell.benchId?)) cell.runtime? (m.isJitB || m.isJitC) none cell.extras? sideOv
        return .ok {
          headerPrefix := hdr, baseTag := tagB, candTag := tagC,
          extraJson := makeGitJsonFields (some (pair, cell.benchId?)) cell.runtime? none cell.extras? sideOv,
          argvB := m.argvB, cwdB := pair.baseCwd, envB := pe.envB, unsetB := pe.unsetB,
          argvC := m.argvC, cwdC := pair.candCwd, envC := pe.envC, unsetC := pe.unsetC,
          filter? := cell.filter?, timeoutMs := (cell.timeoutSeconds.getD 300) * 1000,
          allowSkipIntersection := false, minStackBytes := cell.minStackBytes,
          seedEnvKeysB? := cell.seedEnv?,
          seedEnvKeysC? := cell.seedEnv?
        }
      runSmokeCellItems cells prepGitCell (makeGitJsonFields (some (pair, none)) none none none sideOv) jsonMode
    with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1

  -- When `--all -k` has suite benchmarks, defer `[[verify]]` expansion until after
  -- `narrowGitSuiteCells` so dropped stacks never fail preflight and surviving runtime-less
  -- stacks still fail closed on applicable `{runtime}` verify gates.
  let deferVerifyUntilNarrowed := allMode && filter?.isSome && cells.any (·.isSuite)
  let verifyGatesPre ←
    if runVerify && !deferVerifyUntilNarrowed then
      match ← expandVerifyGates cfg cells anchorDir (buildTasks.isEmpty && candRef == worktreeRef) cliStackMb? with
      | .ok gs   => pure gs
      | .error e => IO.eprintln s!"error: {e}"; return 1
    else pure #[]

  match ← withCaffeinate <| withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
      (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
    if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells baseArgsToks candArgsToks sideOv with
      | .ok cs   => pure cs
      | .error e => return .error e
    for cell in activeCells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := validateCompareCellConfig p cfg cell.blocks? cell.isSuite cell.metric lbl? then
        return .error e
    let verifyGates ←
      if runVerify && deferVerifyUntilNarrowed then
        match ← expandVerifyGates cfg activeCells anchorDir (buildTasks.isEmpty && candRef == worktreeRef) cliStackMb? with
        | .ok gs   => pure gs
        | .error e => return .error e
      else pure verifyGatesPre
    let activeBenchIds : Array String := activeCells.filterMap (·.benchGroup?)
    let uvCandOverridesRef ← IO.mkRef (#[] : Array ((String × Option MatrixExtrasOpt) × String × String))
    let runCell (cell : CompareCell) (batchK : PosNat) : IO (Except String CompareOutcome) := do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      let bp ← match resolveBlockParams p cfg cell.blocks? lbl? with
        | .ok x    => pure x
        | .error e => return .error e
      let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
        | .ok x    => pure x
        | .error e => return .error e
      if let (some rt, some oldExe, some newExe) := (cell.runtime?, cell.runtimeExe?, m.newExeC?) then
        if newExe != oldExe then
          let k := (rt, uvEffectiveExtras? cell.uvSpec?)
          uvCandOverridesRef.modify fun arr =>
            if arr.any (·.1 == k) then arr else arr.push (k, oldExe, newExe)
      if cell.isSuite then
        let tMs := (cell.timeoutSeconds.getD 300) * 1000
        runPairedSuiteCompare cfg p bp.uMax bp.minWin m.argvB pair.baseCwd m.argvC pair.candCwd
          (some (pair, cell.benchId?)) batchK cell.runtime? m.isJitB m.envB cell.filter? tMs none m.isJitC (some m.envC) cell.extras? cell.minStackBytes bp.uMaxExplicit bp.minWinExplicit cell.benchGroup? cell.explicitJit? cell.explicitJit? cell.seedEnv? cell.objectives sideOv
          (rtExeB? := m.newExeB? <|> cell.runtimeExe?) (rtExeC? := m.newExeC? <|> cell.runtimeExe?)
      else
        let tMs := (cell.timeoutSeconds.getD 120) * 1000
        runPairedCompare cfg p bp.uMax bp.minWin m.argvB pair.baseCwd m.argvC pair.candCwd
          (some (pair, cell.benchId?)) batchK cell.runtime? (m.isJitB || m.isJitC) m.envB tMs none (some m.envC) cell.extras? cell.minStackBytes cell.metric bp.uMaxExplicit bp.minWinExplicit cell.benchGroup? cell.objectives sideOv
          (rtExeB? := m.newExeB? <|> cell.runtimeExe?) (rtExeC? := m.newExeC? <|> cell.runtimeExe?)
    let resolveActiveVerifyGates : IO (Except String (Array ResolvedVerifyGate)) := do
      let kept := verifyGates.filter fun g =>
        let benchOk := g.benchmarks.isEmpty || g.benchmarks.any (activeBenchIds.contains ·)
        let rtOk := match g.runtime? with
          | none    => true
          | some rt =>
            activeCells.any fun c =>
              c.runtime? == some rt && uvEffectiveExtras? c.uvSpec? == g.effExtras? &&
              (g.benchmarks.isEmpty || match c.benchGroup? with | some bid => g.benchmarks.contains bid | none => false)
        benchOk && rtOk
      let mut overrides ← uvCandOverridesRef.get
      for g in kept do
        if let some rt := g.runtime? then
          let gk := (rt, g.effExtras?)
          if !overrides.any (·.1 == gk) then
            if let some cell := activeCells.find? (fun c => c.runtime? == some rt && uvEffectiveExtras? c.uvSpec? == gk.2) then
              if let (some oldExe, some _) := (cell.runtimeExe?, cell.uvSpec?) then
                match ← resolveWorktreeUvArgv #[oldExe] cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot pair.candSha? pair.candSubmoduleStamps with
                | .error e => return .error e
                | .ok (_, some newExe) =>
                  if newExe != oldExe then overrides := overrides.push (gk, oldExe, newExe)
                | .ok (_, none) => pure ()
      return .ok <| kept.map fun g =>
        match g.runtime? with
        | some rt =>
          let gk := (rt, g.effExtras?)
          match overrides.find? (·.1 == gk) with
          | some (_, oldExe, newExe) =>
            { g with
              argv := g.argv.map (·.replace oldExe newExe)
              env := g.env.map fun (k, v) => (k, v.replace oldExe newExe)
              runtimeExe? := g.runtimeExe?.map (·.replace oldExe newExe) }
          | none                     => g
        | none => g
    if isMultiCell then
      let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
      let batchK : PosNat := ⟨max 1 activeCells.size, by omega⟩
      let mut outcomes : Array CompareOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runCell cell batchK with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let perfVerdict := aggregateSuiteVerdict (outcomes.toList.map CompareOutcome.verdict)
      -- Skip `[[verify]]` (and any verify-only UV overrides) when performance/parity already failed.
      let (verifyOutcomes, failedGate?) ←
        if runVerify && perfVerdict.exitCode == 0 then
          match ← resolveActiveVerifyGates with
          | .error e => return .error e
          | .ok gs   => runVerifyGates cfg gs pair anchorDir shareCaches
        else pure (#[], none)
      let suiteVerdict := applyVerifyGate perfVerdict failedGate?
      let rc ← emitMultiCellCompareOutcomes outcomes perfVerdict suiteVerdict verifyOutcomes
        batchK (sharedOutcomeFloorBps outcomes floorBps) (makeGitJsonFields (some (pair, none)) none none none sideOv) jsonMode verbose
      return .ok rc
    else
      let some cell := activeCells[0]? | return .error "no benchmark cell to compare"
      match ← runCell cell PosNat.one with
      | .error e => return .error e
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then
            match ← resolveActiveVerifyGates with
            | .error e => return .error e
            | .ok gs   => runVerifyGates cfg gs pair anchorDir shareCaches
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        let saveOut? ← match saveName? with
          | none => pure none
          | some sn =>
            let (gitSha?, gitDirty?) ←
              if candRef == worktreeRef then captureGitSnapshotMeta anchorDir
              else pure (pair.candSha?, some false)
            let inputMeta? := cell.input? <|> (p.flag? "input" |>.map (·.as! String))
            let cmdMeta? := if cell.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (cellSavedEx?, cellSavedAllEx?) := savedExtrasFields cell.uvSpec? cell.extras?
            let savedSuiteArgs := if cell.isSuite then suiteArgs ++ candArgsToks else suiteArgs
            let savedExtraArgs := if cell.isSuite then #[] else candArgsToks
            match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o finalVerdict finalReason?
                cell.benchId? cell.runtime? (cell.uvSpec?.map UvRuntimeSpec.summary) cell.filter? savedSuiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? cellSavedEx? cellSavedAllEx? savedExtraArgs sideOv.candEnv with
            | .ok so   => pure (some so)
            | .error e => return .error e
        emitSingleCompareResult o finalVerdict finalReason? verifyOutcomes saveOut? jsonMode verbose
        return .ok finalVerdict.exitCode
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private structure ProbeOutcome where
  parityMismatch   : Bool := false
  isSuite          : Bool := false
  metric           : CompareMetric := .wall
  benchGroup?      : Option String := none
  cellLabel        : String := ""
  headerPrefix     : String
  baseWallNs       : Nat := 0
  candWallNs       : Nat := 0
  baseMetricMedian : Nat := 0
  candMetricMedian : Nat := 0
  deltaBps         : Int := 0
  factor           : Float := 0.0
  baseUser?        : Option Nat := none
  candUser?        : Option Nat := none
  baseInst?        : Option Nat := none
  candInst?        : Option Nat := none
  baseCyc?         : Option Nat := none
  candCyc?         : Option Nat := none
  baseMinFaults?   : Option Nat := none
  candMinFaults?   : Option Nat := none
  basePeakMemBytes : Nat := 0
  candPeakMemBytes : Nat := 0
  memDeltaBps      : Int := 0
  jsonFields       : List (String × Json)
  renderText       : IO Unit

private def ProbeOutcome.jsonObj (o : ProbeOutcome) : Json :=
  Json.mkObj o.jsonFields

private def ProbeOutcome.exitCode (o : ProbeOutcome) : UInt32 :=
  if o.parityMismatch then Verdict.parityMismatch.exitCode else 0

private def emitSingleProbeOutcome (o : ProbeOutcome) (jsonMode : Bool) : IO UInt32 := do
  if jsonMode then
    IO.println o.jsonObj.pretty
  else
    o.renderText
  return o.exitCode

private def probeOutcomeToSummaryRow (o : ProbeOutcome) : MultiCellSummaryRow :=
  let lbl := if o.cellLabel.isEmpty then o.headerPrefix else o.cellLabel
  let basePrim :=
    if o.isSuite then 0
    else if o.metric == .wall then o.baseWallNs
    else o.baseMetricMedian
  let candPrim :=
    if o.isSuite then 0
    else if o.metric == .wall then o.candWallNs
    else o.candMetricMedian
  { label := lbl
    group := o.benchGroup?.getD (deriveBenchGroup lbl)
    metric := o.metric
    isSuite := o.isSuite
    verdict? := if o.parityMismatch then some Verdict.parityMismatch.name else none
    parityMismatch := o.parityMismatch
    basePrimary := basePrim
    candPrimary := candPrim
    deltaBps := o.deltaBps
    factor := o.factor
    baseWallNs := o.baseWallNs
    candWallNs := o.candWallNs
    baseUserNs? := o.baseUser?
    candUserNs? := o.candUser?
    baseInst? := o.baseInst?
    candInst? := o.candInst?
    baseCyc? := o.baseCyc?
    candCyc? := o.candCyc?
    baseMinFaults? := o.baseMinFaults?
    candMinFaults? := o.candMinFaults?
    basePeakMem := o.basePeakMemBytes
    candPeakMem := o.candPeakMemBytes
    memDeltaBps := o.memDeltaBps }

private def emitMultiCellProbeOutcomes (outcomes : Array ProbeOutcome)
    (gitOrRtFields : List (String × Json)) (multiProfileNote? : Option String)
    (jsonMode : Bool) : IO UInt32 := do
  let anyMismatch := outcomes.any (·.parityMismatch)
  let summaryRows := outcomes.map probeOutcomeToSummaryRow
  if jsonMode then
    let verdictStr := if anyMismatch then Verdict.parityMismatch.name else "OK"
    let noteFields : List (String × Json) := match multiProfileNote? with
      | some note => [("profile_note", Json.str note)]
      | none      => []
    let fields := [
      ("command", Json.str "probe"), ("suite", Json.bool true),
      ("verdict", Json.str verdictStr),
      ("benchmarks", Json.arr (outcomes.map ProbeOutcome.jsonObj))
    ] ++ gitOrRtFields ++ multiCellRollupJsonFields summaryRows ++ noteFields
    IO.println <| (Json.mkObj fields).pretty
  else
    for i in 0...<outcomes.size do
      let some o := outcomes[i]? | continue
      if i > 0 then IO.println ""
      o.renderText
    if let some note := multiProfileNote? then
      IO.println ""
      IO.println s!"Note: {note}"
    if outcomes.size > 1 then
      IO.println ""
      printMultiCellTable summaryRows (isProbe := true)
    if anyMismatch then
      IO.println ""
      IO.println s!"Probe Verdict ({outcomes.size} {plural outcomes.size "cell" "cells"}): {Verdict.parityMismatch.name}"
  return if anyMismatch then Verdict.parityMismatch.exitCode else 0

/-- Capture paired live profiles on baseline and candidate with a locked backend/sub-backend,
    retrying both sides symmetrically under the sub-backend's portable fallback (e.g.
    `python/tachyon -> python/itimer`, `jvm/asprof -> jvm/jfr`) when allowed and the primary
    sub-backend succeeds on baseline but is unavailable on candidate, and computing the normalized
    owned-code McKenney diff. Also returns the effective locked `(ProfilerOpt, Option ProfilerSubBackend)`
    so per-case probe loops keep all cases on the exact same backend/sub-backend. -/
def capturePairedProbeProfilesWithLock
    (profilerOpt : ProfilerOpt) (profReps timeoutMs minStackBytes : Nat)
    (baseTag candTag : String)
    (argvB : Array String) (cwdB : String) (envB : Array (String × String)) (unsetB : Array String)
    (isOwnedB : String → Option String → Bool)
    (argvC : Array String) (cwdC : String) (envC : Array (String × String)) (unsetC : Array String)
    (isOwnedC : String → Option String → Bool)
    (timingScope isSuite : Bool)
    (rootB? rootC? : Option String) (extraRootsB extraRootsC : List String := [])
    (stdinFileB? : Option String := none) (stdinFileC? : Option String := none)
    (event : ProfileEvent := .cpu)
    (subLock? : Option ProfilerSubBackend := none)
    (failOnUnavail? : Option Bool := none) :
    IO (Except String (String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend))) := do
  if profilerOpt == .none then return .ok ("none", none, none, none)
  let mkDiff (pUsed : ProfilerOpt) (irB irC : ProfileIR) (nB nC : Option String) (scopedB scopedC : Bool)
      (lock? : Option (ProfilerOpt × Option ProfilerSubBackend)) :
      String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend) :=
    let steadyNote? :=
      if isSuite then
        if scopedB && scopedC then some "live profile scoped to suite window [READY, DONE]"
        else if scopedB != scopedC then some "live profile steady-state scoping differed between baseline and candidate"
        else some "live profile captures whole-process suite execution"
      else if timingScope then
        if scopedB && scopedC then some "live profile scoped to steady-state [READY, DONE]"
        else if scopedB != scopedC then some "live profile steady-state scoping differed between baseline and candidate"
        else some "live profile captures whole-process execution (startup/teardown included)"
      else none
    let noteOut? := joinNotes? [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·), steadyNote?]
    (pUsed.asStr, noteOut?, some (diffOwnedProfiles irB irC rootB? rootC? extraRootsB extraRootsC), lock?)
  let effFailOnUnavail := failOnUnavail?.getD (profilerOpt != .auto)
  let degradeOrFail (msg : String) :
      Except String (String × Option String × Option (Array McKenneyEntry × Int) × Option (ProfilerOpt × Option ProfilerSubBackend)) :=
    if !effFailOnUnavail then .ok ("none", some msg, none, none)
    else .error msg
  let bothPy := isPythonCommand argvB && isPythonCommand argvC
  let bothJava := isJavaCommand argvB && isJavaCommand argvC
  let allowLangAuto := profilerOpt != .auto || bothPy || bothJava
  let capB (opt : ProfilerOpt) (lock? : Option ProfilerSubBackend) :=
    captureLiveProfileMulti argvB isOwnedB opt profReps timeoutMs cwdB envB lock? timingScope unsetB
      (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes)
      (stdinFile? := stdinFileB?) (allowLangAuto := allowLangAuto) (failOnUnavailable := effFailOnUnavail)
      (event := event)
  let capC (opt : ProfilerOpt) (lock? : Option ProfilerSubBackend) :=
    captureLiveProfileMulti argvC isOwnedC opt profReps timeoutMs cwdC envC lock? timingScope unsetC
      (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes)
      (stdinFile? := stdinFileC?) (allowLangAuto := allowLangAuto) (failOnUnavailable := effFailOnUnavail)
      (event := event)
  match ← capB profilerOpt subLock? with
  | .unavailable reason => return degradeOrFail reason
  | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
  | .captured pB irB nB subB? scopedB =>
    let effSub? := subLock? <|> subB?
    let allowFallback := subLock?.isNone && (profilerOpt == .auto || profilerOpt == .python || profilerOpt == .jvm)
    let candOpt := profilerOpt.lockAfterCapture pB effSub?
    match ← capC candOpt effSub? with
    | .captured _ irC nC _ scopedC =>
      return .ok (mkDiff pB irB irC nB nC scopedB scopedC (some (candOpt, effSub?)))
    | .failed err =>
      return .error s!"{candTag} profile capture failed: {err}"
    | .unavailable reason =>
      let fb? :=
        if allowFallback then
          (effSub?.bind ProfilerSubBackend.fallback?).filter fun fb =>
            (fb.lockOpt != .python || isPythonCommand argvC) &&
            (fb.lockOpt != .jvm || isJavaCommand argvC) &&
            !(fb == .jvmJfr && event == .wall)
        else none
      match fb? with
      | some fb =>
        match ← capB fb.profilerOpt (some fb) with
        | .captured pB2 irB2 nB2 _ scopedB2 =>
          match ← capC fb.profilerOpt (some fb) with
          | .captured _ irC2 nC2 _ scopedC2 =>
            return .ok (mkDiff pB2 irB2 irC2 nB2 nC2 scopedB2 scopedC2 (some (fb.profilerOpt, some fb)))
          | .unavailable r2 =>
            return degradeOrFail s!"{candTag} profile unavailable after {fb.asStr} fallback: {r2}"
          | .failed e2 =>
            return .error s!"{candTag} profile capture failed ({fb.asStr}): {e2}"
        | .unavailable r1 =>
          return degradeOrFail s!"{baseTag} profile unavailable after {fb.asStr} fallback: {r1}"
        | .failed e1 =>
          return .error s!"{baseTag} profile capture failed ({fb.asStr}): {e1}"
      | none =>
        return degradeOrFail s!"{candTag} profile unavailable: {reason}"

/-- Capture paired live profiles on baseline and candidate with a locked backend/sub-backend,
    retrying both sides symmetrically under the sub-backend's portable fallback when allowed,
    and computing the normalized owned-code McKenney diff. -/
def capturePairedProbeProfiles
    (profilerOpt : ProfilerOpt) (profReps timeoutMs minStackBytes : Nat)
    (baseTag candTag : String)
    (argvB : Array String) (cwdB : String) (envB : Array (String × String)) (unsetB : Array String)
    (isOwnedB : String → Option String → Bool)
    (argvC : Array String) (cwdC : String) (envC : Array (String × String)) (unsetC : Array String)
    (isOwnedC : String → Option String → Bool)
    (timingScope isSuite : Bool)
    (rootB? rootC? : Option String) (extraRootsB extraRootsC : List String := [])
    (stdinFileB? : Option String := none) (stdinFileC? : Option String := none)
    (event : ProfileEvent := .cpu) :
    IO (Except String (String × Option String × Option (Array McKenneyEntry × Int))) := do
  match ← capturePairedProbeProfilesWithLock profilerOpt profReps timeoutMs minStackBytes
      baseTag candTag argvB cwdB envB unsetB isOwnedB argvC cwdC envC unsetC isOwnedC
      timingScope isSuite rootB? rootC? extraRootsB extraRootsC stdinFileB? stdinFileC? event with
  | .ok (p, n, d, _) => return .ok (p, n, d)
  | .error e         => return .error e

private structure ProbeCaseProfileSummary where
  caseId        : String
  basePerIterNs : Nat
  candPerIterNs : Nat
  deltaBps      : Int
  factor        : Float
  profilerUsed  : String
  note?         : Option String := none
  diffs?        : Option (Array McKenneyEntry × Int) := none

/-- Rank paired suite cases for `probe --profile-cases N`: largest `|deltaBps|` first, breaking
    ties by slower `max basePerIterNs candPerIterNs` descending, then lexicographically by `id`. -/
def rankProbeCasesForProfiling (cases : Array SuiteCaseReport) : Array SuiteCaseReport :=
  cases.qsort fun a b =>
    let da := a.deltaBps.natAbs
    let db := b.deltaBps.natAbs
    if da != db then da > db
    else
      let ma := max a.basePerIterNs a.candPerIterNs
      let mb := max b.basePerIterNs b.candPerIterNs
      if ma != mb then ma > mb
      else a.id < b.id

private def runPairedProbe (cfg : Config) (p : Parsed) (reps : Nat) (profilerOpt : ProfilerOpt)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (runtime? : Option String := none)
    (extraEnv : Array (String × String) := #[]) (timeoutMs : Nat := 120000)
    (runtimePair? : Option RuntimePairMeta := none)
    (isJit : Bool := false)
    (extraEnvC? : Option (Array (String × String)) := none)
    (extras? : Option MatrixExtrasOpt := none)
    (minStackBytes : Nat := 0)
    (benchGroup? : Option String := none)
    (benchOwnedPrefixes? : Option (List String) := none)
    (sideOv : SideOverrides := {})
    (metric : CompareMetric := .wall)
    (noWarmup : Bool := false)
    (rtExeB? : Option String := none) (rtExeC? : Option String := none) :
    IO (Except String ProbeOutcome) := do
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras? sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta? runtime? isJit runtimePair? extras? sideOv
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg benchOwnedPrefixes?
  let cwdReal? ← resolveCwdReal?
  let cwdBReal? ← resolveOptRealDir cwdB
  let cwdCReal? ← resolveOptRealDir cwdC
  let baseRoots := match gitMeta? with
    | some (pair, _) => [pair.baseCwd, pair.baseRoot]
    | none           => cwdBReal?.toList ++ cwdReal?.toList
  let candRoots := match gitMeta? with
    | some (pair, _) => [pair.candCwd, pair.candRoot]
    | none           => cwdCReal?.toList ++ cwdReal?.toList
  let pe ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC? rtExeB? rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let (uvSitesB, uvOwnedB) ← uvVenvOwnershipInfo argvB rtExeB? envB
  let (uvSitesC, uvOwnedC) ← uvVenvOwnershipInfo argvC rtExeC? envC
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots uvSitesB uvOwnedB
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots uvSitesC uvOwnedC

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("metric", Json.str metric.asStr),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := false, metric, benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let mut expectedSteady? : Option Bool := none
  if !noWarmup then
    let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes unsetB unsetC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity warmB warmC then
      return .ok (mkParityOutcome reason)
    let ws ← match checkTimingModeParity none warmB warmC with
      | .ok s         => pure s
      | .error reason => return .ok (mkParityOutcome reason)
    if (extractMetricSample metric warmB).isNone || (extractMetricSample metric warmC).isNone then
      return .error (metricUnavailableError metric)
    expectedSteady? := some ws

  let mut basePrimary : Array Nat := Array.emptyWithCapacity reps
  let mut candPrimary : Array Nat := Array.emptyWithCapacity reps
  let mut baseWalls : Array Nat := Array.emptyWithCapacity reps
  let mut candWalls : Array Nat := Array.emptyWithCapacity reps
  let mut baseFullWalls : Array Nat := Array.emptyWithCapacity reps
  let mut candFullWalls : Array Nat := Array.emptyWithCapacity reps
  let mut tel : PairTelemetryAcc := PairTelemetryAcc.emptyWithCapacity reps
  for _ in 0...<reps do
    let (resB, resC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC timeoutMs minStackBytes unsetB unsetC with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity resB resC then
      return .ok (mkParityOutcome reason)
    let curSteady ← match checkTimingModeParity expectedSteady? resB resC with
      | .ok s         => pure s
      | .error reason => return .ok (mkParityOutcome reason)
    expectedSteady? := some curSteady
    let (some bPrim, some cPrim) := (extractMetricSample metric resB, extractMetricSample metric resC)
      | return .error (metricUnavailableError metric)
    basePrimary := basePrimary.push bPrim
    candPrimary := candPrimary.push cPrim
    baseWalls := baseWalls.push resB.effectiveWallNs
    candWalls := candWalls.push resC.effectiveWallNs
    baseFullWalls := baseFullWalls.push resB.wallNs
    candFullWalls := candFullWalls.push resC.wallNs
    tel := tel.push resB resC curSteady

  let useSteady := expectedSteady? == some true
  let medBWall := medianNat baseWalls
  let medCWall := medianNat candWalls
  let medBFull := medianNat baseFullWalls
  let medCFull := medianNat candFullWalls
  let medBMetric := medianNat basePrimary
  let medCMetric := medianNat candPrimary
  let ts := tel.summarize (useMeanForCpu := false)
  let deltaBps : Int := relDeltaBps medBMetric medCMetric
  let factor : Float := speedupRatio medBMetric medCMetric
  let pmuGapWarn? := taskScopedPmuWarning? metric ts.baseUser? ts.candUser? ts.baseCyc? ts.candCyc?

  let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
  let profReps := chooseProfileReps (max medBFull medCFull) (reps == 1) profilerOpt
    (isPythonCommand argvB || isPythonCommand argvC)
  let (profilerUsed, profileNote?, diffs?) ← match ← capturePairedProbeProfiles
      profilerOpt profReps timeoutMs minStackBytes baseTag candTag
      argvB cwdB envB unsetB isOwnedB argvC cwdC envC unsetC isOwnedC
      useSteady (isSuite := false)
      (gitMeta?.map (·.1.baseRoot) <|> cwdBReal?) (gitMeta?.map (·.1.candRoot) <|> cwdCReal?)
      uvSitesB uvSitesC
      (event := profileEvent) with
    | .ok x    => pure x
    | .error e => return .error e

  let coreFieldsBase : List (String × Json) := [
    ("command", "probe"), ("reps", reps), ("metric", Json.str metric.asStr),
    ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
    ("delta_bps", deltaBps), ("factor", jsonFloat factor),
    ("base_peak_mem_bytes", ts.basePeakMem), ("cand_peak_mem_bytes", ts.candPeakMem), ("mem_delta_bps", ts.memDeltaBps),
    ("profiler", profilerUsed)
  ]
  let metricFields : List (String × Json) :=
    if metric != .wall then
      [("base_metric_median", toJson medBMetric), ("cand_metric_median", toJson medCMetric)] ++
      (if useSteady then [("metric_scope", Json.str "whole_process")] else [])
    else []
  let pmuWarnFields : List (String × Json) := match pmuGapWarn? with
    | some w => [("pmu_warning", Json.str w)]
    | none   => []
  let warmupFields : List (String × Json) :=
    if noWarmup then [("warmup", Json.bool false)] else []
  let coreFields : List (String × Json) :=
    coreFieldsBase ++ metricFields ++ warmupFields ++ profileEventJsonFields profileEvent (profilerUsed != "none")
  let steadyFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", "steady_state"),
       ("base_startup_ns", ts.baseStartupNs), ("cand_startup_ns", ts.candStartupNs),
       ("base_full_wall_ns", medBFull), ("cand_full_wall_ns", medCFull)]
    else []
  let mut fields : List (String × Json) :=
    coreFields ++ steadyFields ++ ts.jsonFields ++ pmuWarnFields ++ pCoreJsonFields ts.basePCore? ts.candPCore? ts.pCoreWarning? ++ gitJsonFields
  if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
  if let some (diffs, totDelta) := diffs? then
    fields := fields ++ mcKenneyDiffJsonFields diffs totDelta profileEvent
  let renderText : IO Unit := do
    let warmTag := if noWarmup then ", no warmup" else ""
    IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"}{warmTag})"
    let userSysLine? := fmtPairUserSysLine? ts.baseUser? ts.candUser? ts.baseSys? ts.candSys?
    let lblW := if metric != .wall then 24 else if useSteady then 22 else if userSysLine?.isSome then 19 else 14
    if metric == .wall then
      let metricLbl := padRight (if useSteady then "Steady-state (median):" else "Time (median):") lblW
      IO.println s!"  {metricLbl} {fmtDurationNs medBWall} -> {fmtDurationNs medCWall} ({fmtTimeDeltaWithFactor medBWall deltaBps factor})"
    else
      let testedLbl := padRight s!"{metric.displayName} (median):" lblW
      IO.println s!"  {testedLbl} {fmtMetricVal metric medBMetric} -> {fmtMetricVal metric medCMetric} ({fmtMetricDeltaWithFactor metric medBMetric deltaBps factor})"
      let wallLbl := padRight (if useSteady then "Steady-state (median):" else "Time (median):") lblW
      let wallDelta := relDeltaBps medBWall medCWall
      let wallFac := speedupRatio medBWall medCWall
      IO.println s!"  {wallLbl} {fmtDurationNs medBWall} -> {fmtDurationNs medCWall} ({fmtTimeDeltaWithFactor medBWall wallDelta wallFac})"
    if useSteady then
      IO.println s!"  {padRight "Startup (median):" lblW} {fmtDurationNs ts.baseStartupNs} -> {fmtDurationNs ts.candStartupNs}"
    IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes ts.basePeakMem} -> {fmtBytes ts.candPeakMem} ({fmtPeakRssDelta ts.basePeakMem ts.memDeltaBps})"
    if let some usLine := userSysLine? then
      IO.println s!"  {padRight "User/Sys (median):" lblW} {usLine}"
    if let some cpuLine := fmtPairCpuLine? ts.baseInst? ts.candInst? ts.baseCyc? ts.candCyc? ts.baseIpcX100? ts.candIpcX100? then
      IO.println s!"  {padRight "CPU (median):" lblW} {cpuLine}"
    if let some osLine := fmtPairRusageLine? ts.baseMinFaults? ts.candMinFaults? ts.baseMajFaults? ts.candMajFaults? ts.baseVolCtx? ts.candVolCtx? ts.baseInvolCtx? ts.candInvolCtx? then
      IO.println s!"  {padRight "OS (median):" lblW} {osLine}"
    if useSteady && metric != .wall then
      IO.println s!"  Note: primary metric '{metric.asStr}' measures whole-process execution (not scoped to READY..DONE)"
    if let some w := ts.pCoreWarning? then
      IO.println s!"  Warning: {w}"
    if let some w := ts.involCtxWarn? then
      IO.println s!"  Warning: {w}"
    if let some w := pmuGapWarn? then
      IO.println s!"  Warning: {w}"
    if let some note := profileNote? then
      IO.println s!"  Note: {note}"
    if let some (diffs, totDelta) := diffs? then
      let evTag := fmtProfilerTag profilerUsed profileEvent
      printMcKenneyDiff s!"Owned-Code McKenney Diff{evTag}" diffs totDelta (event := profileEvent)
  return .ok {
    parityMismatch := false, isSuite := false, metric, benchGroup?, cellLabel, headerPrefix,
    baseWallNs := medBWall, candWallNs := medCWall,
    baseMetricMedian := medBMetric, candMetricMedian := medCMetric,
    deltaBps, factor,
    baseUser? := ts.baseUser?, candUser? := ts.candUser?,
    baseInst? := ts.baseInst?, candInst? := ts.candInst?,
    baseCyc? := ts.baseCyc?, candCyc? := ts.candCyc?,
    baseMinFaults? := ts.baseMinFaults?, candMinFaults? := ts.candMinFaults?,
    basePeakMemBytes := ts.basePeakMem, candPeakMemBytes := ts.candPeakMem, memDeltaBps := ts.memDeltaBps,
    jsonFields := fields, renderText
  }

private def runPairedSuiteProbe (cfg : Config) (p : Parsed) (reps : Nat) (profilerOpt : ProfilerOpt)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (runtime? : Option String := none)
    (extraEnv : Array (String × String) := #[]) (filter? : Option String := none)
    (timeoutMs : Nat := 300000) (isJitB : Bool := false)
    (harnessFrom? : Option HarnessFrom := none)
    (runtimePair? : Option RuntimePairMeta := none)
    (isJitC : Bool := isJitB)
    (extraEnvC? : Option (Array (String × String)) := none)
    (extras? : Option MatrixExtrasOpt := none)
    (minStackBytes : Nat := 0)
    (benchGroup? : Option String := none)
    (explicitJitB? : Option Bool := none) (explicitJitC? : Option Bool := explicitJitB?)
    (seedEnvKeys? : Option (Array String) := none)
    (benchOwnedPrefixes? : Option (List String) := none)
    (sideOv : SideOverrides := {})
    (rtExeB? : Option String := none) (rtExeC? : Option String := none) :
    IO (Except String ProbeOutcome) := do
  let isJit := isJitB || isJitC
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras? sideOv
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta? runtime? isJit runtimePair? extras? sideOv
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg benchOwnedPrefixes?
  let cwdReal? ← resolveCwdReal?
  let cwdBReal? ← resolveOptRealDir cwdB
  let cwdCReal? ← resolveOptRealDir cwdC
  let baseRoots := match gitMeta? with
    | some (pair, _) =>
      [pair.baseCwd, pair.baseRoot] ++
      (if harnessFrom? == some .cand then [pair.candCwd, pair.candRoot] else [])
    | none           => cwdBReal?.toList ++ cwdReal?.toList
  let candRoots := match gitMeta? with
    | some (pair, _) =>
      [pair.candCwd, pair.candRoot] ++
      (if harnessFrom? == some .base then [pair.baseCwd, pair.baseRoot] else [])
    | none           => cwdCReal?.toList ++ cwdReal?.toList
  let pe ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC? rtExeB? rtExeC?
  let (envB, unsetB, envC, unsetC) := (pe.envB, pe.unsetB, pe.envC, pe.unsetC)
  let (uvSitesB, uvOwnedB) ← uvVenvOwnershipInfo argvB rtExeB? envB
  let (uvSitesC, uvOwnedC) ← uvVenvOwnershipInfo argvC rtExeC? envC
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots uvSitesB uvOwnedB
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots uvSitesC uvOwnedC

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := true, benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let allowSkipInt := runtimePair?.isSome
  IO.FS.withTempDir fun tmpDir => do
    let w ← match ← runPairedSuiteWave argvB cwdB envB baseTag argvC cwdC envC candTag
        filter? timeoutMs isJitB none (some reps) (fun _ _ => pure ()) isJitC allowSkipInt minStackBytes
        explicitJitB? explicitJitC? seedEnvKeys? seedEnvKeys? unsetB unsetC with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn)
      | .ok (.ok w)      => pure w
    let cal := w.cal
    let baseAct0 := cal.singleRoundActive
    let bWaveAct := w.baseSuite.cases.filter (·.isActive)
    let cWaveAct := w.candSuite.cases.filter (·.isActive)
    let lastBaseDiag := bWaveAct.map (·.diagnostics?)
    let lastCandDiag := cWaveAct.map (·.diagnostics?)
    let skipped0 := w.baseSuite.cases.filter (!·.isActive)
    let baseCaseNs := w.baseRoundNs
    let candCaseNs := w.candRoundNs
    let medBWall := w.baseWall / max 1 reps
    let medCWall := w.candWall / max 1 reps
    let medBMem := w.baseMem
    let medCMem := w.candMem
    let basePCore? := w.basePCore
    let candPCore? := w.candPCore
    let probeBaseCaseDeltas := w.baseCasePCoreDeltas
    let probeCandCaseDeltas := w.candCasePCoreDeltas

    let m := baseAct0.size
    let mut caseReports : Array SuiteCaseReport := Array.emptyWithCapacity m
    let mut ratioItems : Array (String × Nat × Nat) := Array.emptyWithCapacity m
    for i in 0...<m do
      let metaCase := baseAct0[i]!
      let bArr := baseCaseNs[i]!
      let cArr := candCaseNs[i]!
      let medB := medianNat bArr
      let medC := medianNat cArr
      let iters := max 1 metaCase.iters
      let dBps : Int := relDeltaBps medB medC
      let fac := speedupRatio medB medC
      ratioItems := ratioItems.push (metaCase.group, medB, medC)
      caseReports := caseReports.push {
        id := metaCase.id, group := metaCase.group, iters,
        parity? := metaCase.parity, extraInfo? := metaCase.extraInfo,
        baseDiagnostics? := lastBaseDiag[i]?.join, candDiagnostics? := lastCandDiag[i]?.join,
        basePerIterNs := medB / iters, candPerIterNs := medC / iters,
        baseMedianPerIterNs? := some (medB / iters), candMedianPerIterNs? := some (medC / iters),
        baseIqrPerIterNs? := some (iqrNat bArr / iters), candIqrPerIterNs? := some (iqrNat cArr / iters),
        baseMinPerIterNs? := some (minNat bArr / iters), candMinPerIterNs? := some (minNat cArr / iters),
        deltaBps := dBps, factor := fac
      }
    let rollup := computeSuiteRatioRollup ratioItems
    let overallGeo? := rollup.overallGeo
    let groups := rollup.groups
    let skippedTriples := skipped0.map fun s => (s.id, s.group, s.skipped.getD "skipped")
    let suiteSummary : SuiteSummaryDisplay := {
      activeCount := m, geoCount := rollup.geoCount, skippedCases := skippedTriples,
      overallGeoFactor := overallGeo?, minFactor := rollup.minFac?, maxFactor := rollup.maxFac?,
      groups, cases := caseReports
    }
    let memDeltaBps : Int := relDeltaBps medBMem medCMem
    let (probeSkewedCases, probeLowCasePCore?) :=
      summarizeProbeCasePCore (baseAct0.map (·.id)) probeBaseCaseDeltas probeCandCaseDeltas
    let pCoreWarn? := formatSuiteCasePCoreWarning? basePCore? candPCore? probeSkewedCases probeLowCasePCore?

    let extraRootsB := (match gitMeta?, harnessFrom? with
      | some (pair, _), some .cand => [pair.candRoot]
      | _, _                       => []) ++ uvSitesB
    let extraRootsC := (match gitMeta?, harnessFrom? with
      | some (pair, _), some .base => [pair.baseRoot]
      | _, _                       => []) ++ uvSitesC
    let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
    let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
    let mut profilerUsed : String := "none"
    let mut profileNote? : Option String := none
    let mut diffs? : Option (Array McKenneyEntry × Int) := none
    let mut caseProfiles : Array ProbeCaseProfileSummary := #[]
    if profilerOpt != .none then
      let timingScope := cal.hasTimingFdB && cal.hasTimingFdC
      let (pEnvB, pUnsetB) ← buildWorkerEnv envB cal.seed (effectiveSeedEnvKeys argvB seedEnvKeys?) filter? cal.effIsJitB "bench" (keepTimingFd := timingScope) unsetB
      let (pEnvC, pUnsetC) ← buildWorkerEnv envC cal.seed (effectiveSeedEnvKeys argvC seedEnvKeys?) filter? cal.effIsJitC "bench" (keepTimingFd := timingScope) unsetC
      let rootB? := gitMeta?.map (·.1.baseRoot) <|> cwdBReal?
      let rootC? := gitMeta?.map (·.1.candRoot) <|> cwdCReal?
      match profileCasesN? with
      | some topN =>
        let ranked := rankProbeCasesForProfiling caseReports
        let targets := ranked.extract 0 topN
        let baseProfMap : Std.HashMap String SuiteProfileCase :=
          cal.profileCasesB.foldl (fun mp c => mp.insert c.id c) {}
        let candProfMap : Std.HashMap String SuiteProfileCase :=
          cal.profileCasesC.foldl (fun mp c => mp.insert c.id c) {}
        let mut lockedOpt := profilerOpt
        let mut lockedSub? : Option ProfilerSubBackend := none
        let mut firstCaptured := false
        for ti in 0...<targets.size do
          let some cr := targets[ti]? | continue
          if let (some pcB, some pcC) := (baseProfMap.get? cr.id, candProfMap.get? cr.id) then
            let caseCycleNs := #[max pcB.estCycleNs pcC.estCycleNs]
            let caseAllCold := pcB.cold || pcC.cold
            let replayPathB ← writeProfileReplayFile tmpDir s!"probe_replay_case_{ti}_b.jsonl"
              #[pcB] filter? cal.effIsJitB cal.hasGcB cal.seed (some caseCycleNs) (some caseAllCold)
            let replayPathC ← writeProfileReplayFile tmpDir s!"probe_replay_case_{ti}_c.jsonl"
              #[pcC] filter? cal.effIsJitC cal.hasGcC cal.seed (some caseCycleNs) (some caseAllCold)
            match ← capturePairedProbeProfilesWithLock
                lockedOpt 1 timeoutMs minStackBytes baseTag candTag
                argvB cwdB pEnvB pUnsetB isOwnedB argvC cwdC pEnvC pUnsetC isOwnedC
                (timingScope := timingScope) (isSuite := true)
                rootB? rootC? extraRootsB extraRootsC
                (stdinFileB? := some replayPathB) (stdinFileC? := some replayPathC)
                (event := profileEvent) (subLock? := lockedSub?)
                (failOnUnavail? := some (!firstCaptured && profilerOpt != .auto)) with
            | .error e => return .error e
            | .ok (pUsed, cNote?, cDiffs?, lock?) =>
              if cDiffs?.isNone && !firstCaptured then
                profileNote? := cNote?
                break
              if !firstCaptured then
                firstCaptured := true
                profilerUsed := pUsed
                if let some (lOpt, lSub?) := lock? then
                  lockedOpt := lOpt
                  lockedSub? := lSub?
              caseProfiles := caseProfiles.push {
                caseId := cr.id,
                basePerIterNs := cr.basePerIterNs,
                candPerIterNs := cr.candPerIterNs,
                deltaBps := cr.deltaBps,
                factor := cr.factor,
                profilerUsed := pUsed,
                note? := cNote?,
                diffs? := cDiffs?
              }
      | none =>
        let allCold := cal.profileCasesB.all (·.cold) && cal.profileCasesC.all (·.cold)
        let replayPathB ← writeProfileReplayFile tmpDir "probe_replay_b.jsonl" cal.profileCasesB filter? cal.effIsJitB cal.hasGcB cal.seed (some cal.maxCaseCycleNs) (some allCold)
        let replayPathC ← writeProfileReplayFile tmpDir "probe_replay_c.jsonl" cal.profileCasesC filter? cal.effIsJitC cal.hasGcC cal.seed (some cal.maxCaseCycleNs) (some allCold)
        match ← capturePairedProbeProfiles
            profilerOpt 1 timeoutMs minStackBytes baseTag candTag
            argvB cwdB pEnvB pUnsetB isOwnedB argvC cwdC pEnvC pUnsetC isOwnedC
            (timingScope := timingScope) (isSuite := true)
            rootB? rootC? extraRootsB extraRootsC
            (stdinFileB? := some replayPathB) (stdinFileC? := some replayPathC)
            (event := profileEvent) with
        | .ok (pUsed, note?, ds?) =>
          profilerUsed := pUsed; profileNote? := note?; diffs? := ds?
        | .error e => return .error e

    let singleDelta? : Option Int :=
      if m == 1 && caseReports.size == 1 then some caseReports[0]!.deltaBps else none
    let overallDelta : Int := match singleDelta?, overallGeo? with
      | some d, _       => d
      | none, some gm   => factorToDeltaBps gm
      | none, none      => 0
    let geoFields : List (String × Json) := match overallGeo? with
      | some gm => [("overall_geo_mean_factor", jsonFloat gm),
                    ("overall_geo_mean_delta_bps", toJson overallDelta)]
      | none    => []
    let skippedJson := skippedTriples.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn
    let coreFieldsBase : List (String × Json) := [
      ("command", "probe"), ("suite_mode", Json.bool true), ("reps", reps),
      ("active_cases", toJson m),
      ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
      ("delta_bps", toJson overallDelta), ("factor", jsonFloat (overallGeo?.getD 0.0)),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("profiler", profilerUsed),
      ("groups", Json.arr (groups.map suiteGroupToJson)),
      ("cases", Json.arr (caseReports.map (suiteCaseReportToJson · false)))
    ]
    let coreFields : List (String × Json) :=
      coreFieldsBase ++ profileEventJsonFields profileEvent (profilerUsed != "none")
    let mut fields : List (String × Json) :=
      coreFields ++ geoFields ++ pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields
    if !skippedJson.isEmpty then fields := fields ++ [("skipped", Json.arr skippedJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    if !caseProfiles.isEmpty then
      let cpArr := caseProfiles.map fun cp =>
        let baseF : List (String × Json) := [
          ("id", Json.str cp.caseId),
          ("base_ns_per_iter", toJson cp.basePerIterNs),
          ("cand_ns_per_iter", toJson cp.candPerIterNs),
          ("delta_bps", toJson cp.deltaBps),
          ("factor", jsonFloat cp.factor),
          ("profiler", Json.str cp.profilerUsed)
        ]
        let evF := profileEventJsonFields profileEvent (cp.profilerUsed != "none")
        let diffF : List (String × Json) := match cp.diffs? with
          | some (cDiffs, cTotDelta) => mcKenneyDiffJsonFields cDiffs cTotDelta profileEvent
          | none                     => []
        let noteF : List (String × Json) := match cp.note? with
          | some cn => [("profile_note", Json.str cn)]
          | none    => []
        Json.mkObj (baseF ++ evF ++ diffF ++ noteF)
      fields := fields ++ [("profile_mode", Json.str "per_case"), ("case_profiles", Json.arr cpArr)]
    else if let some (diffs, totDelta) := diffs? then
      fields := fields ++ mcKenneyDiffJsonFields diffs totDelta profileEvent
    let verbose := p.hasFlag "verbose"
    let renderText : IO Unit := do
      IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"}, suite: {m} {plural m "case" "cases"})"
      printSuiteSummary suiteSummary none (showCerts := false) (verbose := verbose)
      IO.println s!"  Peak RSS: {fmtBytes medBMem} -> {fmtBytes medCMem} ({fmtPeakRssDelta medBMem memDeltaBps})"
      if let some w := pCoreWarn? then IO.println s!"  Warning: {w}"
      if let some note := profileNote? then IO.println s!"  Note: {note}"
      if !caseProfiles.isEmpty then
        let evTag := if profileEvent == .cpu then "" else s!", {profileEvent.asStr}"
        IO.println s!"  Per-Case McKenney Diffs (top {caseProfiles.size} largest |Δ|{evTag}):"
        for cp in caseProfiles do
          IO.println s!"    [{cp.caseId}] ({fmtDurationNs cp.basePerIterNs} -> {fmtDurationNs cp.candPerIterNs}, {fmtTimeDeltaWithFactor cp.basePerIterNs cp.deltaBps cp.factor}):"
          if let some cn := cp.note? then
            IO.println s!"      Note: {cn}"
          if let some (cDiffs, cTotDelta) := cp.diffs? then
            let cEvTag := fmtProfilerTag cp.profilerUsed profileEvent
            printMcKenneyDiff s!"Owned-Code McKenney Diff{cEvTag}" cDiffs cTotDelta (indent := "      ") (event := profileEvent)
      else if let some (diffs, totDelta) := diffs? then
        let evTag := fmtProfilerTag profilerUsed profileEvent
        printMcKenneyDiff s!"Owned-Code McKenney Diff{evTag}" diffs totDelta (event := profileEvent)
    return .ok {
      parityMismatch := false, isSuite := true, benchGroup?, cellLabel, headerPrefix,
      baseWallNs := medBWall, candWallNs := medCWall,
      deltaBps := overallDelta, factor := overallGeo?.getD 0.0,
      basePeakMemBytes := medBMem, candPeakMemBytes := medCMem, memDeltaBps,
      jsonFields := fields, renderText
    }

private def multiCellProfileDisabledNote : String :=
  "live profiling skipped in multi-cell probe (pass --profiler auto|samply|perf|xctrace|python|jvm|jfr|asprof to enable, or probe a single cell)"

private def runProbe (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let suiteArgs ← getSuitePassArgs
  match parseOfflineProfilePair p suiteArgs with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (pA, pB)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let profileEvent := (p.flag? "profile-event" |>.map (·.as! ProfileEvent)).getD .cpu
    let (isOwned, normRoot?, normExtras) ← resolveLocalOwnership p cfg ""
    let irA ← match ← loadProfileFile pA isOwned (event := profileEvent) with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let irB ← match ← loadProfileFile pB isOwned (event := profileEvent) with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let (diffs, totDelta) := diffOwnedProfiles irA irB normRoot? normRoot? normExtras normExtras
    if jsonMode then
      let fs : List (String × Json) :=
        [("command", Json.str "probe"), ("profiler", Json.str "file")] ++
        mcKenneyDiffJsonFields diffs totDelta profileEvent ++
        profileEventJsonFields profileEvent
      IO.println <| (Json.mkObj fs).pretty
    else
      let evTag := fmtProfilerTag "file" profileEvent
      printMcKenneyDiff s!"Owned-Code McKenney Profile Diff{evTag}" diffs totDelta (indent := "") (event := profileEvent)
    return 0
  | .ok none => pure ()

  let reps := (p.flag? "reps" |>.map (·.as! Nat)).getD 3
  if reps == 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  if p.hasFlag "warm-worktrees" && p.hasFlag "no-warm-worktrees" then
    IO.eprintln "error: --warm-worktrees and --no-warm-worktrees cannot be combined"
    return 1
  if p.hasFlag "no-build" && p.hasFlag "force-build" then
    IO.eprintln "error: --no-build and --force-build cannot be combined"
    return 1
  let (hasSideOv, sideOv, baseArgsToks, candArgsToks) ← match ← parseSideOverrides p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let explicitProfiler? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let profileCasesN? := p.flag? "profile-cases" |>.map (·.as! Nat)
  if profileCasesN? == some 0 then
    IO.eprintln "error: --profile-cases must be at least 1"
    return 1
  if p.hasFlag "profile-event" && explicitProfiler? == some .none then
    IO.eprintln "error: --profile-event cannot be combined with --profiler none"
    return 1
  if profileCasesN?.isSome && explicitProfiler? == some .none then
    IO.eprintln "error: --profile-cases cannot be combined with --profiler none"
    return 1
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let cliMetric? := p.flag? "metric" |>.map (·.as! CompareMetric)
  let noWarmup := p.hasFlag "no-warmup"
  let allMode := p.hasFlag "all"
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  if p.hasFlag "profile-event" && listMode then
    IO.eprintln "error: --profile-event cannot be combined with --list"
    return 1
  if profileCasesN?.isSome && listMode then
    IO.eprintln "error: --profile-cases cannot be combined with --list"
    return 1
  if cliMetric?.isSome && listMode then
    IO.eprintln "error: --metric cannot be combined with --list"
    return 1
  if noWarmup && listMode then
    IO.eprintln "error: --no-warmup cannot be combined with --list"
    return 1
  let harnessFrom? := p.flag? "harness-from" |>.map (·.as! HarnessFrom)
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match parseExplicitCmdPair p with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cp ← match ← prepareCmdPairTarget p argvB0Raw argvC0Raw suiteFlag filter? suiteArgs cliStackMb? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listCmdBaseSuite "probe" cp filter? jsonMode
    if profileCasesN?.isSome && !cp.isSuite then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if noWarmup && cp.isSuite then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    let effMetric := cp.cfg.effectiveMetric none cliMetric? (isSuite := cp.isSuite)
    if cp.isSuite && effMetric != .wall then
      IO.eprintln s!"error: metric '{effMetric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
      return 1
    let isJitB ← detectRuntimeIsJit none none cp.argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none cp.argvC[0]? "."
    let effProfiler := explicitProfiler?.getD .auto
    let res ←
      if cp.isSuite then
        runPairedSuiteProbe cp.cfg p reps effProfiler cp.argvB "" cp.argvC "" none none cp.envB filter? 300000 isJitB none none isJitC (some cp.envC) none cp.effStackBytes none
      else
        runPairedProbe cp.cfg p reps effProfiler cp.argvB "" cp.argvC "" none none cp.envB 120000 none (isJitB || isJitC) (some cp.envC) none cp.effStackBytes none none {} effMetric noWarmup
    match res with
    | .ok o    => return ← emitSingleProbeOutcome o jsonMode
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  -- Non-git runtime/extras/args/env A/B probe
  -- (supporting single-cell, multi-point `[benchmarks.matrix]`, and `--all` / `--all -k`)
  match parseRuntimePairFlags p hasSideOv sideOv baseArgsToks candArgsToks with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (_, _, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "probe" allMode suiteFlag filter? suiteArgs cliStackMb? cliMetric? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if listMode then
      return ← listRuntimePairSuites "probe" pairs jsonMode
    if isMultiCell && p.hasFlag "profile-event" && explicitProfiler?.isNone then
      IO.eprintln "error: --profile-event in multi-cell probe requires --profiler <backend> (other than 'none')"
      return 1
    if isMultiCell && profileCasesN?.isSome && explicitProfiler?.isNone then
      IO.eprintln "error: --profile-cases in multi-cell probe requires --profiler <backend> (other than 'none')"
      return 1
    if profileCasesN?.isSome && pairs.any (!·.isSuite) then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if profileCasesN?.isSome && activePairs.any (!·.isSuite) then
      IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
      return 1
    if noWarmup && activePairs.any (·.isSuite) then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    for rp in activePairs do
      if rp.isSuite && rp.metric != .wall then
        IO.eprintln s!"error: metric '{rp.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
        return 1
    maybeWarnIdenticalRuntimePair activePairs
    let runPairCell (rp : ResolvedRuntimePair) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let rtPair : Option RuntimePairMeta := some rp.toMeta
      let symRt? := if rp.baseRt? == rp.candRt? then rp.baseRt? else none
      let symEx? := if rp.baseExtras? == rp.candExtras? then rp.baseExtras? else none
      if rp.isSuite then
        runPairedSuiteProbe rp.cfg p reps effProfiler rp.argvB rp.cwd rp.argvC rp.cwd
          none symRt? rp.envB rp.filter? rp.timeoutMs rp.isJitB none rtPair rp.isJitC (some rp.envC) symEx? rp.minStackBytes rp.benchGroup? rp.explicitJitB? rp.explicitJitC? rp.seedEnv? rp.ownedPrefixes?
          (rtExeB? := rp.baseExe?) (rtExeC? := rp.candExe?)
      else
        runPairedProbe rp.cfg p reps effProfiler rp.argvB rp.cwd rp.argvC rp.cwd
          none symRt? rp.envB rp.timeoutMs rtPair (rp.isJitB || rp.isJitC) (some rp.envC) symEx? rp.minStackBytes rp.benchGroup? rp.ownedPrefixes? {} rp.metric noWarmup
          (rtExeB? := rp.baseExe?) (rtExeC? := rp.candExe?)
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then some multiCellProfileDisabledNote
        else none
      let res : Except String (Array ProbeOutcome) ← withCaffeinate do
        let mut outcomes : Array ProbeOutcome := Array.emptyWithCapacity activePairs.size
        for rp in activePairs do
          match ← runPairCell rp effProfiler with
          | .ok o    => outcomes := outcomes.push o
          | .error e =>
            let lbl := rp.benchId?.getD "benchmark"
            return .error s!"benchmark '{lbl}': {e}"
        return .ok outcomes
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok outcomes =>
        let topRtPair : Option RuntimePairMeta := some rpf.toTopMeta
        return ← emitMultiCellProbeOutcomes outcomes (makeGitJsonFields none none topRtPair) multiProfileNote? jsonMode
    else
      let some rp := activePairs[0]? | do IO.eprintln "error: no benchmark cell to probe"; return 1
      let effProfiler := explicitProfiler?.getD .auto
      match ← runPairCell rp effProfiler with
      | .ok o    => return ← emitSingleProbeOutcome o jsonMode
      | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let warmWorktrees ← match resolveWarmWorktreesFlag p cfg with
    | .ok w    => pure w
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let forceBuild := p.hasFlag "force-build"

  let (isMultiCell, cells) ←
    match ← resolveGitCells p cfg anchorDir cfgLabel
        s!"probe requires --cmd-base/--cmd-cand, --profile-base/--profile-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
        allMode suiteFlag jsonMode filter? extrasFlag? suiteArgs harnessFrom? cliStackMb? cliMetric? with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1

  if listMode then
    return ← listSuiteCellsInRef "probe" cfg anchorDir shareCaches (p.hasFlag "no-build") buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? cells jsonMode cliStackMb? warmWorktrees
      forceBuild baseArgsToks candArgsToks sideOv

  if isMultiCell && p.hasFlag "profile-event" && explicitProfiler?.isNone then
    IO.eprintln "error: --profile-event in multi-cell probe requires --profiler <backend> (other than 'none')"
    return 1
  if isMultiCell && profileCasesN?.isSome && explicitProfiler?.isNone then
    IO.eprintln "error: --profile-cases in multi-cell probe requires --profiler <backend> (other than 'none')"
    return 1
  if profileCasesN?.isSome && cells.any (!·.isSuite) then
    IO.eprintln "error: --profile-cases requires a suite benchmark (suite = true or --suite)"
    return 1
  if !(allMode && filter?.isSome) then
    if noWarmup && cells.any (·.isSuite) then
      IO.eprintln "error: --no-warmup is only supported for non-suite benchmarks"
      return 1
    for cell in cells do
      if cell.isSuite && cell.metric != .wall then
        IO.eprintln s!"error: metric '{cell.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
        return 1

  let buildTasks ← match resolveBuildTasks cfg cells (p.hasFlag "no-build") buildAtRoot cliStackMb? with
    | .ok ts   => pure ts
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let effSharePaths := cfg.effectiveSharePaths (cells.toList.map (·.sharePaths))

  let runGitProbe := withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches)
      (sharePaths := effSharePaths) (warmWorktrees := warmWorktrees) fun pair => do
    if let .error e := ← buildGitPairTasks buildTasks pair forceBuild then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells baseArgsToks candArgsToks sideOv with
      | .ok cs   => pure cs
      | .error e => return .error e
    if profileCasesN?.isSome && activeCells.any (!·.isSuite) then
      return .error "--profile-cases requires a suite benchmark (suite = true or --suite)"
    if noWarmup && activeCells.any (·.isSuite) then
      return .error "--no-warmup is only supported for non-suite benchmarks"
    for cell in activeCells do
      if cell.isSuite && cell.metric != .wall then
        return .error s!"metric '{cell.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
    let runCell (cell : CompareCell) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let m ← match ← materializeGitCell cfg pair cell anchorDir shareCaches jsonMode harnessFrom? baseArgsToks candArgsToks sideOv with
        | .ok x    => pure x
        | .error e => return .error e
      if cell.isSuite then
        let tMs := (cell.timeoutSeconds.getD 300) * 1000
        runPairedSuiteProbe cfg p reps effProfiler m.argvB pair.baseCwd m.argvC pair.candCwd
          (some (pair, cell.benchId?)) cell.runtime? m.envB cell.filter? tMs m.isJitB harnessFrom? none m.isJitC (some m.envC) cell.extras? cell.minStackBytes cell.benchGroup? cell.explicitJit? cell.explicitJit? cell.seedEnv? cell.ownedPrefixes? sideOv
          (rtExeB? := m.newExeB? <|> cell.runtimeExe?) (rtExeC? := m.newExeC? <|> cell.runtimeExe?)
      else
        let tMs := (cell.timeoutSeconds.getD 120) * 1000
        runPairedProbe cfg p reps effProfiler m.argvB pair.baseCwd m.argvC pair.candCwd
          (some (pair, cell.benchId?)) cell.runtime? m.envB tMs none (m.isJitB || m.isJitC) (some m.envC) cell.extras? cell.minStackBytes cell.benchGroup? cell.ownedPrefixes? sideOv cell.metric noWarmup
          (rtExeB? := m.newExeB? <|> cell.runtimeExe?) (rtExeC? := m.newExeC? <|> cell.runtimeExe?)
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then some multiCellProfileDisabledNote
        else none
      let mut outcomes : Array ProbeOutcome := Array.emptyWithCapacity activeCells.size
      for cell in activeCells do
        match ← runCell cell effProfiler with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let rc ← emitMultiCellProbeOutcomes outcomes (makeGitJsonFields (some (pair, none)) none none none sideOv) multiProfileNote? jsonMode
      return .ok rc
    else
      let some cell := activeCells[0]? | return .error "no benchmark cell to probe"
      let effProfiler := explicitProfiler?.getD .auto
      match ← runCell cell effProfiler with
      | .error e => return .error e
      | .ok o    => return .ok (← emitSingleProbeOutcome o jsonMode)
  match ← (if isMultiCell then withCaffeinate runGitProbe else runGitProbe) with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def runStoreCache (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  if p.hasFlag "clean" then
    let ((removed, freedBytes), wtRemoved, wtFreedBytes) ←
      match ← cleanWarmWorktreeCacheAfter anchor (cleanUvVenvCache anchor) with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok x    => pure x
    if isJsonMode p then
      IO.println <| (Json.mkObj [
        ("command", Json.str "store"), ("action", Json.str "cache_clean"),
        ("removed", toJson removed), ("freed_bytes", toJson freedBytes),
        ("worktrees_removed", toJson wtRemoved), ("worktrees_freed_bytes", toJson wtFreedBytes)
      ]).pretty
    else
      IO.println s!"Cleaned {removed} cached uv {plural removed "virtualenv" "virtualenvs"} (freed {fmtBytes freedBytes})."
      if wtRemoved > 0 then
        IO.println s!"Cleaned {wtRemoved} warm {plural wtRemoved "worktree" "worktrees"} (freed {fmtBytes wtFreedBytes})."
    return 0
  else
    let venvs ← match ← listUvVenvCache anchor with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok xs   => pure xs
    let worktrees ← match ← listWarmWorktreeCache anchor with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok xs   => pure xs
    let totalBytes := venvs.foldl (fun acc v => acc + v.sizeBytes) 0
    let wtTotalBytes := worktrees.foldl (fun acc w => acc + w.sizeBytes) 0
    if isJsonMode p then
      let arr := venvs.map fun v => Json.mkObj [
        ("name", Json.str v.name), ("path", Json.str v.path),
        ("ready", Json.bool v.ready), ("size_bytes", toJson v.sizeBytes)
      ]
      let wtArr := worktrees.map fun w =>
        let base : List (String × Json) := [
          ("name", Json.str w.name), ("path", Json.str w.path),
          ("ready", Json.bool w.ready), ("size_bytes", toJson w.sizeBytes)
        ]
        let shaField := match w.headSha? with
          | some sha => [("head_sha", Json.str sha)]
          | none     => []
        Json.mkObj (base ++ shaField)
      IO.println <| (Json.mkObj [
        ("command", Json.str "store"), ("action", Json.str "cache_list"),
        ("count", toJson venvs.size), ("total_bytes", toJson totalBytes),
        ("venvs", Json.arr arr),
        ("worktree_count", toJson worktrees.size), ("worktree_bytes", toJson wtTotalBytes),
        ("worktrees", Json.arr wtArr)
      ]).pretty
    else
      if venvs.isEmpty then
        IO.println "No cached uv virtualenvs in .melpomene/venvs/."
      else
        IO.println s!"Cached uv virtualenvs ({venvs.size}, total {fmtBytes totalBytes}):"
        for v in venvs do
          let st := if v.ready then "ready" else "incomplete"
          IO.println s!"  {v.name} ({fmtBytes v.sizeBytes}, {st})"
      if !worktrees.isEmpty then
        IO.println s!"Warm worktrees ({worktrees.size}, total {fmtBytes wtTotalBytes}):"
        for w in worktrees do
          let st := match w.headSha? with
            | some sha => s!"ready @ {sha.take 7}"
            | none     => "stale"
          IO.println s!"  {w.name} ({fmtBytes w.sizeBytes}, {st})"
    return 0

private def runStoreList (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  match ← listBaselinesWithDiagnostics anchor with
  | .error e                     => IO.eprintln s!"error: {e}"; return 1
  | .ok (snaps, skippedCorrupt)  => printBaselineList snaps (isJsonMode p) skippedCorrupt; return 0

private def runStoreShow (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let name := (p.positionalArg! "name").as! String
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match ← loadBaseline anchor name with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok snap =>
    if filter?.isSome && !snap.suiteMode then
      IO.eprintln "error: --filter requires a suite baseline snapshot"
      return 1
    printBaselineShow snap filter? (isJsonMode p); return 0

private def runStoreDiff (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let baseName := (p.positionalArg! "base").as! String
  let candName := (p.positionalArg! "cand").as! String
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let a ← match ← loadBaseline anchor baseName with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let b ← match ← loadBaseline anchor candName with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match diffBaselines a b filter? with
  | .error e  => IO.eprintln s!"error: {e}"; return 1
  | .ok rep   => printBaselineDiff rep (p.hasFlag "verbose") (isJsonMode p); return 0

private def runStoreDelete (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let name := (p.positionalArg! "name").as! String
  match ← deleteBaseline anchor name with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok ()   =>
    if isJsonMode p then
      IO.println <| (Json.mkObj [("command", Json.str "store"), ("action", Json.str "delete"),
                                 ("deleted", Json.str name)]).pretty
    else
      IO.println s!"Deleted baseline '{name}'."
    return 0

private def diagnoseCmd : Cmd := `[Cli|
  diagnose VIA runDiagnose;
  "Measure wall-time breakdown, attribute hotspots to owned code, or classify scaling (--scale)."
  FLAGS:
    cmd : String;            "Command to execute and profile."
    bench : String;          "Benchmark id from melpomene.toml (default: first default entry)."
    all;                     "Diagnose every default [[benchmarks]] x matrix cell from melpomene.toml."
    runtime : String;        "Runtime executable or alias to substitute for {runtime}."
    extra : String;          "Optional project extra for uv runtimes (repeatable or comma-separated)."
    "all-extras";            "Install all optional project extras for uv runtimes."
    "no-extras";             "Install no optional project extras (clears [uv] default extras)."
    input : String;          "Value to substitute for {input} in benchmark command."
    build;                   "Run the effective build_cmd before diagnosing."
    scale;                   "Classify empirical runtime scaling across input sizes (uses benchmark scales or --scales)."
    scales : String;         "Comma-separated natural-number input sizes (at least 3); implies --scale."
    suite;                   "Treat command as a multi-case suite speaking Worker Protocol v1."
    k, filter : String;      "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
    list;                    "List matched suite cases and exit without running benchmarks."
    smoke;                   "Run each matched suite case once (1 iter + parity check) without timing."
    save : String;           "Save measured timings as a named baseline in .melpomene/baselines/<name>.json."
    overwrite;               "Replace an existing saved baseline when combined with --save."
    reps : Nat;              "Timing repetitions (default: warmup + 3; pass 1 for single-shot)."
    "min-stack-mb" : Nat;    "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    profile : String;            "Offline profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    syms : String;               "Explicit .syms.json sidecar for a Firefox Profiler JSON profile."
    profiler : ProfilerOpt;      "Live capture backend (auto, samply, perf, xctrace, python, jvm, jfr, asprof, or none)."
    "profile-event" : ProfileEvent; "Profiling channel (cpu, wall, lock, or alloc; default: cpu)."
    "profile-cases" : Nat;       "Profile the top N slowest suite cases individually (or up to N alert/slowest cases with --scale --profiler)."
    "owned-prefix" : String;     "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
    v, verbose;              "Print all suite cases and skip reasons without truncation."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def compareCmd : Cmd := `[Cli|
  compare VIA runCompare;
  "Compare baseline vs candidate (git refs, local runtime/extras A/B, or --cmd-base/--cmd-cand)."
  FLAGS:
    base : String;               "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;               "Candidate git ref (default: WORKTREE)."
    bench : String;              "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;            "Single runtime executable or alias to compare (overrides runtimes matrix)."
    extra : String;              "Optional project extra for uv runtimes (repeatable or comma-separated)."
    "all-extras";                "Install all optional project extras for uv runtimes."
    "no-extras";                 "Install no optional project extras (clears [uv] default extras)."
    "base-runtime" : String;     "Baseline runtime alias/exe for non-git runtime-vs-runtime comparison."
    "cand-runtime" : String;     "Candidate runtime alias/exe for non-git runtime-vs-runtime comparison."
    "base-extra" : String;       "Baseline optional extra for local A/B comparison (repeatable or comma-separated)."
    "base-all-extras";           "Install all optional extras on baseline in local A/B comparison."
    "base-no-extras";            "Install no optional extras on baseline in local A/B comparison."
    "cand-extra" : String;       "Candidate optional extra for local A/B comparison (repeatable or comma-separated)."
    "cand-all-extras";           "Install all optional extras on candidate in local A/B comparison."
    "cand-no-extras";            "Install no optional extras on candidate in local A/B comparison."
    "base-args" : String;        "Extra CLI arguments appended to baseline command (repeatable; local A/B unless --base/--cand is set)."
    "cand-args" : String;        "Extra CLI arguments appended to candidate command (repeatable; local A/B unless --base/--cand is set)."
    "base-env" : String;         "Baseline environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
    "cand-env" : String;         "Candidate environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
    all;                         "Compare every default [[benchmarks]] x matrix cell from melpomene.toml."
    suite;                       "Treat command as a multi-case suite speaking Worker Protocol v1."
    k, filter : String;          "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
    list;                        "List matched suite cases and exit without running benchmarks."
    smoke;                       "Run matched suite cases once on both sides and check parity without timing."
    save : String;               "Save candidate timings as a named baseline in .melpomene/baselines/<name>.json."
    overwrite;                   "Replace an existing saved baseline when combined with --save."
    "harness-from" : HarnessFrom; "Bind {harness_root} from 'base' or 'cand' across both refs."
    cmd : String;                "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;              "Value to substitute for {input} in benchmark command."
    "no-build";                  "Skip build_cmd in git-ref comparison mode."
    "force-build";               "Force running build_cmd even when warm worktree build stamps match."
    "no-share-caches";           "Disable sharing/cloning .lake/packages, .venv, and share_paths into worktrees."
    "warm-worktrees";            "Persist and reuse git worktree slots in .melpomene/worktrees/ for faster incremental builds."
    "no-warm-worktrees";         "Disable warm reusable worktrees even if warm_worktrees = true in melpomene.toml."
    verify;                      "Run [[verify]] gates even in local A/B mode."
    "no-verify";                 "Skip [[verify]] post-compare gates."
    "cmd-base" : String;         "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;         "Explicit candidate command (bypasses git-ref mode)."
    blocks : Nat;                "Maximum number of paired blocks."
    "min-win-blocks" : Nat;      "Minimum blocks before certifying a win."
    metric : CompareMetric;      "Primary comparison metric for non-suite benchmarks (wall, instructions, cycles, user, or minor-faults)."
    "min-stack-mb" : Nat;        "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    rope : PercentBps;           "Region of practical equivalence (percent, e.g. 1.0)."
    "max-regression" : PercentBps; "Maximum tolerated slowdown before certifying REGRESSION (percent, e.g. 2.0)."
    "layout-floor" : PercentBps; "Minimum speedup floor for DOMINANT_WIN (percent)."
    "max-memory-regression" : PercentBps; "Maximum tolerated peak-RSS increase before MEMORY_REGRESSION (percent, e.g. 25.0)."
    "memory-floor-mb" : MbBytes; "Minimum absolute peak-RSS increase in MiB required before MEMORY_REGRESSION triggers."
    v, verbose;                  "Print full per-case suite table with medians, rho, and df."
    format : OutputFormat;       "Output format (text or json)."
    json;                        "Shorthand for --format json."
    config : String;             "Path to melpomene.toml."
]

private def probeCmd : Cmd := `[Cli|
  probe VIA runProbe;
  "Fast timing + live or offline owned-code McKenney profile diff (git refs, runtime/extras A/B, commands, or --profile-base/--profile-cand)."
  FLAGS:
    base : String;           "Baseline git ref (default: HEAD; use WORKTREE for live tree)."
    cand : String;           "Candidate git ref (default: WORKTREE)."
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;        "Runtime executable or alias to substitute for {runtime}."
    extra : String;          "Optional project extra for uv runtimes (repeatable or comma-separated)."
    "all-extras";            "Install all optional project extras for uv runtimes."
    "no-extras";             "Install no optional project extras (clears [uv] default extras)."
    "base-runtime" : String; "Baseline runtime alias/exe for non-git runtime-vs-runtime probe."
    "cand-runtime" : String; "Candidate runtime alias/exe for non-git runtime-vs-runtime probe."
    "base-extra" : String;   "Baseline optional extra for local A/B probe (repeatable or comma-separated)."
    "base-all-extras";       "Install all optional extras on baseline in local A/B probe."
    "base-no-extras";        "Install no optional extras on baseline in local A/B probe."
    "cand-extra" : String;   "Candidate optional extra for local A/B probe (repeatable or comma-separated)."
    "cand-all-extras";       "Install all optional extras on candidate in local A/B probe."
    "cand-no-extras";        "Install no optional extras on candidate in local A/B probe."
    "base-args" : String;    "Extra CLI arguments appended to baseline command (repeatable; local A/B unless --base/--cand is set)."
    "cand-args" : String;    "Extra CLI arguments appended to candidate command (repeatable; local A/B unless --base/--cand is set)."
    "base-env" : String;     "Baseline environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
    "cand-env" : String;     "Candidate environment override KEY=VAL (repeatable; local A/B unless --base/--cand is set)."
    all;                     "Probe every default [[benchmarks]] x matrix cell from melpomene.toml."
    suite;                   "Treat command as a multi-case suite speaking Worker Protocol v1."
    k, filter : String;      "Filter suite cases (or multi-cell matrix / --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
    list;                    "List matched suite cases and exit without running benchmarks."
    "harness-from" : HarnessFrom; "Bind {harness_root} from 'base' or 'cand' across both refs."
    cmd : String;            "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;          "Value to substitute for {input} in benchmark command."
    "no-build";              "Skip build_cmd in git-ref mode."
    "force-build";           "Force running build_cmd even when warm worktree build stamps match."
    "no-share-caches";       "Disable sharing/cloning .lake/packages, .venv, and share_paths into worktrees."
    "warm-worktrees";        "Persist and reuse git worktree slots in .melpomene/worktrees/ for faster incremental builds."
    "no-warm-worktrees";     "Disable warm reusable worktrees even if warm_worktrees = true in melpomene.toml."
    "cmd-base" : String;     "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;     "Explicit candidate command (bypasses git-ref mode)."
    "profile-base" : String; "Offline baseline profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    "profile-cand" : String; "Offline candidate profile file (.folded, .json, .json.gz, .jfr, JFR JSON, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    reps : Nat;                  "Paired timing repetitions after warmup (default: 3)."
    "no-warmup";                 "Skip the unmeasured warmup pair before timing reps (non-suite benchmarks)."
    metric : CompareMetric;      "Primary comparison metric for non-suite benchmarks (wall, instructions, cycles, user, or minor-faults)."
    "min-stack-mb" : Nat;        "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    profiler : ProfilerOpt;      "Live capture backend (auto, samply, perf, xctrace, python, jvm, jfr, asprof, or none)."
    "profile-event" : ProfileEvent; "Profiling channel (cpu, wall, lock, or alloc; default: cpu)."
    "profile-cases" : Nat;       "Profile the top N largest-|Δ| suite cases individually (paired McKenney diffs)."
    "owned-prefix" : String;     "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
    v, verbose;              "Print all suite cases and skip reasons without truncation."
    format : OutputFormat;   "Output format (text or json)."
    json;                    "Shorthand for --format json."
    config : String;         "Path to melpomene.toml."
]

private def storeListCmd : Cmd := `[Cli|
  list VIA runStoreList;
  "List saved baseline snapshots in .melpomene/baselines/."
  FLAGS:
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
]

private def storeShowCmd : Cmd := `[Cli|
  "show" VIA runStoreShow;
  "Inspect a saved baseline snapshot."
  FLAGS:
    k, filter : String;    "Filter suite cases by comma-separated OR / +-AND / !exclude substrings."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
  ARGS:
    name : String; "Saved baseline name."
]

private def storeDiffCmd : Cmd := `[Cli|
  diff VIA runStoreDiff;
  "Offline comparison between two saved baseline snapshots (not an interleaved A/B certification)."
  FLAGS:
    k, filter : String;    "Filter suite cases by comma-separated OR / +-AND / !exclude substrings."
    v, verbose;            "Print full matched per-case table."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
  ARGS:
    base : String; "Baseline snapshot name."
    cand : String; "Candidate snapshot name."
]

private def storeDeleteCmd : Cmd := `[Cli|
  delete VIA runStoreDelete;
  "Delete a saved baseline snapshot."
  FLAGS:
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
  ARGS:
    name : String; "Saved baseline name."
]

private def storeCacheCmd : Cmd := `[Cli|
  cache VIA runStoreCache;
  "Inspect or clean (--clean) cached uv virtualenvs and warm worktrees in .melpomene/."
  FLAGS:
    clean;                 "Remove all cached uv virtualenvs and warm worktrees."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
]

private def storeCmd : Cmd := `[Cli|
  store VIA runStoreList;
  "Inspect saved baselines in .melpomene/baselines/ (default: list) and manage cached uv virtualenvs and warm worktrees."
  FLAGS:
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
  SUBCOMMANDS:
    storeListCmd;
    storeShowCmd;
    storeDiffCmd;
    storeDeleteCmd;
    storeCacheCmd
]

private def runDoctor (p : Parsed) : IO UInt32 := do
  if let .error e := ← checkExplicitConfigExists p then
    IO.eprintln s!"error: {e}"
    return 1
  let explicitCfg? := p.flag? "config" |>.map (·.as! String)
  let (anchor, cfgPath?, _) ← resolveConfigAnchorAndPath explicitCfg?
  let hasCfgFile ← match cfgPath? with
    | some _ => pure true
    | none   => (System.FilePath.mk anchor / "melpomene.toml").pathExists
  let cfg? : Option Config ←
    if !hasCfgFile then pure none
    else
      match ← loadConfig cfgPath? anchor with
      | .ok c    => pure (some c)
      | .error e => IO.eprintln s!"error: {e}"; return 1
  let rep ← runDoctorReport cfg? anchor (!p.hasFlag "no-noise")
  renderDoctorReport rep (isJsonMode p)
  return 0

private def doctorCmd : Cmd := `[Cli|
  doctor VIA runDoctor;
  "Inspect host environment, installed profilers/demanglers, manifest FFI coverage, and machine noise floor."
  FLAGS:
    "no-noise";            "Skip the ~200 ms CPU jitter noise-floor probe."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml (auto-discovered if present)."
]

private def runRoot (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 0

private def versionExtension (ver : String) : Extension := {
  extend := fun cmd =>
    cmd.update
      (version? := some ver)
      (flags := cmd.flags.map fun f =>
        if f.longName == "version" then { f with shortName? := some "V" } else f)
}

def mkMelCmd (version : String) : Cmd := `[Cli|
  mel VIA runRoot; ["0.0.0-dev"]
  "Formally grounded performance advisor & verification CLI."
  SUBCOMMANDS:
    doctorCmd;
    diagnoseCmd;
    probeCmd;
    compareCmd;
    storeCmd
  EXTENSIONS:
    versionExtension version;
    helpSubCommand
]

private def suiteSubcmdValueFlags : Array String := Id.run do
  let mut out : Array String := #[]
  for cmd in #[diagnoseCmd, compareCmd, probeCmd] do
    for f in cmd.meta.flags do
      if !f.isParamless then
        let longTok := s!"--{f.longName}"
        if !out.contains longTok then out := out.push longTok
        if let some sn := f.shortName? then
          let shortTok := s!"-{sn}"
          if !out.contains shortTok then out := out.push shortTok
  return out

private def valueTakingSuiteSubcmdFlag (tok : String) : Bool :=
  suiteSubcmdValueFlags.contains tok

/-- Coalesce repeatable `--extra`, `--base-extra`, and `--cand-extra` flags (both `--flag val`
    and `--flag=val`) into comma-separated values before `Cli.Cmd.validate` (which enforces unique
    flags), leaving other flags' values, missing-value invocations, and tokens after `--` untouched. -/
private def coalesceRepeatableExtraFlags (args : List String) : List String :=
  let extraFlags : Array String := match args.head? with
    | some "compare" | some "probe" => #["--extra", "--base-extra", "--cand-extra"]
    | some "diagnose"               => #["--extra"]
    | _                             => #[]
  if extraFlags.isEmpty then args
  else Id.run do
    let matchExtraFlag? (tok : String) : Option (String × Option String) :=
      extraFlags.findSome? fun ef =>
        if tok == ef then some (ef, none)
        else if tok.startsWith (ef ++ "=") then some (ef, some (tok.drop (ef.length + 1)).copy)
        else none
    let mut vals : Std.HashMap String (Array String) := {}
    let mut expectVal := false
    let mut xs := args
    while !xs.isEmpty do
      let tok := xs.head!
      xs := xs.tail!
      if expectVal then expectVal := false; continue
      if tok == "--" then break
      match matchExtraFlag? tok with
      | some (ef, some v) =>
        vals := vals.insert ef ((vals.getD ef #[]).push v)
      | some (ef, none) =>
        if !xs.isEmpty then
          vals := vals.insert ef ((vals.getD ef #[]).push xs.head!)
          xs := xs.tail!
      | none => expectVal := valueTakingSuiteSubcmdFlag tok
    let mut emitted : Std.HashMap String Bool := {}
    let mut out : Array String := #[]
    let mut expectVal2 := false
    let mut ys := args
    while !ys.isEmpty do
      let tok := ys.head!
      ys := ys.tail!
      if expectVal2 then out := out.push tok; expectVal2 := false; continue
      if tok == "--" then out := out.push tok ++ ys.toArray; break
      let mut handled := false
      if let some (ef, inline?) := matchExtraFlag? tok then
        let collected := vals.getD ef #[]
        if collected.size > 1 && (inline?.isSome || !ys.isEmpty) then
          if inline?.isNone then ys := ys.tail!
          if !emitted.contains ef then
            emitted := emitted.insert ef true
            out := out.push ef |>.push (String.intercalate "," collected.toList)
          handled := true
      if !handled then
        out := out.push tok
        expectVal2 := valueTakingSuiteSubcmdFlag tok
    return out.toList

/-- Extract repeatable `--base-args`, `--cand-args`, `--base-env`, and `--cand-env` flags
    losslessly (preserving commas, quotes, spaces, and `=`) while collapsing 2+ occurrences to a
    single flag token for `Cli.Cmd.validate` (which enforces unique flags). Single bare flags
    missing a value are left untouched so `lean4-cli` emits its standard missing-value error. -/
private def extractRepeatableSideFlags (args : List String) :
    List String × Array String × Array String × Array String × Array String :=
  match args.head? with
  | some "compare" | some "probe" =>
    let sideFlags : Array String := #["--base-args", "--cand-args", "--base-env", "--cand-env"]
    let matchSideFlag? (tok : String) : Option (String × Option String) :=
      sideFlags.findSome? fun sf =>
        if tok == sf then some (sf, none)
        else if tok.startsWith (sf ++ "=") then some (sf, some (tok.drop (sf.length + 1)).copy)
        else none
    Id.run do
      let mut vals : Std.HashMap String (Array String) := {}
      let mut expectVal := false
      let mut xs := args
      while !xs.isEmpty do
        let tok := xs.head!
        xs := xs.tail!
        if expectVal then expectVal := false; continue
        if tok == "--" then break
        match matchSideFlag? tok with
        | some (sf, some v) =>
          vals := vals.insert sf ((vals.getD sf #[]).push v)
        | some (sf, none) =>
          if !xs.isEmpty then
            vals := vals.insert sf ((vals.getD sf #[]).push xs.head!)
            xs := xs.tail!
        | none => expectVal := valueTakingSuiteSubcmdFlag tok
      let mut emitted : Std.HashMap String Bool := {}
      let mut out : Array String := #[]
      let mut expectVal2 := false
      let mut ys := args
      while !ys.isEmpty do
        let tok := ys.head!
        ys := ys.tail!
        if expectVal2 then out := out.push tok; expectVal2 := false; continue
        if tok == "--" then out := out.push tok ++ ys.toArray; break
        let mut handled := false
        if let some (sf, inline?) := matchSideFlag? tok then
          let collected := vals.getD sf #[]
          if collected.size > 1 && (inline?.isSome || !ys.isEmpty) then
            if inline?.isNone then ys := ys.tail!
            if !emitted.contains sf then
              emitted := emitted.insert sf true
              out := out.push sf |>.push collected[0]!
            handled := true
        if !handled then
          out := out.push tok
          expectVal2 := valueTakingSuiteSubcmdFlag tok
      return (out.toList, vals.getD "--base-args" #[], vals.getD "--cand-args" #[],
              vals.getD "--base-env" #[], vals.getD "--cand-env" #[])
  | _ => (args, #[], #[], #[], #[])

/-- Split `-- <script_args...>` ONLY for `diagnose`, `compare`, and `probe` (leaving POSIX `--`
    intact for other subcommands such as `store`, and preserving `--` when it appears as the
    argument to a value-taking flag). -/
private def splitSuitePassthroughArgs (args : List String) : List String × Array String :=
  let rec go (xs : List String) (expectVal : Bool) (acc : List String) : List String × Array String :=
    match xs with
    | [] => (acc.reverse, #[])
    | "--" :: rest =>
      if expectVal then go rest false ("--" :: acc)
      else (acc.reverse, rest.toArray)
    | x :: rest =>
      let nextVal := !expectVal && valueTakingSuiteSubcmdFlag x
      go rest nextVal (x :: acc)
  let supportsPass := match args.head? with
    | some "diagnose" | some "compare" | some "probe" => true
    | _ => false
  if supportsPass then go args false [] else (args, #[])

def runCli (args : List String) : IO UInt32 := do
  let version := Melpomene.buildVersion
  let (melArgs0, extraArgs) := splitSuitePassthroughArgs args
  let melArgs1 := coalesceRepeatableExtraFlags melArgs0
  let (melArgs, baseArgsVals, candArgsVals, baseEnvVals, candEnvVals) := extractRepeatableSideFlags melArgs1
  suitePassArgsRef.set extraArgs
  baseArgsFlagRef.set baseArgsVals
  candArgsFlagRef.set candArgsVals
  baseEnvFlagRef.set baseEnvVals
  candEnvFlagRef.set candEnvVals
  try
    (mkMelCmd version).validate melArgs
  finally
    suitePassArgsRef.set #[]
    baseArgsFlagRef.set #[]
    candArgsFlagRef.set #[]
    baseEnvFlagRef.set #[]
    candEnvFlagRef.set #[]
    releaseUvUseLocks

end Melpomene.Cli
