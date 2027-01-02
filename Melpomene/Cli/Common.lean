import Cli
import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git
open Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime

/-- Subcommand-aware pre-parsed CLI extras extracted once in `runCli` before `lean4-cli`
    validation, threaded explicitly into every subcommand handler (zero global `IO.Ref`s). -/
structure CliPreparse where
  suitePassArgs : Array String := #[]
  baseArgsRaw   : Array String := #[]
  candArgsRaw   : Array String := #[]
  baseEnvRaw    : Array String := #[]
  candEnvRaw    : Array String := #[]
  deriving Repr, BEq, Inhabited

def CliPreparse.hasSideOverrides (pre : CliPreparse) : Bool :=
  !pre.baseArgsRaw.isEmpty || !pre.candArgsRaw.isEmpty ||
  !pre.baseEnvRaw.isEmpty || !pre.candEnvRaw.isEmpty

def rejectSuitePassArgs (pre : CliPreparse) : Except String Unit :=
  if pre.suitePassArgs.isEmpty then .ok ()
  else .error "extra arguments after '--' require a suite benchmark (suite = true or --suite)"

inductive OutputFormat where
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

/-- Decimal percentage string (e.g. `"0.5"`, `"1.5"`, `"3"`) parsed to basis points (`50`, `150`, `300`)
    via `Melpomene.Config.parsePercentToBps` (exact decimal round-half-up and `10^12` cap). -/
structure PercentBps where
  bps : Nat
  deriving BEq, Inhabited

instance : ParseableType PercentBps where
  name := "Percent"
  parse? s := (Melpomene.Config.parsePercentToBps s).map PercentBps.mk

/-- Non-negative MiB value (e.g. `"16"`, `"0.5"`, `"1.25"`) parsed cleanly to exact bytes. -/
structure MbBytes where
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
          padded.toNat?.map fun f => w * 1048576 + (f * 1048576 + 500000) / 1000000
    | _ => none

instance : ParseableType MbBytes where
  name := "MiB"
  parse? s := (parseMbToBytes s).map MbBytes.mk

def parseCliObjectives (p : Parsed) : CellObjectives := {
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
    Melpomene.Config.checkUserEnvKey s!"invalid {flagName} '{raw}'" key (allowSuiteTuning := false)
    return (key, val)
  | _ =>
    throw s!"invalid {flagName} '{raw}': expected KEY=VALUE"

private def readRepeatableSideFlag (p : Parsed) (captured : Array String) (flagName : String) :
    Array String :=
  if !captured.isEmpty then captured
  else match p.flag? flagName |>.map (·.as! String) with
    | some v => #[v]
    | none   => #[]

def hasSideOverrideFlags (p : Parsed) (pre : CliPreparse) : Bool :=
  pre.hasSideOverrides ||
  p.hasFlag "base-args" || p.hasFlag "cand-args" ||
  p.hasFlag "base-env" || p.hasFlag "cand-env"

def canonicalizeCliEnv (env : Array (String × String)) : Array (String × String) := Id.run do
  let mut dedup : Array (String × String) := Array.emptyWithCapacity env.size
  for (k, v) in env do
    match dedup.findIdx? (·.1 == k) with
    | some idx => dedup := dedup.set! idx (k, v)
    | none     => dedup := dedup.push (k, v)
  return dedup.qsort fun a b => a.1 < b.1

/-- Parse repeatable `--base-args`, `--cand-args`, `--base-env`, and `--cand-env` flags into
    `(hasAnySideOverride, SideOverrides, baseArgsToks, candArgsToks)`. -/
def parseSideOverrides (p : Parsed) (pre : CliPreparse) :
    Except String (Bool × SideOverrides × Array String × Array String) := do
  if !hasSideOverrideFlags p pre then return (false, {}, #[], #[])
  let rawBaseArgs := readRepeatableSideFlag p pre.baseArgsRaw "base-args"
  let rawCandArgs := readRepeatableSideFlag p pre.candArgsRaw "cand-args"
  let rawBaseEnv := readRepeatableSideFlag p pre.baseEnvRaw "base-env"
  let rawCandEnv := readRepeatableSideFlag p pre.candEnvRaw "cand-env"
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
  let (baseToks, baseDisp?) ← parseArgsArr "--base-args" rawBaseArgs
  let (candToks, candDisp?) ← parseArgsArr "--cand-args" rawCandArgs
  let bEnv ← parseEnvArr "--base-env" rawBaseEnv
  let cEnv ← parseEnvArr "--cand-env" rawCandEnv
  return (true, {
    baseArgs? := baseDisp?, candArgs? := candDisp?, baseEnv := bEnv, candEnv := cEnv
  }, baseToks, candToks)

inductive HarnessFrom where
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

def parseMinStackMbFlag (p : Parsed) : Except String (Option Nat) :=
  match p.flag? "min-stack-mb" |>.map (·.as! Nat) with
  | none   => .ok none
  | some 0 => .error "--min-stack-mb must be a positive integer"
  | some n => .ok (some n)

def validateCommonGitBuildFlags (p : Parsed) : Except String Unit := do
  if p.hasFlag "warm-worktrees" && p.hasFlag "no-warm-worktrees" then
    throw "--warm-worktrees and --no-warm-worktrees cannot be combined"
  if p.hasFlag "no-build" && p.hasFlag "force-build" then
    throw "--no-build and --force-build cannot be combined"

def validateSuiteMetricWall (isSuite : Bool) (metric : CompareMetric)
    (lbl? : Option String := none) : Except String Unit := do
  if isSuite && metric != .wall then
    match lbl? with
    | some lbl =>
      throw s!"benchmark '{lbl}': metric '{metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
    | none =>
      throw s!"metric '{metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"

def extractMetricSample (m : CompareMetric) (r : ExecResult) : Option Nat :=
  match m with
  | .wall         => some r.effectiveWallNs
  | .instructions => r.usage.instructions
  | .cycles       => r.usage.cycles
  | .user         => some r.usage.userNs
  | .minorFaults  => r.usage.minorFaults

def metricUnavailableError (m : CompareMetric) : String :=
  match m with
  | .minorFaults => "metric 'minor-faults' requires wait4 rusage counters, which are unavailable on this host"
  | _            => s!"metric '{m.asStr}' requires hardware performance counters, which are unavailable on this host or for this executable"

def isJsonMode (p : Parsed) : Bool :=
  p.hasFlag "json" || (p.flag? "format" |>.map (·.as! OutputFormat == .json) |>.getD false)

def cfgAnchorAndPathForIO (p : Parsed) : IO (String × Option String) := do
  let (anchor, cfgPath?, _) ← resolveConfigAnchorAndPath (p.flag? "config" |>.map (·.as! String))
  return (anchor, cfgPath?)

def cfgAnchorForIO (p : Parsed) : IO String := do
  return (← cfgAnchorAndPathForIO p).1

def loadCfgFor (p : Parsed) : IO (Except String Config) := do
  let (anchor, cfgPath?) ← cfgAnchorAndPathForIO p
  loadConfig cfgPath? anchor

def checkExplicitConfigExists (p : Parsed) : IO (Except String Unit) := do
  match p.flag? "config" |>.map (·.as! String) with
  | none => return .ok ()
  | some cp =>
    if !(← System.FilePath.pathExists ⟨cp⟩) then
      return .error s!"config file '{cp}' not found"
    return .ok ()

def cfgLabelFor (p : Parsed) : String :=
  (p.flag? "config" |>.map (·.as! String)).getD "melpomene.toml"

/-- Expand late-bound `{harness_root}` across `(argvB, envB)` and `(argvC, envC)` according to
    `hf?` (`base` / `cand` / per-side default). -/
def applyHarnessFrom (hf? : Option HarnessFrom) (argvB : Array String) (cwdB : String)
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

def suiteListObjFields (label : String) (cases : Array SuiteWorkerCaseMeta) :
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

def printListedSuiteCases (cmdName : String) (jsonMode : Bool) (label : String)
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

def printListedSuites (cmdName : String) (jsonMode : Bool)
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
def materializeGitSide (cfg : Config) (pair : GitRefPair) (cell : CompareCell)
    (anchorDir : String) (shareCaches jsonMode fromBase : Bool)
    (harnessFrom? : Option HarnessFrom)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) :
    IO (Except String (Array String × String × Array (String × String) × Array String)) := do
  let (tCwd, tRoot, tSha?, tSubStamps) :=
    if fromBase then (pair.baseCwd, pair.baseRoot, pair.baseSha?, pair.baseSubmoduleStamps)
    else (pair.candCwd, pair.candRoot, pair.candSha?, pair.candSubmoduleStamps)
  let (argvUv, newExe?) ← match ← materializeWorktreeUvCell cell tCwd anchorDir jsonMode tRoot pair.liveRoot tSha? tSubStamps with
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
def listSuiteCellsInRef (cmdName : String) (cfg : Config) (anchorDir : String) (shareCaches : Bool)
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
      let (argvUv, newExe?) ← match ← materializeWorktreeUvCell cell effProjDir anchorDir jsonMode cfg.repoRoot cfg.repoRoot with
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

def parseOwnedPrefixes (p : Parsed) (cfg : Config)
    (benchOwned? : Option (List String) := none) : List String :=
  match p.flag? "owned-prefix" |>.map (·.as! String) with
  | some s => s.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  | none   => match benchOwned? with
    | some ps => ps
    | none    => cfg.ownedPrefixes

def resolveWarmWorktreesFlag (p : Parsed) (cfg : Config) : Except String Bool := do
  if p.hasFlag "warm-worktrees" && p.hasFlag "no-warm-worktrees" then
    throw "--warm-worktrees and --no-warm-worktrees cannot be combined"
  return (cfg.warmWorktrees || p.hasFlag "warm-worktrees") && !p.hasFlag "no-warm-worktrees"

structure ResolvedBlockParams where
  uMax           : Nat
  minWin         : Nat
  uMaxExplicit   : Bool
  minWinExplicit : Bool

def validateCliBlockFlags (p : Parsed) : Except String Unit := do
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

def resolveBlockParams (p : Parsed) (cfg : Config)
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

def parseExtrasSpecFromFlags (p : Parsed) (extraFlag allFlag noFlag : String) :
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

def parseSharedExtrasFlags (p : Parsed) : Except String (Option MatrixExtrasOpt) :=
  parseExtrasSpecFromFlags p "extra" "all-extras" "no-extras"

def hasAnySharedExtrasFlag (p : Parsed) : Bool :=
  p.hasFlag "extra" || p.hasFlag "all-extras" || p.hasFlag "no-extras"

def hasSideExtrasFlag (p : Parsed) : Bool :=
  p.hasFlag "base-extra" || p.hasFlag "base-all-extras" || p.hasFlag "base-no-extras" ||
  p.hasFlag "cand-extra" || p.hasFlag "cand-all-extras" || p.hasFlag "cand-no-extras"

def savedExtrasFields (uvSpec? : Option UvRuntimeSpec) (extrasOverride? : Option MatrixExtrasOpt) :
    Option (Array String) × Option Bool :=
  match uvSpec? with
  | some sp =>
    if sp.allExtras then (none, some true)
    else if !sp.extras.isEmpty then (some (sp.extras.toArray.qsort (· < ·)), none)
    else if extrasOverride?.isSome then (some #[], none)
    else (none, none)
  | none => (none, none)

structure RuntimePairFlags where
  baseRt?      : Option String := none
  candRt?      : Option String := none
  explicitRt   : Bool := false
  baseExtras?  : Option MatrixExtrasOpt := none
  candExtras?  : Option MatrixExtrasOpt := none
  baseArgsToks : Array String := #[]
  candArgsToks : Array String := #[]
  sideOv       : SideOverrides := {}

def parseExplicitCmdPair (p : Parsed) (pre : CliPreparse) (hasCompareFlags : Bool := false) :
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
    hasSideOverrideFlags p pre ||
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

def parseOfflineProfilePair (p : Parsed) (pre : CliPreparse) :
    Except String (Option (String × String)) := do
  let pA? := p.flag? "profile-base" |>.map (·.as! String)
  let pB? := p.flag? "profile-cand" |>.map (·.as! String)
  if pA?.isNone && pB?.isNone then return none
  let hasConflict :=
    p.hasFlag "all" ||
    p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "bench" || p.hasFlag "runtime" ||
    p.hasFlag "base-runtime" || p.hasFlag "cand-runtime" ||
    hasSideOverrideFlags p pre ||
    hasAnySharedExtrasFlag p || hasSideExtrasFlag p ||
    p.hasFlag "suite" || p.hasFlag "filter" || p.hasFlag "list" || p.hasFlag "harness-from" ||
    p.hasFlag "cmd" || p.hasFlag "cmd-base" || p.hasFlag "cmd-cand" || p.hasFlag "input" ||
    p.hasFlag "no-build" || p.hasFlag "force-build" || p.hasFlag "no-share-caches" ||
    p.hasFlag "warm-worktrees" || p.hasFlag "no-warm-worktrees" ||
    p.hasFlag "reps" || p.hasFlag "metric" || p.hasFlag "no-warmup" ||
    p.hasFlag "profiler" || p.hasFlag "profile-cases" || p.hasFlag "min-stack-mb" || p.hasFlag "verbose"
  if hasConflict then
    throw "--profile-base/--profile-cand cannot be combined with execution, git-ref, runtime, suite, or timing flags (--all, --base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --base-args/--cand-args, --base-env/--cand-env, --suite, --filter, --list, --harness-from, --cmd, --cmd-base, --cmd-cand, --input, --no-build, --force-build, --no-share-caches, --warm-worktrees, --no-warm-worktrees, --reps, --metric, --no-warmup, --profiler, --profile-cases, --min-stack-mb, --verbose)"
  if !pre.suitePassArgs.isEmpty then
    throw "extra arguments after '--' cannot be combined with --profile-base/--profile-cand"
  let (some pA, some pB) := (pA?, pB?)
    | throw "--profile-base and --profile-cand must be provided together"
  if pA.isEmpty || pB.isEmpty then
    throw "--profile-base and --profile-cand must be non-empty paths"
  return some (pA, pB)

def parseRuntimeFlag (p : Parsed) : Option String :=
  p.flag? "runtime" |>.map fun f => (f.as! String).trimAscii.copy

/-- Parse local non-git runtime/extras/args/env A/B flags (`--base-runtime`/`--cand-runtime`,
    `--base-extra`/`--cand-extra`, and `--base-args`/`--cand-args`/`--base-env`/`--cand-env`
    when neither `--base` nor `--cand` is set). Returns `none` when standard git-ref mode applies
    (including `--base`/`--cand` combined with `--base-args`/`--cand-args`/`--base-env`/`--cand-env`). -/
def parseRuntimePairFlags (p : Parsed)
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

def parseSaveFlags (p : Parsed) : Except String (Option String × Bool) := do
  let saveName? := p.flag? "save" |>.map fun f => (f.as! String).trimAscii.copy
  let overwrite := p.hasFlag "overwrite"
  if overwrite && saveName?.isNone then
    throw "--overwrite requires --save <name>"
  if let some nm := saveName? then
    validateBaselineName nm
  return (saveName?, overwrite)

def printSmokeSingleResult (jsonMode : Bool) (label : String) (sr : SuiteRunResult) : IO Unit := do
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

def printSmokePairedResult (jsonMode : Bool) (headerPrefix : String)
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

def parseFilterFlag (p : Parsed) : Except String (Option String) :=
  match p.flag? "filter" |>.map (·.as! String) with
  | none => .ok none
  | some raw =>
    let t := raw.trimAscii.copy
    if t.isEmpty || !hasEffectiveFilterTerms t then
      .error "--filter must contain at least one non-empty include or !exclude term"
    else .ok (some t)

/-- Prevent macOS idle/system sleep during long comparisons using `caffeinate -i -s -w <pid>`.
    Automatically exits if `mel` crashes, and is explicitly cleaned up in `finally`. -/
def withCaffeinate (k : IO α) : IO α := do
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

structure ProgressReporter where
  enabled       : Bool
  isTty         : Bool
  labelRef      : IO.Ref String
  startNs       : IO.Ref Nat
  blockStartNs  : IO.Ref Nat
  lastPrintNs   : IO.Ref Nat
  printedNonTty : IO.Ref Bool
  shownTty      : IO.Ref Bool

def ProgressReporter.create (jsonMode : Bool) (label : String) : IO ProgressReporter := do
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

def ProgressReporter.setLabel (pr : ProgressReporter) (label : String) : IO Unit :=
  pr.labelRef.set label

def ProgressReporter.resetBlockClock (pr : ProgressReporter) : IO Unit := do
  pr.blockStartNs.set (← IO.monoNanosNow)

def ProgressReporter.note (pr : ProgressReporter) (msg : String) : IO Unit := do
  if !pr.enabled || !pr.isTty then return
  let now ← IO.monoNanosNow
  let elapsed := now - (← pr.startNs.get)
  let lbl ← pr.labelRef.get
  IO.eprint s!"\r[mel] {lbl}: {msg} (elapsed {fmtEtaSec elapsed})\x1b[K"
  (← IO.getStderr).flush
  pr.shownTty.set true

def ProgressReporter.block (pr : ProgressReporter) (done total : Nat) : IO Unit := do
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

def ProgressReporter.finish (pr : ProgressReporter) : IO Unit := do
  if pr.enabled && pr.isTty && (← pr.shownTty.get) then
    IO.eprint "\r\x1b[K"
    (← IO.getStderr).flush
    pr.shownTty.set false

def chooseProfileReps (wallNs : Nat) (singleShot : Bool) (profilerOpt : ProfilerOpt)
    (isPy : Bool) : Nat :=
  if singleShot || wallNs == 0 || wallNs >= 400000000 then 1
  else if profilerOpt == .python || (profilerOpt == .auto && isPy) then
    min 5 (max 1 (800000000 / wallNs))
  else if wallNs < 150000000 then 3
  else if wallNs < 300000000 then 2
  else 1

def resolveCwdReal? : IO (Option String) := do
  try pure (some (← IO.FS.realPath (← IO.currentDir)).toString)
  catch _ => pure none

def resolveOptRealDir (d : String) : IO (Option String) := do
  if d.isEmpty then return none
  try return some (← IO.FS.realPath ⟨d⟩).toString catch _ => return some d

/-- Resolve `(isOwned, normRoot?, normExtras)` for local commands (`diagnose`, `diagnose --scale`,
    and offline `probe`) from `cfg.repoRoot`, optional execution `cwd`, and current working directory. -/
def resolveLocalOwnership (p : Parsed) (cfg : Config) (cwd : String)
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
def writeProfileReplayFile (dir : System.FilePath) (fileName : String)
    (cases : Array SuiteProfileCase) (filter? : Option String)
    (effIsJit hasGc : Bool) (seed : Nat)
    (maxCycleNs? : Option (Array Nat) := none) (allCold? : Option Bool := none) : IO String := do
  let cycleNs := maxCycleNs?.getD (cases.map (·.estCycleNs))
  let allCold := allCold?.getD (cases.all (·.cold))
  let measRounds := chooseReplayMeasureRounds cycleNs allCold
  let path := (dir / fileName).toString
  IO.FS.writeFile ⟨path⟩ (buildProfileReplayScript cases filter? effIsJit hasGc seed measRounds)
  return path

inductive SaveOutcome where
  | saved (name path : String)
  | refused (name reason : String)

def saveOutcomeJsonFields (res? : Option SaveOutcome) : List (String × Json) :=
  match res? with
  | none => []
  | some (.saved nm dst) =>
    [("baseline_saved", Json.bool true), ("baseline_name", Json.str nm), ("baseline_path", Json.str dst)]
  | some (.refused nm rsn) =>
    [("baseline_saved", Json.bool false), ("baseline_name", Json.str nm), ("baseline_save_refused_reason", Json.str rsn)]

def pickFirstMatrixPoint (b : BenchmarkSpec) (pts : Array ExpandedBenchPoint)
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
def isECoreDip (bp cp : Option Nat) : Bool :=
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

def formatSuiteCasePCoreWarning? (basePCore? candPCore? : Option Nat)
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

structure PairTelemetryAcc where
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

def PairTelemetryAcc.emptyWithCapacity (cap : Nat) : PairTelemetryAcc := {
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

def PairTelemetryAcc.push (a : PairTelemetryAcc) (resB resC : ExecResult)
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

def PairTelemetryAcc.curPCores (a : PairTelemetryAcc) : Option Nat × Option Nat :=
  (if a.basePCores.isEmpty then none else some (meanNat a.basePCores),
   if a.candPCores.isEmpty then none else some (meanNat a.candPCores))

structure PairTelemetryStats where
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

def PairTelemetryAcc.summarize (a : PairTelemetryAcc) (useMeanForCpu : Bool) : PairTelemetryStats :=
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

def PairTelemetryStats.jsonFields (t : PairTelemetryStats) : List (String × Json) :=
  pairTelemetryJsonFields
    t.baseUser? t.candUser? t.baseSys? t.candSys?
    t.baseInst? t.candInst? t.baseCyc? t.candCyc? t.baseIpcX100? t.candIpcX100?
    t.baseMinFaults? t.candMinFaults? t.baseMajFaults? t.candMajFaults?
    t.baseVolCtx? t.candVolCtx? t.baseInvolCtx? t.candInvolCtx? t.involCtxWarn?

/-- Aggregate per-case `(group, baseNs, candNs)` ratios into overall geomean, min/max factor,
    and per-group rollups (shared by `runPairedSuiteCompare` and `runPairedSuiteProbe`). -/
structure SuiteRatioRollup where
  geoCount   : Nat
  overallGeo : Option Float
  minFac?    : Option Float
  maxFac?    : Option Float
  groups     : Array SuiteGroupSummary

def computeSuiteRatioRollup (items : Array (String × Nat × Nat)) : SuiteRatioRollup := Id.run do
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

def resolveSingleCmdGitTarget (p : Parsed) (cfg : Config) (cmdStr : String)
    (anchorDir : String := ".") (quiet : Bool := false) (deferUvProvision : Bool := false)
    (extrasFlag? : Option MatrixExtrasOpt := none)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none) :
    IO (Except String CompareCell) := do
  let inputFlag? := p.flag? "input" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
  let suiteFlag := p.hasFlag "suite"
  match ← resolveTemplateTargetWithUvIO cmdStr [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
      cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir quiet deferUvProvision cfg.uvDefaults [] "" extrasFlag? cfg.vars with
  | .error e => return .error e
  | .ok (argv, rt, argvTemplate?) =>
    let (explicitJit?, isJit) ← detectUvRuntimeIsJit none rt.uvSpec? rt.label? rt.exe? argv anchorDir rt.jit?
    return .ok {
      benchId? := none, runtime? := rt.label?, extras? := extrasFlag?,
      input? := inputFlag?, runtimeExe? := rt.exe?, runtimeArgs := rt.args, runtimeEnv := rt.env,
      uvSpec? := rt.uvSpec?, argvTemplate?,
      argv, isJit, explicitJit?, suite := suiteFlag,
      minStackBytes := cfg.effectiveMinStackBytes none cliMinStackMb?,
      metric := cfg.effectiveMetric none cliMetric? (isSuite := suiteFlag),
      buildCmd? := cfg.buildCmd,
      buildTimeoutMs := cfg.effectiveBuildTimeoutMs none,
      buildEnv := cfg.env.toArray,
      env := rt.env
    }

structure ResolvedRuntimePair where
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

def ResolvedRuntimePair.isSuite (rp : ResolvedRuntimePair) : Bool :=
  rp.suite

def ResolvedRuntimePair.toMeta (rp : ResolvedRuntimePair) : RuntimePairMeta := {
  baseRt := rp.baseRt?.getD "", candRt := rp.candRt?.getD "", benchId? := rp.benchId?,
  baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?,
  baseArgs? := rp.sideOv.baseArgs?, candArgs? := rp.sideOv.candArgs?,
  baseEnv := rp.sideOv.baseEnv, candEnv := rp.sideOv.candEnv
}

def RuntimePairFlags.toTopMeta (rpf : RuntimePairFlags) : RuntimePairMeta := {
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

def maybeWarnIdenticalRuntimePair (pairs : Array ResolvedRuntimePair) : IO Unit := do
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
def resolveRuntimePairCells (p : Parsed) (rpf : RuntimePairFlags) (subcmd : String)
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
def narrowRuntimePairSuites (pairs : Array ResolvedRuntimePair) (allMode : Bool)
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
def narrowGitSuiteCells (cfg : Config) (pair : GitRefPair) (anchorDir cfgLabel : String)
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

structure PreparedCmdPair where
  cfg           : Config
  argvB         : Array String
  argvC         : Array String
  envB          : Array (String × String)
  unsetB        : Array String := #[]
  envC          : Array (String × String)
  unsetC        : Array String := #[]
  isSuite       : Bool
  effStackBytes : Nat

def prepareCmdPairTarget (p : Parsed) (argvB0Raw argvC0Raw : Array String)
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

def listCmdBaseSuite (cmdName : String) (cp : PreparedCmdPair) (filter? : Option String)
    (jsonMode : Bool) : IO UInt32 := do
  if !cp.isSuite then
    IO.eprintln "error: --list requires a suite command (--suite)"
    return 1
  match ← listSuiteWorkerCases cp.argvB "" filter? cp.envB 300000 cp.effStackBytes none cp.unsetB with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok cs   => printListedSuiteCases cmdName jsonMode "cmd-base" cs; return 0

def listRuntimePairSuites (cmdName : String) (pairs : Array ResolvedRuntimePair)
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

def resolveGitCells (p : Parsed) (cfg : Config) (anchorDir cfgLabel missingBenchHint : String)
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
    if c.isSuite then c.appendArgs suiteArgs else c
  if harnessFrom?.isSome && !cells.any (fun c => usesHarnessRoot c.argv (cfg.env.toArray ++ c.env)) then
    return .error "--harness-from requires '{harness_root}' in benchmark command or env"
  return .ok (isMultiCell, cells)

structure MaterializedGitCell where
  argvB    : Array String
  argvC    : Array String
  envB     : Array (String × String)
  envC     : Array (String × String)
  newExeB? : Option String
  newExeC? : Option String
  isJitB   : Bool
  isJitC   : Bool

def materializeGitCell (cfg : Config) (pair : GitRefPair) (cell : CompareCell)
    (anchorDir : String) (shareCaches jsonMode : Bool) (harnessFrom? : Option HarnessFrom)
    (baseArgsToks candArgsToks : Array String := #[]) (sideOv : SideOverrides := {}) :
    IO (Except String MaterializedGitCell) := do
  let (argvBUv, newExeB?) ← match ← materializeWorktreeUvCell cell pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot pair.baseSha? pair.baseSubmoduleStamps with
    | .ok x    => pure x
    | .error e => return .error e
  let (argvCUv, newExeC?) ← match ← materializeWorktreeUvCell cell pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot pair.candSha? pair.candSubmoduleStamps with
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

/-- Resolved baseline/candidate execution endpoints and provenance metadata shared by paired
    `compare` and `probe` runners. -/
structure PairedEndpoints where
  argvB        : Array String
  cwdB         : String := ""
  envB         : Array (String × String) := #[]
  argvC        : Array String
  cwdC         : String := ""
  envC?        : Option (Array (String × String)) := none
  gitMeta?     : Option (GitRefPair × Option String) := none
  runtime?     : Option String := none
  runtimePair? : Option RuntimePairMeta := none
  extras?      : Option MatrixExtrasOpt := none
  sideOv       : SideOverrides := {}
  benchGroup?  : Option String := none
  rtExeB?      : Option String := none
  rtExeC?      : Option String := none

def PairedEndpoints.fromCmdPair (cp : PreparedCmdPair) : PairedEndpoints := {
  argvB := cp.argvB, cwdB := "", envB := cp.envB,
  argvC := cp.argvC, cwdC := "", envC? := some cp.envC
}

def PairedEndpoints.fromRuntimePair (rp : ResolvedRuntimePair) : PairedEndpoints := {
  argvB := rp.argvB, cwdB := rp.cwd, envB := rp.envB,
  argvC := rp.argvC, cwdC := rp.cwd, envC? := some rp.envC,
  runtime? := if rp.baseRt? == rp.candRt? then rp.baseRt? else none,
  runtimePair? := some rp.toMeta,
  extras? := if rp.baseExtras? == rp.candExtras? then rp.baseExtras? else none,
  benchGroup? := rp.benchGroup?,
  rtExeB? := rp.baseExe?, rtExeC? := rp.candExe?
}

def PairedEndpoints.fromGitCell (pair : GitRefPair) (cell : CompareCell) (m : MaterializedGitCell)
    (sideOv : SideOverrides := {}) : PairedEndpoints := {
  argvB := m.argvB, cwdB := pair.baseCwd, envB := m.envB,
  argvC := m.argvC, cwdC := pair.candCwd, envC? := some m.envC,
  gitMeta? := some (pair, cell.benchId?),
  runtime? := cell.runtime?,
  extras? := cell.extras?,
  sideOv,
  benchGroup? := cell.benchGroup?,
  rtExeB? := m.newExeB? <|> cell.runtimeExe?,
  rtExeC? := m.newExeC? <|> cell.runtimeExe?
}

/-- Shared git-ref configuration and expanded cells prepared upfront by both `compare` and `probe`. -/
structure GitRunSetup where
  cfg           : Config
  anchorDir     : String
  cfgLabel      : String
  buildAtRoot   : Bool
  baseRef       : String
  candRef       : String
  shareCaches   : Bool
  warmWorktrees : Bool
  forceBuild    : Bool
  isMultiCell   : Bool
  cells         : Array CompareCell

def prepareGitRunSetup (p : Parsed) (mkMissingBenchHint : String → String)
    (allMode suiteFlag jsonMode : Bool) (filter? : Option String) (suiteArgs : Array String)
    (harnessFrom? : Option HarnessFrom) (cliStackMb? : Option Nat)
    (cliMetric? : Option CompareMetric)
    (saveCheck? : Option (String × Bool) := none) : IO (Except String GitRunSetup) := do
  let extrasFlag? ← match parseSharedExtrasFlags p with
    | .ok x    => pure x
    | .error e => return .error e
  let (cfg, anchorDir, cfgLabel, buildAtRoot) ← match ← loadCompareConfig (p.flag? "config" |>.map (·.as! String)) with
    | .ok x    => pure x
    | .error e => return .error e
  if let some (sn, ov) := saveCheck? then
    if let .error e := ← checkSaveBaselinePrecondition anchorDir sn ov then
      return .error e
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let warmWorktrees ← match resolveWarmWorktreesFlag p cfg with
    | .ok w    => pure w
    | .error e => return .error e
  let forceBuild := p.hasFlag "force-build"
  let (isMultiCell, cells) ← match ← resolveGitCells p cfg anchorDir cfgLabel (mkMissingBenchHint cfgLabel)
      allMode suiteFlag jsonMode filter? extrasFlag? suiteArgs harnessFrom? cliStackMb? cliMetric? with
    | .ok x    => pure x
    | .error e => return .error e
  return .ok {
    cfg, anchorDir, cfgLabel, buildAtRoot, baseRef, candRef,
    shareCaches, warmWorktrees, forceBuild, isMultiCell, cells
  }

end Melpomene.Cli
