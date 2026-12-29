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

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling Melpomene.Git
open Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime

/-- Extra script arguments forwarded after `--` in `runCli` for `{py_suite}` benchmarks. -/
private initialize suitePassArgsRef : IO.Ref (Array String) ← IO.mkRef #[]

private def getSuitePassArgs : IO (Array String) :=
  suitePassArgsRef.get

export Melpomene.Runtime (resolveRuntimeExe detectRuntimeIsJit)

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
  name := "auto|samply|perf|xctrace|python|none"
  parse?
    | "auto"    => some .auto
    | "samply"  => some .samply
    | "perf"    => some .perf
    | "xctrace" => some .xctrace
    | "python"  => some .python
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

private def dirHasProjectMarkers (dir : String) : IO Bool := do
  let (lang, _, _) ← detectLanguage dir
  if lang != "unknown" then return true
  let p : System.FilePath := ⟨dir⟩
  for mf in ["uv.lock", "uv.toml", "setup.cfg", "requirements.txt"] do
    if ← (p / mf).pathExists then return true
  return false

/-- Resolve `(projectAnchorDir, effectiveConfigPath?)` consistently with `loadCompareConfig`:
    - With `--config <cp>`: anchor to `<cp>`'s parent dir when inside a git repo, when it contains
      project markers (e.g. `pyproject.toml`, `uv.lock`, `Cargo.toml`, `lakefile.lean`), or when
      CWD itself is not inside a git repo; fall back to `"."` when an external overlay config
      outside any project directory targets a git repo in CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo and
      `<repoRoot>/melpomene.toml` exists, anchor to `repoRoot` so `diagnose`/`compare`/`store`
      all share the same config and `.melpomene/baselines/` store from any subdirectory. -/
private def cfgAnchorAndPathForIO (p : Parsed) : IO (String × Option String) := do
  match p.flag? "config" |>.map (·.as! String) with
  | some cp =>
    let parentDir := (System.FilePath.mk cp).parent.map (·.toString) |>.getD "."
    let anchor ← match ← resolveRepo parentDir with
      | .ok _    => pure parentDir
      | .error _ =>
        if ← dirHasProjectMarkers parentDir then pure parentDir
        else
          match ← resolveRepo "." with
          | .ok _    => pure "."
          | .error _ => pure parentDir
    return (anchor, some cp)
  | none =>
    if ← System.FilePath.pathExists ⟨"melpomene.toml"⟩ then
      return (".", none)
    match ← resolveRepo "." with
    | .ok (repoRoot, _) =>
      let rootCfg := System.FilePath.mk repoRoot / "melpomene.toml"
      if ← rootCfg.pathExists then
        return (repoRoot, some rootCfg.toString)
      return (".", none)
    | .error _ => return (".", none)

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

/-- Rewrite `{py_suite}` benchmark path arguments so baseline and candidate execute the same
    benchmark harness (from `cand` or `base`) while preserving each ref's `PYTHONPATH` isolation.
    Rewrites both relative tokens and `{repo_root}`-anchored paths when `repoRoot` lies inside
    `liveRoot` (preserving any config subdirectory under `liveRoot`, and leaving external paths
    outside the git repository untouched). -/
private def applyHarnessFrom (hf? : Option HarnessFrom) (argvB : Array String) (cwdB : String)
    (argvC : Array String) (cwdC : String) (repoRoot : String := "")
    (liveRoot : String := "") (baseRoot : String := "") (candRoot : String := "") :
    Array String × Array String :=
  let cleanDir (r : String) : String := (r.dropEndWhile (· == '/')).toString
  let cleanRepo := cleanDir repoRoot
  let cleanLive := cleanDir liveRoot
  let repoTargetFor (srcRoot : String) : Option String :=
    if cleanRepo.isEmpty then none
    else if cleanLive.isEmpty || cleanRepo == cleanLive then
      let sr := cleanDir srcRoot
      if sr.isEmpty then none else some sr
    else if cleanRepo.startsWith (cleanLive ++ "/") then
      let sub := (cleanRepo.drop (cleanLive.length + 1)).toString
      let sr := cleanDir srcRoot
      if sr.isEmpty then none else some (System.FilePath.mk sr / sub).toString
    else
      none
  let repoPfx := if cleanRepo.isEmpty then "" else cleanRepo ++ "/"
  let rewriteFrom (argv : Array String) (srcCwd srcRoot : String) : Array String :=
    let baseDir := if srcCwd.isEmpty then System.FilePath.mk "." else System.FilePath.mk srcCwd
    let targetRoot? := repoTargetFor srcRoot
    match argv.findIdx? (·.contains "{py_suite}") with
    | none => argv
    | some idx =>
      Id.run do
        let mut out := argv
        for i in [idx + 1 : argv.size] do
          let tok := argv[i]!
          if tok == "--" then break
          if !tok.isEmpty && !tok.startsWith "-" then
            if !tok.startsWith "/" then
              out := out.set! i (baseDir / tok).toString
            else if let some tRoot := targetRoot? then
              if cleanDir tok == cleanRepo then
                out := out.set! i tRoot
              else if !repoPfx.isEmpty && tok.startsWith repoPfx then
                let rel := (tok.drop repoPfx.length).toString
                out := out.set! i (System.FilePath.mk tRoot / rel).toString
        return out
  match hf? with
  | none       => (argvB, argvC)
  | some .cand => (rewriteFrom argvB cwdC candRoot, rewriteFrom argvC cwdC candRoot)
  | some .base => (rewriteFrom argvB cwdB baseRoot, rewriteFrom argvC cwdB baseRoot)

private def suiteListObjFields (label : String) (cases : Array SuiteWorkerCaseMeta) :
    List (String × Json) :=
  let active := cases.filter (·.skipped.isNone)
  let skipped := cases.filter (·.skipped.isSome)
  let cJson := cases.map fun c =>
    let fs : List (String × Json) := [
      ("id", Json.str c.id), ("group", Json.str c.group), ("active", Json.bool c.skipped.isNone)
    ] ++ (match c.skipped with | some r => [("skipped", Json.str r)] | none => [])
    Json.mkObj fs
  [("target", Json.str label), ("active_cases", toJson active.size),
   ("skipped_cases", toJson skipped.size), ("cases", Json.arr cJson)]

private def printListedSuiteCases (cmdName : String) (jsonMode : Bool) (label : String)
    (cases : Array SuiteWorkerCaseMeta) : IO Unit := do
  if jsonMode then
    IO.println <| (Json.mkObj ([("command", Json.str cmdName), ("list", Json.bool true)] ++
      suiteListObjFields label cases)).pretty
  else
    let active := cases.filter (·.skipped.isNone)
    let skipped := cases.filter (·.skipped.isSome)
    IO.println s!"Suite Cases [{label}] ({active.size} active, {skipped.size} skipped):"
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

/-- List `{py_suite}` cases for `compare --list` and `probe --list`, honoring `--base`/`--cand`/
    `--harness-from` (materializing non-`WORKTREE` refs via `withGitRefPair` when requested, while
    keeping the common `WORKTREE` listing fast without creating worktrees). -/
private def listSuiteCellsInRef (cmdName : String) (cfg : Config) (anchorDir : String) (shareCaches : Bool)
    (buildArgv? : Option (Array String)) (buildAtRoot : Bool) (baseRef candRef : String)
    (explicitBase : Bool) (harnessFrom? : Option HarnessFrom) (suiteCells : Array CompareCell)
    (jsonMode : Bool) (buildStackBytes : Nat := 0) : IO UInt32 := do
  let mut uniqueCells : Array ((String × Option String × Option String) × CompareCell) := #[]
  for cell in suiteCells do
    let key := (cell.benchId?.getD "suite", cell.runtime?, cell.extras?.map MatrixExtrasOpt.tag)
    if !uniqueCells.any (·.1 == key) then
      uniqueCells := uniqueCells.push (key, cell)
  let labelFor (bid : String) (rt? : Option String) (ex? : Option MatrixExtrasOpt) : String :=
    let hasMultiRt := (uniqueCells.filter (·.1.1 == bid)).size > 1
    let effRt? := if hasMultiRt then rt? else none
    (formatCellLabel (some bid) effRt? ex?).getD bid
  let targetFromBase := harnessFrom? == some .base
  let targetRef := if targetFromBase then baseRef else candRef
  let needGit := targetRef != worktreeRef || (explicitBase && baseRef != worktreeRef)
  if !needGit then
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.mkEmpty uniqueCells.size
    let listCwd := if anchorDir != "." then anchorDir else ""
    let effProjDir := if listCwd.isEmpty then anchorDir else listCwd
    for ((bid, rt?, _), cell) in uniqueCells do
      let lbl := labelFor bid rt? cell.extras?
      let (argvUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? effProjDir anchorDir jsonMode cfg.repoRoot cfg.repoRoot with
        | .ok x    => pure x
        | .error e => IO.eprintln s!"error: benchmark '{lbl}': {e}"; return 1
      let argv0 ← resolveAnchorVenvArgv argvUv anchorDir true
      let listEnv ← ensureUvProjectPythonPath cell.uvSpec? cfg.repoRoot effProjDir (cfg.env.toArray ++ cell.env) argv0
      let res ← withPySuiteArgv argv0 fun runArgv =>
        listSuiteWorkerCases runArgv listCwd cell.filter? listEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok cs   => listed := listed.push (lbl, cs)
    printListedSuites cmdName jsonMode listed
    return 0
  match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) (sharePaths := cfg.sharePaths) fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray buildStackBytes cfg.effectiveBuildTimeoutMs then
      return .error e
    let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.mkEmpty uniqueCells.size
    for ((bid, rt?, _), cell) in uniqueCells do
      let lbl := labelFor bid rt? cell.extras?
      let (tCwd, tRoot) := if targetFromBase then (pair.baseCwd, pair.baseRoot) else (pair.candCwd, pair.candRoot)
      let (argvUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? tCwd anchorDir jsonMode tRoot pair.liveRoot with
        | .ok x    => pure x
        | .error e => return .error s!"benchmark '{lbl}': {e}"
      let argv0 ← resolveWorktreeVenvArgv argvUv tCwd anchorDir shareCaches tRoot pair.liveRoot
      let (argvB, argvC) := applyHarnessFrom harnessFrom? argv0 pair.baseCwd argv0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
      let (envB, envC) ← resolvePairEnvs cfg argvB argvC (some (pair, cell.benchId?)) cell.env
      let (tArgv, tEnv) := if targetFromBase then (argvB, envB) else (argvC, envC)
      let res ← withPySuiteArgv tArgv fun runArgv =>
        listSuiteWorkerCases runArgv tCwd cell.filter? tEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes
      match res with
      | .error e => return .error s!"benchmark '{lbl}': {e}"
      | .ok cs   => listed := listed.push (lbl, cs)
    printListedSuites cmdName jsonMode listed
    return .ok (0 : UInt32)
  with
  | .ok rc   => return rc
  | .error e => IO.eprintln s!"error: {e}"; return 1

private def parseOwnedPrefixes (p : Parsed) (cfg : Config) : List String :=
  match p.flag? "owned-prefix" |>.map (·.as! String) with
  | some s => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  | none   => cfg.ownedPrefixes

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
      let ex := part.trimAscii.toString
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
  baseRt      : String
  candRt      : String
  baseExtras? : Option MatrixExtrasOpt := none
  candExtras? : Option MatrixExtrasOpt := none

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
    hasAnySharedExtrasFlag p || hasSideExtrasFlag p ||
    p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "no-build" ||
    p.hasFlag "no-share-caches" || p.hasFlag "harness-from" || allMode || noVerify || forceVerify
  if hasGitFlags then
    let flagList := if hasCompareFlags then "--base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --all, --cmd, --input, --no-build, --no-share-caches, --harness-from, --verify, --no-verify"
                    else "--base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --all, --cmd, --input, --no-build, --no-share-caches, --harness-from"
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
    hasAnySharedExtrasFlag p || hasSideExtrasFlag p ||
    p.hasFlag "suite" || p.hasFlag "filter" || p.hasFlag "list" || p.hasFlag "harness-from" ||
    p.hasFlag "cmd" || p.hasFlag "cmd-base" || p.hasFlag "cmd-cand" || p.hasFlag "input" ||
    p.hasFlag "no-build" || p.hasFlag "no-share-caches" ||
    p.hasFlag "reps" || p.hasFlag "profiler" || p.hasFlag "min-stack-mb" || p.hasFlag "verbose"
  if hasConflict then
    throw "--profile-base/--profile-cand cannot be combined with execution, git-ref, runtime, suite, or timing flags (--all, --base, --cand, --bench, --runtime, --base-runtime, --cand-runtime, --extra/--all-extras/--no-extras, --base-extra/--cand-extra, --suite, --filter, --list, --harness-from, --cmd, --cmd-base, --cmd-cand, --input, --no-build, --no-share-caches, --reps, --profiler, --min-stack-mb, --verbose)"
  if !suiteArgs.isEmpty then
    throw "extra arguments after '--' cannot be combined with --profile-base/--profile-cand"
  let (some pA, some pB) := (pA?, pB?)
    | throw "--profile-base and --profile-cand must be provided together"
  if pA.isEmpty || pB.isEmpty then
    throw "--profile-base and --profile-cand must be non-empty paths"
  return some (pA, pB)

private def parseRuntimeFlag (p : Parsed) : Option String :=
  p.flag? "runtime" |>.map fun f => (f.as! String).trimAscii.toString

/-- Parse local non-git runtime/extras A/B flags (`--base-runtime`/`--cand-runtime` and/or
    `--base-extra`/`--cand-extra`, `--base-all-extras`/`--cand-all-extras`,
    `--base-no-extras`/`--cand-no-extras`). When `--base-runtime`/`--cand-runtime` are omitted
    and side-specific extra flags are used (e.g. `--runtime cpython --cand-extra format`), both
    sides share `--runtime`. -/
private def parseRuntimePairFlags (p : Parsed) :
    Except String (Option RuntimePairFlags) := do
  let b? := p.flag? "base-runtime" |>.map fun f => (f.as! String).trimAscii.toString
  let c? := p.flag? "cand-runtime" |>.map fun f => (f.as! String).trimAscii.toString
  let sideEx := hasSideExtrasFlag p
  if b?.isNone && c?.isNone && !sideEx then return none
  let hasPairRt := b?.isSome || c?.isSome
  if p.hasFlag "base" || p.hasFlag "cand" || p.hasFlag "harness-from" ||
     p.hasFlag "no-build" || p.hasFlag "no-share-caches" ||
     (hasPairRt && p.hasFlag "runtime") then
    let conflicts :=
      if hasPairRt then
        "--runtime, --base, --cand, --harness-from, --no-build, --no-share-caches"
      else
        "--base, --cand, --harness-from, --no-build, --no-share-caches"
    let subj := if hasPairRt then "--base-runtime/--cand-runtime" else "--base-extra/--cand-extra"
    throw s!"{subj} cannot be combined with {conflicts}"
  let (baseRt, candRt) ←
    if hasPairRt then
      let (some br, some cr) := (b?, c?)
        | throw "--base-runtime and --cand-runtime must be provided together"
      if br.isEmpty || cr.isEmpty then
        throw "--base-runtime and --cand-runtime must be non-empty"
      pure (br, cr)
    else
      match parseRuntimeFlag p with
      | some rt =>
        if rt.isEmpty then throw "--runtime must be non-empty"
        pure (rt, rt)
      | none =>
        throw "--base-extra/--cand-extra (or --base-all-extras/--cand-all-extras/--base-no-extras/--cand-no-extras) requires --runtime <rt> or --base-runtime/--cand-runtime"
  let sharedEx? ← parseSharedExtrasFlags p
  let baseEx? ← parseExtrasSpecFromFlags p "base-extra" "base-all-extras" "base-no-extras"
  let candEx? ← parseExtrasSpecFromFlags p "cand-extra" "cand-all-extras" "cand-no-extras"
  if sharedEx?.isSome && (baseEx?.isSome || candEx?.isSome) then
    throw "cannot combine --extra/--all-extras/--no-extras with --base-extra/--cand-extra/--base-all-extras/--cand-all-extras/--base-no-extras/--cand-no-extras"
  let (effBaseEx?, effCandEx?) :=
    if sharedEx?.isSome then (sharedEx?, sharedEx?) else (baseEx?, candEx?)
  return some { baseRt, candRt, baseExtras? := effBaseEx?, candExtras? := effCandEx? }

private def parseSaveFlags (p : Parsed) : Except String (Option String × Bool) := do
  let saveName? := p.flag? "save" |>.map fun f => (f.as! String).trimAscii.toString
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
    let t := raw.trimAscii.toString
    if t.isEmpty || !hasEffectiveFilterTerms t then
      .error "--filter must contain at least one non-empty include or !exclude term"
    else .ok (some t)

private def argvUsesSuite (argv : Array String) : Bool :=
  argv.any (·.contains "{py_suite}")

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
  label         : String
  startNs       : IO.Ref Nat
  blockStartNs  : IO.Ref Nat
  lastPrintNs   : IO.Ref Nat
  printedNonTty : IO.Ref Bool
  shownTty      : IO.Ref Bool

private def ProgressReporter.create (jsonMode : Bool) (label : String) : IO ProgressReporter := do
  let enabled := !jsonMode
  let isTty ← if enabled then (← IO.getStderr).isTty else pure false
  let now ← IO.monoNanosNow
  let startRef ← IO.mkRef now
  let blkStartRef ← IO.mkRef now
  let lastRef ← IO.mkRef now
  let printedRef ← IO.mkRef false
  let shownRef ← IO.mkRef false
  return { enabled, isTty, label, startNs := startRef, blockStartNs := blkStartRef,
           lastPrintNs := lastRef, printedNonTty := printedRef, shownTty := shownRef }

private def ProgressReporter.resetBlockClock (pr : ProgressReporter) : IO Unit := do
  pr.blockStartNs.set (← IO.monoNanosNow)

private def ProgressReporter.note (pr : ProgressReporter) (msg : String) : IO Unit := do
  if !pr.enabled || !pr.isTty then return
  let now ← IO.monoNanosNow
  let elapsed := now - (← pr.startNs.get)
  IO.eprint s!"\r[mel] {pr.label}: {msg} (elapsed {fmtEtaSec elapsed})\x1b[K"
  (← IO.getStderr).flush
  pr.shownTty.set true

private def ProgressReporter.block (pr : ProgressReporter) (done total : Nat) : IO Unit := do
  if !pr.enabled || done == 0 then return
  let now ← IO.monoNanosNow
  let elapsed := now - (← pr.startNs.get)
  let blkElapsed := now - (← pr.blockStartNs.get)
  let eta := if done >= total then 0 else (blkElapsed / done) * (total - done)
  if pr.isTty then
    let already ← pr.shownTty.get
    if already || elapsed >= 1500000000 then
      IO.eprint s!"\r[mel] {pr.label}: block {done}/{total} (elapsed {fmtEtaSec elapsed}, ETA ~{fmtEtaSec eta})\x1b[K"
      (← IO.getStderr).flush
      pr.shownTty.set true
  else
    let printed ← pr.printedNonTty.get
    let last ← pr.lastPrintNs.get
    if (!printed && elapsed >= 5000000000) || (printed && now - last >= 15000000000) then
      IO.eprintln s!"[mel] {pr.label}: block {done}/{total} (elapsed {fmtEtaSec elapsed}, ETA ~{fmtEtaSec eta})"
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
    (allowInput : Bool := true) : IO ExpandedBenchPoint := do
  let pt := pts[0]?.getD { displayId := b.id, runtime? := fallbackRt?, extras? := fallbackExtras?, inputOverride? := fallbackInput?, env := b.env }
  if pts.size > 1 && !quiet then
    let cellLbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
    let selFlags :=
      if allowInput then "--runtime / --extra / --no-extras / --input"
      else "--runtime / --extra / --no-extras"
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
  for i in [0:max bDeltas.size cDeltas.size] do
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
  for i in [0:max bDeltas.size cDeltas.size] do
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
  for i in [0:max bDeltas.size cDeltas.size] do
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
  for i in [0:min ids.size deltas.size] do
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
  for i in [0:min ids.size (min baseDeltas.size candDeltas.size)] do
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

private def renderDiagnoseOutput (jsonMode : Bool) (diagBenchId? diagRuntime? : Option String)
    (bd : WallTimeBreakdown) (peakMem : Nat) (medExec? : Option ExecResult)
    (steadyWallNs? startupWallNs? : Option Nat) (prof? : Option ProfileIR)
    (profilerUsed : String) (profileNote? : Option String) (profileSteadyScoped : Bool)
    (suiteCases? : Option (Array (String × String × Nat × Nat × Nat) × Array SuiteCaseSample) := none)
    (verbose : Bool := false) (saveOutcome? : Option SaveOutcome := none)
    (diagExtras? : Option MatrixExtrasOpt := none)
    (minCasePCore? : Option (String × Nat) := none) :
    IO Unit := do
  let cpuTotal := bd.userNs + bd.sysNs
  let wallCeilFor (totalCost cost : Nat) : AmdahlCeiling :=
    if profileSteadyScoped then .unavailable "steady-state profile (whole-process rusage)"
    else wallTimeAmdahlCeiling bd.wallNs cpuTotal totalCost cost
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
        let wallC := wallCeilFor attr.totalCost cost
        let shareBps := if attr.totalCost == 0 then 0 else divRound (cost * 10000) attr.totalCost
        let hps := (pathsByOwner.getD sid #[]).map (hotPathToJson ir attr.totalCost)
        let mut tf : List (String × Json) := [
          ("symbol", nm), ("attributed_ns", cost), ("share_bps", shareBps),
          ("on_cpu_amdahl", ceilToJson onCpu), ("wall_amdahl", ceilToJson wallC),
          ("hot_paths", Json.arr hps)
        ]
        if let some f := sym?.bind Symbol.file then tf := tf ++ [("file", Json.str f)]
        if let some l := sym?.bind Symbol.line then tf := tf ++ [("line", toJson l)]
        targetsJson := targetsJson.push (Json.mkObj tf)
    let mut fields : List (String × Json) := [
      ("command", "diagnose"), ("profiler", profilerUsed),
      ("wall_ns", bd.wallNs), ("user_ns", bd.userNs), ("sys_ns", bd.sysNs),
      ("off_cpu_wait_ns", bd.offCpuWaitNs), ("peak_mem_bytes", peakMem),
      ("owned_targets", Json.arr targetsJson), ("external_ns", extCost), ("total_profile_ns", totCost)
    ]
    if let some (sortedCases, skippedCases) := suiteCases? then
      let casesJson := sortedCases.map fun (cid, grp, iters, medTot, perIter) =>
        Json.mkObj [("id", Json.str cid), ("group", Json.str grp), ("iters", toJson iters),
                    ("median_total_ns", toJson medTot), ("ns_per_iter", toJson perIter)]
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
      match aggPCore? with
      | some pBps =>
        if pBps < 9000 then
          some s!"P-core share {fmtFixed2 pBps}% (macOS may have scheduled run on E-cores)"
        else match minCasePCore? with
          | some (cid, cp) =>
            some s!"case '{cid}' P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)"
          | none => none
      | none =>
        match minCasePCore? with
        | some (cid, cp) =>
          some s!"case '{cid}' P-core share {fmtFixed2 cp}% (macOS may have scheduled case on E-cores)"
        | none => none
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
    IO.println <| (Json.mkObj fields).pretty
  else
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
      let srcTag := if profilerUsed == "file" then "" else s!" [{profilerUsed}]"
      let extBps := if attr.totalCost == 0 then 0 else divRound (attr.externalCost * 10000) attr.totalCost
      let omitWallCeil := profileSteadyScoped || bd.wallNs == 0 || cpuTotal > bd.wallNs
      let wallOmitNote :=
        if !profileSteadyScoped && bd.wallNs > 0 && cpuTotal > bd.wallNs then
          ", wall ceiling n/a: multi-threaded CPU > wall"
        else ""
      IO.println s!"  Top Owned Hotspots{srcTag} (external={fmtFixed2 extBps}%{wallOmitNote}):"
      if attr.ownedCosts.isEmpty then
        IO.println (if extPaths.isEmpty then "    (no samples)" else "    (none)")
      for (sid, cost) in attr.ownedCosts.extract 0 10 do
        let onCpu := amdahlCeiling attr.totalCost cost
        let wallC := wallCeilFor attr.totalCost cost
        let pct := if attr.totalCost == 0 then 0 else divRound (cost * 10000) attr.totalCost
        IO.println s!"    {fmtSymLoc ir.symbols[sid]? sid}: {fmtFixed2 pct}% ({fmtAmdahlSummary wallC onCpu omitWallCeil})"
        for hp in (pathsByOwner.getD sid #[]).extract 0 2 do
          let pPct := if attr.totalCost == 0 then 0 else divRound (hp.costNs * 10000) attr.totalCost
          IO.println s!"      path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames (some sid)}"
      if attr.ownedCosts.isEmpty && !extPaths.isEmpty then
        IO.println "  Top External Call Paths (check owned_prefixes if unexpected):"
        for hp in extPaths.extract 0 3 do
          let pPct := if attr.totalCost == 0 then 0 else divRound (hp.costNs * 10000) attr.totalCost
          IO.println s!"    path ({fmtFixed2 pPct}%): {fmtHotPath ir hp.frames none}"
    if let some (sortedCases, skippedCases) := suiteCases? then
      IO.println s!"  Suite Cases ({sortedCases.size} active, slowest per-iter first):"
      if sortedCases.isEmpty then
        IO.println "    (none)"
      else
        let shownCases := if verbose then sortedCases else sortedCases.extract 0 15
        for (cid, _, iters, _, perIter) in shownCases do
          IO.println s!"    {cid}: {fmtDurationNs perIter}/iter (iters={iters})"
        if !verbose && sortedCases.size > 15 then
          IO.println s!"    ... and {sortedCases.size - 15} more"
      printSkippedCases (skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped")) verbose

private def runDiagnoseScale (p : Parsed) (cfg : Config) (repsFlag? : Option Nat) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let cmdFlag? := p.flag? "cmd" |>.map (·.as! String)
  let benchFlag? := p.flag? "bench" |>.map (·.as! String)
  let runtimeFlag? := parseRuntimeFlag p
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
  let (benchId?, cmd, defaultScales, defaultRt?, scaleExtras?, scaleEnv0, scaleTimeoutMs, scaleStackBytes, scaleVarSubsts, scaleExtraArgs) ← match cmdFlag? with
    | some c => pure (none, c, ([] : List String), none, extrasFlag?, cfg.env.toArray, 120000, cfg.effectiveMinStackBytes none cliStackMb?, ([] : List (String × String)), "")
    | none =>
      let bOpt? ← match benchFlag? with
        | some bid =>
          match findBenchmark cfg (cfgLabelFor p) bid with
          | .ok b    => pure (some b)
          | .error e => IO.eprintln s!"error: {e}"; return 1
        | none => pure cfg.benchmarks.head?
      match bOpt? with
      | some b =>
        if b.suite || argvUsesSuite (splitArgv b.command) then
          IO.eprintln "error: diagnose --scale cannot be used with suite benchmarks (suite = true or {py_suite})"
          return 1
        let pt ← match expandBenchmarkMatrix cfg b none runtimeFlag? extrasFlag? (ignoreInputAxis := true) with
          | .ok pts  => pickFirstMatrixPoint b pts jsonMode runtimeFlag? none extrasFlag? (allowInput := false)
          | .error e => IO.eprintln s!"error: {e}"; return 1
        pure (some pt.displayId, b.command, b.scales, pt.runtime?, pt.extras?, (cfg.env ++ pt.env).toArray, (b.timeoutSeconds.getD 120) * 1000, cfg.effectiveMinStackBytes (some b) cliStackMb?, pt.varSubsts, pt.extraArgs)
      | none => pure (none, "", ([] : List String), none, extrasFlag?, cfg.env.toArray, 120000, cfg.effectiveMinStackBytes none cliStackMb?, ([] : List (String × String)), "")
  let scales : List String := match p.flag? "scales" |>.map (·.as! String) with
    | some (s : String) => s.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    | none              => defaultScales
  let rawTemplateToks := splitArgv cmd
  if !hasValidExe rawTemplateToks then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  if argvUsesSuite rawTemplateToks then
    IO.eprintln "error: diagnose --scale cannot be used with suite benchmarks (suite = true or {py_suite})"
    return 1
  if !rawTemplateToks.any (containsPlaceholder · "input") then
    IO.eprintln "error: diagnose --scale requires a command containing '{input}'"
    return 1
  if scales.length < 3 then
    IO.eprintln "error: diagnose --scale requires at least 3 input sizes (via --scales n1,n2,n3,... or benchmark 'scales')"
    return 1
  let mut parsedScales : Array (Nat × String) := Array.mkEmpty scales.length
  for s in scales do
    let some n := s.toNat? | do IO.eprintln s!"error: scale '{s}' is not a natural number"; return 1
    parsedScales := parsedScales.push (n, s)
  let chosenRt? := runtimeFlag?.orElse fun _ => defaultRt?
  let hasRuntime := rawTemplateToks.any (containsPlaceholder · "runtime")
  let (resolvedRt?, resolvedExe?, scaleUvSpec?) ←
    if hasRuntime then
      match chosenRt? with
      | none =>
        IO.eprintln "error: diagnose --scale command contains '{runtime}' but neither --runtime nor runtimes is set"
        return 1
      | some rt =>
        let trimmed := rt.trimAscii.toString
        match ← resolveRuntimeExeWithUv trimmed cfg.runtimeAliases cfg.uvRuntimes scaleAnchor scaleAnchor jsonMode false cfg.repoRoot cfg.uvDefaults scaleExtras? with
        | .ok (exe, uvSpec?) => pure (some trimmed, some exe, uvSpec?)
        | .error e           => IO.eprintln s!"error: {e}"; return 1
    else
      if runtimeFlag?.isSome then
        IO.eprintln "error: a runtime flag (--runtime/--base-runtime/--cand-runtime) was specified but diagnose --scale command does not contain '{runtime}'"
        return 1
      if scaleExtras?.isSome then
        IO.eprintln "error: an extras flag (--extra/--all-extras/--no-extras) was specified but diagnose --scale command does not contain '{runtime}'"
        return 1
      pure (none, none, none)
  let baseBindings : List (String × String) :=
    (if cfg.repoRoot.isEmpty then [] else [("repo_root", cfg.repoRoot)]) ++
    cfg.vars ++
    scaleVarSubsts ++
    (match resolvedExe? with | some exe => [("runtime", exe)] | none => [])
  let extraToks :=
    let t := scaleExtraArgs.trimAscii.toString
    if t.isEmpty then #[] else splitArgv t
  let buildScaleArgv (s : String) : IO (Array String) :=
    resolveAnchorVenvArgv
      ((rawTemplateToks.map (expandBracedPlaceholders · (baseBindings ++ [("input", s)]))) ++ extraToks)
      scaleAnchor benchId?.isSome
  let probeArgv ← buildScaleArgv (parsedScales[0]?.map Prod.snd |>.getD "1")
  if !hasValidExe probeArgv then
    IO.eprintln "error: diagnose --scale requires --cmd <template with {input}> or a [[benchmarks]] entry"
    return 1
  let scaleCwd := if benchId?.isSome && scaleAnchor != "." then scaleAnchor else ""
  let scaleEnv ← ensureUvProjectPythonPath scaleUvSpec? cfg.repoRoot (if scaleCwd.isEmpty then scaleAnchor else scaleCwd) scaleEnv0 probeArgv
  let scaleReps : Nat := repsFlag?.getD 3
  let doWarmup : Bool := repsFlag? != some 1
  -- Discard one warmup run at the first scale so freshly built binaries start warm
  -- (skipped for single-shot `--reps 1`).
  let mut expectedSteady? : Option Bool := none
  if doWarmup then
    if let some (n0, s0) := parsedScales[0]? then
      let warmArgv ← buildScaleArgv s0
      let warmRes ← execTimed warmArgv scaleCwd scaleTimeoutMs scaleEnv #[] (timingPipe := true) (minStackBytes := scaleStackBytes)
      if !warmRes.succeeded then
        IO.eprintln s!"error: scale command failed during warmup at N={n0} {warmRes.errSummary}"
        return 1
      expectedSteady? := some warmRes.phaseTiming.isSome
  let mut pts : Array (Nat × Rat) := Array.mkEmpty parsedScales.size
  let mut obsJson : Array Json := Array.mkEmpty parsedScales.size
  for (n, s) in parsedScales do
    let argv ← buildScaleArgv s
    let mut reps : Array Nat := Array.mkEmpty scaleReps
    for _ in [0:scaleReps] do
      let res ← execTimed argv scaleCwd scaleTimeoutMs scaleEnv #[] (timingPipe := true) (minStackBytes := scaleStackBytes)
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
    obsJson := obsJson.push <| Json.mkObj [("n", n), ("wall_ns", med)]
  let useSteady := expectedSteady? == some true
  let diag := classifyScaling pts.toList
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
    IO.println <| (Json.mkObj fields).pretty
  else
    let stTag := if useSteady then " (steady-state)" else ""
    IO.println s!"Scaling Diagnosis{formatTargetTag benchId? resolvedRt? false scaleExtras?}{stTag}: {diag.cls.toString}"
    let nStrs := pts.map fun (n, _) => toString n
    let tStrs := pts.map fun (_, t) => fmtDurationNs t.floor.toNat
    let nW := colWidth 1 nStrs
    let tW := colWidth 1 tStrs
    for i in [0:pts.size] do
      IO.println s!"  N={padLeft nStrs[i]! nW}: {padLeft tStrs[i]! tW}"
  return 0

private def runDiagnose (p : Parsed) : IO UInt32 := do
  let cfg ← match ← loadCfgFor p with
    | .ok c    => pure c
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let suiteArgs ← getSuitePassArgs
  let repsFlag? := p.flag? "reps" |>.map (·.as! Nat)
  let scaleMode := p.hasFlag "scale" || p.hasFlag "scales"
  if scaleMode then
    let hasScaleConflict :=
      p.hasFlag "profile" || p.hasFlag "syms" || p.hasFlag "profiler" ||
      p.hasFlag "input" || p.hasFlag "suite" || p.hasFlag "filter" ||
      p.hasFlag "list" || p.hasFlag "smoke" || p.hasFlag "save" ||
      p.hasFlag "overwrite" || p.hasFlag "owned-prefix" || p.hasFlag "verbose"
    if hasScaleConflict then
      IO.eprintln "error: --scale/--scales cannot be combined with --profile, --syms, --profiler, --input, --suite, --filter, --list, --smoke, --save, --overwrite, --owned-prefix, or --verbose"
      return 1
    if !suiteArgs.isEmpty then
      IO.eprintln "error: extra arguments after '--' cannot be combined with --scale/--scales"
      return 1
    if repsFlag? == some 0 then
      IO.eprintln "error: --reps must be at least 1"
      return 1
    return ← runDiagnoseScale p cfg repsFlag?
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
  if profilePath?.isSome && (suiteFlag || filter?.isSome || listMode || smokeMode || saveName?.isSome || extrasFlag?.isSome) then
    IO.eprintln "error: --suite, --filter, --list, --smoke, --save, and --extra/--all-extras/--no-extras cannot be combined with --profile"
    return 1
  if profilePath?.isSome && cliStackMb?.isSome && cmdFlag?.isNone && benchFlag?.isNone then
    IO.eprintln "error: --min-stack-mb cannot be combined with offline --profile (requires --cmd or --bench)"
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
  -- Only fall back to `melpomene.toml` default benchmark when not inspecting an offline `--profile`.
  let diagAnchor ← cfgAnchorForIO p
  if let some sn := saveName? then
    if let .error e := ← checkSaveBaselinePrecondition diagAnchor sn saveOverwrite then
      IO.eprintln s!"error: {e}"; return 1
  let resolveDiagVenv (a : Array String) (useAnchor : Bool) : IO (Array String) :=
    resolveAnchorVenvArgv a diagAnchor useAnchor
  let (cmdArgv, diagBenchId?, diagRuntime?, diagExtras?, diagInput?, diagUvSpec?, diagEnv0, diagIsSuite, diagIsJit, diagTimeoutMs, diagStackBytes) ← match cmdFlag? with
    | some c =>
      match ← resolveTemplateArgvWithUvIO c [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
          cfg.runtimeAliases cfg.uvRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults [] "" extrasFlag? cfg.vars with
      | .ok (a, rt?, exe?, uvSpec?) =>
        let a' ← resolveDiagVenv a false
        let isS := suiteFlag || argvUsesSuite a'
        let jitOv := uvSpec?.bind fun s => s.jit.orElse fun _ => if runtimeLooksLikeJit s.python then some true else none
        let isJ ← detectRuntimeIsJit jitOv (rt?.orElse fun _ => uvSpec?.map (·.python)) (exe?.orElse fun _ => a'[0]?) diagAnchor
        pure (a', none, rt?, extrasFlag?, inputFlag?, uvSpec?, cfg.env.toArray, isS, isJ, if isS then 300000 else 120000, cfg.effectiveMinStackBytes none cliStackMb?)
      | .error e        => IO.eprintln s!"error: {e}"; return 1
    | none =>
      let benchOpt? ← match benchFlag? with
        | some bid =>
          match findBenchmark cfg (cfgLabelFor p) bid with
          | .ok b    => pure (some b)
          | .error e => IO.eprintln s!"error: {e}"; return 1
        | none => pure (if profilePath?.isNone then cfg.benchmarks.head? else none)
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
        pure (#[], none, none, none, none, none, cfg.env.toArray, false, false, 120000, 0)
      | some b =>
        let pt ← match expandBenchmarkMatrix cfg b inputFlag? runtimeFlag? extrasFlag? with
          | .ok pts  => pickFirstMatrixPoint b pts jsonMode runtimeFlag? inputFlag? extrasFlag?
          | .error e => IO.eprintln s!"error: {e}"; return 1
        match ← resolveTemplateArgvWithUvIO b.command b.scales pt.inputOverride? true pt.runtime? runtimeFlag?.isSome
            cfg.runtimeAliases cfg.uvRuntimes cfg.repoRoot diagAnchor diagAnchor jsonMode false cfg.uvDefaults pt.varSubsts pt.extraArgs pt.extras? cfg.vars with
        | .ok (a, rt?, exe?, uvSpec?) =>
          let a' ← resolveDiagVenv a true
          let isS := b.suite || suiteFlag || argvUsesSuite a'
          let jitOv := b.jit.orElse fun _ =>
            uvSpec?.bind fun s => s.jit.orElse fun _ => if runtimeLooksLikeJit s.python then some true else none
          let isJ ← detectRuntimeIsJit jitOv (rt?.orElse fun _ => uvSpec?.map (·.python)) (exe?.orElse fun _ => a'[0]?) diagAnchor
          let defSec := if isS then 300 else 120
          let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
          pure (a', some pt.displayId, rt?, pt.extras?, resolvedInput?, uvSpec?, (cfg.env ++ pt.env).toArray, isS, isJ, (b.timeoutSeconds.getD defSec) * 1000, cfg.effectiveMinStackBytes (some b) cliStackMb?)
        | .error e        => IO.eprintln s!"error: {e}"; return 1
  let (diagSavedEx?, diagSavedAllEx?) := savedExtrasFields diagUvSpec? diagExtras?
  let diagRuntimeSpec? := diagUvSpec?.map UvRuntimeSpec.summary
  let diagCmdMeta? := if diagBenchId?.isNone then cmdFlag? else none
  if !suiteArgs.isEmpty && !argvUsesSuite cmdArgv then
    IO.eprintln "error: extra arguments after '--' require a {py_suite} benchmark"
    return 1
  let cmdArgv := appendSuiteArgs cmdArgv suiteArgs
  if filter?.isSome && !diagIsSuite then
    IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
    return 1
  let diagCwd := if diagBenchId?.isSome && diagAnchor != "." then diagAnchor else ""
  let diagEnv ← ensureUvProjectPythonPath diagUvSpec? cfg.repoRoot (if diagCwd.isEmpty then diagAnchor else diagCwd) diagEnv0 cmdArgv
  let diagCwdReal? ←
    if diagCwd.isEmpty then pure none
    else try pure (some (← IO.FS.realPath ⟨diagCwd⟩).toString) catch _ => pure (some diagCwd)
  let repoRoot? : Option String := if cfg.repoRoot.isEmpty then none else some cfg.repoRoot
  let cwdReal? ← resolveCwdReal?
  let ownedRoots : List String :=
    (repoRoot?.toList ++ diagCwdReal?.toList ++ cwdReal?.toList).foldl
      (fun acc r => if acc.contains r then acc else acc ++ [r]) []
  let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg) ownedRoots
  if !hasValidExe cmdArgv && profilePath?.isNone then
    IO.eprintln s!"error: diagnose requires --cmd <command>, --profile <file>, or a [[benchmarks]] entry in {cfgLabelFor p}"
    return 1
  let diagLbl : String :=
    (formatCellLabel diagBenchId? diagRuntime? diagExtras?).getD "suite"
  if listMode then
    if !argvUsesSuite cmdArgv then
      IO.eprintln "error: --list requires a {py_suite} suite benchmark"
      return 1
    let rc : UInt32 ← withPySuiteArgv cmdArgv fun runArgv => do
      match ← listSuiteWorkerCases runArgv diagCwd filter? diagEnv diagTimeoutMs diagStackBytes with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok cs =>
        printListedSuiteCases "diagnose" jsonMode diagLbl cs
        return 0
    return rc
  if smokeMode then
    if !argvUsesSuite cmdArgv then
      IO.eprintln "error: --smoke requires a {py_suite} suite benchmark"
      return 1
    let rc : UInt32 ← withPySuiteArgv cmdArgv fun runArgv => do
      match ← runSuiteSmokeSingle runArgv diagCwd filter? diagEnv diagLbl diagTimeoutMs diagStackBytes with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok sm   => printSmokeSingleResult jsonMode diagLbl sm.suite; return 0
    return rc
  if diagIsSuite && !cmdArgv.isEmpty then
    let rc : UInt32 ← withPySuiteArgv cmdArgv fun runArgv => IO.FS.withTempDir fun tmpDir => do
      let calPath := (tmpDir / "cal.json").toString
      let mut medExec? : Option ExecResult := none
      let mut refActive : Array SuiteCaseSample := #[]
      let mut skippedCases : Array SuiteCaseSample := #[]
      let mut caseTotals : Array (Array Nat) := #[]
      let mut diagCasePCoreDeltas : Array (Option (Nat × Nat)) := #[]
      let mut diagRepWalls : Array Nat := #[]
      let checkDiagSuiteConsistent (tmpl cur : SuiteRunResult) : Except String (Array SuiteCaseSample) := do
        let (_, curAct, _) ← checkSuitePairParity tmpl cur (some tmpl)
        return curAct
      if argvUsesSuite cmdArgv then
        let targetReps := repsFlag?.getD 3
        match ← runSingleSuiteWorker runArgv diagCwd filter? diagEnv targetReps diagTimeoutMs diagIsJit diagStackBytes with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok sr =>
          refActive := sr.active
          skippedCases := sr.skipped
          caseTotals := sr.caseTotals
          diagCasePCoreDeltas := sr.casePCoreDeltas
          diagRepWalls := sr.repWallNs
          writeCalibrationFile calPath refActive
          medExec? := some {
            status := .exited 0, timedOut := false, wallNs := sr.wallNs,
            usage := {
              userNs := sr.userNs, sysNs := sr.sysNs, peakMemBytes := sr.peakMemBytes,
              instructions := sr.instructions?, cycles := sr.cycles?,
              pCoreInstructions := sr.pCoreInstructions?, pCoreCycles := sr.pCoreCycles?
            },
            stdoutTruncated := false, stderrTruncated := false,
            stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty
          }
      else match repsFlag? with
      | some 1 =>
        let out0 := (tmpDir / "diag_0.json").toString
        let (res, sr) ← match ← runSuiteOnce runArgv diagCwd out0 none filter? diagEnv "" "" diagTimeoutMs diagIsJit diagStackBytes with
          | .ok x    => pure x
          | .error e => IO.eprintln s!"error: {e}"; return 1
        medExec? := some res
        diagRepWalls := #[res.wallNs]
        refActive := sr.cases.filter (·.isActive)
        skippedCases := sr.cases.filter (!·.isActive)
        writeCalibrationFile calPath refActive
        caseTotals := refActive.map fun c => #[c.totalNs]
      | _ =>
        let targetReps := repsFlag?.getD 3
        let warmOut := (tmpDir / "diag_warm.json").toString
        let (_, warmSr) ← match ← runSuiteOnce runArgv diagCwd warmOut none filter? diagEnv "" " during warmup" diagTimeoutMs diagIsJit diagStackBytes with
          | .ok x    => pure x
          | .error e => IO.eprintln s!"error: {e}"; return 1
        refActive := warmSr.cases.filter (·.isActive)
        skippedCases := warmSr.cases.filter (!·.isActive)
        writeCalibrationFile calPath refActive
        caseTotals := refActive.map fun _ => #[]
        let mut runs : Array ExecResult := Array.mkEmpty targetReps
        for i in [0:targetReps] do
          let outI := (tmpDir / s!"diag_{i}.json").toString
          let (res, sr) ← match ← runSuiteOnce runArgv diagCwd outI (some calPath) filter? diagEnv "" s!" on rep {i + 1}" diagTimeoutMs diagIsJit diagStackBytes with
            | .ok x    => pure x
            | .error e => IO.eprintln s!"error: {e}"; return 1
          let aligned ← match checkDiagSuiteConsistent warmSr sr with
            | .ok a    => pure a
            | .error e => IO.eprintln s!"error: suite consistency error on rep {i + 1}: {e}"; return 1
          runs := runs.push res
          for idx in [0:aligned.size] do
            caseTotals := caseTotals.modify idx (·.push aligned[idx]!.totalNs)
          if repsFlag?.isNone && i == 0 && res.wallNs > 2000000000 then break
        let sorted := runs.qsort (fun a b => a.wallNs < b.wallNs)
        medExec? := sorted[sorted.size / 2]?
        diagRepWalls := runs.map (·.wallNs)
      let bd := match medExec? with
        | some med => WallTimeBreakdown.fromExec med
        | none     => { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
      let peakMem := (medExec?.map (·.peakMemBytes)).getD 0
      let mut prof? : Option ProfileIR := none
      let mut profilerUsed : String := "none"
      let mut profileNote? : Option String := none
      let mut profileSteadyScoped : Bool := false
      if profilerOpt != .none then
        let profOut := (tmpDir / "diag_prof.json").toString
        let (profEnv, profUnset) := buildSuiteRunEnv diagEnv profOut (some calPath) filter? (activeOnly := true) (isJit := diagIsJit)
        let profReps := chooseProfileReps bd.wallNs (repsFlag? == some 1) profilerOpt (isPythonCommand runArgv)
        match ← captureLiveProfileMulti runArgv isOwned profilerOpt profReps diagTimeoutMs diagCwd profEnv none true profUnset (minStackBytes := diagStackBytes) with
        | .captured backend ir note? _ steadyScoped =>
          prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
          let steadyNote? :=
            if steadyScoped then some "live profile scoped to suite window [READY, DONE]"
            else some "live profile captures whole-process suite execution"
          let notes := [note?, steadyNote?].filterMap id
          if !notes.isEmpty then profileNote? := some (String.intercalate "; " notes)
        | .unavailable reason => profileNote? := some reason
        | .failed err         => IO.eprintln s!"error: {err}"; return 1
      let mut caseSummaries : Array (String × String × Nat × Nat × Nat) := Array.mkEmpty refActive.size
      let mut savedCases : Array SavedCaseStat := Array.mkEmpty refActive.size
      for idx in [0:refActive.size] do
        let c := refActive[idx]!
        let iters := max 1 c.iters
        let tots := caseTotals[idx]!
        let medTot := medianNat tots
        let perIter := medTot / iters
        let minPerIter := minNat tots / iters
        let iqrPerIter := iqrNat tots / iters
        caseSummaries := caseSummaries.push (c.id, c.group, c.iters, medTot, perIter)
        savedCases := savedCases.push {
          id := c.id, group := c.group, iters, perIterNs := perIter,
          medianPerIterNs? := some perIter, minPerIterNs? := some minPerIter,
          iqrPerIterNs? := some iqrPerIter, parity? := c.parity, extraInfo? := c.extraInfo
        }
      let sortedCases := caseSummaries.qsort (fun a b => a.2.2.2.2 > b.2.2.2.2)
      let diagMinCasePCore? : Option (String × Nat) :=
        findWorstLowPCoreCase (refActive.map (·.id)) diagCasePCoreDeltas 2000000
      -- Save BEFORE emitting JSON/stdout so a save failure exits 1 without printing partial output.
      let saveOut? : Option SaveOutcome ← match saveName? with
        | none => pure none
        | some sn =>
          let diagPCore? := medExec?.bind (·.pCoreShareBps)
          let refuseWhy? : Option String :=
            if diagPCore?.any (· < 9000) then
              some s!"P-core share was {fmtFixed2 (diagPCore?.getD 0)}% (< 90%; E-core contaminated)"
            else match diagMinCasePCore? with
              | some (cid, cp) =>
                some s!"case '{cid}' P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)"
              | none => none
          if let some why := refuseWhy? then
            IO.eprintln s!"warning: baseline '{sn}' not saved because {why}"
            pure (some (.refused sn why))
          else
            let (osStr, archStr) ← captureHostMeta
            let (gitSha?, gitDirty?) ← captureGitSnapshotMeta diagAnchor
            let epochS ← currentEpochSeconds
            let medW := if diagRepWalls.isEmpty then bd.wallNs else medianNat diagRepWalls
            let snap : SavedBaseline := {
              name := sn, createdEpochS := epochS, gitSha?, gitDirty?,
              os := osStr, arch := archStr, benchmarkId? := diagBenchId?, runtime? := diagRuntime?,
              extras? := diagSavedEx?, allExtras? := diagSavedAllEx?,
              runtimeSpec? := diagRuntimeSpec?, input? := diagInput?, cmd? := diagCmdMeta?,
              timingMode? := some "wall", suiteMode := true,
              filter? := filter?, suiteArgs := suiteArgs,
              wallNs := medW, medianWallNs? := some medW,
              minWallNs? := if diagRepWalls.isEmpty then none else some (minNat diagRepWalls),
              iqrWallNs? := if diagRepWalls.isEmpty then none else some (iqrNat diagRepWalls),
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
              cases := savedCases,
              skippedCases := skippedCases.map fun s => (s.id, s.group, s.skipped.getD "skipped")
            }
            match ← saveBaseline diagAnchor snap saveOverwrite with
            | .ok dst  => pure (some (.saved sn dst.toString))
            | .error e => IO.eprintln s!"error: {e}"; return 1
      renderDiagnoseOutput jsonMode diagBenchId? diagRuntime? bd peakMem medExec? none none
        prof? profilerUsed profileNote? profileSteadyScoped (some (sortedCases, skippedCases))
        (verbose := p.hasFlag "verbose") (saveOutcome? := saveOut?) (diagExtras? := diagExtras?)
        (minCasePCore? := diagMinCasePCore?)
      if !jsonMode then
        if let some (.saved sn dst) := saveOut? then
          IO.println s!"  Saved baseline '{sn}' -> {dst}"
      return (0 : UInt32)
    return rc
  let mut bd : WallTimeBreakdown := { wallNs := 0, userNs := 0, sysNs := 0, offCpuWaitNs := 0 }
  let mut peakMem : Nat := 0
  let mut steadyWallNs? : Option Nat := none
  let mut startupWallNs? : Option Nat := none
  let mut medExec? : Option ExecResult := none
  let mut diagWallSamples : Array Nat := #[]
  if !cmdArgv.isEmpty then
    match repsFlag? with
    | some 1 =>
      let res ← execTimed cmdArgv diagCwd diagTimeoutMs diagEnv #[] (timingPipe := true) (minStackBytes := diagStackBytes)
      if !res.succeeded then
        IO.eprintln s!"error: command failed {res.errSummary}"
        return 1
      medExec? := some res
      diagWallSamples := #[res.effectiveWallNs]
    | some n =>
      let mut runs : Array ExecResult := Array.mkEmpty n
      let mut expectedSteady? : Option Bool := none
      for i in [0:n] do
        let res ← execTimed cmdArgv diagCwd diagTimeoutMs diagEnv #[] (timingPipe := true) (minStackBytes := diagStackBytes)
        if !res.succeeded then
          IO.eprintln s!"error: command failed on rep {i + 1}/{n} {res.errSummary}"
          return 1
        match expectedSteady? with
        | none => expectedSteady? := some res.phaseTiming.isSome
        | some exp =>
          if res.phaseTiming.isSome != exp then
            IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
            return 1
        runs := runs.push res
      let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
      medExec? := sorted[sorted.size / 2]?
      diagWallSamples := runs.map (·.effectiveWallNs)
    | none =>
      -- Warm up once to absorb cold-cache and macOS Gatekeeper stalls, then decide extra reps
      -- from the first post-warmup measurement (`r0`) rather than the cold warmup duration.
      let warm ← execTimed cmdArgv diagCwd diagTimeoutMs diagEnv #[] (timingPipe := true) (minStackBytes := diagStackBytes)
      if !warm.succeeded then
        IO.eprintln s!"error: command failed during warmup {warm.errSummary}"
        return 1
      let expectedSteady := warm.phaseTiming.isSome
      let r0 ← execTimed cmdArgv diagCwd diagTimeoutMs diagEnv #[] (timingPipe := true) (minStackBytes := diagStackBytes)
      if !r0.succeeded then
        IO.eprintln s!"error: command failed on rep 1 {r0.errSummary}"
        return 1
      if r0.phaseTiming.isSome != expectedSteady then
        IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
        return 1
      let mut runs : Array ExecResult := #[r0]
      if r0.wallNs <= 2000000000 then
        for i in [1:3] do
          let res ← execTimed cmdArgv diagCwd diagTimeoutMs diagEnv #[] (timingPipe := true) (minStackBytes := diagStackBytes)
          if !res.succeeded then
            IO.eprintln s!"error: command failed on rep {i + 1}/3 {res.errSummary}"
            return 1
          if res.phaseTiming.isSome != expectedSteady then
            IO.eprintln "error: inconsistent READY timing protocol across diagnose reps"
            return 1
          runs := runs.push res
      let sorted := runs.qsort (fun a b => a.effectiveWallNs < b.effectiveWallNs)
      medExec? := some ((sorted[sorted.size / 2]?).getD r0)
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
    match ← loadProfileFile fp isOwned symsPath? with
    | .ok ir   => prof? := some ir; profilerUsed := "file"
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | none =>
    if !cmdArgv.isEmpty && profilerOpt != .none then
      let profReps := chooseProfileReps bd.wallNs (repsFlag? == some 1) profilerOpt (isPythonCommand cmdArgv)
      match ← captureLiveProfileMulti cmdArgv isOwned profilerOpt profReps diagTimeoutMs diagCwd diagEnv none steadyWallNs?.isSome (minStackBytes := diagStackBytes) with
      | .captured backend ir note? _ steadyScoped =>
        prof? := some ir; profilerUsed := backend.asStr; profileSteadyScoped := steadyScoped
        let steadyNote? :=
          if steadyWallNs?.isSome then
            if steadyScoped then
              some "live profile scoped to steady-state [READY, DONE]"
            else
              some "live profile captures whole-process execution (startup/teardown included)"
          else none
        let notes := [note?, steadyNote?].filterMap id
        if !notes.isEmpty then profileNote? := some (String.intercalate "; " notes)
      | .unavailable reason          => profileNote? := some reason
      | .failed err                  => IO.eprintln s!"error: {err}"; return 1
  let saveOut? : Option SaveOutcome ← match saveName? with
    | none => pure none
    | some sn =>
      let diagPCore? := medExec?.bind (·.pCoreShareBps)
      if diagPCore?.any (· < 9000) then
        let why := s!"P-core share was {fmtFixed2 (diagPCore?.getD 0)}% (< 90%; E-core contaminated)"
        IO.eprintln s!"warning: baseline '{sn}' not saved because {why}"
        pure (some (.refused sn why))
      else
        let (osStr, archStr) ← captureHostMeta
        let (gitSha?, gitDirty?) ← captureGitSnapshotMeta diagAnchor
        let epochS ← currentEpochSeconds
        let effWall := steadyWallNs?.getD bd.wallNs
        let snap : SavedBaseline := {
          name := sn, createdEpochS := epochS, gitSha?, gitDirty?,
          os := osStr, arch := archStr, benchmarkId? := diagBenchId?, runtime? := diagRuntime?,
          extras? := diagSavedEx?, allExtras? := diagSavedAllEx?,
          runtimeSpec? := diagRuntimeSpec?, input? := diagInput?, cmd? := diagCmdMeta?,
          timingMode? := some (if steadyWallNs?.isSome then "steady_state" else "wall"),
          suiteMode := false, suiteArgs := suiteArgs,
          wallNs := effWall,
          medianWallNs? := if diagWallSamples.isEmpty then some effWall else some (medianNat diagWallSamples),
          minWallNs? := if diagWallSamples.isEmpty then none else some (minNat diagWallSamples),
          iqrWallNs? := if diagWallSamples.isEmpty then none else some (iqrNat diagWallSamples),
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
          involCtxSwitches? := medExec?.bind (·.usage.involCtxSwitches)
        }
        match ← saveBaseline diagAnchor snap saveOverwrite with
        | .ok dst  => pure (some (.saved sn dst.toString))
        | .error e => IO.eprintln s!"error: {e}"; return 1
  renderDiagnoseOutput jsonMode diagBenchId? diagRuntime? bd peakMem medExec? steadyWallNs? startupWallNs?
    prof? profilerUsed profileNote? profileSteadyScoped none (saveOutcome? := saveOut?) (diagExtras? := diagExtras?)
  if !jsonMode then
    if let some (.saved sn dst) := saveOut? then
      IO.println s!"  Saved baseline '{sn}' -> {dst}"
  return 0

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
    (extras? : Option (Array String) := none) (allExtras? : Option Bool := none) : IO (Except String SaveOutcome) := do
  let refuse? : Option String :=
    match finalVerdict with
    | .parityMismatch | .verifyFailed _ =>
      some s!"verdict was {finalVerdict.name}"
    | .inconclusive r =>
      if r == "differential_drift" || r == "insufficient_df_eff" || r == "e_core_skew" then
        some s!"verdict was INCONCLUSIVE ({fmtVerdictReason r})"
      else none
    | _ => none
  let refuse? := refuse?.orElse fun _ =>
    if o.driftBlocked then some "measurement exhibited differential drift"
    else if o.insufficientDf then some "measurement had insufficient effective degrees of freedom"
    else none
  let refuse? := refuse?.orElse fun _ =>
    match o.candPCoreBps? with
    | some cp =>
      if cp < 9000 then
        some s!"candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)"
      else none
    | none => none
  let refuse? := refuse?.orElse fun _ =>
    match o.candMinCasePCore? with
    | some (cid, cp) =>
      some s!"case '{cid}' candidate P-core share was {fmtFixed2 cp}% (< 90%; E-core contaminated)"
    | none => none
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
          parity? := c.parity?, extraInfo? := c.extraInfo? }
      let approxWall := cases.foldl (fun acc c => acc + c.perIterNs * c.iters) 0
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := true, filter? := filter?, suiteArgs := suiteArgs,
        verdict? := some finalVerdict.name, verdictReason? := finalReason?,
        wallNs := approxWall, peakMemBytes := o.candPeakMemBytes,
        pCoreShareBps? := o.candPCoreBps?, cases, skippedCases := ss.skippedCases }
    | none =>
      { name, createdEpochS := epochS, gitSha?, gitDirty?, os := osStr, arch := archStr,
        benchmarkId? := benchId?, runtime? := runtime?, extras?, allExtras?, runtimeSpec? := runtimeSpec?,
        input?, cmd?, timingMode?, suiteMode := false, suiteArgs := suiteArgs,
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
      let lblW := if o.metric != .wall then 22 else if o.steadyState then 20 else 12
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
    baseInst? := o.baseInstMean?
    candInst? := o.candInstMean?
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
  match ← resolveTemplateArgvWithUvIO cmdStr [] inputFlag? false runtimeFlag? runtimeFlag?.isSome
      cfg.runtimeAliases cfg.uvRuntimes cfg.repoRoot anchorDir anchorDir quiet deferUvProvision cfg.uvDefaults [] "" extrasFlag? cfg.vars with
  | .error e => return .error e
  | .ok (argv, resolvedRt?, resolvedExe?, uvSpec?) =>
    let jitOv := uvSpec?.bind fun s => s.jit.orElse fun _ => if runtimeLooksLikeJit s.python then some true else none
    let exeForJit := match resolvedExe? with
      | some e => if isDeferredUvExe e then none else some e
      | none   => argv[0]?.filter (!isDeferredUvExe ·)
    let isJit ← detectRuntimeIsJit jitOv (resolvedRt?.orElse fun _ => uvSpec?.map (·.python)) exeForJit anchorDir
    let isSuiteCell := suiteFlag || argvUsesSuite argv
    return .ok {
      benchId? := none, runtime? := resolvedRt?, extras? := extrasFlag?,
      input? := inputFlag?, runtimeExe? := resolvedExe?, uvSpec?,
      argv, isJit, isSuite := isSuiteCell,
      minStackBytes := cfg.effectiveMinStackBytes none cliMinStackMb?,
      metric := cfg.effectiveMetric none cliMetric? (isSuite := isSuiteCell)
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
    (benchGroup? : Option String := none) :
    IO (Except String CompareOutcome) := do
  let (uMax, minWin) := effectiveBlockParamsWithOverrides uMax0 minWin0 isJit uMaxExplicit minWinExplicit
  let jitBlocksNote? : Option String :=
    if isJit && minWin < 32 then
      some s!"JIT benchmark using {uMax} blocks / min-win {minWin} (< 32 default JIT floor)"
    else none
  let ropeBps := (p.flag? "rope" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.ropeBps
  let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras?
  let jitJsonFields : List (String × Json) :=
    (if isJit then [("jit", Json.bool true), ("min_win_blocks", toJson minWin)] else []) ++
    (match jitBlocksNote? with | some note => [("jit_blocks_note", Json.str note)] | none => []) ++
    (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else [])
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" gitMeta? runtime? isJit runtimePair? extras?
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
  let mut basePrimary : Array Nat := Array.mkEmpty uMax
  let mut candPrimary : Array Nat := Array.mkEmpty uMax
  let mut baseNs : Array Nat := Array.mkEmpty uMax
  let mut candNs : Array Nat := Array.mkEmpty uMax
  let mut baseUsers : Array Nat := Array.mkEmpty uMax
  let mut candUsers : Array Nat := Array.mkEmpty uMax
  let mut baseSyss : Array Nat := Array.mkEmpty uMax
  let mut candSyss : Array Nat := Array.mkEmpty uMax
  let mut baseInsts : Array Nat := Array.mkEmpty uMax
  let mut candInsts : Array Nat := Array.mkEmpty uMax
  let mut baseCycs : Array Nat := Array.mkEmpty uMax
  let mut candCycs : Array Nat := Array.mkEmpty uMax
  let mut baseMinFlts : Array Nat := Array.mkEmpty uMax
  let mut candMinFlts : Array Nat := Array.mkEmpty uMax
  let mut baseMajFlts : Array Nat := Array.mkEmpty uMax
  let mut candMajFlts : Array Nat := Array.mkEmpty uMax
  let mut baseVolCsws : Array Nat := Array.mkEmpty uMax
  let mut candVolCsws : Array Nat := Array.mkEmpty uMax
  let mut baseInvolCsws : Array Nat := Array.mkEmpty uMax
  let mut candInvolCsws : Array Nat := Array.mkEmpty uMax
  let mut baseMems : Array Nat := Array.mkEmpty uMax
  let mut candMems : Array Nat := Array.mkEmpty uMax
  let mut baseStartups : Array Nat := Array.mkEmpty uMax
  let mut candStartups : Array Nat := Array.mkEmpty uMax
  let mut basePCores : Array Nat := Array.mkEmpty uMax
  let mut candPCores : Array Nat := Array.mkEmpty uMax

  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC?
  -- Discard randomized warmup pair(s) so OS page cache, .pyc bytecode cache, Gatekeeper, and CPU
  -- boost state stabilize symmetrically. Cross-invocation JIT variance is guarded by `minWin >= 32`;
  -- extra process-level warmup pairs run only on fast (< 500 ms) full-process JIT workloads.
  let (warmB0, warmC0) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes with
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
    for _ in [0:2] do
      let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes with
        | .ok pair => pure pair
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmB warmC then
        return .ok (mkParityOutcome reason 0)
      if let .error reason := checkTimingModeParity (some useSteady) warmB warmC then
        return .ok (mkParityOutcome reason 0)

  let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
  for blk in [0:uMax] do
    let runOneBlock : IO (Except String (Except String (ExecResult × ExecResult))) := do
      match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC timeoutMs minStackBytes with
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
    baseUsers := baseUsers.push resB.usage.userNs
    candUsers := candUsers.push resC.usage.userNs
    baseSyss := baseSyss.push resB.usage.sysNs
    candSyss := candSyss.push resC.usage.sysNs
    if let some v := resB.usage.instructions then baseInsts := baseInsts.push v
    if let some v := resC.usage.instructions then candInsts := candInsts.push v
    if let some v := resB.usage.cycles then baseCycs := baseCycs.push v
    if let some v := resC.usage.cycles then candCycs := candCycs.push v
    if let some v := resB.usage.minorFaults then baseMinFlts := baseMinFlts.push v
    if let some v := resC.usage.minorFaults then candMinFlts := candMinFlts.push v
    if let some v := resB.usage.majorFaults then baseMajFlts := baseMajFlts.push v
    if let some v := resC.usage.majorFaults then candMajFlts := candMajFlts.push v
    if let some v := resB.usage.volCtxSwitches then baseVolCsws := baseVolCsws.push v
    if let some v := resC.usage.volCtxSwitches then candVolCsws := candVolCsws.push v
    if let some v := resB.usage.involCtxSwitches then baseInvolCsws := baseInvolCsws.push v
    if let some v := resC.usage.involCtxSwitches then candInvolCsws := candInvolCsws.push v
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes
    if useSteady then
      baseStartups := baseStartups.push ((resB.phaseTiming.map (·.startupNs)).getD 0)
      candStartups := candStartups.push ((resC.phaseTiming.map (·.startupNs)).getD 0)
    if let some bp := resB.pCoreShareBps then basePCores := basePCores.push bp
    if let some cp := resC.pCoreShareBps then candPCores := candPCores.push cp
    progress.block (blk + 1) uMax

    if lookIdx < plans.size then
      let plan := plans[lookIdx]!
      if basePrimary.size >= plan.u then
        let ev := evalLook basePrimary.toList candPrimary.toList plan ropeBps cfg.regBps
        lastEv := ev
        lookIdx := lookIdx + 1
        let curBasePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
        let curCandPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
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
  let nBlks := baseNs.size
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
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let medBStart := medianNat baseStartups
  let medCStart := medianNat candStartups
  let baseUserMean? := if nBlks > 0 then some (meanNat baseUsers) else none
  let candUserMean? := if nBlks > 0 then some (meanNat candUsers) else none
  let baseSysMean? := if nBlks > 0 then some (meanNat baseSyss) else none
  let candSysMean? := if nBlks > 0 then some (meanNat candSyss) else none
  let optMeanAll (xs : Array Nat) : Option Nat :=
    if nBlks > 0 && xs.size == nBlks then some (meanNat xs) else none
  let optMedAll (xs : Array Nat) : Option Nat :=
    if nBlks > 0 && xs.size == nBlks then some (medianNat xs) else none
  let baseInstMean? := optMeanAll baseInsts
  let candInstMean? := optMeanAll candInsts
  let baseCycMean? := optMeanAll baseCycs
  let candCycMean? := optMeanAll candCycs
  let ratioIpc (insts cycs : Array Nat) : Option Nat :=
    if nBlks > 0 && insts.size == nBlks && cycs.size == nBlks then
      let si := insts.foldl (· + ·) 0
      let sc := cycs.foldl (· + ·) 0
      if si > 0 && sc > 0 then some ((si * 100) / sc) else none
    else none
  let baseIpcX100? := ratioIpc baseInsts baseCycs
  let candIpcX100? := ratioIpc candInsts candCycs
  let baseMinFaults? := optMedAll baseMinFlts
  let candMinFaults? := optMedAll candMinFlts
  let baseMajFaults? := optMedAll baseMajFlts
  let candMajFaults? := optMedAll candMajFlts
  let baseVolCtx? := optMedAll baseVolCsws
  let candVolCtx? := optMedAll candVolCsws
  let baseInvolCtx? := optMedAll baseInvolCsws
  let candInvolCtx? := optMedAll candInvolCsws
  let involCtxWarn? := involCtxSkewWarning? baseInvolCtx? candInvolCtx?
  let pmuGapWarn? := taskScopedPmuWarning? metric baseUserMean? candUserMean? baseCycMean? candCycMean?
  let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
  let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
  let pCoreWarn? := pCoreSkewWarning? basePCore? candPCore?
  let memDeltaBps : Int := relDeltaBps medBMem medCMem
  let eCoreChecked := applyECoreGateForMetric metric dec0.verdict basePCore? candPCore?
  let verdict := applyMemoryGate eCoreChecked medBMem medCMem cfg.maxMemRegBps
  let reasonOpt : Option String := verdictReason? verdict
  let steadyJsonFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", Json.str "steady_state"),
       ("base_startup_ns", toJson medBStart), ("cand_startup_ns", toJson medCStart)]
    else []
  let pCoreFields := pCoreJsonFields basePCore? candPCore? pCoreWarn?
  let telemetryFields := pairTelemetryJsonFields
    baseUserMean? candUserMean? baseSysMean? candSysMean?
    baseInstMean? candInstMean? baseCycMean? candCycMean? baseIpcX100? candIpcX100?
    baseMinFaults? candMinFaults? baseMajFaults? candMajFaults?
    baseVolCtx? candVolCtx? baseInvolCtx? candInvolCtx? involCtxWarn?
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
    ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps)
  ]
  let fields := baseFields ++ metricJsonFields ++ ciJsonFields ++ telemetryFields ++ pmuWarnFields ++ pCoreFields ++ gitJsonFields ++ jitJsonFields ++ steadyJsonFields ++
    (match reasonOpt with | some r => [("reason", Json.str r)] | none => [])
  return .ok {
    verdict, metric, blocksUsed := dec0.blocksUsed, looksEvaluated := dec0.looksEvaluated,
    deltaBps := dec0.deltaBps, factor, layoutFloorBps := floorBps, baseMeanNs, candMeanNs,
    baseMetricMean, candMetricMean, baseMetricSum := basePrimSum, candMetricSum := candPrimSum,
    candMedianWallNs? := some (medianNat candNs), candMinWallNs? := some (minNat candNs),
    candIqrWallNs? := some (iqrNat candNs),
    baseUserMeanNs? := baseUserMean?, candUserMeanNs? := candUserMean?,
    baseSysMeanNs? := baseSysMean?, candSysMeanNs? := candSysMean?,
    baseInstMean?, candInstMean?, baseCycMean?, candCycMean?, baseIpcX100?, candIpcX100?,
    baseMinFaults?, candMinFaults?, baseMajFaults?, candMajFaults?,
    baseVolCtx?, candVolCtx?, baseInvolCtx?, candInvolCtx?,
    candPCoreBps? := candPCore?,
    driftBlocked := dec0.driftBlocked, insufficientDf := dec0.dfEff.isNone,
    deltaCi?,
    basePeakMemBytes := medBMem, candPeakMemBytes := medCMem,
    memDeltaBps, steadyState := useSteady, baseStartupNs := medBStart, candStartupNs := medCStart,
    pCoreWarning? := pCoreWarn?, involCtxWarning? := involCtxWarn?,
    pmuGapWarning? := pmuGapWarn?, jitBlocksNote?,
    reason? := reasonOpt, benchGroup?, cellLabel, headerPrefix, jsonFields := fields
  }
  finally
    progress.finish

/-- Paired A/B comparison for a multi-case suite (`suite = true` / `--suite` / `{py_suite}`).
    For `{py_suite}` commands, each paired block runs as an independent fresh `(base, cand)` worker
    wave with shared random `PYTHONHASHSEED`, per-case monomorphic runners, `pypyjit`-guided JIT
    convergence warmup (parallel across waves 1..uMax), and hot interleaved rounds per case (zero
    process-level pseudoreplication and zero JIT trace-cache eviction). External custom suite
    commands use one-shot `MEL_SUITE_OUT` + `MEL_SUITE_CALIBRATION` per block. Uses single-case
    full-α testing when 1 case is active, and split-α equal-weighted aggregate + per-case
    Holm–Bonferroni when `m ≥ 2` cases are active. -/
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
    (benchGroup? : Option String := none) :
    IO (Except String CompareOutcome) := do
  let useWaveWorkers := argvUsesSuite argvB && argvUsesSuite argvC
  let isJit := isJitB || isJitC
  let (uMax, minWin) := effectiveBlockParamsWithOverrides uMax0 minWin0 isJit uMaxExplicit minWinExplicit
  let jitBlocksNote? : Option String :=
    if isJit && minWin < 32 then
      some s!"JIT benchmark using {uMax} blocks / min-win {minWin} (< 32 default JIT floor)"
    else none
  let ropeBps := (p.flag? "rope" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.ropeBps
  let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras?
  let jitJsonFields : List (String × Json) :=
    (if isJit then [("jit", Json.bool true), ("min_win_blocks", toJson minWin)] else []) ++
    (match jitBlocksNote? with | some note => [("jit_blocks_note", Json.str note)] | none => []) ++
    (if batchK.val > 1 then [("batch_k", toJson batchK.val)] else [])
  let (headerPrefix, baseTag, candTag) := makePairTags "Compare" gitMeta? runtime? isJit runtimePair? extras?
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix

  let mkParityOutcome (reason : String) (blocksUsed : Nat) : CompareOutcome :=
    let fields := [("command", Json.str "compare"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("blocks_used", toJson blocksUsed), ("reason", Json.str reason)] ++ gitJsonFields ++ jitJsonFields
    { verdict := .parityMismatch, blocksUsed, looksEvaluated := 0, deltaBps := 0,
      basePeakMemBytes := 0, candPeakMemBytes := 0, memDeltaBps := 0,
      reason? := some reason, benchGroup?, cellLabel, headerPrefix, jsonFields := fields }

  let allowSkipInt := runtimePair?.isSome
  let progress ← ProgressReporter.create (isJsonMode p) headerPrefix
  try
  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC?
  withPySuiteArgvPair argvB argvC fun runArgvB runArgvC => IO.FS.withTempDir fun tmpDir => do
    let calPath := (tmpDir / "cal.json").toString
    -- Initialize calibration, template, and independent aggregate weights in a separate Wave 0
    -- so all `uMax` measured waves run with symmetric parallel warmup and independent weights.
    let mut waveCal? : Option SuiteWaveCal := none
    let mut warmSuiteB : SuiteRunResult := { cases := #[] }
    let mut baseAct0 : Array SuiteCaseSample := #[]
    let mut skipped0 : Array SuiteCaseSample := #[]
    let mut weightBaseNs : Array Nat := #[]
    if useWaveWorkers then
      progress.note "calibrating..."
      let subProg (done tot : Nat) : IO Unit :=
        if tot >= 10 then progress.note s!"calibrating (case {done}/{tot})" else pure ()
      match ← calibratePairedSuiteWave runArgvB cwdB envB baseTag runArgvC cwdC envC candTag
          filter? timeoutMs isJitB subProg isJitC allowSkipInt minStackBytes with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn 0)
      | .ok (.ok cal) =>
        waveCal? := some cal
        warmSuiteB := cal.template
        baseAct0 := cal.template.cases.filter (·.isActive)
        skipped0 := cal.skipped
        weightBaseNs := cal.weightBaseNs
    else
      let warmOutB := (tmpDir / "warm_b.json").toString
      let warmOutC := (tmpDir / "warm_c.json").toString
      progress.note "warming up baseline..."
      let (warmExecB, wSB) ← match ← runSuiteOnce runArgvB cwdB warmOutB none filter? envB baseTag " during warmup" timeoutMs isJitB minStackBytes with
        | .ok x    => pure x
        | .error e => return .error e
      let warmBaseAct := wSB.cases.filter (·.isActive)
      writeCalibrationFile calPath warmBaseAct
      progress.note "warming up candidate..."
      let (warmExecC, wSC) ← match ← runSuiteOnce runArgvC cwdC warmOutC (some calPath) filter? envC candTag " during warmup" timeoutMs isJitC minStackBytes with
        | .ok x    => pure x
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmExecB warmExecC then
        return .ok (mkParityOutcome reason 0)
      let (bAct, _, sk) ← match checkSuitePairParity wSB wSC none allowSkipInt with
        | .ok aligned   => pure aligned
        | .error reason => return .ok (mkParityOutcome reason 0)
      if allowSkipInt then
        writeCalibrationFile calPath bAct
      warmSuiteB := { cases := bAct ++ sk }
      baseAct0 := bAct
      skipped0 := sk
      weightBaseNs := bAct.map (·.totalNs)

    let m := baseAct0.size
    let weights := suiteCaseWeights weightBaseNs
    let (aggPlans, casePlans) : Array LookPlan × Array LookPlan :=
      if m <= 1 then
        let ps := (buildLookPlan uMax minWin (batchK := batchK)).toArray
        (ps, ps)
      else
        let (aPs, cPs) := buildSuiteLookPlan uMax minWin (batchK := batchK)
        (aPs.toArray, cPs.toArray)

    let mut baseCaseNs : Array (Array Nat) := Array.replicate m (Array.mkEmpty uMax)
    let mut candCaseNs : Array (Array Nat) := Array.replicate m (Array.mkEmpty uMax)
    let mut baseCaseCyc : Array Nat := Array.replicate m 0
    let mut baseCasePCyc : Array Nat := Array.replicate m 0
    let mut candCaseCyc : Array Nat := Array.replicate m 0
    let mut candCasePCyc : Array Nat := Array.replicate m 0
    let mut aggBaseNs : Array Nat := Array.mkEmpty uMax
    let mut aggCandNs : Array Nat := Array.mkEmpty uMax
    let mut baseMems : Array Nat := Array.mkEmpty uMax
    let mut candMems : Array Nat := Array.mkEmpty uMax
    let mut basePCores : Array Nat := Array.mkEmpty uMax
    let mut candPCores : Array Nat := Array.mkEmpty uMax
    let mut lookIdx : Nat := 0
    let mut earlyDec? : Option CompareDecision := none
    let mut lastAggEv : LookEval := default
    let mut lastCaseEvals : Array SuiteCaseEval := #[]

    -- Accumulate raw per-case (cycles, pCoreCycles) deltas across waves before dividing so fast
    -- P-core waves are never dropped while slower E-core waves are kept (zero selection bias).
    let findSkewedCases (bCycArr bPCycArr cCycArr cPCycArr : Array Nat) : Array (String × Nat × Nat) := Id.run do
      let mut out : Array (String × Nat × Nat) := #[]
      for i in [0:m] do
        let bC := bCycArr[i]!; let cC := cCycArr[i]!
        if bC >= 20000000 && cC >= 20000000 then
          let bp := min 10000 ((bPCycArr[i]! * 10000) / bC)
          let cp := min 10000 ((cPCycArr[i]! * 10000) / cC)
          if hasPersistentECoreSkew (some bp) (some cp) then
            out := out.push (baseAct0[i]!.id, bp, cp)
      return out

    progress.resetBlockClock
    let mut eCoreRetriesLeft : Nat := max 2 (uMax / 4)
    for blk in [0:uMax] do
      let runOneWave : IO (Except String (Except String SuiteWaveSample)) := do
        if useWaveWorkers then
          let subProg (done tot : Nat) : IO Unit :=
            if tot >= 10 then progress.note s!"block {blk + 1}/{uMax} (case {done}/{tot})" else pure ()
          match ← runPairedSuiteWave runArgvB cwdB envB baseTag runArgvC cwdC envC candTag
              filter? timeoutMs isJitB waveCal? none subProg isJitC allowSkipInt minStackBytes with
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
        else
          let outB := (tmpDir / s!"blk_{blk}_b.json").toString
          let outC := (tmpDir / s!"blk_{blk}_c.json").toString
          match ← runSuiteRandomizedPair runArgvB cwdB runArgvC cwdC outB outC (some calPath) filter? baseTag candTag "" envB envC timeoutMs isJitB isJitC minStackBytes with
          | .error e => return .error e
          | .ok (resB, sb, resC, sc) =>
            if let .error reason := checkStdoutParity resB resC then
              return .ok (.error reason)
            match checkSuitePairParity sb sc (some warmSuiteB) allowSkipInt with
            | .error rsn          => return .ok (.error rsn)
            | .ok (bAct, cAct, _) =>
              return .ok (.ok {
                baseActive := bAct, candActive := cAct,
                baseMem := resB.peakMemBytes, candMem := resC.peakMemBytes,
                basePCore? := resB.pCoreShareBps, candPCore? := resC.pCoreShareBps,
                baseCasePCoreDeltas := #[], candCasePCoreDeltas := #[]
              })
      let mut wave ← match ← runOneWave with
        | .error e         => return .error e
        | .ok (.error rsn) => return .ok (mkParityOutcome rsn (blk + 1))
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
        | .ok (.error rsn) => return .ok (mkParityOutcome rsn (blk + 1))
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
      for i in [0:m] do
        baseCaseNs := baseCaseNs.modify i (·.push bRow[i]!)
        candCaseNs := candCaseNs.modify i (·.push cRow[i]!)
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
          let aggEv := evalLook aggBaseNs.toList aggCandNs.toList aPlan ropeBps cfg.regBps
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
              cPlan ropeBps cfg.regBps
            lastCaseEvals := cEvals
            lookIdx := lookIdx + 1
            if !skewedNow then
              if let some v := suiteEarlyStopVerdict aggEv cEvals minWin cfg.regBps floorBps then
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

    let mut caseReports : Array SuiteCaseReport := Array.mkEmpty m
    let mut gmPairs : Array (Nat × Nat) := Array.mkEmpty m
    let mut grpItems : Array (String × Nat × Nat) := Array.mkEmpty m
    let mut minFac? : Option Float := none
    let mut maxFac? : Option Float := none
    for i in [0:m] do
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
      if bSum > 0 && cSum > 0 then
        gmPairs := gmPairs.push (bSum, cSum)
        grpItems := grpItems.push (metaCase.group, bSum, cSum)
        minFac? := some (match minFac? with | some cur => min cur fac | none => fac)
        maxFac? := some (match maxFac? with | some cur => max cur fac | none => fac)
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
        basePerIterNs := bPerIter, candPerIterNs := cPerIter,
        baseMedianPerIterNs? := some bMedPerIter, candMedianPerIterNs? := some cMedPerIter,
        baseIqrPerIterNs? := some bIqrPerIter, candIqrPerIterNs? := some cIqrPerIter,
        baseMinPerIterNs? := some bMinPerIter, candMinPerIterNs? := some cMinPerIter,
        deltaBps := dBps, factor := fac, ci95? := cCi?,
        rhoCorr? := rhoCorr?, dfEff? := dfEff?,
        winCert, regCert, regWarn, driftBlocked := cDrift
      }

    let overallGeo? := geoMeanFactor gmPairs.toList
    let groups := computeGroupRollups grpItems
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
    let pCoreWarn0? := pCoreSkewWarning? basePCore? candPCore?
    let pCoreWarn? : Option String :=
      if !skewedCases.isEmpty then
        let (scId, scB, scC) := skewedCases[0]!
        let caseNote := s!"per-case P-core skew on {skewedCases.size} {plural skewedCases.size "case" "cases"} (e.g. '{scId}': {fmtFixed2 scB}% -> {fmtFixed2 scC}%)"
        match pCoreWarn0? with
        | some w => some s!"{w}; {caseNote}"
        | none   => some caseNote
      else match candMinCasePCore? with
        | some (cid, cp) =>
          let caseNote := s!"per-case E-core scheduling on '{cid}' (candidate P-core share {fmtFixed2 cp}%)"
          match pCoreWarn0? with
          | some w => some s!"{w}; {caseNote}"
          | none   => some caseNote
        | none => pCoreWarn0?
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
    let verdict := applyMemoryGate eCoreVerdict medBMem medCMem cfg.maxMemRegBps
    let suiteUntest? := if m == 1 then none else suiteUntestableReason? lastAggEv lastCaseEvals
    let suiteDriftFlag := dec0.driftBlocked || suiteUntest? == some "differential_drift"
    let suiteInsuffDf := (if m == 1 then dec0.dfEff.isNone else suiteUntest? == some "insufficient_df_eff")
    let earlyWinStop := m >= 2 && earlyDec?.isSome && dec0.verdict == .dominantWin && dec0.blocksUsed < uMax
    let aggBaseMeanNs := if aggBaseSum > 0 then max 1 (meanNat aggBaseNs) else 0
    let aggCandMeanNs := if aggCandSum > 0 then max 1 (meanNat aggCandNs) else 0
    let suiteSummary : SuiteSummaryDisplay := {
      activeCount := m, geoCount := gmPairs.size, skippedCases := skippedTriples,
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
  baseRt               : String
  candRt               : String
  baseExtras?          : Option MatrixExtrasOpt := none
  candExtras?          : Option MatrixExtrasOpt := none
  baseExe?             : Option String := none
  baseRawExe?          : Option String := none
  baseUvSpec?          : Option UvRuntimeSpec := none
  candExe?             : Option String
  candRawExe?          : Option String := none
  candUvSpec?          : Option UvRuntimeSpec := none
  candRuntimeSpec?     : Option String := none
  candUvPyPathRuntimes : Array (String × Option MatrixExtrasOpt) := #[]
  argvB                : Array String
  argvC                : Array String
  isSuite              : Bool
  filter?              : Option String := none
  isJitB               : Bool
  isJitC               : Bool
  envB                 : Array (String × String)
  envC                 : Array (String × String)
  timeoutMs            : Nat
  minStackBytes        : Nat := 0
  blocks?              : Option Nat := none
  metric               : CompareMetric := .wall

private def rtIsUvManaged (cfg : Config) (rt : String) : Bool :=
  rt.trimAscii.toString.startsWith "uv:" || (cfg.lookupUvRuntime rt).isSome

/-- Resolve a single `(benchmark, matrixPoint)` or ad-hoc `--cmd` into a `ResolvedRuntimePair`
    for local non-git runtime/extras A/B execution (`--base-runtime`/`--cand-runtime` and/or
    `--base-extra`/`--cand-extra`), validating executables upfront so missing relative binaries
    fail immediately rather than after baseline warmup. -/
private def resolveRuntimePairPoint (cfg : Config) (anchorDir : String) (quiet : Bool)
    (rpf : RuntimePairFlags) (suiteFlag : Bool)
    (benchSpec? : Option BenchmarkSpec) (benchId? : Option String) (cmdTemplate : String)
    (scales : List String) (effInput? benchResolvedInput? : Option String)
    (isBenchSuite : Bool) (jitOv : Option Bool) (extraEnv : Array (String × String))
    (timeoutSec? : Option Nat) (useAnchor : Bool)
    (varSubsts : List (String × String)) (extraArgs : String)
    (ptExtras? : Option MatrixExtrasOpt := none) (ptMatrixEnv : List (String × String) := [])
    (cellFilter? : Option String := none)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none) :
    IO (Except String ResolvedRuntimePair) := do
  let baseRt := rpf.baseRt
  let candRt := rpf.candRt
  let hasExplicitSideExtras := rpf.baseExtras?.isSome || rpf.candExtras?.isSome
  let inheritExtrasFor (rt : String) : Option MatrixExtrasOpt :=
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
  let effBaseExtras? := rpf.baseExtras?.orElse fun _ => ptExtras?.orElse fun _ => inheritExtrasFor baseRt
  let effCandExtras? := rpf.candExtras?.orElse fun _ => ptExtras?.orElse fun _ => inheritExtrasFor candRt
  let (rawB, _, exeB?, uvSpecB?) ← match ← resolveTemplateArgvWithUvIO cmdTemplate scales effInput? useAnchor
      (some baseRt) true cfg.runtimeAliases cfg.uvRuntimes cfg.repoRoot anchorDir anchorDir quiet false cfg.uvDefaults varSubsts extraArgs effBaseExtras? cfg.vars with
    | .ok x    => pure x
    | .error e => return .error e
  let (rawC, _, exeC?, uvSpecC?) ← match ← resolveTemplateArgvWithUvIO cmdTemplate scales effInput? useAnchor
      (some candRt) true cfg.runtimeAliases cfg.uvRuntimes cfg.repoRoot anchorDir anchorDir quiet false cfg.uvDefaults varSubsts extraArgs effCandExtras? cfg.vars with
    | .ok x    => pure x
    | .error e => return .error e
  let argvB ← resolveAnchorVenvArgv rawB anchorDir useAnchor
  let argvC ← resolveAnchorVenvArgv rawC anchorDir useAnchor
  let resolvedBaseExe? ← match exeB? with
    | none => pure none
    | some e =>
      let resolved ← resolveAnchorVenvArgv #[e] anchorDir useAnchor
      pure (resolved[0]?)
  let resolvedCandExe? ← match exeC? with
    | none => pure none
    | some e =>
      let resolved ← resolveAnchorVenvArgv #[e] anchorDir useAnchor
      pure (resolved[0]?)
  let cwd := if benchId?.isSome && anchorDir != "." then anchorDir else ""
  let effProjDir := if cwd.isEmpty then anchorDir else cwd
  let preflightDir := if useAnchor then effProjDir else "."
  if let .error e := ← checkExePreflight s!"baseline runtime ('{baseRt}')" argvB preflightDir true then
    return .error e
  if let .error e := ← checkExePreflight s!"candidate runtime ('{candRt}')" argvC preflightDir true then
    return .error e
  if let some eB := resolvedBaseExe? then
    if argvB[0]? != some eB then
      if let .error e := ← checkExePreflight s!"baseline runtime ('{baseRt}')" #[eB] preflightDir true then
        return .error e
  if let some eC := resolvedCandExe? then
    if argvC[0]? != some eC then
      if let .error e := ← checkExePreflight s!"candidate runtime ('{candRt}')" #[eC] preflightDir true then
        return .error e
  let usesPySuite := argvUsesSuite argvB || argvUsesSuite argvC
  let isSuite := isBenchSuite || suiteFlag || usesPySuite
  let jitOvB := jitOv.orElse fun _ =>
    uvSpecB?.bind fun s => s.jit.orElse fun _ => if runtimeLooksLikeJit s.python then some true else none
  let jitOvC := jitOv.orElse fun _ =>
    uvSpecC?.bind fun s => s.jit.orElse fun _ => if runtimeLooksLikeJit s.python then some true else none
  let isJitB ← detectRuntimeIsJit jitOvB (some (uvSpecB?.map (·.python) |>.getD baseRt)) (resolvedBaseExe?.orElse fun _ => argvB[0]?) anchorDir
  let isJitC ← detectRuntimeIsJit jitOvC (some (uvSpecC?.map (·.python) |>.getD candRt)) (resolvedCandExe?.orElse fun _ => argvC[0]?) anchorDir
  let envB ← ensureUvProjectPythonPath uvSpecB? cfg.repoRoot effProjDir extraEnv argvB
  let envC ← ensureUvProjectPythonPath uvSpecC? cfg.repoRoot effProjDir extraEnv argvC
  let candUvPyPathRuntimes :=
    if (uvSpecC?.map (!·.noProject)).getD false then #[(candRt, uvEffectiveExtras? uvSpecC?)]
    else #[]
  let defSec := if isSuite then 300 else 120
  return .ok {
    cfg, anchorDir, cwd, preflightDir, benchId?, benchGroup? := benchSpec?.map (·.id),
    input? := benchResolvedInput?, baseRt, candRt,
    baseExtras? := effBaseExtras?, candExtras? := effCandExtras?,
    baseExe? := resolvedBaseExe?, baseRawExe? := exeB?, baseUvSpec? := uvSpecB?,
    candExe? := resolvedCandExe?, candRawExe? := exeC?, candUvSpec? := uvSpecC?,
    candRuntimeSpec? := uvSpecC?.map UvRuntimeSpec.summary, candUvPyPathRuntimes, argvB, argvC,
    isSuite, filter? := if isSuite then cellFilter? else none, isJitB, isJitC, envB, envC,
    timeoutMs := (timeoutSec?.getD defSec) * 1000,
    minStackBytes := cfg.effectiveMinStackBytes benchSpec? cliMinStackMb?,
    blocks? := benchSpec?.bind (·.blocks),
    metric := cfg.effectiveMetric benchSpec? cliMetric? (isSuite := isSuite)
  }

private def maybeWarnIdenticalRuntimePair (pairs : Array ResolvedRuntimePair) : IO Unit := do
  for rp in pairs do
    if rp.baseUvSpec?.isNone && rp.candUvSpec?.isNone &&
       rp.baseExtras? == rp.candExtras? &&
       rp.envB == rp.envC then
      if let (some baseExe, some candExe) :=
          (rp.baseExe?.orElse fun _ => rp.argvB[0]?, rp.candExe?.orElse fun _ => rp.argvC[0]?) then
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
  if suiteArgs.isEmpty then return pairs
  if !pairs.any (fun rp => argvUsesSuite rp.argvB || argvUsesSuite rp.argvC) then
    throw "extra arguments after '--' require a {py_suite} benchmark"
  return pairs.map fun rp => {
    rp with
    argvB := if argvUsesSuite rp.argvB then appendSuiteArgs rp.argvB suiteArgs else rp.argvB
    argvC := if argvUsesSuite rp.argvC then appendSuiteArgs rp.argvC suiteArgs else rp.argvC
  }

/-- Resolve one or more non-git runtime/extras A/B comparison/probe cells
    (supporting `--all`, `--all -k`, and multi-point `[benchmarks.matrix]` expansion symmetrically
    across `baseRt` and `candRt`). -/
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
    !(rtIsUvManaged cfg rpf.baseRt && rtIsUvManaged cfg rpf.candRt)
  if allMode then
    if p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || suiteFlag then
      return .error "--all cannot be combined with --bench, --cmd, --input, or --suite"
    if cfg.benchmarks.isEmpty then
      return .error s!"--all requires at least one [[benchmarks]] entry in {cfgLabel}"
    if filter?.isSome then
      let hasPlain := cfg.benchmarks.any fun b => !b.suite && !b.command.contains "{py_suite}"
      let hasCustomSuite := cfg.benchmarks.any fun b => b.suite && !b.command.contains "{py_suite}"
      if hasPlain && hasCustomSuite then
        return .error "--all --filter cannot mix non-suite benchmarks with custom (non-{py_suite}) suites"
    let mut pairs : Array ResolvedRuntimePair := #[]
    for b in cfg.benchmarks do
      let bIsSuite := b.suite || b.command.contains "{py_suite}"
      -- Under `--all -k`, skip unrelated `{py_suite}` benchmarks that lack `{runtime}` so
      -- filtering to plain `{runtime}` benchmarks succeeds (without `-k`, still fail closed).
      if filter?.isSome && bIsSuite && !containsPlaceholder b.command "runtime" then
        continue
      let pts ← match expandBenchmarkMatrixPair cfg b rpf.baseRt rpf.candRt none
          rpf.baseExtras? rpf.candExtras? ignoreExtrasAxis (allowEmpty := true) with
        | .ok xs   => pure xs
        | .error e => return .error e
      for pt in pts do
        let keep := match filter? with
          | none     => true
          | some pat =>
            if !bIsSuite then
              let ptLbl := (formatCellLabel (some pt.displayId) none pt.extras?).getD pt.displayId
              matchesFilter pat ptLbl
            else true
        if !keep then continue
        let cellFilt? := if bIsSuite then filter? else none
        let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
        let rp ← match ← resolveRuntimePairPoint cfg anchorDir quiet rpf false
            (some b) (some pt.displayId) b.command b.scales pt.inputOverride? resolvedInput?
            b.suite b.jit (cfg.env ++ pt.env).toArray b.timeoutSeconds true
            pt.varSubsts pt.extraArgs pt.extras? pt.matrixEnv cellFilt? cliMinStackMb? cliMetric? with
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
          none none c [] inputFlag? inputFlag? false none cfg.env.toArray none false [] "" none []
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
          match cfg.benchmarks.head? with
          | some x => pure x
          | none   => return .error s!"{subcmd} with --base-runtime/--cand-runtime or --base-extra/--cand-extra requires --cmd <template with \{runtime}> or a [[benchmarks]] entry in {cfgLabel}"
      let pts ← match expandBenchmarkMatrixPair cfg b rpf.baseRt rpf.candRt inputFlag?
          rpf.baseExtras? rpf.candExtras? ignoreExtrasAxis (allowEmpty := false) with
        | .ok xs   => pure xs
        | .error e => return .error e
      let mut pairs : Array ResolvedRuntimePair := Array.mkEmpty pts.size
      for pt in pts do
        let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
        let rp ← match ← resolveRuntimePairPoint cfg anchorDir quiet rpf suiteFlag
            (some b) (some pt.displayId) b.command b.scales pt.inputOverride? resolvedInput?
            b.suite b.jit (cfg.env ++ pt.env).toArray b.timeoutSeconds true
            pt.varSubsts pt.extraArgs pt.extras? pt.matrixEnv filter? cliMinStackMb? cliMetric? with
          | .ok x    => pure x
          | .error e => return .error s!"benchmark '{pt.displayId}': {e}"
        pairs := pairs.push rp
      if filter?.isSome && !pairs.any (·.isSuite) then
        return .error "--filter requires a suite benchmark (suite = true or --suite)"
      match attachSuiteArgsToPairs pairs suiteArgs with
      | .ok ps   => return .ok (cfg, anchorDir, cfgLabel, ps.size > 1, ps)
      | .error e => return .error e

/-- Narrow provisional `{py_suite}` cells under local runtime-pair `--all -k` by intersecting
    active cases across both baseline and candidate runtimes (matching `allowSkipIntersection := true`). -/
private def narrowRuntimePairSuites (pairs : Array ResolvedRuntimePair) (allMode : Bool)
    (filter? : Option String) (cfgLabel : String) :
    IO (Except String (Array ResolvedRuntimePair)) := do
  if !(allMode && filter?.isSome && pairs.any (fun rp => argvUsesSuite rp.argvB)) then
    return .ok pairs
  let mut kept : Array ResolvedRuntimePair := Array.mkEmpty pairs.size
  for rp in pairs do
    if argvUsesSuite rp.argvB then
      let lbl := rp.benchId?.getD "suite"
      let probeRes : Except String Bool ← withPySuiteArgvPair rp.argvB rp.argvC fun runB runC => do
        let listB ← match ← listSuiteWorkerCases runB rp.cwd rp.filter? rp.envB rp.timeoutMs rp.minStackBytes with
          | .ok xs   => pure xs
          | .error e => return .error e
        let listC ← match ← listSuiteWorkerCases runC rp.cwd rp.filter? rp.envC rp.timeoutMs rp.minStackBytes with
          | .ok xs   => pure xs
          | .error e => return .error e
        let activeCIds : Std.HashMap String Unit :=
          listC.foldl (fun m c => if c.skipped.isNone then m.insert c.id () else m) {}
        return .ok (listB.any fun c => c.skipped.isNone && activeCIds.contains c.id)
      match probeRes with
      | .error e   => return .error s!"benchmark '{lbl}': {e}"
      | .ok hasAct => if hasAct then kept := kept.push rp
    else
      kept := kept.push rp
  if kept.isEmpty then
    return .error s!"--filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
  return .ok kept

/-- Narrow provisional `{py_suite}` cells under git-ref `--all -k` per `(benchId, runtime?, extras?)`
    against the built target ref so runtimes with extra dependencies keep matching cases while real
    import/syntax errors propagate immediately. -/
private def narrowGitSuiteCells (cfg : Config) (pair : GitRefPair) (anchorDir cfgLabel : String)
    (shareCaches jsonMode allMode : Bool) (filter? : Option String)
    (harnessFrom? : Option HarnessFrom) (cells : Array CompareCell) :
    IO (Except String (Array CompareCell)) := do
  if !(allMode && filter?.isSome && cells.any (fun c => argvUsesSuite c.argv)) then
    return .ok cells
  let probeFromBase := harnessFrom? == some .base
  let mut probed : Std.HashMap (String × Option String × Option String) Bool := {}
  for cell in cells do
    if argvUsesSuite cell.argv then
      let key := (cell.benchId?.getD "suite", cell.runtime?, cell.extras?.map MatrixExtrasOpt.tag)
      if !probed.contains key then
        let lbl := (formatCellLabel (some key.1) key.2.1 cell.extras?).getD key.1
        let (pCwd, pRoot) := if probeFromBase then (pair.baseCwd, pair.baseRoot) else (pair.candCwd, pair.candRoot)
        let (argvUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pCwd anchorDir jsonMode pRoot pair.liveRoot with
          | .ok x    => pure x
          | .error e => return .error s!"benchmark '{lbl}': {e}"
        let argv0 ← resolveWorktreeVenvArgv argvUv pCwd anchorDir shareCaches pRoot pair.liveRoot
        let (argvB, argvC) := applyHarnessFrom harnessFrom? argv0 pair.baseCwd argv0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
        let (envB, envC) ← resolvePairEnvs cfg argvB argvC (some (pair, cell.benchId?)) cell.env
        let (pArgv, pEnv) := if probeFromBase then (argvB, envB) else (argvC, envC)
        let probeRes ← withPySuiteArgv pArgv fun rArgv =>
          listSuiteWorkerCases rArgv pCwd cell.filter? pEnv ((cell.timeoutSeconds.getD 300) * 1000) cell.minStackBytes
        match probeRes with
        | .error e => return .error s!"benchmark '{lbl}': {e}"
        | .ok list => probed := probed.insert key (list.any (·.skipped.isNone))
  let filtered := cells.filter fun c =>
    if argvUsesSuite c.argv then probed.getD (c.benchId?.getD "suite", c.runtime?, c.extras?.map MatrixExtrasOpt.tag) false else true
  if filtered.isEmpty then
    return .error s!"--filter '{filter?.getD ""}' matched 0 benchmarks or suite cases in {cfgLabel}"
  return .ok filtered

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
    IO.eprintln "error: --smoke cannot be combined with --all (specify a single {py_suite} benchmark)"
    return 1
  match parseExplicitCmdPair p (hasCompareFlags := true) with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let argvB0 := expandCommandTokens argvB0Raw cfg.repoRoot cfg.vars
    let argvC0 := expandCommandTokens argvC0Raw cfg.repoRoot cfg.vars
    let anchorDir ← cfgAnchorForIO p
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    let usesPySuite := argvUsesSuite argvB0 || argvUsesSuite argvC0
    if !suiteArgs.isEmpty && !usesPySuite then
      IO.eprintln "error: extra arguments after '--' require a {py_suite} benchmark"
      return 1
    let argvB := if argvUsesSuite argvB0 then appendSuiteArgs argvB0 suiteArgs else argvB0
    let argvC := if argvUsesSuite argvC0 then appendSuiteArgs argvC0 suiteArgs else argvC0
    let isSuiteCmd := suiteFlag || usesPySuite
    if filter?.isSome && !isSuiteCmd then
      IO.eprintln "error: --filter requires --suite with --cmd-base/--cmd-cand"
      return 1
    let effStackBytes := cfg.effectiveMinStackBytes none cliStackMb?
    if listMode then
      if !argvUsesSuite argvB then
        IO.eprintln "error: --list requires a {py_suite} command"
        return 1
      let rc : UInt32 ← withPySuiteArgv argvB fun runArgv => do
        match ← listSuiteWorkerCases runArgv "" filter? cfg.env.toArray 300000 effStackBytes with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok cs   => printListedSuiteCases "compare" jsonMode "cmd-base" cs; return 0
      return rc
    if smokeMode then
      if !argvUsesSuite argvB || !argvUsesSuite argvC then
        IO.eprintln "error: --smoke requires {py_suite} commands"
        return 1
      let rc : UInt32 ← withPySuiteArgvPair argvB argvC fun runB runC => do
        match ← runSuiteSmokePaired runB "" cfg.env.toArray "baseline" runC "" cfg.env.toArray "candidate" filter? 300000 false effStackBytes with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok res  => printSmokePairedResult jsonMode "Compare" [] res
      return rc
    let bp ← match resolveBlockParams p cfg with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let isJitB ← detectRuntimeIsJit none none argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none argvC[0]? "."
    let effMetric := cfg.effectiveMetric none cliMetric? (isSuite := isSuiteCmd)
    if isSuiteCmd && effMetric != .wall then
      IO.eprintln s!"error: metric '{effMetric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
      return 1
    let res ← withCaffeinate do
      if isSuiteCmd then
        runPairedSuiteCompare cfg p bp.uMax bp.minWin argvB "" argvC "" none PosNat.one none isJitB #[] filter? 300000 none isJitC none none effStackBytes bp.uMaxExplicit bp.minWinExplicit
      else
        runPairedCompare cfg p bp.uMax bp.minWin argvB "" argvC "" none (isJit := isJitB || isJitC) (minStackBytes := effStackBytes) (metric := effMetric) (uMaxExplicit := bp.uMaxExplicit) (minWinExplicit := bp.minWinExplicit)
    match res with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o =>
      let saveOut? ← match saveName? with
        | none => pure none
        | some sn =>
          let (gitSha?, gitDirty?) ← captureGitSnapshotMeta anchorDir
          let candCmd? := p.flag? "cmd-cand" |>.map (·.as! String)
          match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o o.verdict o.reason?
              none none none (if isSuiteCmd then filter? else none) suiteArgs gitSha? gitDirty? none candCmd? with
          | .ok so   => pure (some so)
          | .error e => IO.eprintln s!"error: {e}"; return 1
      emitSingleCompareResult o o.verdict o.reason? #[] saveOut? jsonMode verbose
      return o.verdict.exitCode
  | .ok none => pure ()

  -- Non-git runtime/extras A/B comparison (`--base-runtime`/`--cand-runtime` and/or `--base-extra`/`--cand-extra`,
  -- supporting single-cell, multi-point `[benchmarks.matrix]`, and `--all` / `--all -k`)
  match parseRuntimePairFlags p with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (cfg, anchorDir, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "compare" allMode suiteFlag filter? suiteArgs cliStackMb? cliMetric? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if isMultiCell && saveName?.isSome then
      IO.eprintln "error: --save requires a single benchmark cell (pass --bench / --input to select one cell)"
      return 1
    if let some sn := saveName? then
      if let .error e := ← checkSaveBaselinePrecondition anchorDir sn saveOverwrite then
        IO.eprintln s!"error: {e}"; return 1
    if !listMode && !smokeMode && !(allMode && filter?.isSome) then
      for rp in pairs do
        if let .error e := resolveBlockParams p rp.cfg rp.blocks? rp.benchId? then
          IO.eprintln s!"error: {e}"; return 1
        if rp.isSuite && rp.metric != .wall then
          let lbl := rp.benchId?.getD "suite"
          IO.eprintln s!"error: benchmark '{lbl}': metric '{rp.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
          return 1
    if listMode then
      let suitePairs := pairs.filter fun rp => argvUsesSuite rp.argvB
      if suitePairs.isEmpty then
        IO.eprintln "error: --list requires a {py_suite} benchmark"
        return 1
      let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.mkEmpty suitePairs.size
      for rp in suitePairs do
        let lbl := (formatCellLabel rp.benchId? (some rp.baseRt) rp.baseExtras?).getD rp.baseRt
        let res ← withPySuiteArgv rp.argvB fun runArgv =>
          listSuiteWorkerCases runArgv rp.cwd rp.filter? rp.envB rp.timeoutMs rp.minStackBytes
        match res with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok cs   => listed := listed.push (lbl, cs)
      printListedSuites "compare" jsonMode listed
      return 0
    if smokeMode then
      if pairs.any (fun rp => !argvUsesSuite rp.argvB || !argvUsesSuite rp.argvC) then
        IO.eprintln "error: --smoke requires a {py_suite} benchmark"
        return 1
      if pairs.size == 1 then
        let some rp := pairs[0]? | do IO.eprintln "error: no benchmark cell to smoke-check"; return 1
        let rtPair : Option RuntimePairMeta := some {
          baseRt := rp.baseRt, candRt := rp.candRt, benchId? := rp.benchId?,
          baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?
        }
        let (hdr, tagB, tagC) := makePairTags "Compare" none none (rp.isJitB || rp.isJitC) rtPair
        let rtJson := makeGitJsonFields none none rtPair
        let rc : UInt32 ← withPySuiteArgvPair rp.argvB rp.argvC fun runB runC => do
          match ← runSuiteSmokePaired runB rp.cwd rp.envB tagB runC rp.cwd rp.envC tagC rp.filter? rp.timeoutMs (allowSkipIntersection := true) (minStackBytes := rp.minStackBytes) with
          | .error e => IO.eprintln s!"error: {e}"; return 1
          | .ok res  => printSmokePairedResult jsonMode hdr rtJson res
        return rc
      else
        let mut cellObjs : Array Json := Array.mkEmpty pairs.size
        let mut anyMismatch := false
        for rp in pairs do
          let rtPair : Option RuntimePairMeta := some {
            baseRt := rp.baseRt, candRt := rp.candRt, benchId? := rp.benchId?,
            baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?
          }
          let (hdr, tagB, tagC) := makePairTags "Compare" none none (rp.isJitB || rp.isJitC) rtPair
          let rtJson := makeGitJsonFields none none rtPair
          let smRes ← withPySuiteArgvPair rp.argvB rp.argvC fun runB runC =>
            runSuiteSmokePaired runB rp.cwd rp.envB tagB runC rp.cwd rp.envC tagC rp.filter? rp.timeoutMs (allowSkipIntersection := true) (minStackBytes := rp.minStackBytes)
          match smRes with
          | .error e => IO.eprintln s!"error: {e}"; return 1
          | .ok (.ok (active, skipped)) =>
            if jsonMode then
              cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str "PARITY_OK"),
                ("active_cases", toJson active.size), ("skipped_cases", toJson skipped.size)] ++ rtJson))
            else
              IO.println s!"{hdr} (smoke) — Verdict: PARITY_OK ({active.size} active, {skipped.size} skipped)"
          | .ok (.error rsn) =>
            anyMismatch := true
            if jsonMode then
              cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str Verdict.parityMismatch.name),
                ("reason", Json.str rsn)] ++ rtJson))
            else
              IO.println s!"{hdr} (smoke) — Verdict: PARITY_MISMATCH ({rsn})"
        let vStr := if anyMismatch then Verdict.parityMismatch.name else "PARITY_OK"
        if jsonMode then
          let topRtPair : Option RuntimePairMeta := some {
            baseRt := rpf.baseRt, candRt := rpf.candRt, benchId? := none,
            baseExtras? := rpf.baseExtras?, candExtras? := rpf.candExtras?
          }
          let fields := [("command", Json.str "compare"), ("smoke", Json.bool true), ("suite", Json.bool true),
                         ("verdict", Json.str vStr), ("benchmarks", Json.arr cellObjs)] ++
                         makeGitJsonFields none none topRtPair
          IO.println <| (Json.mkObj fields).pretty
        return if anyMismatch then Verdict.parityMismatch.exitCode else 0
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    for rp in activePairs do
      if let .error e := resolveBlockParams p rp.cfg rp.blocks? rp.benchId? then
        IO.eprintln s!"error: {e}"; return 1
      if rp.isSuite && rp.metric != .wall then
        let lbl := rp.benchId?.getD "suite"
        IO.eprintln s!"error: benchmark '{lbl}': metric '{rp.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
        return 1
    -- In local A/B runtime/extras mode code is unchanged, so `[[verify]]` is opt-in via `--verify`.
    let runVerify := p.hasFlag "verify" && !cfg.verify.isEmpty
    let verifyGates ←
      if runVerify then
        let candCells : Array CompareCell := activePairs.map fun rp => {
          benchId? := rp.benchId?, benchGroup? := rp.benchGroup?, runtime? := some rp.candRt, extras? := rp.candExtras?,
          runtimeExe? := rp.candExe?, uvSpec? := rp.candUvSpec?, argv := rp.argvC,
          isJit := rp.isJitC, isSuite := rp.isSuite, timeoutSeconds := none, env := rp.envC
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
      let rtPair : Option RuntimePairMeta := some {
        baseRt := rp.baseRt, candRt := rp.candRt, benchId? := rp.benchId?,
        baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?
      }
      if rp.isSuite then
        runPairedSuiteCompare rp.cfg p bp.uMax bp.minWin rp.argvB rp.cwd rp.argvC rp.cwd
          none batchK none rp.isJitB rp.envB rp.filter? rp.timeoutMs rtPair rp.isJitC (some rp.envC) none rp.minStackBytes bp.uMaxExplicit bp.minWinExplicit rp.benchGroup?
      else
        runPairedCompare rp.cfg p bp.uMax bp.minWin rp.argvB rp.cwd rp.argvC rp.cwd
          none batchK none (rp.isJitB || rp.isJitC) rp.envB rp.timeoutMs rtPair (some rp.envC) none rp.minStackBytes rp.metric bp.uMaxExplicit bp.minWinExplicit rp.benchGroup?
    let collectCandUvPyPath (ps : Array ResolvedRuntimePair) : Array (String × Option MatrixExtrasOpt) := Id.run do
      let mut out : Array (String × Option MatrixExtrasOpt) := #[]
      for rp in ps do
        for k in rp.candUvPyPathRuntimes do
          if !out.contains k then out := out.push k
      return out
    if isMultiCell then
      let floorBps := (p.flag? "layout-floor" |>.map (fun f => (f.as! PercentBps).bps)).getD cfg.layoutFloorBps
      let batchK : PosNat := ⟨max 1 activePairs.size, by omega⟩
      let res : Except String (Array CompareOutcome) ← withCaffeinate do
        let mut outcomes : Array CompareOutcome := Array.mkEmpty activePairs.size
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
            runVerifyGatesLocal cfg verifyGates verifyCwd anchorDir (collectCandUvPyPath activePairs)
          else pure (#[], none)
        let suiteVerdict := applyVerifyGate perfVerdict failedGate?
        let suiteReason? : Option String := verdictReason? suiteVerdict (multiCell := true)
        let summaryRows := outcomes.map compareOutcomeToSummaryRow
        if jsonMode then
          let topRtPair : Option RuntimePairMeta := some {
            baseRt := rpf.baseRt, candRt := rpf.candRt, benchId? := none,
            baseExtras? := rpf.baseExtras?, candExtras? := rpf.candExtras?
          }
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
          ] ++ makeGitJsonFields none none topRtPair ++ multiCellRollupJsonFields summaryRows ++ extra
          IO.println <| (Json.mkObj fields).pretty
        else
          for h : i in [0:outcomes.size] do
            if i > 0 then IO.println ""
            printCompareOutcome outcomes[i] verbose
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
    else
      let some rp := activePairs[0]? | do IO.eprintln "error: no benchmark cell to compare"; return 1
      let res ← withCaffeinate <| runPairCell rp PosNat.one
      match res with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok o =>
        let (verifyOutcomes, failedGate?) ←
          if runVerify && o.verdict.exitCode == 0 then
            runVerifyGatesLocal rp.cfg verifyGates rp.cwd rp.anchorDir rp.candUvPyPathRuntimes
          else pure (#[], none)
        let finalVerdict := applyVerifyGate o.verdict failedGate?
        let finalReason? := match finalVerdict with
          | .verifyFailed g => some s!"verification gate '{g}' failed"
          | _               => o.reason?
        let saveOut? ← match saveName? with
          | none => pure none
          | some sn =>
            let (gitSha?, gitDirty?) ← captureGitSnapshotMeta rp.anchorDir
            let inputMeta? := rp.input?.orElse fun _ => p.flag? "input" |>.map (·.as! String)
            let cmdMeta? := if rp.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (candSavedEx?, candSavedAllEx?) := savedExtrasFields rp.candUvSpec? rp.candExtras?
            match ← saveCompareCandidateBaseline rp.anchorDir sn saveOverwrite o finalVerdict finalReason?
                rp.benchId? (some rp.candRt) rp.candRuntimeSpec? rp.filter? suiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? candSavedEx? candSavedAllEx? with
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
  if allMode && (p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "runtime" || extrasFlag?.isSome || suiteFlag) then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, --input, --runtime, --extra/--all-extras/--no-extras, or --suite"
    return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let runVerify := !p.hasFlag "no-verify" && !cfg.verify.isEmpty
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1

  -- Expand all benchmark × runtime cells and `[[verify]]` gates up front so config or missing-tool
  -- errors fail closed before git worktree creation. For `--all -k` with non-suite benchmarks,
  -- filter pure matrix points against the canonical cell label (`displayId@runtime`) BEFORE
  -- resolving runtimes so excluded benchmarks never crash on unavailable runtimes. For `{py_suite}`
  -- benchmarks, suite case probing runs inside `withGitRefPair` after `buildGitPair`.
  let (isMultiCell, cells) : Bool × Array CompareCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
        return 1
      if filter?.isSome then
        let hasPlain := cfg.benchmarks.any fun b => !b.suite && !b.command.contains "{py_suite}"
        let hasCustomSuite := cfg.benchmarks.any fun b => b.suite && !b.command.contains "{py_suite}"
        if hasPlain && hasCustomSuite then
          IO.eprintln "error: --all --filter cannot mix non-suite benchmarks with custom (non-{py_suite}) suites"
          return 1
      let mut allCells : Array CompareCell := #[]
      for b in cfg.benchmarks do
        let bIsSuite := b.suite || b.command.contains "{py_suite}"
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
            let isS := c.isSuite || argvUsesSuite c.argv
            allCells := allCells.push { c with isSuite := isS, filter? := if isS then filter? else none }
        | .error e => IO.eprintln s!"error: {e}"; return 1
      if allCells.isEmpty then
        match filter? with
        | some pat => IO.eprintln s!"error: --filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"
        | none     => IO.eprintln s!"error: --all matched 0 benchmarks in {cfgLabel}"
        return 1
      pure (true, allCells)
    else
      match p.flag? "cmd" |>.map (·.as! String) with
      | some cmdStr =>
        match ← resolveSingleCmdGitTarget p cfg cmdStr anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? cliMetric? with
        | .ok c =>
          if filter?.isSome && !c.isSuite then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{ c with filter? := if c.isSuite then filter? else none }])
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        let b ← match p.flag? "bench" |>.map (·.as! String) with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok x    => pure x
            | .error e => IO.eprintln s!"error: {e}"; return 1
          | none =>
            match cfg.benchmarks.head? with
            | some x => pure x
            | none =>
              IO.eprintln s!"error: compare requires --cmd-base/--cmd-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
              return 1
        let inputFlag? := p.flag? "input" |>.map (·.as! String)
        let runtimeFlag? := parseRuntimeFlag p
        match ← expandBenchmarkCells cfg b inputFlag? runtimeFlag? anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? cliMetric? with
        | .ok cs =>
          let cs' := cs.map fun c =>
            let isS := c.isSuite || suiteFlag || argvUsesSuite c.argv
            let met := if isS && !c.isSuite then cfg.effectiveMetric (some b) cliMetric? (isSuite := true) else c.metric
            { c with isSuite := isS, metric := met, filter? := if isS then filter? else none }
          let isSuiteTarget := cs'.any (·.isSuite)
          if filter?.isSome && !isSuiteTarget then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (cs'.size > 1, cs')
        | .error e => IO.eprintln s!"error: {e}"; return 1

  if !suiteArgs.isEmpty && !cells.any (fun c => argvUsesSuite c.argv) then
    IO.eprintln "error: extra arguments after '--' require a {py_suite} benchmark"
    return 1
  let cells := cells.map fun c =>
    if argvUsesSuite c.argv then { c with argv := appendSuiteArgs c.argv suiteArgs } else c

  if isMultiCell && saveName?.isSome then
    IO.eprintln "error: --save requires a single benchmark × runtime cell (pass --runtime <rt> / --extra ... / --no-extras)"
    return 1

  if harnessFrom?.isSome && !cells.any (fun c => argvUsesSuite c.argv) then
    IO.eprintln "error: --harness-from requires a {py_suite} benchmark"
    return 1

  let buildStackBytes := cfg.effectiveMinStackBytes none cliStackMb?
  if !listMode && !smokeMode && !(allMode && filter?.isSome) then
    for cell in cells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := resolveBlockParams p cfg cell.blocks? lbl? then
        IO.eprintln s!"error: {e}"; return 1
      if cell.isSuite && cell.metric != .wall then
        let lbl := lbl?.getD "suite"
        IO.eprintln s!"error: benchmark '{lbl}': metric '{cell.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
        return 1

  if listMode then
    let suiteCells := cells.filter fun c => argvUsesSuite c.argv
    if suiteCells.isEmpty then
      IO.eprintln "error: --list requires a {py_suite} benchmark"
      return 1
    return ← listSuiteCellsInRef "compare" cfg anchorDir shareCaches buildArgv? buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? suiteCells jsonMode buildStackBytes

  if smokeMode then
    if cells.any (fun c => !argvUsesSuite c.argv) then
      IO.eprintln "error: --smoke requires a {py_suite} benchmark"
      return 1
    match ← withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) (sharePaths := cfg.sharePaths) fun pair => do
      if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray buildStackBytes cfg.effectiveBuildTimeoutMs then
        return .error e
      if cells.size == 1 then
        let some cell := cells[0]? | return .error "no benchmark cell to smoke-check"
        let (argvBUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot with
          | .ok x    => pure x
          | .error e => return .error e
        let (argvCUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot with
          | .ok x    => pure x
          | .error e => return .error e
        let argvB0 ← resolveWorktreeVenvArgv argvBUv pair.baseCwd anchorDir shareCaches pair.baseRoot pair.liveRoot
        let argvC0 ← resolveWorktreeVenvArgv argvCUv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
        let (argvB, argvC) := applyHarnessFrom harnessFrom? argvB0 pair.baseCwd argvC0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
        let (envB, envC) ← resolvePairEnvs cfg argvB argvC (some (pair, cell.benchId?)) cell.env
        let (hdr, tagB, tagC) := makePairTags "Compare" (some (pair, cell.benchId?)) cell.runtime? cell.isJit none cell.extras?
        let gJson := makeGitJsonFields (some (pair, cell.benchId?)) cell.runtime? none cell.extras?
        let tMs := (cell.timeoutSeconds.getD 300) * 1000
        let rc ← withPySuiteArgvPair argvB argvC fun runB runC => do
          match ← runSuiteSmokePaired runB pair.baseCwd envB tagB runC pair.candCwd envC tagC cell.filter? tMs false cell.minStackBytes with
          | .error e => return .error e
          | .ok res  => return .ok (← printSmokePairedResult jsonMode hdr gJson res)
        return rc
      else
        let mut cellObjs : Array Json := Array.mkEmpty cells.size
        let mut anyMismatch := false
        for cell in cells do
          let (argvBUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot with
            | .ok x    => pure x
            | .error e => return .error e
          let (argvCUv, _) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot with
            | .ok x    => pure x
            | .error e => return .error e
          let argvB0 ← resolveWorktreeVenvArgv argvBUv pair.baseCwd anchorDir shareCaches pair.baseRoot pair.liveRoot
          let argvC0 ← resolveWorktreeVenvArgv argvCUv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
          let (argvB, argvC) := applyHarnessFrom harnessFrom? argvB0 pair.baseCwd argvC0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
          let (envB, envC) ← resolvePairEnvs cfg argvB argvC (some (pair, cell.benchId?)) cell.env
          let (hdr, tagB, tagC) := makePairTags "Compare" (some (pair, cell.benchId?)) cell.runtime? cell.isJit none cell.extras?
          let gJson := makeGitJsonFields (some (pair, cell.benchId?)) cell.runtime? none cell.extras?
          let tMs := (cell.timeoutSeconds.getD 300) * 1000
          let smRes ← withPySuiteArgvPair argvB argvC fun runB runC =>
            runSuiteSmokePaired runB pair.baseCwd envB tagB runC pair.candCwd envC tagC cell.filter? tMs false cell.minStackBytes
          match smRes with
          | .error e => return .error e
          | .ok (.ok (active, skipped)) =>
            if jsonMode then
              cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str "PARITY_OK"),
                ("active_cases", toJson active.size), ("skipped_cases", toJson skipped.size)] ++ gJson))
            else
              IO.println s!"{hdr} (smoke) — Verdict: PARITY_OK ({active.size} active, {skipped.size} skipped)"
          | .ok (.error rsn) =>
            anyMismatch := true
            if jsonMode then
              cellObjs := cellObjs.push (Json.mkObj ([("verdict", Json.str Verdict.parityMismatch.name),
                ("reason", Json.str rsn)] ++ gJson))
            else
              IO.println s!"{hdr} (smoke) — Verdict: PARITY_MISMATCH ({rsn})"
        let vStr := if anyMismatch then Verdict.parityMismatch.name else "PARITY_OK"
        if jsonMode then
          let fields := [("command", Json.str "compare"), ("smoke", Json.bool true), ("suite", Json.bool true),
                         ("verdict", Json.str vStr), ("benchmarks", Json.arr cellObjs)] ++
                         makeGitJsonFields (some (pair, none))
          IO.println <| (Json.mkObj fields).pretty
        return .ok (if anyMismatch then Verdict.parityMismatch.exitCode else (0 : UInt32))
    with
    | .ok rc   => return rc
    | .error e => IO.eprintln s!"error: {e}"; return 1

  let verifyGates ←
    if runVerify then
      match ← expandVerifyGates cfg cells anchorDir (buildArgv?.isNone && candRef == worktreeRef) cliStackMb? with
      | .ok gs   => pure gs
      | .error e => IO.eprintln s!"error: {e}"; return 1
    else pure #[]

  match ← withCaffeinate <| withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) (sharePaths := cfg.sharePaths) fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray buildStackBytes cfg.effectiveBuildTimeoutMs then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells with
      | .ok cs   => pure cs
      | .error e => return .error e
    for cell in activeCells do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      if let .error e := resolveBlockParams p cfg cell.blocks? lbl? then
        return .error e
      if cell.isSuite && cell.metric != .wall then
        let lbl := lbl?.getD "suite"
        return .error s!"benchmark '{lbl}': metric '{cell.metric.asStr}' is only supported for non-suite benchmarks (suite benchmarks report per-case wall time)"
    let activeRtKeys : Array (String × Option MatrixExtrasOpt) := activeCells.filterMap fun c =>
      c.runtime?.map fun rt => (rt, uvEffectiveExtras? c.uvSpec?)
    let uvCandOverridesRef ← IO.mkRef (#[] : Array ((String × Option MatrixExtrasOpt) × String × String))
    let runCell (cell : CompareCell) (batchK : PosNat) : IO (Except String CompareOutcome) := do
      let lbl? := formatCellLabel cell.benchId? cell.runtime? cell.extras?
      let bp ← match resolveBlockParams p cfg cell.blocks? lbl? with
        | .ok x    => pure x
        | .error e => return .error e
      let (argvBUv, newExeB?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot with
        | .ok x    => pure x
        | .error e => return .error e
      let (argvCUv, newExeC?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot with
        | .ok x    => pure x
        | .error e => return .error e
      if let (some rt, some oldExe, some newExe) := (cell.runtime?, cell.runtimeExe?, newExeC?) then
        if newExe != oldExe then
          let k := (rt, uvEffectiveExtras? cell.uvSpec?)
          uvCandOverridesRef.modify fun arr =>
            if arr.any (·.1 == k) then arr else arr.push (k, oldExe, newExe)
      let argvB0 ← resolveWorktreeVenvArgv argvBUv pair.baseCwd anchorDir shareCaches pair.baseRoot pair.liveRoot
      let argvC0 ← resolveWorktreeVenvArgv argvCUv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
      let (argvB, argvC) := applyHarnessFrom harnessFrom? argvB0 pair.baseCwd argvC0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
      -- Recompute JIT classification from materialized `uv` venv executables so `pyvenv.cfg`
      -- inspection runs even when provisioning was deferred until worktree creation.
      let (isJitB, isJitC) ←
        if let some spec := cell.uvSpec? then
          let benchJit? := cell.benchId?.bind fun bid =>
            ((cfg.benchmarks.find? (·.id == bid)).orElse fun _ =>
              cfg.benchmarks.find? (fun b => bid.startsWith (b.id ++ "["))).bind (·.jit)
          let jitOv := benchJit?.orElse fun _ => spec.jit
          let jB ← detectRuntimeIsJit jitOv (cell.runtime?.orElse fun _ => some spec.python) (newExeB?.orElse fun _ => argvB[0]?) pair.baseCwd
          let jC ← detectRuntimeIsJit jitOv (cell.runtime?.orElse fun _ => some spec.python) (newExeC?.orElse fun _ => argvC[0]?) pair.candCwd
          pure (jB, jC)
        else
          pure (cell.isJit, cell.isJit)
      if cell.isSuite then
        let tMs := (cell.timeoutSeconds.getD 300) * 1000
        runPairedSuiteCompare cfg p bp.uMax bp.minWin argvB pair.baseCwd argvC pair.candCwd
          (some (pair, cell.benchId?)) batchK cell.runtime? isJitB cell.env cell.filter? tMs none isJitC none cell.extras? cell.minStackBytes bp.uMaxExplicit bp.minWinExplicit cell.benchGroup?
      else
        let tMs := (cell.timeoutSeconds.getD 120) * 1000
        runPairedCompare cfg p bp.uMax bp.minWin argvB pair.baseCwd argvC pair.candCwd
          (some (pair, cell.benchId?)) batchK cell.runtime? (isJitB || isJitC) cell.env tMs none none cell.extras? cell.minStackBytes cell.metric bp.uMaxExplicit bp.minWinExplicit cell.benchGroup?
    let resolveActiveVerifyGates : IO (Except String (Array ResolvedVerifyGate)) := do
      let kept := verifyGates.filter fun g =>
        match g.runtime? with
        | none    => true
        | some rt => activeRtKeys.contains (rt, g.effExtras?)
      let mut overrides ← uvCandOverridesRef.get
      for g in kept do
        if let some rt := g.runtime? then
          let gk := (rt, g.effExtras?)
          if !overrides.any (·.1 == gk) then
            if let some cell := activeCells.find? (fun c => c.runtime? == some rt && uvEffectiveExtras? c.uvSpec? == gk.2) then
              if let (some oldExe, some _) := (cell.runtimeExe?, cell.uvSpec?) then
                match ← resolveWorktreeUvArgv #[oldExe] cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot with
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
      let mut outcomes : Array CompareOutcome := Array.mkEmpty activeCells.size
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
        ] ++ makeGitJsonFields (some (pair, none)) ++ multiCellRollupJsonFields summaryRows ++ extra
        IO.println <| (Json.mkObj fields).pretty
      else
        for h : i in [0:outcomes.size] do
          if i > 0 then IO.println ""
          printCompareOutcome outcomes[i] verbose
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
      return .ok suiteVerdict.exitCode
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
            let inputMeta? := cell.input?.orElse fun _ => p.flag? "input" |>.map (·.as! String)
            let cmdMeta? := if cell.benchId?.isNone then p.flag? "cmd" |>.map (·.as! String) else none
            let (cellSavedEx?, cellSavedAllEx?) := savedExtrasFields cell.uvSpec? cell.extras?
            match ← saveCompareCandidateBaseline anchorDir sn saveOverwrite o finalVerdict finalReason?
                cell.benchId? cell.runtime? (cell.uvSpec?.map UvRuntimeSpec.summary) cell.filter? suiteArgs gitSha? gitDirty?
                inputMeta? cmdMeta? cellSavedEx? cellSavedAllEx? with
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
  benchGroup?      : Option String := none
  cellLabel        : String := ""
  headerPrefix     : String
  baseWallNs       : Nat := 0
  candWallNs       : Nat := 0
  deltaBps         : Int := 0
  factor           : Float := 0.0
  baseInst?        : Option Nat := none
  candInst?        : Option Nat := none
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
  { label := lbl
    group := o.benchGroup?.getD (deriveBenchGroup lbl)
    metric := .wall
    isSuite := o.isSuite
    verdict? := if o.parityMismatch then some Verdict.parityMismatch.name else none
    parityMismatch := o.parityMismatch
    basePrimary := if o.isSuite then 0 else o.baseWallNs
    candPrimary := if o.isSuite then 0 else o.candWallNs
    deltaBps := o.deltaBps
    factor := o.factor
    baseWallNs := o.baseWallNs
    candWallNs := o.candWallNs
    baseInst? := o.baseInst?
    candInst? := o.candInst?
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
    for h : i in [0:outcomes.size] do
      if i > 0 then IO.println ""
      outcomes[i].renderText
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

private def runPairedProbe (cfg : Config) (p : Parsed) (reps : Nat) (profilerOpt : ProfilerOpt)
    (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (gitMeta? : Option (GitRefPair × Option String)) (runtime? : Option String := none)
    (extraEnv : Array (String × String) := #[]) (timeoutMs : Nat := 120000)
    (runtimePair? : Option RuntimePairMeta := none)
    (isJit : Bool := false)
    (extraEnvC? : Option (Array (String × String)) := none)
    (extras? : Option MatrixExtrasOpt := none)
    (minStackBytes : Nat := 0)
    (benchGroup? : Option String := none) :
    IO (Except String ProbeOutcome) := do
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras?
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta? runtime? isJit runtimePair? extras?
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg
  let cwdReal? ← resolveCwdReal?
  let resolveOptDir (d : String) : IO (Option String) := do
    if d.isEmpty then return none
    try return some (← IO.FS.realPath ⟨d⟩).toString catch _ => return some d
  let cwdBReal? ← resolveOptDir cwdB
  let cwdCReal? ← resolveOptDir cwdC
  let baseRoots := match gitMeta? with
    | some (pair, _) => [pair.baseCwd, pair.baseRoot]
    | none           => cwdBReal?.toList ++ cwdReal?.toList
  let candRoots := match gitMeta? with
    | some (pair, _) => [pair.candCwd, pair.candRoot]
    | none           => cwdCReal?.toList ++ cwdReal?.toList
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots
  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC?

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("verdict", Json.str Verdict.parityMismatch.name),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := false, benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let (warmB, warmC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag " during warmup" envB envC timeoutMs minStackBytes with
    | .ok pair => pure pair
    | .error e => return .error e
  if let .error reason := checkStdoutParity warmB warmC then
    return .ok (mkParityOutcome reason)
  let useSteady ← match checkTimingModeParity none warmB warmC with
    | .ok s         => pure s
    | .error reason => return .ok (mkParityOutcome reason)

  let mut baseWalls : Array Nat := Array.mkEmpty reps
  let mut candWalls : Array Nat := Array.mkEmpty reps
  let mut baseFullWalls : Array Nat := Array.mkEmpty reps
  let mut candFullWalls : Array Nat := Array.mkEmpty reps
  let mut baseStartups : Array Nat := Array.mkEmpty reps
  let mut candStartups : Array Nat := Array.mkEmpty reps
  let mut baseUsers : Array Nat := Array.mkEmpty reps
  let mut candUsers : Array Nat := Array.mkEmpty reps
  let mut baseSyss : Array Nat := Array.mkEmpty reps
  let mut candSyss : Array Nat := Array.mkEmpty reps
  let mut baseInsts : Array Nat := Array.mkEmpty reps
  let mut candInsts : Array Nat := Array.mkEmpty reps
  let mut baseCycs : Array Nat := Array.mkEmpty reps
  let mut candCycs : Array Nat := Array.mkEmpty reps
  let mut baseMinFlts : Array Nat := Array.mkEmpty reps
  let mut candMinFlts : Array Nat := Array.mkEmpty reps
  let mut baseMajFlts : Array Nat := Array.mkEmpty reps
  let mut candMajFlts : Array Nat := Array.mkEmpty reps
  let mut baseVolCsws : Array Nat := Array.mkEmpty reps
  let mut candVolCsws : Array Nat := Array.mkEmpty reps
  let mut baseInvolCsws : Array Nat := Array.mkEmpty reps
  let mut candInvolCsws : Array Nat := Array.mkEmpty reps
  let mut basePCores : Array Nat := Array.mkEmpty reps
  let mut candPCores : Array Nat := Array.mkEmpty reps
  let mut baseMems : Array Nat := Array.mkEmpty reps
  let mut candMems : Array Nat := Array.mkEmpty reps
  for _ in [0:reps] do
    let (resB, resC) ← match ← runRandomizedPair argvB cwdB argvC cwdC baseTag candTag "" envB envC timeoutMs minStackBytes with
      | .ok pair => pure pair
      | .error e => return .error e
    if let .error reason := checkStdoutParity resB resC then
      return .ok (mkParityOutcome reason)
    if let .error reason := checkTimingModeParity (some useSteady) resB resC then
      return .ok (mkParityOutcome reason)
    baseWalls := baseWalls.push resB.effectiveWallNs
    candWalls := candWalls.push resC.effectiveWallNs
    baseFullWalls := baseFullWalls.push resB.wallNs
    candFullWalls := candFullWalls.push resC.wallNs
    baseUsers := baseUsers.push resB.usage.userNs
    candUsers := candUsers.push resC.usage.userNs
    baseSyss := baseSyss.push resB.usage.sysNs
    candSyss := candSyss.push resC.usage.sysNs
    if let some v := resB.usage.instructions then baseInsts := baseInsts.push v
    if let some v := resC.usage.instructions then candInsts := candInsts.push v
    if let some v := resB.usage.cycles then baseCycs := baseCycs.push v
    if let some v := resC.usage.cycles then candCycs := candCycs.push v
    if let some v := resB.usage.minorFaults then baseMinFlts := baseMinFlts.push v
    if let some v := resC.usage.minorFaults then candMinFlts := candMinFlts.push v
    if let some v := resB.usage.majorFaults then baseMajFlts := baseMajFlts.push v
    if let some v := resC.usage.majorFaults then candMajFlts := candMajFlts.push v
    if let some v := resB.usage.volCtxSwitches then baseVolCsws := baseVolCsws.push v
    if let some v := resC.usage.volCtxSwitches then candVolCsws := candVolCsws.push v
    if let some v := resB.usage.involCtxSwitches then baseInvolCsws := baseInvolCsws.push v
    if let some v := resC.usage.involCtxSwitches then candInvolCsws := candInvolCsws.push v
    if useSteady then
      baseStartups := baseStartups.push ((resB.phaseTiming.map (·.startupNs)).getD 0)
      candStartups := candStartups.push ((resC.phaseTiming.map (·.startupNs)).getD 0)
    if let some bp := resB.pCoreShareBps then basePCores := basePCores.push bp
    if let some cp := resC.pCoreShareBps then candPCores := candPCores.push cp
    baseMems := baseMems.push resB.peakMemBytes
    candMems := candMems.push resC.peakMemBytes

  let nReps := baseWalls.size
  let medBWall := medianNat baseWalls
  let medCWall := medianNat candWalls
  let medBFull := medianNat baseFullWalls
  let medCFull := medianNat candFullWalls
  let medBStart := medianNat baseStartups
  let medCStart := medianNat candStartups
  let optMedAll (xs : Array Nat) : Option Nat :=
    if nReps > 0 && xs.size == nReps then some (medianNat xs) else none
  let medBUser? := optMedAll baseUsers
  let medCUser? := optMedAll candUsers
  let medBSys? := optMedAll baseSyss
  let medCSys? := optMedAll candSyss
  let medBInst? := optMedAll baseInsts
  let medCInst? := optMedAll candInsts
  let medBCyc? := optMedAll baseCycs
  let medCCyc? := optMedAll candCycs
  let ratioIpc (insts cycs : Array Nat) : Option Nat :=
    if nReps > 0 && insts.size == nReps && cycs.size == nReps then
      let si := insts.foldl (· + ·) 0
      let sc := cycs.foldl (· + ·) 0
      if si > 0 && sc > 0 then some ((si * 100) / sc) else none
    else none
  let bIpc? := ratioIpc baseInsts baseCycs
  let cIpc? := ratioIpc candInsts candCycs
  let medBMin? := optMedAll baseMinFlts
  let medCMin? := optMedAll candMinFlts
  let medBMaj? := optMedAll baseMajFlts
  let medCMaj? := optMedAll candMajFlts
  let medBVol? := optMedAll baseVolCsws
  let medCVol? := optMedAll candVolCsws
  let medBInvol? := optMedAll baseInvolCsws
  let medCInvol? := optMedAll candInvolCsws
  let involCtxWarn? := involCtxSkewWarning? medBInvol? medCInvol?
  let basePCore? : Option Nat := if basePCores.isEmpty then none else some (meanNat basePCores)
  let candPCore? : Option Nat := if candPCores.isEmpty then none else some (meanNat candPCores)
  let pCoreWarn? := pCoreSkewWarning? basePCore? candPCore?
  let deltaBps : Int := relDeltaBps medBWall medCWall
  let factor : Float := speedupRatio medBWall medCWall
  let medBMem := medianNat baseMems
  let medCMem := medianNat candMems
  let memDeltaBps : Int := relDeltaBps medBMem medCMem

  let mut profilerUsed : String := "none"
  let mut profileNote? : Option String := none
  let mut diffs? : Option (Array McKenneyEntry × Int) := none
  if profilerOpt != .none then
    let profReps := chooseProfileReps (max medBFull medCFull) (reps == 1) profilerOpt
      (isPythonCommand argvB || isPythonCommand argvC)
    let mkProbeDiff (pUsed : ProfilerOpt) (irB irC : ProfileIR) (nB nC : Option String) (scopedB scopedC : Bool) :
        String × Option String × Option (Array McKenneyEntry × Int) :=
      let steadyNote? :=
        if useSteady then
          if scopedB && scopedC then
            some "live profile scoped to steady-state [READY, DONE]"
          else if scopedB != scopedC then
            some "live profile steady-state scoping differed between baseline and candidate"
          else
            some "live profile captures whole-process execution (startup/teardown included)"
        else none
      let notes := [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·), steadyNote?].filterMap id
      let noteOut? := if !notes.isEmpty then some (String.intercalate "; " notes) else none
      let rootB? := gitMeta?.map (·.1.baseRoot) <|> cwdBReal?
      let rootC? := gitMeta?.map (·.1.candRoot) <|> cwdCReal?
      (pUsed.asStr, noteOut?, some (diffOwnedProfiles irB irC rootB? rootC?))
    match ← captureLiveProfileMulti argvB isOwnedB profilerOpt profReps timeoutMs cwdB envB none useSteady (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
    | .unavailable reason => profileNote? := some reason
    | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
    | .captured pB irB nB pyLock? scopedB =>
      -- Lock candidate capture to the same backend `pB`, Python sub-backend `pyLock?`, and `profReps`.
      -- If Tachyon succeeded on baseline (e.g. CPython 3.15) but is unavailable on candidate (e.g. PyPy),
      -- retry both sides symmetrically under portable `ITIMER_PROF` before degrading to a note.
      match ← captureLiveProfileMulti argvC isOwnedC pB profReps timeoutMs cwdC envC pyLock? useSteady (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
      | .captured _ irC nC _ scopedC =>
        let (pu, pn, df) := mkProbeDiff pB irB irC nB nC scopedB scopedC
        profilerUsed := pu; profileNote? := pn; diffs? := df
      | .unavailable reason =>
        if (profilerOpt == .auto || profilerOpt == .python) && pB == .python && pyLock? == some true then
          match ← captureLiveProfileMulti argvB isOwnedB .python profReps timeoutMs cwdB envB (some false) useSteady (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
          | .captured _ irB2 nB2 _ scopedB2 =>
            match ← captureLiveProfileMulti argvC isOwnedC .python profReps timeoutMs cwdC envC (some false) useSteady (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
            | .captured _ irC2 nC2 _ scopedC2 =>
              let (pu, pn, df) := mkProbeDiff .python irB2 irC2 nB2 nC2 scopedB2 scopedC2
              profilerUsed := pu; profileNote? := pn; diffs? := df
            | .unavailable r2 =>
              if profilerOpt == .python then
                return .error s!"{candTag} profile unavailable after ITIMER_PROF fallback: {r2}"
              else profileNote? := some s!"{candTag} profile unavailable: {r2}"
            | .failed e2 =>
              if profilerOpt == .python then
                return .error s!"{candTag} profile capture failed (python): {e2}"
              else profileNote? := some s!"{candTag} profile capture skipped (python): {e2}"
          | .unavailable r1 =>
            if profilerOpt == .python then
              return .error s!"{baseTag} profile unavailable after ITIMER_PROF fallback: {r1}"
            else profileNote? := some s!"{candTag} profile unavailable: {reason}"
          | .failed e1 =>
            if profilerOpt == .python then
              return .error s!"{baseTag} profile capture failed (python): {e1}"
            else profileNote? := some s!"{candTag} profile unavailable: {reason}"
        else if profilerOpt == .python then
          return .error s!"{candTag} profile unavailable: {reason}"
        else
          profileNote? := some s!"{candTag} profile unavailable: {reason}"
      | .failed err =>
        if profilerOpt == .auto then
          profileNote? := some s!"{candTag} profile capture skipped ({pB.asStr}): {err}"
        else
          return .error s!"{candTag} profile capture failed: {err}"

  let coreFields : List (String × Json) := [
    ("command", "probe"), ("reps", reps),
    ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
    ("delta_bps", deltaBps), ("factor", jsonFloat factor),
    ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
    ("profiler", profilerUsed)
  ]
  let steadyFields : List (String × Json) :=
    if useSteady then
      [("timing_mode", "steady_state"),
       ("base_startup_ns", medBStart), ("cand_startup_ns", medCStart),
       ("base_full_wall_ns", medBFull), ("cand_full_wall_ns", medCFull)]
    else []
  let telemetryFields := pairTelemetryJsonFields
    medBUser? medCUser? medBSys? medCSys?
    medBInst? medCInst? medBCyc? medCCyc? bIpc? cIpc?
    medBMin? medCMin? medBMaj? medCMaj? medBVol? medCVol? medBInvol? medCInvol? involCtxWarn?
  let mut fields : List (String × Json) :=
    coreFields ++ steadyFields ++ telemetryFields ++ pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields
  if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
  if let some (diffs, totDelta) := diffs? then
    let arr := diffs.map mcKenneyEntryToJson
    fields := fields ++ [("total_delta_ns", toJson totDelta), ("diffs", Json.arr arr)]
  let finalProfUsed := profilerUsed
  let finalProfNote? := profileNote?
  let finalDiffs? := diffs?
  let renderText : IO Unit := do
    IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"})"
    let lblW := if useSteady then 22 else 14
    let metricLbl := padRight (if useSteady then "Steady-state (median):" else "Time (median):") lblW
    IO.println s!"  {metricLbl} {fmtDurationNs medBWall} -> {fmtDurationNs medCWall} ({fmtTimeDeltaWithFactor medBWall deltaBps factor})"
    if useSteady then
      IO.println s!"  {padRight "Startup (median):" lblW} {fmtDurationNs medBStart} -> {fmtDurationNs medCStart}"
    IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes medBMem} -> {fmtBytes medCMem} ({fmtPeakRssDelta medBMem memDeltaBps})"
    if let some cpuLine := fmtPairCpuLine? medBInst? medCInst? medBCyc? medCCyc? bIpc? cIpc? then
      IO.println s!"  {padRight "CPU (median):" lblW} {cpuLine}"
    if let some osLine := fmtPairRusageLine? medBMin? medCMin? medBMaj? medCMaj? medBVol? medCVol? medBInvol? medCInvol? then
      IO.println s!"  {padRight "OS (median):" lblW} {osLine}"
    if let some w := pCoreWarn? then
      IO.println s!"  Warning: {w}"
    if let some w := involCtxWarn? then
      IO.println s!"  Warning: {w}"
    if let some note := finalProfNote? then
      IO.println s!"  Note: {note}"
    if let some (diffs, totDelta) := finalDiffs? then
      printMcKenneyDiff s!"Owned-Code McKenney Diff [{finalProfUsed}]" diffs totDelta
  return .ok {
    parityMismatch := false, isSuite := false, benchGroup?, cellLabel, headerPrefix,
    baseWallNs := medBWall, candWallNs := medCWall,
    deltaBps, factor,
    baseInst? := medBInst?, candInst? := medCInst?,
    baseMinFaults? := medBMin?, candMinFaults? := medCMin?,
    basePeakMemBytes := medBMem, candPeakMemBytes := medCMem, memDeltaBps,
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
    (benchGroup? : Option String := none) :
    IO (Except String ProbeOutcome) := do
  let useWaveWorkers := argvUsesSuite argvB && argvUsesSuite argvC
  let isJit := isJitB || isJitC
  let gitJsonFields := makeGitJsonFields gitMeta? runtime? runtimePair? extras?
  let (headerPrefix, baseTag, candTag) := makePairTags "Probe" gitMeta? runtime? isJit runtimePair? extras?
  let cellLabel := (formatCellLabel (gitMeta?.bind Prod.snd <|> runtimePair?.bind RuntimePairMeta.benchId?) runtime? extras?).getD headerPrefix
  let ownedPrefixes := parseOwnedPrefixes p cfg
  let cwdReal? ← resolveCwdReal?
  let resolveOptDir (d : String) : IO (Option String) := do
    if d.isEmpty then return none
    try return some (← IO.FS.realPath ⟨d⟩).toString catch _ => return some d
  let cwdBReal? ← resolveOptDir cwdB
  let cwdCReal? ← resolveOptDir cwdC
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
  let isOwnedB := makeOwnershipFn ownedPrefixes baseRoots
  let isOwnedC := makeOwnershipFn ownedPrefixes candRoots
  let (envB, envC) ← resolvePairEnvs cfg argvB argvC gitMeta? extraEnv extraEnvC?

  let mkParityOutcome (reason : String) : ProbeOutcome :=
    let fields := [("command", Json.str "probe"), ("suite_mode", Json.bool true),
                   ("verdict", Json.str Verdict.parityMismatch.name),
                   ("reason", Json.str reason)] ++ gitJsonFields
    { parityMismatch := true, isSuite := true, benchGroup?, cellLabel, headerPrefix, jsonFields := fields,
      renderText := IO.println s!"{headerPrefix} — Verdict: PARITY_MISMATCH ({reason})" }

  let allowSkipInt := runtimePair?.isSome
  withPySuiteArgvPair argvB argvC fun runArgvB runArgvC => IO.FS.withTempDir fun tmpDir => do
    let calPath := (tmpDir / "cal.json").toString
    let mut baseAct0 : Array SuiteCaseSample := #[]
    let mut skipped0 : Array SuiteCaseSample := #[]
    let mut baseCaseNs : Array (Array Nat) := #[]
    let mut candCaseNs : Array (Array Nat) := #[]
    let mut medBWall : Nat := 0
    let mut medCWall : Nat := 0
    let mut medBMem : Nat := 0
    let mut medCMem : Nat := 0
    let mut basePCore? : Option Nat := none
    let mut candPCore? : Option Nat := none
    let mut probeBaseCaseDeltas : Array (Option (Nat × Nat)) := #[]
    let mut probeCandCaseDeltas : Array (Option (Nat × Nat)) := #[]

    if useWaveWorkers then
      match ← runPairedSuiteWave runArgvB cwdB envB baseTag runArgvC cwdC envC candTag
          filter? timeoutMs isJitB none (some reps) (fun _ _ => pure ()) isJitC allowSkipInt minStackBytes with
      | .error e         => return .error e
      | .ok (.error rsn) => return .ok (mkParityOutcome rsn)
      | .ok (.ok w) =>
        baseAct0 := w.cal.singleRoundActive
        skipped0 := w.baseSuite.cases.filter (!·.isActive)
        writeCalibrationFile calPath baseAct0
        baseCaseNs := w.baseRoundNs
        candCaseNs := w.candRoundNs
        medBWall := w.baseWall / max 1 reps
        medCWall := w.candWall / max 1 reps
        medBMem := w.baseMem
        medCMem := w.candMem
        basePCore? := w.basePCore
        candPCore? := w.candPCore
        probeBaseCaseDeltas := w.baseCasePCoreDeltas
        probeCandCaseDeltas := w.candCasePCoreDeltas
    else
      let warmOutB := (tmpDir / "warm_b.json").toString
      let warmOutC := (tmpDir / "warm_c.json").toString
      let (warmExecB, warmSuiteB) ← match ← runSuiteOnce runArgvB cwdB warmOutB none filter? envB baseTag " during warmup" timeoutMs isJitB minStackBytes with
        | .ok x    => pure x
        | .error e => return .error e
      let warmBaseAct := warmSuiteB.cases.filter (·.isActive)
      writeCalibrationFile calPath warmBaseAct
      let (warmExecC, warmSuiteC) ← match ← runSuiteOnce runArgvC cwdC warmOutC (some calPath) filter? envC candTag " during warmup" timeoutMs isJitC minStackBytes with
        | .ok x    => pure x
        | .error e => return .error e
      if let .error reason := checkStdoutParity warmExecB warmExecC then
        return .ok (mkParityOutcome reason)
      let (bAct0, _, sk0) ← match checkSuitePairParity warmSuiteB warmSuiteC none allowSkipInt with
        | .ok aligned   => pure aligned
        | .error reason => return .ok (mkParityOutcome reason)
      if allowSkipInt then
        writeCalibrationFile calPath bAct0
      let tmplSuite : SuiteRunResult := { cases := bAct0 ++ sk0 }
      baseAct0 := bAct0
      skipped0 := sk0
      let m0 := bAct0.size
      baseCaseNs := Array.replicate m0 (Array.mkEmpty reps)
      candCaseNs := Array.replicate m0 (Array.mkEmpty reps)
      let mut baseWalls : Array Nat := Array.mkEmpty reps
      let mut candWalls : Array Nat := Array.mkEmpty reps
      let mut baseMems : Array Nat := Array.mkEmpty reps
      let mut candMems : Array Nat := Array.mkEmpty reps
      let mut basePCores : Array Nat := Array.mkEmpty reps
      let mut candPCores : Array Nat := Array.mkEmpty reps
      for rep in [0:reps] do
        let outB := (tmpDir / s!"rep_{rep}_b.json").toString
        let outC := (tmpDir / s!"rep_{rep}_c.json").toString
        let (resB, sB, resC, sC) ← match ← runSuiteRandomizedPair runArgvB cwdB runArgvC cwdC outB outC (some calPath) filter? baseTag candTag "" envB envC timeoutMs isJitB isJitC minStackBytes with
          | .ok quad => pure quad
          | .error e => return .error e
        if let .error reason := checkStdoutParity resB resC then
          return .ok (mkParityOutcome reason)
        let (bAct, cAct, _) ← match checkSuitePairParity sB sC (some tmplSuite) allowSkipInt with
          | .ok aligned   => pure aligned
          | .error reason => return .ok (mkParityOutcome reason)
        for i in [0:m0] do
          baseCaseNs := baseCaseNs.modify i (·.push bAct[i]!.totalNs)
          candCaseNs := candCaseNs.modify i (·.push cAct[i]!.totalNs)
        baseWalls := baseWalls.push resB.wallNs
        candWalls := candWalls.push resC.wallNs
        baseMems := baseMems.push resB.peakMemBytes
        candMems := candMems.push resC.peakMemBytes
        if let some bp := resB.pCoreShareBps then basePCores := basePCores.push bp
        if let some cp := resC.pCoreShareBps then candPCores := candPCores.push cp
      medBWall := medianNat baseWalls
      medCWall := medianNat candWalls
      medBMem := medianNat baseMems
      medCMem := medianNat candMems
      basePCore? := if basePCores.isEmpty then none else some (meanNat basePCores)
      candPCore? := if candPCores.isEmpty then none else some (meanNat candPCores)

    let m := baseAct0.size
    let mut caseReports : Array SuiteCaseReport := Array.mkEmpty m
    let mut gmPairs : Array (Nat × Nat) := Array.mkEmpty m
    let mut grpItems : Array (String × Nat × Nat) := Array.mkEmpty m
    let mut minFac? : Option Float := none
    let mut maxFac? : Option Float := none
    for i in [0:m] do
      let metaCase := baseAct0[i]!
      let bArr := baseCaseNs[i]!
      let cArr := candCaseNs[i]!
      let medB := medianNat bArr
      let medC := medianNat cArr
      let iters := max 1 metaCase.iters
      let dBps : Int := relDeltaBps medB medC
      let fac := speedupRatio medB medC
      if medB > 0 && medC > 0 then
        gmPairs := gmPairs.push (medB, medC)
        grpItems := grpItems.push (metaCase.group, medB, medC)
        minFac? := some (match minFac? with | some cur => min cur fac | none => fac)
        maxFac? := some (match maxFac? with | some cur => max cur fac | none => fac)
      caseReports := caseReports.push {
        id := metaCase.id, group := metaCase.group, iters,
        parity? := metaCase.parity, extraInfo? := metaCase.extraInfo,
        basePerIterNs := medB / iters, candPerIterNs := medC / iters,
        baseMedianPerIterNs? := some (medB / iters), candMedianPerIterNs? := some (medC / iters),
        baseIqrPerIterNs? := some (iqrNat bArr / iters), candIqrPerIterNs? := some (iqrNat cArr / iters),
        baseMinPerIterNs? := some (minNat bArr / iters), candMinPerIterNs? := some (minNat cArr / iters),
        deltaBps := dBps, factor := fac
      }
    let overallGeo? := geoMeanFactor gmPairs.toList
    let groups := computeGroupRollups grpItems
    let skippedTriples := skipped0.map fun s => (s.id, s.group, s.skipped.getD "skipped")
    let suiteSummary : SuiteSummaryDisplay := {
      activeCount := m, geoCount := gmPairs.size, skippedCases := skippedTriples,
      overallGeoFactor := overallGeo?, minFactor := minFac?, maxFactor := maxFac?,
      groups, cases := caseReports
    }
    let memDeltaBps : Int := relDeltaBps medBMem medCMem
    let (probeSkewedCases, probeLowCasePCore?) :=
      summarizeProbeCasePCore (baseAct0.map (·.id)) probeBaseCaseDeltas probeCandCaseDeltas
    let pCoreWarn0? := pCoreSkewWarning? basePCore? candPCore?
    let pCoreWarn? : Option String :=
      if !probeSkewedCases.isEmpty then
        let (scId, scB, scC) := probeSkewedCases[0]!
        let caseNote := s!"per-case P-core skew on {probeSkewedCases.size} {plural probeSkewedCases.size "case" "cases"} (e.g. '{scId}': {fmtFixed2 scB}% -> {fmtFixed2 scC}%)"
        match pCoreWarn0? with
        | some w => some s!"{w}; {caseNote}"
        | none   => some caseNote
      else match probeLowCasePCore? with
        | some (cid, cp, side) =>
          let caseNote := s!"per-case E-core scheduling on '{cid}' ({side} P-core share {fmtFixed2 cp}%)"
          match pCoreWarn0? with
          | some w => some s!"{w}; {caseNote}"
          | none   => some caseNote
        | none => pCoreWarn0?

    let mut profilerUsed : String := "none"
    let mut profileNote? : Option String := none
    let mut diffs? : Option (Array McKenneyEntry × Int) := none
    if profilerOpt != .none then
      let profOutB := (tmpDir / "prof_b.json").toString
      let profOutC := (tmpDir / "prof_c.json").toString
      let (pEnvB, pUnsetB) := buildSuiteRunEnv envB profOutB (some calPath) filter? (activeOnly := true) (isJit := isJitB)
      let (pEnvC, pUnsetC) := buildSuiteRunEnv envC profOutC (some calPath) filter? (activeOnly := true) (isJit := isJitC)
      let profReps := chooseProfileReps (max medBWall medCWall) (reps == 1) profilerOpt
        (isPythonCommand runArgvB || isPythonCommand runArgvC)
      let mkSuiteProbeDiff (pUsed : ProfilerOpt) (irB irC : ProfileIR) (nB nC : Option String) (scopedB scopedC : Bool) :
          String × Option String × Option (Array McKenneyEntry × Int) :=
        let steadyNote? :=
          if scopedB && scopedC then some "live profile scoped to suite window [READY, DONE]"
          else if scopedB != scopedC then some "live profile steady-state scoping differed between baseline and candidate"
          else some "live profile captures whole-process suite execution"
        let notes := [nB.map (s!"baseline: " ++ ·), nC.map (s!"candidate: " ++ ·), steadyNote?].filterMap id
        let noteOut? := if !notes.isEmpty then some (String.intercalate "; " notes) else none
        let rootB? := gitMeta?.map (·.1.baseRoot) <|> cwdBReal?
        let rootC? := gitMeta?.map (·.1.candRoot) <|> cwdCReal?
        let extraRootsB := match gitMeta?, harnessFrom? with
          | some (pair, _), some .cand => [pair.candRoot]
          | _, _                       => []
        let extraRootsC := match gitMeta?, harnessFrom? with
          | some (pair, _), some .base => [pair.baseRoot]
          | _, _                       => []
        (pUsed.asStr, noteOut?, some (diffOwnedProfiles irB irC rootB? rootC? extraRootsB extraRootsC))
      match ← captureLiveProfileMulti runArgvB isOwnedB profilerOpt profReps timeoutMs cwdB pEnvB none true pUnsetB (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
      | .unavailable reason => profileNote? := some reason
      | .failed err         => return .error s!"{baseTag} profile capture failed: {err}"
      | .captured pB irB nB pyLock? scopedB =>
        match ← captureLiveProfileMulti runArgvC isOwnedC pB profReps timeoutMs cwdC pEnvC pyLock? true pUnsetC (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
        | .captured _ irC nC _ scopedC =>
          let (pu, pn, df) := mkSuiteProbeDiff pB irB irC nB nC scopedB scopedC
          profilerUsed := pu; profileNote? := pn; diffs? := df
        | .unavailable reason =>
          if (profilerOpt == .auto || profilerOpt == .python) && pB == .python && pyLock? == some true then
            match ← captureLiveProfileMulti runArgvB isOwnedB .python profReps timeoutMs cwdB pEnvB (some false) true pUnsetB (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
            | .captured _ irB2 nB2 _ scopedB2 =>
              match ← captureLiveProfileMulti runArgvC isOwnedC .python profReps timeoutMs cwdC pEnvC (some false) true pUnsetC (offlineFlagHint := "--profile-base/--profile-cand") (minStackBytes := minStackBytes) with
              | .captured _ irC2 nC2 _ scopedC2 =>
                let (pu, pn, df) := mkSuiteProbeDiff .python irB2 irC2 nB2 nC2 scopedB2 scopedC2
                profilerUsed := pu; profileNote? := pn; diffs? := df
              | .unavailable r2 =>
                if profilerOpt == .python then
                  return .error s!"{candTag} profile unavailable after ITIMER_PROF fallback: {r2}"
                else profileNote? := some s!"{candTag} profile unavailable: {r2}"
              | .failed e2 =>
                if profilerOpt == .python then
                  return .error s!"{candTag} profile capture failed (python): {e2}"
                else profileNote? := some s!"{candTag} profile capture skipped (python): {e2}"
            | .unavailable r1 =>
              if profilerOpt == .python then
                return .error s!"{baseTag} profile unavailable after ITIMER_PROF fallback: {r1}"
              else profileNote? := some s!"{candTag} profile unavailable: {reason}"
            | .failed e1 =>
              if profilerOpt == .python then
                return .error s!"{baseTag} profile capture failed (python): {e1}"
              else profileNote? := some s!"{candTag} profile unavailable: {reason}"
          else if profilerOpt == .python then
            return .error s!"{candTag} profile unavailable: {reason}"
          else
            profileNote? := some s!"{candTag} profile unavailable: {reason}"
        | .failed err =>
          if profilerOpt == .auto then
            profileNote? := some s!"{candTag} profile capture skipped ({pB.asStr}): {err}"
          else
            return .error s!"{candTag} profile capture failed: {err}"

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
    let coreFields : List (String × Json) := [
      ("command", "probe"), ("suite_mode", Json.bool true), ("reps", reps),
      ("active_cases", toJson m),
      ("base_wall_ns", medBWall), ("cand_wall_ns", medCWall),
      ("delta_bps", toJson overallDelta), ("factor", jsonFloat (overallGeo?.getD 0.0)),
      ("base_peak_mem_bytes", medBMem), ("cand_peak_mem_bytes", medCMem), ("mem_delta_bps", memDeltaBps),
      ("profiler", profilerUsed),
      ("groups", Json.arr (groups.map suiteGroupToJson)),
      ("cases", Json.arr (caseReports.map (suiteCaseReportToJson · false)))
    ]
    let mut fields : List (String × Json) :=
      coreFields ++ geoFields ++ pCoreJsonFields basePCore? candPCore? pCoreWarn? ++ gitJsonFields
    if !skippedJson.isEmpty then fields := fields ++ [("skipped", Json.arr skippedJson)]
    if let some note := profileNote? then fields := fields ++ [("profile_note", Json.str note)]
    if let some (diffs, totDelta) := diffs? then
      fields := fields ++ [("total_delta_ns", toJson totDelta), ("diffs", Json.arr (diffs.map mcKenneyEntryToJson))]
    let finalProfUsed := profilerUsed
    let finalProfNote? := profileNote?
    let finalDiffs? := diffs?
    let verbose := p.hasFlag "verbose"
    let renderText : IO Unit := do
      IO.println s!"{headerPrefix} ({reps} {plural reps "rep" "reps"}, suite: {m} {plural m "case" "cases"})"
      printSuiteSummary suiteSummary none (showCerts := false) (verbose := verbose)
      IO.println s!"  Peak RSS: {fmtBytes medBMem} -> {fmtBytes medCMem} ({fmtPeakRssDelta medBMem memDeltaBps})"
      if let some w := pCoreWarn? then IO.println s!"  Warning: {w}"
      if let some note := finalProfNote? then IO.println s!"  Note: {note}"
      if let some (diffs, totDelta) := finalDiffs? then
        printMcKenneyDiff s!"Owned-Code McKenney Diff [{finalProfUsed}]" diffs totDelta
    return .ok {
      parityMismatch := false, isSuite := true, benchGroup?, cellLabel, headerPrefix,
      baseWallNs := medBWall, candWallNs := medCWall,
      deltaBps := overallDelta, factor := overallGeo?.getD 0.0,
      basePeakMemBytes := medBMem, candPeakMemBytes := medCMem, memDeltaBps,
      jsonFields := fields, renderText
    }

private def runProbe (p : Parsed) : IO UInt32 := do
  let jsonMode := isJsonMode p
  let suiteArgs ← getSuitePassArgs
  match parseOfflineProfilePair p suiteArgs with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (pA, pB)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let cwdReal? ← resolveCwdReal?
    let repoRoot? : Option String := if cfg.repoRoot.isEmpty then none else some cfg.repoRoot
    let extraCwd : List String := match cwdReal?, repoRoot? with
      | some c, some r => if c == r then [] else [c]
      | some c, none   => [c]
      | none, _        => []
    let ownedRoots : List String := repoRoot?.toList ++ extraCwd
    let isOwned := makeOwnershipFn (parseOwnedPrefixes p cfg) ownedRoots
    let irA ← match ← loadProfileFile pA isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let irB ← match ← loadProfileFile pB isOwned with | .ok x => pure x | .error e => IO.eprintln s!"error: {e}"; return 1
    let normRoot? := repoRoot? <|> cwdReal?
    let normExtras : List String := match normRoot?, cwdReal? with
      | some r, some c => if c == r then [] else [c]
      | _, _           => []
    let (diffs, totDelta) := diffOwnedProfiles irA irB normRoot? normRoot? normExtras normExtras
    if jsonMode then
      let arr := diffs.map mcKenneyEntryToJson
      IO.println <| (Json.mkObj [
        ("command", "probe"), ("profiler", "file"),
        ("total_delta_ns", totDelta), ("diffs", Json.arr arr)
      ]).pretty
    else
      printMcKenneyDiff "Owned-Code McKenney Profile Diff" diffs totDelta (indent := "")
    return 0
  | .ok none => pure ()

  let reps := (p.flag? "reps" |>.map (·.as! Nat)).getD 3
  if reps == 0 then
    IO.eprintln "error: --reps must be at least 1"
    return 1
  let explicitProfiler? := p.flag? "profiler" |>.map (·.as! ProfilerOpt)
  let cliStackMb? ← match parseMinStackMbFlag p with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let allMode := p.hasFlag "all"
  let suiteFlag := p.hasFlag "suite"
  let listMode := p.hasFlag "list"
  let harnessFrom? := p.flag? "harness-from" |>.map (·.as! HarnessFrom)
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match parseExplicitCmdPair p with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some (argvB0Raw, argvC0Raw)) =>
    let cfg ← match ← loadCfgFor p with
      | .ok c    => pure c
      | .error e => IO.eprintln s!"error: {e}"; return 1
    let argvB0 := expandCommandTokens argvB0Raw cfg.repoRoot cfg.vars
    let argvC0 := expandCommandTokens argvC0Raw cfg.repoRoot cfg.vars
    let usesPySuite := argvUsesSuite argvB0 || argvUsesSuite argvC0
    if !suiteArgs.isEmpty && !usesPySuite then
      IO.eprintln "error: extra arguments after '--' require a {py_suite} benchmark"
      return 1
    let argvB := if argvUsesSuite argvB0 then appendSuiteArgs argvB0 suiteArgs else argvB0
    let argvC := if argvUsesSuite argvC0 then appendSuiteArgs argvC0 suiteArgs else argvC0
    let isSuiteCmd := suiteFlag || usesPySuite
    if filter?.isSome && !isSuiteCmd then
      IO.eprintln "error: --filter requires --suite with --cmd-base/--cmd-cand"
      return 1
    let effStackBytes := cfg.effectiveMinStackBytes none cliStackMb?
    if listMode then
      if !argvUsesSuite argvB then
        IO.eprintln "error: --list requires a {py_suite} command"
        return 1
      let rc : UInt32 ← withPySuiteArgv argvB fun runArgv => do
        match ← listSuiteWorkerCases runArgv "" filter? cfg.env.toArray 300000 effStackBytes with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok cs   => printListedSuiteCases "probe" jsonMode "cmd-base" cs; return 0
      return rc
    let isJitB ← detectRuntimeIsJit none none argvB[0]? "."
    let isJitC ← detectRuntimeIsJit none none argvC[0]? "."
    let effProfiler := explicitProfiler?.getD .auto
    let res ←
      if isSuiteCmd then
        runPairedSuiteProbe cfg p reps effProfiler argvB "" argvC "" none none #[] filter? 300000 isJitB none none isJitC none none effStackBytes
      else
        runPairedProbe cfg p reps effProfiler argvB "" argvC "" none none #[] 120000 none (isJitB || isJitC) none none effStackBytes
    match res with
    | .ok o    => return ← emitSingleProbeOutcome o jsonMode
    | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok none => pure ()

  -- Non-git runtime/extras A/B probe (`--base-runtime`/`--cand-runtime` and/or `--base-extra`/`--cand-extra`,
  -- supporting single-cell, multi-point `[benchmarks.matrix]`, and `--all` / `--all -k`)
  match parseRuntimePairFlags p with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok (some rpf) =>
    let (_, _, cfgLabel, isMultiCell, pairs) ←
      match ← resolveRuntimePairCells p rpf "probe" allMode suiteFlag filter? suiteArgs cliStackMb? with
      | .ok x    => pure x
      | .error e => IO.eprintln s!"error: {e}"; return 1
    if listMode then
      let suitePairs := pairs.filter fun rp => argvUsesSuite rp.argvB
      if suitePairs.isEmpty then
        IO.eprintln "error: --list requires a {py_suite} benchmark"
        return 1
      let mut listed : Array (String × Array SuiteWorkerCaseMeta) := Array.mkEmpty suitePairs.size
      for rp in suitePairs do
        let lbl := (formatCellLabel rp.benchId? (some rp.baseRt) rp.baseExtras?).getD rp.baseRt
        let res ← withPySuiteArgv rp.argvB fun runArgv =>
          listSuiteWorkerCases runArgv rp.cwd rp.filter? rp.envB rp.timeoutMs rp.minStackBytes
        match res with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok cs   => listed := listed.push (lbl, cs)
      printListedSuites "probe" jsonMode listed
      return 0
    let activePairs ← match ← narrowRuntimePairSuites pairs allMode filter? cfgLabel with
      | .ok ps   => pure ps
      | .error e => IO.eprintln s!"error: {e}"; return 1
    maybeWarnIdenticalRuntimePair activePairs
    let runPairCell (rp : ResolvedRuntimePair) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let rtPair : Option RuntimePairMeta := some {
        baseRt := rp.baseRt, candRt := rp.candRt, benchId? := rp.benchId?,
        baseExtras? := rp.baseExtras?, candExtras? := rp.candExtras?
      }
      if rp.isSuite then
        runPairedSuiteProbe rp.cfg p reps effProfiler rp.argvB rp.cwd rp.argvC rp.cwd
          none none rp.envB rp.filter? rp.timeoutMs rp.isJitB none rtPair rp.isJitC (some rp.envC) none rp.minStackBytes rp.benchGroup?
      else
        runPairedProbe rp.cfg p reps effProfiler rp.argvB rp.cwd rp.argvC rp.cwd
          none none rp.envB rp.timeoutMs rtPair (rp.isJitB || rp.isJitC) (some rp.envC) none rp.minStackBytes rp.benchGroup?
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then
          some "live profiling skipped in multi-cell probe (pass --profiler auto|samply|perf|xctrace|python to enable, or probe a single cell)"
        else none
      let res : Except String (Array ProbeOutcome) ← withCaffeinate do
        let mut outcomes : Array ProbeOutcome := Array.mkEmpty activePairs.size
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
        let topRtPair : Option RuntimePairMeta := some {
          baseRt := rpf.baseRt, candRt := rpf.candRt, benchId? := none,
          baseExtras? := rpf.baseExtras?, candExtras? := rpf.candExtras?
        }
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
  if allMode && (p.hasFlag "bench" || p.hasFlag "cmd" || p.hasFlag "input" || p.hasFlag "runtime" || extrasFlag?.isSome || suiteFlag) then
    IO.eprintln "error: --all cannot be combined with --bench, --cmd, --input, --runtime, --extra/--all-extras/--no-extras, or --suite"
    return 1
  if p.hasFlag "bench" && p.hasFlag "cmd" then
    IO.eprintln "error: --bench and --cmd cannot be combined"
    return 1
  let baseRef := (p.flag? "base" |>.map (·.as! String)).getD "HEAD"
  let candRef := (p.flag? "cand" |>.map (·.as! String)).getD worktreeRef
  let shareCaches := cfg.shareCaches && !p.hasFlag "no-share-caches"
  let buildArgv? ← match resolveBuildArgv cfg (p.hasFlag "no-build") with
    | .ok a    => pure a
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let buildStackBytes := cfg.effectiveMinStackBytes none cliStackMb?

  let (isMultiCell, cells) : Bool × Array CompareCell ←
    if allMode then
      if cfg.benchmarks.isEmpty then
        IO.eprintln s!"error: --all requires at least one [[benchmarks]] entry in {cfgLabel}"
        return 1
      if filter?.isSome then
        let hasPlain := cfg.benchmarks.any fun b => !b.suite && !b.command.contains "{py_suite}"
        let hasCustomSuite := cfg.benchmarks.any fun b => b.suite && !b.command.contains "{py_suite}"
        if hasPlain && hasCustomSuite then
          IO.eprintln "error: --all --filter cannot mix non-suite benchmarks with custom (non-{py_suite}) suites"
          return 1
      let mut allCells : Array CompareCell := #[]
      for b in cfg.benchmarks do
        let bIsSuite := b.suite || b.command.contains "{py_suite}"
        let ptFilt? : Option (ExpandedBenchPoint → Bool) :=
          match filter? with
          | some pat =>
            if !bIsSuite then
              some fun pt =>
                let lbl := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
                matchesFilter pat lbl
            else none
          | none => none
        match ← expandBenchmarkCells cfg b none none anchorDir jsonMode (deferUvProvision := true) none cliStackMb? none ptFilt? with
        | .ok cs =>
          for c in cs do
            let isS := c.isSuite || argvUsesSuite c.argv
            allCells := allCells.push { c with isSuite := isS, filter? := if isS then filter? else none }
        | .error e => IO.eprintln s!"error: {e}"; return 1
      if allCells.isEmpty then
        match filter? with
        | some pat => IO.eprintln s!"error: --filter '{pat}' matched 0 benchmarks or suite cases in {cfgLabel}"
        | none     => IO.eprintln s!"error: --all matched 0 benchmarks in {cfgLabel}"
        return 1
      pure (true, allCells)
    else
      match p.flag? "cmd" |>.map (·.as! String) with
      | some cmdStr =>
        match ← resolveSingleCmdGitTarget p cfg cmdStr anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? with
        | .ok c =>
          if filter?.isSome && !c.isSuite then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (false, #[{ c with filter? := if c.isSuite then filter? else none }])
        | .error e => IO.eprintln s!"error: {e}"; return 1
      | none =>
        let b ← match p.flag? "bench" |>.map (·.as! String) with
          | some bid =>
            match findBenchmark cfg cfgLabel bid with
            | .ok x    => pure x
            | .error e => IO.eprintln s!"error: {e}"; return 1
          | none =>
            match cfg.benchmarks.head? with
            | some x => pure x
            | none =>
              IO.eprintln s!"error: probe requires --cmd-base/--cmd-cand, --profile-base/--profile-cand, --cmd <cmd>, or a [[benchmarks]] entry in {cfgLabel}"
              return 1
        let inputFlag? := p.flag? "input" |>.map (·.as! String)
        let runtimeFlag? := parseRuntimeFlag p
        match ← expandBenchmarkCells cfg b inputFlag? runtimeFlag? anchorDir jsonMode (deferUvProvision := true) extrasFlag? cliStackMb? with
        | .ok cs =>
          let cs' := cs.map fun c =>
            let isS := c.isSuite || suiteFlag || argvUsesSuite c.argv
            { c with isSuite := isS, filter? := if isS then filter? else none }
          let isSuiteTarget := cs'.any (·.isSuite)
          if filter?.isSome && !isSuiteTarget then
            IO.eprintln "error: --filter requires a suite benchmark (suite = true or --suite)"
            return 1
          pure (cs'.size > 1, cs')
        | .error e => IO.eprintln s!"error: {e}"; return 1

  if !suiteArgs.isEmpty && !cells.any (fun c => argvUsesSuite c.argv) then
    IO.eprintln "error: extra arguments after '--' require a {py_suite} benchmark"
    return 1
  let cells := cells.map fun c =>
    if argvUsesSuite c.argv then { c with argv := appendSuiteArgs c.argv suiteArgs } else c

  if harnessFrom?.isSome && !cells.any (fun c => argvUsesSuite c.argv) then
    IO.eprintln "error: --harness-from requires a {py_suite} benchmark"
    return 1

  if listMode then
    let suiteCells := cells.filter fun c => argvUsesSuite c.argv
    if suiteCells.isEmpty then
      IO.eprintln "error: --list requires a {py_suite} benchmark"
      return 1
    return ← listSuiteCellsInRef "probe" cfg anchorDir shareCaches buildArgv? buildAtRoot
      baseRef candRef (p.hasFlag "base") harnessFrom? suiteCells jsonMode buildStackBytes

  let runGitProbe := withGitRefPair baseRef candRef anchorDir (shareCaches := shareCaches) (sharePaths := cfg.sharePaths) fun pair => do
    if let .error e := ← buildGitPair buildArgv? pair buildAtRoot cfg.env.toArray buildStackBytes cfg.effectiveBuildTimeoutMs then
      return .error e
    let activeCells ← match ← narrowGitSuiteCells cfg pair anchorDir cfgLabel shareCaches jsonMode allMode filter? harnessFrom? cells with
      | .ok cs   => pure cs
      | .error e => return .error e
    let runCell (cell : CompareCell) (effProfiler : ProfilerOpt) : IO (Except String ProbeOutcome) := do
      let (argvBUv, newExeB?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.baseCwd anchorDir jsonMode pair.baseRoot pair.liveRoot with
        | .ok x    => pure x
        | .error e => return .error e
      let (argvCUv, newExeC?) ← match ← resolveWorktreeUvArgv cell.argv cell.runtime? cell.runtimeExe? cell.uvSpec? pair.candCwd anchorDir jsonMode pair.candRoot pair.liveRoot with
        | .ok x    => pure x
        | .error e => return .error e
      let argvB0 ← resolveWorktreeVenvArgv argvBUv pair.baseCwd anchorDir shareCaches pair.baseRoot pair.liveRoot
      let argvC0 ← resolveWorktreeVenvArgv argvCUv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
      let (argvB, argvC) := applyHarnessFrom harnessFrom? argvB0 pair.baseCwd argvC0 pair.candCwd cfg.repoRoot pair.liveRoot pair.baseRoot pair.candRoot
      let (isJitB, isJitC) ←
        if let some spec := cell.uvSpec? then
          let benchJit? := cell.benchId?.bind fun bid =>
            ((cfg.benchmarks.find? (·.id == bid)).orElse fun _ =>
              cfg.benchmarks.find? (fun b => bid.startsWith (b.id ++ "["))).bind (·.jit)
          let jitOv := benchJit?.orElse fun _ => spec.jit
          let jB ← detectRuntimeIsJit jitOv (cell.runtime?.orElse fun _ => some spec.python) (newExeB?.orElse fun _ => argvB[0]?) pair.baseCwd
          let jC ← detectRuntimeIsJit jitOv (cell.runtime?.orElse fun _ => some spec.python) (newExeC?.orElse fun _ => argvC[0]?) pair.candCwd
          pure (jB, jC)
        else
          pure (cell.isJit, cell.isJit)
      if cell.isSuite then
        let tMs := (cell.timeoutSeconds.getD 300) * 1000
        runPairedSuiteProbe cfg p reps effProfiler argvB pair.baseCwd argvC pair.candCwd
          (some (pair, cell.benchId?)) cell.runtime? cell.env cell.filter? tMs isJitB harnessFrom? none isJitC none cell.extras? cell.minStackBytes cell.benchGroup?
      else
        let tMs := (cell.timeoutSeconds.getD 120) * 1000
        runPairedProbe cfg p reps effProfiler argvB pair.baseCwd argvC pair.candCwd
          (some (pair, cell.benchId?)) cell.runtime? cell.env tMs none (isJitB || isJitC) none cell.extras? cell.minStackBytes cell.benchGroup?
    if isMultiCell then
      let effProfiler := explicitProfiler?.getD .none
      let multiProfileNote? : Option String :=
        if explicitProfiler?.isNone then
          some "live profiling skipped in multi-cell probe (pass --profiler auto|samply|perf|xctrace|python to enable, or probe a single cell)"
        else none
      let mut outcomes : Array ProbeOutcome := Array.mkEmpty activeCells.size
      for cell in activeCells do
        match ← runCell cell effProfiler with
        | .ok o    => outcomes := outcomes.push o
        | .error e =>
          let label := (formatCellLabel cell.benchId? cell.runtime? cell.extras?).getD "benchmark"
          return .error s!"benchmark '{label}': {e}"
      let rc ← emitMultiCellProbeOutcomes outcomes (makeGitJsonFields (some (pair, none))) multiProfileNote? jsonMode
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
    match ← cleanUvVenvCache anchor with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok (removed, freedBytes) =>
      if isJsonMode p then
        IO.println <| (Json.mkObj [
          ("command", Json.str "store"), ("action", Json.str "cache_clean"),
          ("removed", toJson removed), ("freed_bytes", toJson freedBytes)
        ]).pretty
      else
        IO.println s!"Cleaned {removed} cached uv {plural removed "virtualenv" "virtualenvs"} (freed {fmtBytes freedBytes})."
      return 0
  else
    match ← listUvVenvCache anchor with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok venvs =>
      let totalBytes := venvs.foldl (fun acc v => acc + v.sizeBytes) 0
      if isJsonMode p then
        let arr := venvs.map fun v => Json.mkObj [
          ("name", Json.str v.name), ("path", Json.str v.path),
          ("ready", Json.bool v.ready), ("size_bytes", toJson v.sizeBytes)
        ]
        IO.println <| (Json.mkObj [
          ("command", Json.str "store"), ("action", Json.str "cache_list"),
          ("count", toJson venvs.size), ("total_bytes", toJson totalBytes),
          ("venvs", Json.arr arr)
        ]).pretty
      else
        if venvs.isEmpty then
          IO.println "No cached uv virtualenvs in .melpomene/venvs/."
        else
          IO.println s!"Cached uv virtualenvs ({venvs.size}, total {fmtBytes totalBytes}):"
          for v in venvs do
            let st := if v.ready then "ready" else "incomplete"
            IO.println s!"  {v.name} ({fmtBytes v.sizeBytes}, {st})"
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
    bench : String;          "Benchmark id from melpomene.toml (default: first entry)."
    runtime : String;        "Runtime executable or alias to substitute for {runtime}."
    extra : String;          "Optional project extra for uv runtimes (repeatable or comma-separated)."
    "all-extras";            "Install all optional project extras for uv runtimes."
    "no-extras";             "Install no optional project extras (clears [uv] default extras)."
    input : String;          "Value to substitute for {input} in benchmark command."
    scale;                   "Classify empirical runtime scaling across input sizes (uses benchmark scales or --scales)."
    scales : String;         "Comma-separated natural-number input sizes (at least 3); implies --scale."
    suite;                   "Treat command as a multi-case suite reporting per-case timings via MEL_SUITE_OUT."
    k, filter : String;      "Filter suite cases by comma-separated OR / +-AND / !exclude substrings."
    list;                    "List matched {py_suite} cases and exit without running benchmarks."
    smoke;                   "Run each matched {py_suite} case once (1 iter + expect check) without timing."
    save : String;           "Save measured timings as a named baseline in .melpomene/baselines/<name>.json."
    overwrite;               "Replace an existing saved baseline when combined with --save."
    reps : Nat;              "Timing repetitions (default: warmup + 3; pass 1 for single-shot)."
    "min-stack-mb" : Nat;    "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    profile : String;        "Offline profile file (.folded, .json, .json.gz, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    syms : String;           "Explicit .syms.json sidecar for a Firefox Profiler JSON profile."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, python, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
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
    all;                         "Compare every [[benchmarks]] x matrix cell from melpomene.toml."
    suite;                       "Treat command as a multi-case suite reporting per-case timings via MEL_SUITE_OUT."
    k, filter : String;          "Filter suite cases (or --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
    list;                        "List matched {py_suite} cases and exit without running benchmarks."
    smoke;                       "Run matched {py_suite} cases once on both sides and check parity without timing."
    save : String;               "Save candidate timings as a named baseline in .melpomene/baselines/<name>.json."
    overwrite;                   "Replace an existing saved baseline when combined with --save."
    "harness-from" : HarnessFrom; "Run both refs with the {py_suite} benchmark harness from 'base' or 'cand'."
    cmd : String;                "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;              "Value to substitute for {input} in benchmark command."
    "no-build";                  "Skip build_cmd in git-ref comparison mode."
    "no-share-caches";           "Disable sharing/cloning .lake/packages and .venv into temp worktrees."
    verify;                      "Run [[verify]] gates even in local runtime/extras A/B mode."
    "no-verify";                 "Skip [[verify]] post-compare gates."
    "cmd-base" : String;         "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;         "Explicit candidate command (bypasses git-ref mode)."
    blocks : Nat;                "Maximum number of paired blocks."
    "min-win-blocks" : Nat;      "Minimum blocks before certifying a win."
    metric : CompareMetric;      "Primary comparison metric for non-suite benchmarks (wall, instructions, cycles, user, or minor-faults)."
    "min-stack-mb" : Nat;        "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    rope : PercentBps;           "Region of practical equivalence (percent, e.g. 1.0)."
    "layout-floor" : PercentBps; "Minimum speedup floor for DOMINANT_WIN (percent)."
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
    all;                     "Probe every [[benchmarks]] x matrix cell from melpomene.toml."
    suite;                   "Treat command as a multi-case suite reporting per-case timings via MEL_SUITE_OUT."
    k, filter : String;      "Filter suite cases (or --all benchmarks) by comma-separated OR / +-AND / !exclude substrings."
    list;                    "List matched {py_suite} cases and exit without running benchmarks."
    "harness-from" : HarnessFrom; "Run both refs with the {py_suite} benchmark harness from 'base' or 'cand'."
    cmd : String;            "Benchmark command to run in both git refs (overrides melpomene.toml)."
    input : String;          "Value to substitute for {input} in benchmark command."
    "no-build";              "Skip build_cmd in git-ref mode."
    "no-share-caches";       "Disable sharing/cloning .lake/packages and .venv into temp worktrees."
    "cmd-base" : String;     "Explicit baseline command (bypasses git-ref mode)."
    "cmd-cand" : String;     "Explicit candidate command (bypasses git-ref mode)."
    "profile-base" : String; "Offline baseline profile file (.folded, .json, .json.gz, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    "profile-cand" : String; "Offline candidate profile file (.folded, .json, .json.gz, perf script, or xctrace JSON; auto-loads adjacent .syms.json)."
    reps : Nat;              "Paired timing repetitions after warmup (default: 3)."
    "min-stack-mb" : Nat;    "Minimum child stack size in MiB (RLIMIT_STACK, clamped to rlim_max)."
    profiler : ProfilerOpt;  "Live capture backend (auto, samply, perf, xctrace, python, or none)."
    "owned-prefix" : String; "Comma-separated symbol/file ownership patterns (prefix, * globs, and ! exclusions)."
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
  "Inspect or clean (--clean) cached uv virtualenvs in .melpomene/venvs/."
  FLAGS:
    clean;                 "Remove all cached uv virtualenvs."
    format : OutputFormat; "Output format (text or json)."
    json;                  "Shorthand for --format json."
    config : String;       "Path to melpomene.toml."
]

private def storeCmd : Cmd := `[Cli|
  store VIA runStoreList;
  "Inspect saved baselines in .melpomene/baselines/ (default: list) and manage cached uv virtualenvs."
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
    diagnoseCmd;
    probeCmd;
    compareCmd;
    storeCmd
  EXTENSIONS:
    versionExtension version;
    helpSubCommand
]

private def valueTakingSuiteSubcmdFlag (tok : String) : Bool :=
  #["--cmd", "--cmd-base", "--cmd-cand", "--bench", "--runtime", "--base-runtime", "--cand-runtime",
    "--extra", "--base-extra", "--cand-extra", "--scales",
    "--base", "--cand", "--input", "-k", "--filter", "--save", "--config",
    "--profile", "--profile-base", "--profile-cand", "--syms",
    "--profiler", "--owned-prefix", "--harness-from", "--reps", "--blocks", "--min-win-blocks",
    "--metric", "--min-stack-mb",
    "--rope", "--layout-floor", "--format"].contains tok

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
    let mut vals : Std.HashMap String (Array String) := {}
    let mut expectVal := false
    let mut xs := args
    while !xs.isEmpty do
      let tok := xs.head!
      xs := xs.tail!
      if expectVal then
        expectVal := false
        continue
      if tok == "--" then break
      let mut matched := false
      for ef in extraFlags do
        if tok == ef then
          if !xs.isEmpty then
            let v := xs.head!
            xs := xs.tail!
            vals := vals.insert ef ((vals.getD ef #[]).push v)
          matched := true
          break
        else if tok.startsWith (ef ++ "=") then
          let v := (tok.drop (ef.length + 1)).toString
          vals := vals.insert ef ((vals.getD ef #[]).push v)
          matched := true
          break
      if !matched then
        expectVal := valueTakingSuiteSubcmdFlag tok
    let mut emitted : Std.HashMap String Bool := {}
    let mut out : Array String := #[]
    let mut expectVal2 := false
    let mut ys := args
    while !ys.isEmpty do
      let tok := ys.head!
      ys := ys.tail!
      if expectVal2 then
        out := out.push tok
        expectVal2 := false
        continue
      if tok == "--" then
        out := out.push tok
        out := out ++ ys.toArray
        break
      let mut handled := false
      for ef in extraFlags do
        if tok == ef then
          let collected := vals.getD ef #[]
          if collected.size > 1 && !ys.isEmpty then
            ys := ys.tail!
            if !emitted.contains ef then
              emitted := emitted.insert ef true
              out := out.push ef
              out := out.push (String.intercalate "," collected.toList)
            handled := true
          break
        else if tok.startsWith (ef ++ "=") then
          let collected := vals.getD ef #[]
          if collected.size > 1 then
            if !emitted.contains ef then
              emitted := emitted.insert ef true
              out := out.push ef
              out := out.push (String.intercalate "," collected.toList)
            handled := true
          break
      if !handled then
        out := out.push tok
        expectVal2 := valueTakingSuiteSubcmdFlag tok
    return out.toList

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
  let melArgs := coalesceRepeatableExtraFlags melArgs0
  suitePassArgsRef.set extraArgs
  try
    (mkMelCmd version).validate melArgs
  finally
    suitePassArgsRef.set #[]
    releaseUvUseLocks

end Melpomene.Cli
