import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Profile
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format

namespace Melpomene.Runtime

open Lean Melpomene.Exec Melpomene.Config Melpomene.Profile Melpomene.Git Melpomene.Suite Melpomene.Format

def hasValidExe (argv : Array String) : Bool :=
  !argv.isEmpty && !argv[0]!.isEmpty

def findBenchmark (cfg : Config) (cfgLabel bid : String) : Except String BenchmarkSpec :=
  match cfg.benchmarks.find? (·.id == bid) with
  | some b => .ok b
  | none =>
    let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
    .error s!"benchmark '{bid}' not found in {cfgLabel} (available: {if avail.isEmpty then "none" else avail})"

/-- Resolve a PEP 405 virtualenv entrypoint path (`<venv>/bin/python`) under `anchorDir` to an
    absolute path while preserving the symlink leaf so Python still discovers `pyvenv.cfg`. -/
def resolveLocalVenvPath? (relExe anchorDir : String) : IO (Option String) := do
  let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
  let cand := base / relExe
  if !(← isExecutable cand.toString) then return none
  let some binDir := cand.parent | return none
  let some leaf := cand.fileName | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvRoot := binReal.parent | return none
  if !(← (venvRoot / "pyvenv.cfg").pathExists) then return none
  return some (binReal / leaf).toString

/-- Resolve a runtime identifier or `[runtimes]` alias (e.g. `"pypy"`, `"cpython3.15"`, or
    `".nox/bench-pypy/bin/python"`) to an executable. Bare names are verified in `PATH` and
    absolute paths via `isExecutable` up front; relative paths containing `'/'` are preserved
    so each worktree executes its own binary/venv (falling back to live PEP 405 venvs per
    worktree only when `shareCaches` is enabled and the worktree has no local executable). -/
def resolveRuntimeExe (rt : String) (aliases : List (String × String) := []) :
    IO (Except String String) := do
  let trimmed := rt.trimAscii.toString
  if trimmed.isEmpty then return .error "runtime cannot be empty"
  let target := (aliases.find? (·.1 == trimmed) |>.map Prod.snd).getD trimmed
  if target.contains '/' then
    if target.startsWith "/" then
      if !(← isExecutable target) then
        if target == trimmed then
          return .error s!"runtime '{trimmed}' is not an executable file"
        else
          return .error s!"runtime '{trimmed}' ('{target}') is not an executable file"
    return .ok target
  if let some bin ← findInPath target then return .ok bin
  if target.startsWith "cpython" then
    let suffix := (target.drop 7).toString
    let candidates := if suffix.isEmpty then ["python3", "python"] else ["python" ++ suffix]
    for cand in candidates do
      if let some bin ← findInPath cand then return .ok bin
    let tried := String.intercalate "' or '" candidates
    return .error s!"runtime '{trimmed}' (resolved as '{tried}') not found in PATH"
  if target == trimmed then return .error s!"runtime '{trimmed}' not found in PATH"
  return .error s!"runtime '{trimmed}' (aliased to '{target}') not found in PATH"

/-- Inspect a PEP 405 `pyvenv.cfg` file for JIT vs non-JIT implementation.
    `implementation` is authoritative (e.g. `CPython` -> `some false`, `PyPy` -> `some true`),
    preventing false positives from unrelated user/directory names in `home`. -/
private def pyvenvCfgJit? (cfgPath : System.FilePath) : IO (Option Bool) := do
  if !(← cfgPath.pathExists) then return none
  let text ← try IO.FS.readFile cfgPath catch _ => return none
  let mut impl? : Option String := none
  let mut baseExe? : Option String := none
  let mut home? : Option String := none
  for line in text.splitOn "\n" do
    match line.splitOn "=" with
    | k :: v :: vRest =>
      let key := k.trimAscii.toString.toLower
      let val := (String.intercalate "=" (v :: vRest)).trimAscii.toString
      if key == "implementation" then impl? := some val
      else if key == "base-executable" || key == "executable" then
        if baseExe?.isNone then baseExe? := some val
      else if key == "home" then home? := some val
    | _ => pure ()
  if let some impl := impl? then
    return some (runtimeLooksLikeJit impl)
  if let some be := baseExe? then
    if runtimeLooksLikeJit be then return some true
  if let some h := home? then
    -- Check only the trailing path components of `home` (e.g. `.../pypy-3.12/bin`), not ancestor user dirs.
    let hp : System.FilePath := ⟨h⟩
    let segs : List (Option String) := [
      hp.fileName,
      hp.parent.bind (·.fileName),
      (hp.parent.bind (·.parent)).bind (·.fileName)
    ]
    if segs.any fun s? => (s?.map runtimeLooksLikeJit).getD false then
      return some true
  return none

private def exePyvenvJit? (exePath : System.FilePath) : IO (Option Bool) := do
  let some binDir := exePath.parent | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvRoot := binReal.parent | return none
  pyvenvCfgJit? (venvRoot / "pyvenv.cfg")

/-- Classify whether a runtime target is a JIT runtime, honoring explicit `jit = true/false`,
    then inspecting the resolved executable (resolving bare names via `PATH`, canonical parent
    `pyvenv.cfg`, and symlink target `realPath`), falling back to `rtLabel?` for opaque wrappers. -/
def detectRuntimeIsJit (explicitJit? : Option Bool) (rtLabel? rtExe? : Option String)
    (anchorDir : String := ".") : IO Bool := do
  if let some j := explicitJit? then return j
  if let some exe := rtExe? then
    if runtimeLooksLikeJit exe then return true
    let exePath? : Option System.FilePath ←
      if exe.startsWith "/" then pure (some ⟨exe⟩)
      else if exe.contains '/' then
        let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
        pure (some (base / exe))
      else
        pure ((← findInPath exe).map System.FilePath.mk)
    if let some exePath := exePath? then
      if let some v := ← exePyvenvJit? exePath then return v
      let realExe? ← try pure (some (← IO.FS.realPath exePath)) catch _ => pure none
      if let some realExe := realExe? then
        if runtimeLooksLikeJit realExe.toString then return true
        if let some v := ← exePyvenvJit? realExe then return v
  if let some lbl := rtLabel? then
    if runtimeLooksLikeJit lbl then return true
  return false

/-- Validate `{runtime}` placeholder presence before resolving the runtime executable so
    misplaced `--runtime` flags report a placeholder error rather than a `PATH` lookup error. -/
def resolveRuntimeInTokens (rawTokens : Array String) (runtimeName? : Option String)
    (explicitRuntime : Bool) (aliases : List (String × String) := [])
    (label : String := "benchmark") :
    IO (Except String (Array String × Option String × Option String)) := do
  let hasRuntime := rawTokens.any (·.contains "{runtime}")
  if hasRuntime then
    match runtimeName? with
    | none =>
      return .error s!"{label} command contains '\{runtime}' but neither --runtime nor runtimes is set"
    | some rt =>
      let trimmed := rt.trimAscii.toString
      match ← resolveRuntimeExe trimmed aliases with
      | .error e => return .error e
      | .ok exe  => return .ok (rawTokens.map (·.replace "{runtime}" exe), some trimmed, some exe)
  else
    if explicitRuntime then
      return .error s!"a runtime flag (--runtime/--base-runtime/--cand-runtime) was specified but {label} command does not contain '\{runtime}'"
    return .ok (rawTokens, none, none)

def expandRepoRootTokens (toks : Array String) (repoRoot : String) : Array String :=
  if repoRoot.isEmpty then toks else toks.map (·.replace "{repo_root}" repoRoot)

def resolveTemplateArgvIO (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (repoRoot : String := "") :
    IO (Except String (Array String × Option String × Option String)) := do
  let rawTokens := expandRepoRootTokens (splitArgv cmdTemplate) repoRoot
  let (rtTokens, resolvedRt?, resolvedExe?) ←
    match ← resolveRuntimeInTokens rawTokens runtimeName? explicitRuntime aliases with
    | .ok x    => pure x
    | .error e => return .error e
  let hasPlaceholder := rtTokens.any (·.contains "{input}")
  let argv ←
    if hasPlaceholder then
      let val? := inputFlag?.orElse fun _ => if allowLastScale then scales.getLast? else none
      match val? with
      | some v => pure (rtTokens.map (·.replace "{input}" v))
      | none =>
        if allowLastScale then
          return .error "benchmark command contains '{input}' but neither --input nor scales is set"
        else
          return .error "--cmd contains '{input}' but --input was not set"
    else
      if inputFlag?.isSome then
        return .error "--input was specified but benchmark command does not contain '{input}'"
      pure rtTokens
  if !hasValidExe argv then
    return .error "benchmark command must be non-empty"
  return .ok (argv, resolvedRt?, resolvedExe?)

/-- Resolve `(config, projectAnchorDir, configLabel, buildAtRepoRoot)` for git-ref comparison:
    - With `--config <p>`: anchor to `<p>`'s parent dir when inside a git repo, else CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo, fall back to
      `<repoRoot>/melpomene.toml` anchored to `repoRoot`, or detect language/build at `repoRoot`
      while keeping command execution in CWD (`buildAtRepoRoot = true`). -/
def loadCompareConfig (cfgOpt : Option String) : IO (Except String (Config × String × String × Bool)) := do
  let wrap (anchor label : String) (atRoot : Bool) (res : Except String Config) :=
    res.map fun cfg => (cfg, anchor, label, atRoot)
  match cfgOpt with
  | some p =>
    let parentDir := (System.FilePath.mk p).parent.map (·.toString) |>.getD "."
    let anchorDir ← match ← resolveRepo parentDir with | .ok _ => pure parentDir | .error _ => pure "."
    return wrap anchorDir p false (← loadConfig (some p) anchorDir)
  | none =>
    if ← System.FilePath.pathExists ⟨"melpomene.toml"⟩ then
      return wrap "." "melpomene.toml" false (← loadConfig none ".")
    match ← resolveRepo "." with
    | .error _ => return wrap "." "melpomene.toml" false (← loadConfig none ".")
    | .ok (repoRoot, _) =>
      let rootCfg := System.FilePath.mk repoRoot / "melpomene.toml"
      if ← rootCfg.pathExists then
        return wrap repoRoot rootCfg.toString false (← loadConfig (some rootCfg.toString) repoRoot)
      match ← loadConfig none "." with
      | .error e => return .error e
      | .ok localCfg =>
        if localCfg.language != "unknown" then return .ok (localCfg, ".", "melpomene.toml", false)
        else return wrap "." "melpomene.toml" true (← loadConfig none repoRoot)

def checkStdoutParity (resB resC : ExecResult) : Except String Unit :=
  if !resB.stdoutTruncated && !resC.stdoutTruncated && resB.stdoutBytes == resC.stdoutBytes then
    .ok ()
  else if resB.stdoutTruncated || resC.stdoutTruncated then
    .error "stdout truncated (>4 MiB)"
  else
    .error "stdout differs between baseline and candidate"

def checkTimingModeParity (expected? : Option Bool) (resB resC : ExecResult) :
    Except String Bool :=
  let bSteady := resB.steadyWallNs.isSome
  let cSteady := resC.steadyWallNs.isSome
  if bSteady != cSteady then
    .error "timing protocol mismatch: baseline and candidate must both emit READY or neither"
  else match expected? with
    | some exp =>
      if bSteady != exp then
        .error "timing protocol mismatch: READY signal was inconsistent across runs"
      else .ok bSteady
    | none => .ok bSteady

/-- Run baseline and candidate in randomized order, short-circuiting on failure. -/
def runRandomizedPair (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (baseTag candTag : String) (phase : String := "")
    (envB : Array (String × String) := #[]) (envC : Array (String × String) := #[])
    (timeoutMs : Nat := 120000) :
    IO (Except String (ExecResult × ExecResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let c ← execTimed argvC cwdC timeoutMs envC #[] (timingPipe := true)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    let b ← execTimed argvB cwdB timeoutMs envB #[] (timingPipe := true)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    return .ok (b, c)
  else
    let b ← execTimed argvB cwdB timeoutMs envB #[] (timingPipe := true)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    let c ← execTimed argvC cwdC timeoutMs envC #[] (timingPipe := true)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    return .ok (b, c)

private def isKnownPythonTool (argv : Array String) : Bool :=
  match argv[0]? with
  | none => false
  | some exe =>
    let base := ((System.FilePath.mk exe).fileName.getD exe).toLower
    base == "pytest" || base == "pyright" || base == "mypy" || base == "virtue" ||
    base == "tox" || base == "nox" || base == "ruff" || base == "flake8" ||
    base == "coverage" || base == "trial" || base == "hypothesis"

private def isVenvEntrypointIn (argv : Array String) (cwdDir : String) : IO Bool := do
  match argv[0]? with
  | none => return false
  | some exe =>
    if exe.startsWith ".venv/bin/" || exe.contains "/.venv/bin/" ||
       exe.startsWith "venv/bin/" || exe.contains "/venv/bin/" then
      return true
    if exe.contains '/' then
      let exePath : System.FilePath :=
        if exe.startsWith "/" then ⟨exe⟩ else System.FilePath.mk cwdDir / exe
      if let some venvRoot := exePath.parent.bind (·.parent) then
        if ← (venvRoot / "pyvenv.cfg").pathExists then return true
    return false

private def dirHasPythonManifest (dir : String) : IO Bool := do
  let p : System.FilePath := ⟨dir⟩
  for mf in ["pyproject.toml", "uv.lock", "requirements.txt", "setup.py", "setup.cfg",
             "poetry.lock", "pdm.lock", "Pipfile.lock", ".python-version"] do
    if ← (p / mf).pathExists then return true
  return false

/-- True when `argv` or the repo worktree needs `PYTHONPATH` worktree isolation to prevent
    editable installs in a shared `.venv` from importing the live working tree instead of `rootDir`. -/
private def needsPythonWorktreeEnv (cfg : Config) (argv : Array String)
    (rootDir cwdDir : String) : IO Bool := do
  if cfg.language == "python" || isPythonCommand argv || isKnownPythonTool argv then return true
  if ← isVenvEntrypointIn argv cwdDir then return true
  if ← dirHasPythonManifest rootDir then return true
  if cwdDir != rootDir then return ← dirHasPythonManifest cwdDir
  return false

private def lastEnvVal? (env : Array (String × String)) (key : String) : Option String :=
  env.foldl (fun acc (k, v) => if k == key then some v else acc) none

private def mergeWorktreePyEnv (userEnv : Array (String × String)) (wtRoot wtCwd : String) :
    IO (Array (String × String)) := do
  let pyEnv ← pythonWorktreeEnv wtRoot wtCwd (lastEnvVal? userEnv "PYTHONPATH")
  return userEnv ++ pyEnv

def resolvePairEnvs (cfg : Config) (argvB argvC : Array String)
    (gitMeta? : Option (GitRefPair × Option String))
    (extraEnv : Array (String × String) := #[]) :
    IO (Array (String × String) × Array (String × String)) := do
  let userEnv := cfg.env.toArray ++ extraEnv
  match gitMeta? with
  | none => return (userEnv, userEnv)
  | some (pair, _) =>
    let needB ← needsPythonWorktreeEnv cfg argvB pair.baseRoot pair.baseCwd
    let needC ← needsPythonWorktreeEnv cfg argvC pair.candRoot pair.candCwd
    if needB || needC then
      return (← mergeWorktreePyEnv userEnv pair.baseRoot pair.baseCwd,
              ← mergeWorktreePyEnv userEnv pair.candRoot pair.candCwd)
    return (userEnv, userEnv)

/-- Per-worktree PEP 405 virtualenv fallback for relative paths like `.nox/.../bin/python` or
    `.nox/.../bin/pytest`. Only runs when `shareCaches` is enabled, Python manifests/lockfiles match
    between both `(wtCwd, anchorDir)` and `(wtRoot, liveRoot)` (preventing silently benchmarking an
    older commit with upgraded dependencies even when invoked from a repo subdirectory), and the
    worktree does not already contain the executable. Leaves `.venv/...` alone when a Python manifest
    exists so `linkPythonVenvIfCompatible` remains authoritative. -/
def resolveWorktreeVenvArgv (argv : Array String) (wtCwd anchorDir : String)
    (shareCaches : Bool) (wtRoot : String := "") (liveRoot : String := "") : IO (Array String) := do
  if !shareCaches || !hasValidExe argv then return argv
  let exe := argv[0]!
  if !exe.contains '/' || exe.startsWith "/" then return argv
  let wtExe := (System.FilePath.mk wtCwd / exe).toString
  if ← isExecutable wtExe then return argv
  let stripped := if exe.startsWith "./" then (exe.drop 2).toString else exe
  let hasRootPair := !wtRoot.isEmpty && !liveRoot.isEmpty
  if stripped.startsWith ".venv/" || stripped.contains "/.venv/" then
    if (← dirHasPythonManifest anchorDir) || (hasRootPair && (← dirHasPythonManifest liveRoot)) then
      return argv
  if wtCwd != anchorDir && !(← pythonManifestsMatch wtCwd anchorDir) then
    return argv
  if hasRootPair && wtRoot != liveRoot && (wtRoot != wtCwd || liveRoot != anchorDir) then
    if !(← pythonManifestsMatch wtRoot liveRoot) then
      return argv
  match ← resolveLocalVenvPath? exe anchorDir with
  | some absExe => return argv.set! 0 absExe
  | none        => return argv

def buildGitPair (buildArgv? : Option (Array String)) (pair : GitRefPair) (buildAtRoot : Bool)
    (env : Array (String × String) := #[]) :
    IO (Except String Unit) := do
  if let some bArgv := buildArgv? then
    let cleanEnv := stripSuiteEnv env
    let baseBuildCwd := if buildAtRoot then pair.baseRoot else pair.baseCwd
    let candBuildCwd := if buildAtRoot then pair.candRoot else pair.candCwd
    let bRes ← execTimed bArgv baseBuildCwd 300000 cleanEnv scrubSuiteEnvKeys
    if !bRes.succeeded then
      return .error s!"baseline ({pair.baseLabel}) build failed {bRes.errSummary}"
    if candBuildCwd != baseBuildCwd then
      let cRes ← execTimed bArgv candBuildCwd 300000 cleanEnv scrubSuiteEnvKeys
      if !cRes.succeeded then
        return .error s!"candidate ({pair.candLabel}) build failed {cRes.errSummary}"
  return .ok ()

def resolveBuildArgv (cfg : Config) (noBuild : Bool) : Except String (Option (Array String)) := do
  if noBuild then return none
  match cfg.buildCmd with
  | none => return none
  | some bCmd =>
    let bArgv := expandRepoRootTokens (splitArgv bCmd) cfg.repoRoot
    if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
    return some bArgv

structure CompareCell where
  benchId?       : Option String
  runtime?       : Option String
  runtimeExe?    : Option String
  argv           : Array String
  isJit          : Bool
  isSuite        : Bool := false
  filter?        : Option String := none
  timeoutSeconds : Option Nat := none
  env            : Array (String × String) := #[]

structure ResolvedVerifyGate where
  name      : String
  runtime?  : Option String
  command   : String
  argv      : Array String
  timeoutMs : Nat
  env       : Array (String × String) := #[]

structure VerifyOutcome where
  name     : String
  runtime? : Option String
  command  : String
  passed   : Bool
  wallNs   : Nat
  error?   : Option String

def verifyOutcomeToJson (v : VerifyOutcome) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str v.name), ("command", Json.str v.command),
    ("passed", Json.bool v.passed), ("wall_ns", toJson v.wallNs)
  ]
  Json.mkObj (base ++
    (match v.runtime? with | some rt => [("runtime", Json.str rt)] | none => []) ++
    (match v.error? with | some e => [("error", Json.str e)] | none => []))

private def checkVerifyExePreflight (gateName : String) (argv : Array String)
    (anchorDir : String := ".") (checkLocalRelative : Bool := false) : IO (Except String Unit) := do
  if !hasValidExe argv then
    return .error s!"verify gate '{gateName}': command must be non-empty"
  let exe := argv[0]!
  if !exe.contains '/' then
    if (← findInPath exe).isNone then
      return .error s!"verify gate '{gateName}': executable '{exe}' not found in PATH"
  else if exe.startsWith "/" then
    if !(← isExecutable exe) then
      return .error s!"verify gate '{gateName}': executable '{exe}' is not an executable file"
  else if checkLocalRelative then
    let relPath := (System.FilePath.mk anchorDir / exe).toString
    if !(← isExecutable relPath) then
      return .error s!"verify gate '{gateName}': relative executable '{exe}' not found under '{anchorDir}'"
  return .ok ()

/-- Expand and pre-validate `[[verify]]` gates before creating git worktrees. Gates containing
    `{runtime}` expand once per distinct active runtime across `cells`. -/
def expandVerifyGates (cfg : Config) (cells : Array CompareCell)
    (anchorDir : String := ".") (checkLocalRelative : Bool := false) :
    IO (Except String (Array ResolvedVerifyGate)) := do
  let mut activeRts : Array (String × String) := #[]
  for cell in cells do
    if let (some rt, some exe) := (cell.runtime?, cell.runtimeExe?) then
      if !activeRts.any (·.1 == rt) then
        activeRts := activeRts.push (rt, exe)
  let mut gates : Array ResolvedVerifyGate := Array.mkEmpty cfg.verify.length
  for v in cfg.verify do
    let vName := v.name.getD v.command
    let timeoutMs := (v.timeoutSeconds.getD 300) * 1000
    let vEnv := v.env.toArray
    let rawToks := expandRepoRootTokens (splitArgv v.command) cfg.repoRoot
    if rawToks.any (·.contains "{runtime}") then
      if activeRts.isEmpty then
        return .error s!"[[verify]] entry '{vName}' contains '\{runtime}' but no active runtime is configured for this comparison"
      for (rt, exe) in activeRts do
        let expandedCmd := (v.command.replace "{runtime}" rt).replace "{repo_root}" cfg.repoRoot
        let gName := match v.name with | some n => s!"{n}@{rt}" | none => expandedCmd
        let argv := rawToks.map (·.replace "{runtime}" exe)
        if let .error e := ← checkVerifyExePreflight gName argv anchorDir checkLocalRelative then return .error e
        gates := gates.push {
          name := gName, runtime? := some rt,
          command := expandedCmd, argv, timeoutMs, env := vEnv
        }
    else
      if let .error e := ← checkVerifyExePreflight vName rawToks anchorDir checkLocalRelative then return .error e
      gates := gates.push {
        name := vName, runtime? := none,
        command := v.command.replace "{repo_root}" cfg.repoRoot,
        argv := rawToks, timeoutMs, env := vEnv
      }
  return .ok gates

/-- Execute pre-expanded `[[verify]]` gates against the candidate working directory, preserving
    Python worktree isolation (`PYTHONPATH`) when needed. Returns all gate outcomes and the name
    of the first failing gate (if any). -/
def runVerifyGates (cfg : Config) (gates : Array ResolvedVerifyGate) (pair : GitRefPair)
    (anchorDir : String) (shareCaches : Bool) :
    IO (Array VerifyOutcome × Option String) := do
  let mut outcomes : Array VerifyOutcome := Array.mkEmpty gates.size
  let mut firstFailed? : Option String := none
  for g in gates do
    let argv ← resolveWorktreeVenvArgv g.argv pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot
    let userEnv := stripSuiteEnv (cfg.env.toArray ++ g.env)
    let needPy ← needsPythonWorktreeEnv cfg argv pair.candRoot pair.candCwd
    let env ←
      if needPy then mergeWorktreePyEnv userEnv pair.candRoot pair.candCwd
      else pure userEnv
    let res ← execTimed argv pair.candCwd g.timeoutMs env scrubSuiteEnvKeys
    let err? := if res.succeeded then none else some res.errSummary
    outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, command := g.command,
                                passed := res.succeeded, wallNs := res.wallNs, error? := err? }
    if !res.succeeded && firstFailed?.isNone then
      firstFailed? := some g.name
  return (outcomes, firstFailed?)

/-- Resolve a relative executable path under `base` to an absolute path while preserving the final
    symlink leaf (so PEP 405 `pyvenv.cfg` lookup still finds the venv root), preventing double
    prefixing when callers spawn children with `cwd := anchorDir`. -/
def resolveRelativeExeAbs? (relExe base : String) : IO (Option String) := do
  let cand := System.FilePath.mk base / relExe
  if !(← isExecutable cand.toString) then return none
  let some parent := cand.parent | return none
  let some leaf := cand.fileName | return none
  let parentReal ← try IO.FS.realPath parent catch _ => return none
  return some (parentReal / leaf).toString

def resolveAnchorVenvArgv (argv : Array String) (anchorDir : String) (useAnchor : Bool) :
    IO (Array String) := do
  if !hasValidExe argv || !argv[0]!.contains '/' || argv[0]!.startsWith "/" then return argv
  let candidates := if useAnchor && anchorDir != "." then [anchorDir, "."] else ["."]
  for base in candidates do
    if let some absExe ← resolveRelativeExeAbs? argv[0]! base then
      return argv.set! 0 absExe
    if let some absExe ← resolveLocalVenvPath? argv[0]! base then
      return argv.set! 0 absExe
  return argv

/-- Run resolved `[[verify]]` gates locally in `cwd` (used for non-git `--base-runtime`/`--cand-runtime`
    comparisons without worktree creation). -/
def runVerifyGatesLocal (cfg : Config) (gates : Array ResolvedVerifyGate)
    (cwd anchorDir : String) : IO (Array VerifyOutcome × Option String) := do
  let mut outcomes : Array VerifyOutcome := Array.mkEmpty gates.size
  let mut firstFailed? : Option String := none
  for g in gates do
    let argv ← resolveAnchorVenvArgv g.argv anchorDir true
    let env := stripSuiteEnv (cfg.env.toArray ++ g.env)
    let res ← execTimed argv cwd g.timeoutMs env scrubSuiteEnvKeys
    let err? := if res.succeeded then none else some res.errSummary
    outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, command := g.command,
                                passed := res.succeeded, wallNs := res.wallNs, error? := err? }
    if !res.succeeded && firstFailed?.isNone then
      firstFailed? := some g.name
  return (outcomes, firstFailed?)

def printVerifyOutcomes (outcomes : Array VerifyOutcome) : IO Unit := do
  for v in outcomes do
    if v.passed then
      IO.println s!"  Verify [{v.name}]: PASS ({fmtMs v.wallNs})"
    else
      let eStr := v.error?.getD "failed"
      IO.println s!"  Verify [{v.name}]: FAIL ({fmtMs v.wallNs}) {eStr}"

def expandBenchmarkCells (cfg : Config) (b : BenchmarkSpec)
    (inputFlag? runtimeFlag? : Option String) (anchorDir : String := ".") :
    IO (Except String (Array CompareCell)) := do
  let rtList : List (Option String) :=
    match runtimeFlag? with
    | some rt => [some rt]
    | none    => if b.runtimes.isEmpty then [none] else b.runtimes.map some
  let mut cells : Array CompareCell := Array.mkEmpty rtList.length
  for rt? in rtList do
    match ← resolveTemplateArgvIO b.command b.scales inputFlag? true rt? runtimeFlag?.isSome cfg.runtimeAliases cfg.repoRoot with
    | .ok (argv, resolvedRt?, resolvedExe?) =>
      let isJit ← detectRuntimeIsJit b.jit resolvedRt? (resolvedExe?.orElse fun _ => argv[0]?) anchorDir
      cells := cells.push {
        benchId? := some b.id, runtime? := resolvedRt?, runtimeExe? := resolvedExe?,
        argv, isJit, isSuite := b.suite, timeoutSeconds := b.timeoutSeconds,
        env := b.env.toArray
      }
    | .error e =>
      let label := match rt? with | some rt => s!"{b.id}@{rt}" | none => b.id
      return .error s!"benchmark '{label}': {e}"
  return .ok cells

end Melpomene.Runtime
