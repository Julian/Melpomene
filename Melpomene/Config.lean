module

import Lake.Toml
import Melpomene.Exec
public import Melpomene.Stats

namespace Melpomene.Config

open Melpomene.Stats Melpomene.Exec

public section

/-- Declarative `uv`-provisioned Python runtime specification (from `[runtimes.<name>]` in
    `melpomene.toml` or inline `uv:<python>`). -/
structure UvRuntimeSpec where
  python           : String
  pythonPreference : Option String := none
  extras           : List String := []
  allExtras        : Bool := false
  groups           : List String := []
  packages         : List String := []
  noDev            : Bool := false
  noDefaultGroups  : Bool := false
  noProject        : Bool := false
  noInstallProject : Bool := false
  offline          : Bool := false
  jit              : Option Bool := none
  deriving Repr, BEq

/-- Declarative non-`uv` command runtime specification (`[runtimes.<name>]` with `exe` and
    optional `args`, `env`, and `jit`), allowing reusable flag/env configurations such as
    `./my-vm --jit off` or `java -XX:+UseZGC`. -/
structure CommandRuntimeSpec where
  exe  : String
  args : List String := []
  env  : List (String × String) := []
  jit  : Option Bool := none
  deriving Repr, BEq

def UvRuntimeSpec.summary (s : UvRuntimeSpec) : String :=
  let exPart :=
    if s.allExtras then "+all-extras"
    else if s.extras.isEmpty then ""
    else s!"+extras({String.intercalate "," (s.extras.toArray.qsort (· < ·)).toList})"
  let grpPart :=
    if s.groups.isEmpty then ""
    else s!"+groups({String.intercalate "," (s.groups.toArray.qsort (· < ·)).toList})"
  let pkgPart :=
    if s.packages.isEmpty then ""
    else s!"+pkgs({String.intercalate "," (s.packages.toArray.qsort (· < ·)).toList})"
  let prefPart := match s.pythonPreference with
    | some p => s!"+pref({p})"
    | none   => ""
  let flags :=
    prefPart ++
    (if s.noDev then "+no-dev" else "") ++
    (if s.noDefaultGroups then "+no-default-groups" else "") ++
    (if s.noProject then "+no-project" else "") ++
    (if s.noInstallProject then "+no-install-project" else "") ++
    (if s.offline then "+offline" else "")
  s!"uv:{s.python}{exPart}{grpPart}{pkgPart}{flags}"

/-- Parse an inline `uv:` runtime spec such as `"uv:3.15"`, `"uv:3.15t"`, `"uv:3.15+gil"`, or
    `"uv:pypy3.12"`. Returns `.ok none` when `raw` does not start with `"uv:"`.
    Extras are configured orthogonally via `[uv]`, `[runtimes.<name>]`, `[benchmarks.matrix]`,
    or CLI `--extra` / `--all-extras` / `--no-extras` flags (never bracketed onto the Python spec). -/
def parseInlineUvRuntimeSpec (raw : String) : Except String (Option UvRuntimeSpec) := do
  let t := raw.trimAscii
  if !t.startsWith "uv:" then return none
  let body := (t.drop 3).trimAscii.copy
  if body.isEmpty then
    throw s!"invalid uv runtime spec '{raw}': missing Python version after 'uv:'"
  if body.contains '\x00' then
    throw s!"invalid uv runtime spec '{raw}': cannot contain NUL"
  if body.contains '[' || body.contains ']' then
    throw s!"invalid uv runtime spec '{raw}': bracketed '[extras]' syntax is not supported; configure extras via '[runtimes.<name>]' / '[benchmarks.matrix]' or pass '--extra <name>' / '--all-extras' / '--no-extras'"
  if body.startsWith "-" || body.any (fun c => c == ' ' || c == '\t' || c == '\n') then
    throw s!"invalid uv runtime spec '{raw}': invalid Python spec '{body}'"
  return some { python := body }

/-- Shared default options for all `uv`-managed runtimes (structured `[runtimes.<name>]`,
    inline `[runtimes] alias = "uv:..."`, and CLI `uv:...`). -/
structure UvDefaults where
  pythonPreference : Option String := none
  extras           : List String := []
  allExtras        : Bool := false
  groups           : List String := []
  packages         : List String := []
  noDev            : Bool := false
  noDefaultGroups  : Bool := false
  noProject        : Bool := false
  noInstallProject : Bool := false
  offline          : Bool := false
  deriving Repr, BEq

def UvRuntimeSpec.applyDefaults (s : UvRuntimeSpec) (d : UvDefaults) :
    Except String UvRuntimeSpec := do
  return {
    s with
    pythonPreference := s.pythonPreference <|> d.pythonPreference
    extras := if s.allExtras || !s.extras.isEmpty then s.extras else d.extras
    allExtras := s.allExtras || (s.extras.isEmpty && d.allExtras)
    groups := if s.groups.isEmpty then d.groups else s.groups
    packages := if s.packages.isEmpty then d.packages else s.packages
    noDev := s.noDev || d.noDev
    noDefaultGroups := s.noDefaultGroups || d.noDefaultGroups
    noProject := s.noProject || d.noProject
    noInstallProject := s.noInstallProject || d.noInstallProject
    offline := s.offline || d.offline
  }

/-- Extras selection used in `[matrix]` / `[benchmarks.matrix]` `extras` axes and CLI
    `--extra` / `--all-extras` / `--no-extras` overrides. -/
structure MatrixExtrasOpt where
  extras    : List String := []
  allExtras : Bool := false
  deriving Repr, BEq

def MatrixExtrasOpt.canonical (e : MatrixExtrasOpt) : MatrixExtrasOpt :=
  if e.allExtras then { extras := [], allExtras := true }
  else
    let sorted := (e.extras.toArray.qsort (· < ·)).foldl (fun acc x =>
      if acc.contains x then acc else acc.push x) #[]
    { extras := sorted.toList, allExtras := false }

def MatrixExtrasOpt.isEmpty (e : MatrixExtrasOpt) : Bool :=
  !e.allExtras && e.extras.isEmpty

def MatrixExtrasOpt.tag (e : MatrixExtrasOpt) : String :=
  let c := e.canonical
  if c.allExtras then "all"
  else if c.extras.isEmpty then "none"
  else String.intercalate "," c.extras

def MatrixExtrasOpt.display (e : MatrixExtrasOpt) : String :=
  s!"extras={e.tag}"

def UvRuntimeSpec.applyExtrasOverride (s : UvRuntimeSpec) (ex : MatrixExtrasOpt) :
    Except String UvRuntimeSpec := do
  let c := ex.canonical
  if s.noProject && !c.isEmpty then
    throw s!"cannot apply {c.display} to '{s.summary}' when 'no_project = true'"
  return { s with extras := c.extras, allExtras := c.allExtras }

/-- Single exclusion rule inside `matrix.exclude = [ { ... }, ... ]`. Every specified field in
    the rule must match a candidate matrix point for that point to be excluded. -/
structure MatrixExcludeRule where
  runtime? : Option String := none
  extras?  : Option MatrixExtrasOpt := none
  args?    : Option String := none
  env      : List (String × String) := []
  vars     : List (String × String) := []
  deriving Repr, BEq

/-- Cartesian-product matrix specification (`[matrix]` or `[benchmarks.matrix]`). -/
structure MatrixSpec where
  runtimes : List String := []
  extras   : List MatrixExtrasOpt := []
  args     : List String := []
  envAxes  : List (String × List String) := []
  varAxes  : List (String × List String) := []
  exclude  : List MatrixExcludeRule := []
  deriving Repr, BEq

/-- One concrete benchmark invocation expanded from `[[benchmarks]]` and its `MatrixSpec`. -/
structure ExpandedBenchPoint where
  displayId      : String
  runtime?       : Option String := none
  extras?        : Option MatrixExtrasOpt := none
  inputOverride? : Option String := none
  varSubsts      : List (String × String) := []
  extraArgs      : String := ""
  env            : List (String × String) := []
  matrixEnv      : List (String × String) := []
  deriving Repr, BEq, Inhabited

/-- Optional per-benchmark statistical/memory objective overrides (`[[benchmarks]]`),
    overriding `[objectives]` defaults while still yielding to explicit CLI flags. -/
structure CellObjectives where
  ropeBps?        : Option Nat := none
  regBps?         : Option Nat := none
  layoutFloorBps? : Option Nat := none
  maxMemRegBps?   : Option Nat := none
  memFloorBytes?  : Option Nat := none
  deriving Repr, BEq, Inhabited

structure BenchmarkSpec where
  id                  : String
  command             : String
  default             : Bool := true
  scales              : List String := []
  runtimes            : List String := []
  matrix?             : Option MatrixSpec := none
  jit                 : Option Bool := none
  suite               : Bool := false
  seedEnv?            : Option (List String) := none
  timeoutSeconds      : Option Nat := none
  minStackMb          : Option Nat := none
  blocks              : Option Nat := none
  metric              : Option CompareMetric := none
  buildCmd?           : Option (Option String) := none
  buildTimeoutSeconds : Option Nat := none
  sharePaths          : List String := []
  ownedPrefixes?      : Option (List String) := none
  ropeBps?            : Option Nat := none
  regBps?             : Option Nat := none
  layoutFloorBps?     : Option Nat := none
  maxMemRegBps?       : Option Nat := none
  memFloorBytes?      : Option Nat := none
  env                 : List (String × String) := []
  deriving Repr, BEq

def BenchmarkSpec.cellObjectives (b : BenchmarkSpec) : CellObjectives := {
  ropeBps? := b.ropeBps?
  regBps? := b.regBps?
  layoutFloorBps? := b.layoutFloorBps?
  maxMemRegBps? := b.maxMemRegBps?
  memFloorBytes? := b.memFloorBytes?
}

structure VerifySpec where
  name           : Option String := none
  command        : String
  benchmarks     : List String := []
  timeoutSeconds : Option Nat := none
  minStackMb     : Option Nat := none
  env            : List (String × String) := []
  deriving Repr, BEq

/-- True when a runtime name/path refers to a JIT runtime (e.g. `pypy3`, `graalpy`, `node`,
    `java`, `luajit`, `julia`), requiring a higher minimum block count (`≥ 32`)
    to stabilize across-invocation JIT variance. -/
def runtimeLooksLikeJit (rt : String) : Bool :=
  let trimmed := rt.trimAscii.copy
  let base := ((System.FilePath.mk trimmed).fileName.getD trimmed).toLower
  let hasVerOrExact (pfx : String) : Bool :=
    base == pfx ||
    (base.startsWith pfx &&
      match (base.drop pfx.length).front? with
      | some c => c.isDigit || c == '.' || c == '-'
      | none   => false)
  base.startsWith "pypy" || base.startsWith "graalpy" || base.startsWith "jython" ||
  base == "nodejs" || hasVerOrExact "node" || base == "bun" || base == "deno" ||
  hasVerOrExact "java" || hasVerOrExact "luajit" || hasVerOrExact "julia"

structure Config where
  language            : String := "unknown"
  repoRoot            : String := ""
  buildCmd            : Option String := none
  buildTimeoutSeconds : Option Nat := none
  shareCaches         : Bool := true
  warmWorktrees       : Bool := false
  sharePaths          : List String := []
  ownedPrefixes       : List String := []
  uvDefaults          : UvDefaults := {}
  vars                : List (String × String) := []
  matrix?             : Option MatrixSpec := none
  runtimeAliases      : List (String × String) := []
  uvRuntimes          : List (String × UvRuntimeSpec) := []
  cmdRuntimes         : List (String × CommandRuntimeSpec) := []
  env                 : List (String × String) := []
  benchmarks          : List BenchmarkSpec := []
  verify              : List VerifySpec := []
  minStackMb          : Option Nat := none
  metric              : CompareMetric := .wall
  ropeBps             : Nat := 100
  regBps              : Nat := 200
  layoutFloorBps      : Nat := 0
  maxMemRegBps        : Nat := 2500
  memFloorBytes       : Nat := 0
  blocks              : Nat := 32
  deriving Repr, BEq

def Config.effectiveBuildCmd (cfg : Config) (bench? : Option BenchmarkSpec := none) : Option String :=
  match bench?.bind (·.buildCmd?) with
  | some ov => ov
  | none    => cfg.buildCmd

def Config.effectiveBuildTimeoutMs (cfg : Config) (bench? : Option BenchmarkSpec := none) : Nat :=
  let secs? := bench?.bind (·.buildTimeoutSeconds) <|> cfg.buildTimeoutSeconds
  (secs?.getD 300) * 1000

def Config.effectiveRopeBps (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliRopeBps? : Option Nat := none) : Nat :=
  (cliRopeBps? <|> bench?.bind (·.ropeBps?)).getD cfg.ropeBps

def Config.effectiveRegBps (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliRegBps? : Option Nat := none) : Nat :=
  (cliRegBps? <|> bench?.bind (·.regBps?)).getD cfg.regBps

def Config.effectiveLayoutFloorBps (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliFloorBps? : Option Nat := none) : Nat :=
  (cliFloorBps? <|> bench?.bind (·.layoutFloorBps?)).getD cfg.layoutFloorBps

def Config.effectiveMaxMemRegBps (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliMaxMemBps? : Option Nat := none) : Nat :=
  (cliMaxMemBps? <|> bench?.bind (·.maxMemRegBps?)).getD cfg.maxMemRegBps

def Config.effectiveMemFloorBytes (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliMemFloorBytes? : Option Nat := none) : Nat :=
  (cliMemFloorBytes? <|> bench?.bind (·.memFloorBytes?)).getD cfg.memFloorBytes

def Config.effectiveOwnedPrefixes (cfg : Config) (bench? : Option BenchmarkSpec := none) : List String :=
  (bench?.bind (·.ownedPrefixes?)).getD cfg.ownedPrefixes

def Config.effectiveSharePaths (cfg : Config) (extraLists : List (List String) := []) : List String := Id.run do
  let mut out : Array String := #[]
  for p in cfg.sharePaths do
    if !out.contains p then out := out.push p
  for xs in extraLists do
    for p in xs do
      if !out.contains p then out := out.push p
  return out.toList

/-- Benchmarks included by default in `--all` runs (entries with `default = true`). -/
def Config.defaultBenchmarks (cfg : Config) : List BenchmarkSpec :=
  cfg.benchmarks.filter (·.default)

/-- Default single benchmark when neither `--bench` nor `--cmd` is specified: returns the first
    benchmark with `default = true`, or `none` when no default benchmark exists (including when
    all benchmarks are opt-in `default = false`). -/
def Config.primaryBenchmark? (cfg : Config) : Option BenchmarkSpec :=
  cfg.benchmarks.find? (·.default)

def Config.effectiveMinStackBytes (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliMb? : Option Nat := none) : Nat :=
  let mb? := cliMb? <|> bench?.bind (·.minStackMb) <|> cfg.minStackMb
  (mb?.map (· * 1024 * 1024)).getD 0

def Config.effectiveVerifyMinStackBytes (cfg : Config) (v : VerifySpec)
    (cliMb? : Option Nat := none) : Nat :=
  let mb? := cliMb? <|> v.minStackMb <|> cfg.minStackMb
  (mb?.map (· * 1024 * 1024)).getD 0

/-- Resolve the effective `(blocks, isExplicit)` for a benchmark cell (`CLI --blocks > [[benchmarks]].blocks > [objectives].blocks`).
    `isExplicit` is `true` only when CLI `--blocks` or per-benchmark `[[benchmarks]].blocks` was explicitly specified,
    preserving the safe JIT default floor when only global `[objectives].blocks` applies. -/
def Config.effectiveBlocks (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliBlocks? : Option Nat := none) : Nat × Bool :=
  match cliBlocks? <|> bench?.bind (·.blocks) with
  | some n => (n, true)
  | none   => (cfg.blocks, false)

/-- Resolve the effective primary comparison metric (`CLI > benchmark > [objectives].metric`).
    Suite targets default to `.wall` rather than inheriting `[objectives].metric` (which is
    documented as the primary non-suite comparison metric), so explicit CLI `--metric` or
    per-benchmark `metric` on a suite still fail closed while mixed configs work cleanly. -/
def Config.effectiveMetric (cfg : Config) (bench? : Option BenchmarkSpec := none)
    (cliMetric? : Option CompareMetric := none) (isSuite : Bool := false) : CompareMetric :=
  let suiteTarget := isSuite || (bench?.map (·.suite) |>.getD false)
  (cliMetric? <|> bench?.bind (·.metric)).getD (if suiteTarget then .wall else cfg.metric)

def Config.lookupUvRuntime (cfg : Config) (name : String) : Option UvRuntimeSpec :=
  cfg.uvRuntimes.find? (·.1 == name) |>.map Prod.snd

def Config.lookupCmdRuntime (cfg : Config) (name : String) : Option CommandRuntimeSpec :=
  cfg.cmdRuntimes.find? (·.1 == name) |>.map Prod.snd

/-- Merge benchmark default `env`, optional runtime `env`, and matrix cell `env` with precedence
    `b.env < rtEnv < pt.matrixEnv` (and top-level `[env]` sits below `b.env`, CLI `--base-env`/
    `--cand-env` sits above everything). -/
def ExpandedBenchPoint.mergeRuntimeEnv (b : BenchmarkSpec) (pt : ExpandedBenchPoint)
    (rtEnv : List (String × String)) : List (String × String) :=
  if rtEnv.isEmpty then pt.env else b.env ++ rtEnv ++ pt.matrixEnv

end

/-- If `chars[i]` starts a non-empty `{name}` placeholder not immediately preceded by `$`
    (leaving POSIX shell `${name}` syntax untouched), return `some (name, closeIdx)`. -/
def matchPlaceholderAt (chars : Array Char) (i : Nat) : Option (String × Nat) :=
  if i >= chars.size || chars[i]! != '{' || (i > 0 && chars[i - 1]! == '$') then none
  else Id.run do
    let n := chars.size
    let mut j := i + 1
    while j < n && chars[j]! != '}' && chars[j]! != '{' do
      j := j + 1
    if j < n && chars[j]! == '}' && j > i + 1 then
      return some (String.ofList ((chars.extract (i + 1) j).toList), j)
    return none

/-- True when `s` contains `{name}` not immediately preceded by `$` (leaving POSIX shell `${name}`
    references untouched). -/
public def containsPlaceholder (s name : String) : Bool := Id.run do
  if name.isEmpty || !s.contains '{' then return false
  let chars := s.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  while i < n do
    match matchPlaceholderAt chars i with
    | some (key, j) =>
      if key == name then return true
      i := j + 1
    | none =>
      i := i + 1
  return false

/-- Effective matrix for benchmark `b`: uses `b.matrix?` (inheriting only `topM.runtimes` from
    top-level `[matrix]` when `b.matrix?` omits `runtime`, `b.runtimes` is empty, and `b.command`
    uses `{runtime}`; other top-level axes and `exclude` rules are not merged), or inherits
    top-level `cfg.matrix?` in full when `b` defines neither `matrix` nor `runtimes` and satisfies
    the matrix's placeholders. -/
public def Config.effectiveMatrixFor (cfg : Config) (b : BenchmarkSpec) : Option MatrixSpec :=
  match b.matrix? with
  | some m =>
    if m.runtimes.isEmpty && b.runtimes.isEmpty && containsPlaceholder b.command "runtime" then
      match cfg.matrix? with
      | some topM =>
        if !topM.runtimes.isEmpty then some { m with runtimes := topM.runtimes }
        else some m
      | none => some m
    else some m
  | none   =>
    if !b.runtimes.isEmpty then none
    else match cfg.matrix? with
      | none => none
      | some m =>
        let rtOk := m.runtimes.isEmpty || containsPlaceholder b.command "runtime"
        let varsOk := m.varAxes.all fun (k, _) => containsPlaceholder b.command k
        if rtOk && varsOk then some m else none

/-- True when `m` has at least one multi-valued axis (optionally ignoring `runtime` or `extras`
    when replaced by CLI pair flags). -/
public def MatrixSpec.hasMultiValuedAxis (m : MatrixSpec)
    (ignoreRuntimes : Bool := false) (ignoreExtras : Bool := false) : Bool :=
  (!ignoreRuntimes && m.runtimes.length > 1) ||
  (!ignoreExtras && m.extras.length > 1) ||
  m.args.length > 1 ||
  m.varAxes.any (fun (_, vs) => vs.length > 1) ||
  m.envAxes.any (fun (_, vs) => vs.length > 1)

/-- True when benchmark `b` expands over a multi-cell matrix (either via its effective `MatrixSpec`
    or multiple `runtimes`), accounting for axes replaced by CLI pair flags. Single-cell
    benchmarks inheriting a 1-element top-level `[matrix]` return `false`. -/
public def Config.hasMultiCellMatrix (cfg : Config) (b : BenchmarkSpec)
    (ignoreRuntimes : Bool := false) (ignoreExtras : Bool := false) : Bool :=
  match cfg.effectiveMatrixFor b with
  | some m =>
    m.hasMultiValuedAxis ignoreRuntimes ignoreExtras ||
    (!ignoreRuntimes && m.runtimes.isEmpty && b.runtimes.length > 1)
  | none =>
    !ignoreRuntimes && b.runtimes.length > 1

/-- Single-pass simultaneous substitution of `{name}` placeholders using `bindings` (last-wins).
    Never re-scans substituted values (preventing placeholder injection between `repo_root`,
    `[vars]`, `{runtime}`, `{input}`, and matrix `{var}` axes), skips `${name}` (shell syntax),
    and leaves unknown or malformed `{...}` substrings literal. -/
public def expandBracedPlaceholders (s : String) (bindings : List (String × String)) : String := Id.run do
  if bindings.isEmpty || !s.contains '{' then return s
  let rev := bindings.reverse
  let lookup (k : String) : Option String :=
    rev.find? (·.1 == k) |>.map Prod.snd
  let chars := s.toList.toArray
  let n := chars.size
  let mut out : String := ""
  let mut i : Nat := 0
  while i < n do
    match matchPlaceholderAt chars i with
    | some (key, j) =>
      match lookup key with
      | some v =>
        out := out ++ v
        i := j + 1
      | none =>
        out := out.push '{'
        i := i + 1
    | none =>
      out := out.push chars[i]!
      i := i + 1
  return out

def rtHasDefaultExtras (cfg : Config) (rt : String) : Bool :=
  match cfg.lookupUvRuntime rt with
  | some spec => spec.allExtras || !spec.extras.isEmpty
  | none      => rt.startsWith "uv:" && (cfg.uvDefaults.allExtras || !cfg.uvDefaults.extras.isEmpty)

public def matrixRuleMatches (rule : MatrixExcludeRule) (rt? : Option String)
    (ex? : Option MatrixExtrasOpt) (args? : Option String)
    (envKvs varsKvs : List (String × String)) : Bool :=
  let rtOk := match rule.runtime? with | none => true | some r => rt? == some r
  let exOk := match rule.extras? with
    | none   => true
    | some e => ex?.map MatrixExtrasOpt.canonical == some e.canonical
  let argsOk := match rule.args? with | none => true | some a => args? == some a
  let envOk := rule.env.all fun (k, v) => envKvs.any fun (ek, ev) => ek == k && ev == v
  let varOk := rule.vars.all fun (k, v) => varsKvs.any fun (vk, vv) => vk == k && vv == v
  rtOk && exOk && argsOk && envOk && varOk

def matrixRuleExcluded (rules : List MatrixExcludeRule)
    (explicitRt explicitEx explicitInp : Bool)
    (rt? : Option String) (ex? : Option MatrixExtrasOpt) (arg? : Option String)
    (envRow vars : List (String × String)) : Bool :=
  rules.any fun rule =>
    let varsForcedByCli := rule.vars.all fun (k, _) => k == "input" && explicitInp
    let ruleForcedByCli :=
      rule.args?.isNone && rule.env.isEmpty && varsForcedByCli &&
      (rule.runtime?.isNone || explicitRt) &&
      (rule.extras?.isNone || explicitEx)
    if ruleForcedByCli then false
    else matrixRuleMatches rule rt? ex? arg? envRow vars

def boundedProdAxes (axes : List (String × List String)) (cap : Nat) :
    Except String (List (List (String × String))) := do
  let mut rows : List (List (String × String)) := [[]]
  for (k, vs) in axes.reverse do
    if rows.length * vs.length > cap then
      throw "matrix expansion exceeds maximum of 256 cells"
    rows := vs.flatMap fun v => rows.map fun row => (k, v) :: row
  return rows

def expandMatrixCore (b : BenchmarkSpec) (mat : MatrixSpec)
    (rtAxis : List (Option String)) (exAxis : List (Option MatrixExtrasOpt))
    (inputFlag? : Option String) (ignoreInputAxis allowEmpty : Bool)
    (isExcluded : Option String → Option MatrixExtrasOpt → Option String →
      List (String × String) → List (String × String) → Bool)
    (hasDefaultExtras : Option String → Bool) : Except String (Array ExpandedBenchPoint) := do
  let argsAxis : List (Option String) :=
    if mat.args.isEmpty then [none] else mat.args.map some
  let effVarAxes : List (String × List String) :=
    (if ignoreInputAxis then mat.varAxes.filter (fun (k, _) => k != "input") else mat.varAxes).map fun (k, vs) =>
      if k == "input" then
        match inputFlag? with
        | some inp => (k, [inp])
        | none     => (k, vs)
      else (k, vs)
  let rawPreCap := if mat.exclude.isEmpty then 256 else 4096
  let varCombos ← match boundedProdAxes effVarAxes rawPreCap with
    | .ok xs   => pure xs
    | .error e => throw s!"benchmark '{b.id}': {e}"
  let envCombos ← match boundedProdAxes mat.envAxes rawPreCap with
    | .ok xs   => pure xs
    | .error e => throw s!"benchmark '{b.id}': {e}"
  let rawTotal := rtAxis.length * exAxis.length * argsAxis.length * varCombos.length * envCombos.length
  if mat.exclude.isEmpty && rawTotal > 256 then
    throw s!"benchmark '{b.id}': matrix expansion exceeds maximum of 256 cells"
  let mut out : Array ExpandedBenchPoint := #[]
  for rt? in rtAxis do
    for ex? in exAxis do
      for arg? in argsAxis do
        for vars in varCombos do
          for envRow in envCombos do
            if isExcluded rt? ex? arg? envRow vars then
              continue
            if out.size >= 256 then
              throw s!"benchmark '{b.id}': matrix expansion exceeds maximum of 256 cells"
            let mut tags : Array String := #[]
            if let some ex := ex? then
              if !mat.extras.isEmpty && (!ex.isEmpty || hasDefaultExtras rt?) then
                tags := tags.push s!"extras={ex.tag}"
            for (k, v) in vars do tags := tags.push s!"{k}={v}"
            for (k, v) in envRow do tags := tags.push s!"{k}={v}"
            if let some a := arg? then
              let trimmed := a.trimAscii
              if !trimmed.isEmpty then tags := tags.push s!"args={trimmed.copy}"
            let displayId :=
              if tags.isEmpty then b.id
              else s!"{b.id}[{String.intercalate "," tags.toList}]"
            let mut inputOv? := if ignoreInputAxis then none else inputFlag?
            let mut substs : Array (String × String) := #[]
            for (k, v) in vars do
              if k == "input" then inputOv? := some v
              else substs := substs.push (k, v)
            out := out.push {
              displayId
              runtime? := rt?
              extras? := ex?
              inputOverride? := inputOv?
              varSubsts := substs.toList
              extraArgs := arg?.getD ""
              env := b.env ++ envRow
              matrixEnv := envRow
            }
  if out.isEmpty && !allowEmpty then
    throw s!"benchmark '{b.id}': matrix produced 0 cells after exclusions"
  return out

/-- Expand `b` (combining `b.runtimes`, `[benchmarks.matrix]` / `[matrix]`, and CLI `--runtime` /
    `--extra` / `--all-extras` / `--no-extras` / `--input` overrides) into concrete
    `ExpandedBenchPoint`s. Explicit `--runtime` and `--extra` flags constrain their respective
    orthogonal axes; an `exclude` rule is bypassed only when every axis it constrains was
    explicitly forced on the CLI, while compound exclusions involving remaining axes still apply. -/
public def expandBenchmarkMatrix (cfg : Config) (b : BenchmarkSpec)
    (inputFlag? runtimeFlag? : Option String)
    (extrasFlag? : Option MatrixExtrasOpt := none)
    (ignoreExtrasAxis : Bool := false)
    (ignoreInputAxis : Bool := false) : Except String (Array ExpandedBenchPoint) := do
  match cfg.effectiveMatrixFor b with
  | none =>
    let rtList : List (Option String) :=
      match runtimeFlag? with
      | some rt => [some rt]
      | none    => if b.runtimes.isEmpty then [none] else b.runtimes.map some
    let ex? := extrasFlag?.map MatrixExtrasOpt.canonical
    return rtList.toArray.map fun rt? => {
      displayId := b.id, runtime? := rt?, extras? := ex?, inputOverride? := inputFlag?, env := b.env
    }
  | some mat =>
    let rtAxis : List (Option String) :=
      match runtimeFlag? with
      | some rt => [some rt]
      | none =>
        let rts := if !mat.runtimes.isEmpty then mat.runtimes else b.runtimes
        if rts.isEmpty then [none] else rts.map some
    let exAxis : List (Option MatrixExtrasOpt) :=
      if ignoreExtrasAxis then [none]
      else match extrasFlag? with
        | some ex => [some ex.canonical]
        | none    => if mat.extras.isEmpty then [none] else mat.extras.map (some ·.canonical)
    expandMatrixCore b mat rtAxis exAxis inputFlag? ignoreInputAxis (allowEmpty := false)
      (matrixRuleExcluded mat.exclude runtimeFlag?.isSome extrasFlag?.isSome inputFlag?.isSome)
      (fun rt? => match rt? with | some baseRt => rtHasDefaultExtras cfg baseRt | none => false)

/-- Expand `b` symmetrically for a local runtime/extras A/B comparison (`baseRt` vs `candRt`).
    Applies `matrix.exclude` identically to both sides (bypassing a rule only when every axis
    constrained by that rule was explicitly forced on the CLI), expands `matrix.extras`
    symmetrically when `ignoreExtrasAxis = false` (e.g. two `uv` runtimes with no CLI extras
    overrides), and fails closed on empty results unless `allowEmpty = true` (used by `--all`
    to skip fully-excluded benchmarks symmetrically). -/
public def expandBenchmarkMatrixPair (cfg : Config) (b : BenchmarkSpec)
    (baseRt candRt : String) (inputFlag? : Option String)
    (baseExtrasFlag? candExtrasFlag? : Option MatrixExtrasOpt := none)
    (ignoreExtrasAxis : Bool := false) (allowEmpty : Bool := false) :
    Except String (Array ExpandedBenchPoint) := do
  match cfg.effectiveMatrixFor b with
  | none =>
    return #[{
      displayId := b.id, runtime? := none, extras? := none,
      inputOverride? := inputFlag?, env := b.env, matrixEnv := []
    }]
  | some mat =>
    let exAxis : List (Option MatrixExtrasOpt) :=
      if ignoreExtrasAxis || mat.extras.isEmpty then [none]
      else mat.extras.map (some ·.canonical)
    let explicitInp := inputFlag?.isSome
    let pairExcluded (_ : Option String) (ex? : Option MatrixExtrasOpt) (arg? : Option String)
        (envRow vars : List (String × String)) : Bool :=
      let (effBaseEx?, effCandEx?, expBaseEx, expCandEx) :=
        if ignoreExtrasAxis then
          (baseExtrasFlag?.map MatrixExtrasOpt.canonical,
           candExtrasFlag?.map MatrixExtrasOpt.canonical,
           baseExtrasFlag?.isSome, candExtrasFlag?.isSome)
        else
          (ex?, ex?, false, false)
      matrixRuleExcluded mat.exclude true expBaseEx explicitInp (some baseRt) effBaseEx? arg? envRow vars ||
      matrixRuleExcluded mat.exclude true expCandEx explicitInp (some candRt) effCandEx? arg? envRow vars
    let hasDefEx := rtHasDefaultExtras cfg baseRt || rtHasDefaultExtras cfg candRt
    expandMatrixCore b mat [none] exAxis inputFlag? (ignoreInputAxis := false) allowEmpty
      pairExcluded (fun _ => hasDefEx)

open Lean Lake.Toml

def tblGet (t : Table) (k : String) : Option Value :=
  t.find? (Name.mkSimple k)

def asStr? : Value → Option String
  | .string _ s => some s | _ => none

def asNat? : Value → Option Nat
  | .integer _ n => if n >= 0 then some n.toNat else none | _ => none

def maxPercentValue : Nat := 1000000000000

partial def syntaxAtomText : Syntax → String
  | .atom _ val    => val
  | .node _ _ args => args.foldl (fun acc a => acc ++ syntaxAtomText a) ""
  | _              => ""

/-- Parse a non-negative decimal percentage string (e.g. `"0.5"`, `"1.235"`, `"3"`) to basis
    points (`50`, `124`, `300`) using exact decimal round-half-up (never truncating). Rejects
    empty strings, signs/negatives, trailing characters, malformed decimals, and values above
    `1e12` percent (`1e14` bps, strictly below `2^53`). -/
public def parsePercentToBps (s : String) : Option Nat :=
  let t := s.trimAscii.copy
  if t.isEmpty then none
  else match t.splitOn "." with
    | [whole] =>
      if whole.isEmpty || !whole.all Char.isDigit then none
      else match whole.toNat? with
        | some w => if w <= maxPercentValue then some (w * 100) else none
        | none   => none
    | [whole, frac] =>
      if whole.isEmpty || !whole.all Char.isDigit || frac.isEmpty || !frac.all Char.isDigit then none
      else match whole.toNat? with
        | none => none
        | some w =>
          if w > maxPercentValue then none
          else if w == maxPercentValue && frac.any (· != '0') then none
          else
            let (d1, d2, roundUp) := match frac.toList with
              | [c1]                => (c1.toNat - '0'.toNat, 0, 0)
              | [c1, c2]            => (c1.toNat - '0'.toNat, c2.toNat - '0'.toNat, 0)
              | c1 :: c2 :: c3 :: _ =>
                (c1.toNat - '0'.toNat, c2.toNat - '0'.toNat, if c3 >= '5' then 1 else 0)
              | []                  => (0, 0, 0)
            some (w * 100 + d1 * 10 + d2 + roundUp)
    | _ => none

def asBps? : Value → Option Nat
  | .float ref f =>
    let raw := (syntaxAtomText ref).trimAscii.copy.replace "_" ""
    if raw.startsWith "-" then
      none
    else if !raw.isEmpty && !raw.contains 'e' && !raw.contains 'E' then
      let unsigned := if raw.startsWith "+" then (raw.drop 1).copy else raw
      parsePercentToBps unsigned
    else if !f.isNaN && !f.isInf && f >= 0.0 && f <= Float.ofNat maxPercentValue then
      some (Float.floor (f * 100.0 + 0.5)).toUInt64.toNat
    else
      none
  | .integer ref n =>
    let raw := (syntaxAtomText ref).trimAscii.copy
    if raw.startsWith "-" then none
    else if n >= 0 && n.toNat <= maxPercentValue then some (n.toNat * 100) else none
  | _ => none

def asMbToBytes? : Value → Option Nat
  | .float _ f   =>
    if !f.isNaN && !f.isInf && f >= 0.0 && f <= 1.0e9 then
      some (f * 1048576.0 + 0.5).toUInt64.toNat
    else none
  | .integer _ n =>
    if n >= 0 && n.toNat <= 1000000000 then some (n.toNat * 1048576) else none
  | _            => none

def checkAllowedKeys (fileName ctx : String) (tbl : Table) (allowed : List String) :
    Except String Unit := do
  for (rawKey, _) in tbl.items do
    let k := match rawKey with
      | .str .anonymous s => s
      | other             => toString other
    if !allowed.contains k then
      throw s!"{fileName}: unknown key '{k}' in {ctx} (allowed: {String.intercalate ", " allowed})"

def parseStrListStrict (fileName fieldName : String) (v : Value) : Except String (List String) := do
  let .array _ xs := v
    | throw s!"{fileName}: '{fieldName}' must be an array of strings"
  let mut out : Array String := Array.emptyWithCapacity xs.size
  for x in xs do
    let some s := asStr? x
      | throw s!"{fileName}: '{fieldName}' elements must be strings"
    let trimmed := s.trimAscii.copy
    if trimmed.isEmpty then
      throw s!"{fileName}: '{fieldName}' cannot contain empty strings"
    if trimmed.contains '\x00' then
      throw s!"{fileName}: '{fieldName}' cannot contain NUL"
    out := out.push trimmed
  return out.toList

def parseScaleListStrict (fileName fieldName : String) (v : Value) : Except String (List String) := do
  let .array _ xs := v
    | throw s!"{fileName}: '{fieldName}' must be an array of strings or non-negative integers"
  let mut out : Array String := Array.emptyWithCapacity xs.size
  for x in xs do
    match x with
    | .string _ s  =>
      let trimmed := s.trimAscii.copy
      if trimmed.isEmpty then
        throw s!"{fileName}: '{fieldName}' cannot contain empty strings"
      out := out.push trimmed
    | .integer _ n =>
      if n >= 0 then out := out.push (toString n)
      else throw s!"{fileName}: '{fieldName}' integers must be non-negative"
    | _ => throw s!"{fileName}: '{fieldName}' elements must be strings or non-negative integers"
  return out.toList

def parseBpsField (fileName fieldName : String) (tbl : Table) (key : String) (default : Nat) :
    Except String Nat := do
  match tblGet tbl key with
  | none   => return default
  | some v =>
    match asBps? v with
    | some bps => return bps
    | none     => throw s!"{fileName}: '{fieldName}.{key}' must be a non-negative number"

def parseMbToBytesField (fileName fieldName : String) (tbl : Table) (key : String) (default : Nat) :
    Except String Nat := do
  match tblGet tbl key with
  | none   => return default
  | some v =>
    match asMbToBytes? v with
    | some bytes => return bytes
    | none       => throw s!"{fileName}: '{fieldName}.{key}' must be a non-negative number (MiB)"

def asTable? : Value → Option Table
  | .table _ t => some t | _ => none

/-- User-configurable `MEL_SUITE_*` tuning variables honored by Melpomene's suite runner.
    All other `MEL_SUITE_*` variables and `MEL_TIMING_FD` are reserved for Melpomene's internal
    worker and timing-pipe protocols. -/
public def userConfigurableSuiteEnvVars : List String :=
  ["MEL_SUITE_SEED", "MEL_SUITE_TARGET_MS", "MEL_SUITE_WARMUP_MS"]

/-- Return `some reason` when `key` is a Melpomene-managed environment variable that users must
    not set.
    - `allowSuiteTuning := true` (default; manifest benchmark/runtime/matrix env tables `[env]`,
      `[benchmarks.env]`, `[runtimes.<name>.env]`, `[matrix.env]`, `[benchmarks.matrix.env]`):
      permits the documented user-tunable suite keys (`MEL_SUITE_SEED`, `MEL_SUITE_TARGET_MS`,
      `MEL_SUITE_WARMUP_MS`) and rejects `MEL_TIMING_FD` plus all other `MEL_SUITE_*` keys.
    - `allowSuiteTuning := false` (`[[verify]].env`, `seed_env`, and asymmetric CLI side overrides
      `--base-env`/`--cand-env`): rejects `MEL_TIMING_FD` and all `MEL_SUITE_*` keys unconditionally. -/
public def disallowedUserEnvVar? (key : String) (allowSuiteTuning : Bool := true) : Option String :=
  if key == "MEL_TIMING_FD" then
    some s!"cannot set Melpomene-managed key '{key}'"
  else if key.startsWith "MEL_SUITE_" &&
      (!allowSuiteTuning || !userConfigurableSuiteEnvVars.contains key) then
    if allowSuiteTuning then
      some s!"cannot set Melpomene-managed key '{key}' (user-configurable MEL_SUITE_* keys: {String.intercalate ", " userConfigurableSuiteEnvVars})"
    else
      some s!"cannot set Melpomene-managed key '{key}'"
  else
    none

/-- Validate that a user-specified environment variable `key` is not reserved by Melpomene. -/
public def checkUserEnvKey (ctx key : String) (allowSuiteTuning : Bool := true) : Except String Unit :=
  match disallowedUserEnvVar? key allowSuiteTuning with
  | some reason => .error s!"{ctx}: {reason}"
  | none        => .ok ()

def parseStringTable (fileName sectionName : String) (v : Value)
    (allowEmptyVal : Bool := true) (isEnv : Bool := false)
    (allowSuiteTuning : Bool := true) :
    Except String (List (String × String)) := do
  let some tbl := asTable? v
    | throw s!"{fileName}: '{sectionName}' must be a table of strings"
  let mut out : Array (String × String) := Array.emptyWithCapacity tbl.items.size
  for (rawKey, val) in tbl.items do
    let keyStr ← match rawKey with
      | .str .anonymous s => pure s
      | _                 => throw s!"{fileName}: '{sectionName}' keys must be simple strings (quote keys containing dots)"
    let k := keyStr.trimAscii.copy
    if k.isEmpty then
      throw s!"{fileName}: '{sectionName}' keys must be non-empty"
    if k.contains '\x00' then
      throw s!"{fileName}: '{sectionName}' key '{k}' cannot contain NUL"
    if isEnv then
      if k.contains '=' then
        throw s!"{fileName}: '{sectionName}' key '{k}' cannot contain '='"
      checkUserEnvKey s!"{fileName}: '{sectionName}'" k allowSuiteTuning
    if out.any (·.1 == k) then
      throw s!"{fileName}: '{sectionName}' has duplicate key '{k}'"
    let s ← match val with
      | .string _ str => pure str
      | .table _ _    => throw s!"{fileName}: '{sectionName}.{k}' must be a string (quote keys containing dots)"
      | _             => throw s!"{fileName}: '{sectionName}.{k}' must be a string"
    if s.contains '\x00' then
      throw s!"{fileName}: '{sectionName}.{k}' cannot contain NUL"
    let storedVal := if allowEmptyVal then s else s.trimAscii.copy
    if !allowEmptyVal && storedVal.isEmpty then
      throw s!"{fileName}: '{sectionName}.{k}' must be a non-empty string"
    out := out.push (k, storedVal)
  return out.toList

def isEnvVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    (c.isAlpha || c == '_') && rest.all (fun x => x.isAlphanum || x == '_')

def reservedVarNames : List String :=
  ["runtime", "runtime_exe", "runtimes", "input", "repo_root", "harness_root", "extras", "args", "env", "exclude"]

def parseVarsTable (fileName : String) (v : Value) : Except String (List (String × String)) := do
  let kvs ← parseStringTable fileName "vars" v (allowEmptyVal := true) (isEnv := false)
  for (k, _) in kvs do
    if !isEnvVarName k then
      throw s!"{fileName}: 'vars.{k}' must be a valid identifier ([A-Za-z_][A-Za-z0-9_]*)"
    if reservedVarNames.contains k then
      throw s!"{fileName}: 'vars' cannot define reserved placeholder name '{k}'"
  return kvs

def parseUvArgListStrict (fileName fieldName : String) (v : Value) : Except String (List String) := do
  let xs ← parseStrListStrict fileName fieldName v
  let mut out : Array String := Array.emptyWithCapacity xs.length
  for s in xs do
    if s.startsWith "-" then
      throw s!"{fileName}: '{fieldName}' entry '{s}' cannot start with '-'"
    if !out.contains s then out := out.push s
  return out.toList

def validPythonPreferences : List String := [
  "only-managed", "managed", "system", "only-system"
]

def hasWhitespace (s : String) : Bool :=
  s.any fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

def validateUvPythonSpec (fileName ctx py : String) : Except String String := do
  let t := py.trimAscii.copy
  if t.isEmpty || t.contains '\x00' || t.startsWith "-" || hasWhitespace t then
    throw s!"{fileName}: {ctx} 'python' must be a non-empty Python version/spec (no whitespace/NUL, not starting with '-')"
  return t

def validateUvPackageEntry (fileName ctx pkg : String) : Except String String := do
  let t := pkg.trimAscii.copy
  if t.isEmpty || t.contains '\x00' || t.startsWith "-" then
    throw s!"{fileName}: {ctx} package entry '{t}' must be non-empty (no NUL, not starting with '-')"
  return t

def validateUvArgEntry (fileName ctx field entry : String) : Except String String := do
  let t := entry.trimAscii.copy
  if t.isEmpty || t.contains '\x00' || t.startsWith "-" || hasWhitespace t then
    throw s!"{fileName}: {ctx} '{field}' entry '{t}' must be non-empty (no whitespace/NUL, not starting with '-')"
  return t

def validateUvPythonPreference (fileName ctx rawPref : String) : Except String String := do
  let pref := rawPref.trimAscii.copy
  if !validPythonPreferences.contains pref then
    throw s!"{fileName}: '{ctx}.python_preference' must be one of {String.intercalate ", " validPythonPreferences} (got '{pref}')"
  return pref

def parseOptBoolField (fileName ctx : String) (tbl : Table) (key : String) (default : Bool) :
    Except String Bool :=
  match tblGet tbl key with
  | none                => .ok default
  | some (.boolean _ b) => .ok b
  | some _              => .error s!"{fileName}: '{ctx}.{key}' must be a boolean"

def uvCommonAllowedKeys : List String := [
  "python_preference", "extras", "all_extras", "groups", "packages",
  "no_dev", "no_default_groups", "no_project", "no_install_project", "offline"
]

def parseUvCommonFields (fileName ctx fieldPrefix : String) (tbl : Table)
    (d : UvDefaults := {}) : Except String UvDefaults := do
  let pythonPreference ← match tblGet tbl "python_preference" with
    | none => pure d.pythonPreference
    | some pv =>
      let some rawPref := asStr? pv
        | throw s!"{fileName}: '{ctx}.python_preference' must be a string"
      let pref := rawPref.trimAscii.copy
      if pref.contains "${" || pref.contains "{" then pure (some pref)
      else pure (some (← validateUvPythonPreference fileName ctx pref))
  let hasEx := (tblGet tbl "extras").isSome
  let hasNoProj := (tblGet tbl "no_project").isSome
  let noProject ← parseOptBoolField fileName ctx tbl "no_project" d.noProject
  -- If `no_project = true` was explicitly set on this table, clear inherited project-only fields
  -- from `[uv]` unless also explicitly set on this table (which triggers the conflict error below).
  let clearInheritedProj := hasNoProj && noProject
  let allExtras ← parseOptBoolField fileName ctx tbl "all_extras"
    (if clearInheritedProj || hasEx then false else d.allExtras)
  let extras ← match tblGet tbl "extras" with
    | none   => pure (if clearInheritedProj || allExtras then ([] : List String) else d.extras)
    | some v => parseUvArgListStrict fileName s!"{fieldPrefix}.extras" v
  if allExtras && !extras.isEmpty then
    throw s!"{fileName}: {ctx} cannot set both 'all_extras = true' and non-empty 'extras'"
  let groups ← match tblGet tbl "groups" with
    | none   => pure (if clearInheritedProj then ([] : List String) else d.groups)
    | some v => parseUvArgListStrict fileName s!"{fieldPrefix}.groups" v
  let packages ← match tblGet tbl "packages" with
    | none   => pure d.packages
    | some v => parseUvArgListStrict fileName s!"{fieldPrefix}.packages" v
  let noDev ← parseOptBoolField fileName ctx tbl "no_dev" d.noDev
  let noDefaultGroups ← parseOptBoolField fileName ctx tbl "no_default_groups"
    (if clearInheritedProj then false else d.noDefaultGroups)
  let noInstallProject ← parseOptBoolField fileName ctx tbl "no_install_project"
    (if clearInheritedProj then false else d.noInstallProject)
  let offline ← parseOptBoolField fileName ctx tbl "offline" d.offline
  if noProject && (allExtras || !extras.isEmpty || !groups.isEmpty || noDefaultGroups || noInstallProject) then
    throw s!"{fileName}: {ctx} cannot combine 'no_project = true' with extras, all_extras, groups, no_default_groups, or no_install_project"
  return { pythonPreference, extras, allExtras, groups, packages,
           noDev, noDefaultGroups, noProject, noInstallProject, offline }

def parseUvDefaultsTable (fileName : String) (v : Value) : Except String UvDefaults := do
  let some tbl := asTable? v
    | throw s!"{fileName}: 'uv' must be a table"
  checkAllowedKeys fileName "[uv]" tbl uvCommonAllowedKeys
  parseUvCommonFields fileName "[uv]" "uv" tbl {}

def parseUvRuntimeTable (fileName name : String) (tbl : Table) (d : UvDefaults := {}) :
    Except String UvRuntimeSpec := do
  let ctx := s!"[runtimes.{name}]"
  checkAllowedKeys fileName ctx tbl ("python" :: uvCommonAllowedKeys ++ ["jit"])
  let some rawPy := tblGet tbl "python" >>= asStr?
    | throw s!"{fileName}: {ctx} missing string 'python'"
  let py ← validateUvPythonSpec fileName ctx rawPy
  let common ← parseUvCommonFields fileName ctx s!"runtimes.{name}" tbl d
  let jit ← match tblGet tbl "jit" with
    | none                => pure none
    | some (.boolean _ b) => pure (some b)
    | some _              => throw s!"{fileName}: '{ctx}.jit' must be a boolean"
  return {
    python := py, pythonPreference := common.pythonPreference,
    extras := common.extras, allExtras := common.allExtras,
    groups := common.groups, packages := common.packages,
    noDev := common.noDev, noDefaultGroups := common.noDefaultGroups,
    noProject := common.noProject, noInstallProject := common.noInstallProject,
    offline := common.offline, jit
  }

def parseCmdRuntimeTable (fileName name : String) (tbl : Table) :
    Except String CommandRuntimeSpec := do
  let ctx := s!"[runtimes.{name}]"
  checkAllowedKeys fileName ctx tbl ["exe", "args", "env", "jit"]
  let some rawExe := tblGet tbl "exe" >>= asStr?
    | throw s!"{fileName}: {ctx} missing string 'exe'"
  if rawExe.contains '\x00' then
    throw s!"{fileName}: '{ctx}.exe' cannot contain NUL"
  let exe := rawExe.trimAscii.copy
  if exe.isEmpty then
    throw s!"{fileName}: '{ctx}.exe' must be a non-empty string"
  if exe.startsWith "uv:" then
    throw s!"{fileName}: '{ctx}.exe' cannot start with 'uv:' (use 'python = ...' for uv-managed runtimes)"
  let args ← match tblGet tbl "args" with
    | none => pure ([] : List String)
    | some (.string _ s) =>
      if s.contains '\x00' then
        throw s!"{fileName}: '{ctx}.args' cannot contain NUL"
      pure (splitArgv s).toList
    | some (.array _ xs) =>
      let mut out : Array String := Array.emptyWithCapacity xs.size
      for x in xs do
        let some s := asStr? x
          | throw s!"{fileName}: '{ctx}.args' array elements must be strings"
        if s.contains '\x00' then
          throw s!"{fileName}: '{ctx}.args' elements cannot contain NUL"
        out := out.push s
      pure out.toList
    | some _ =>
      throw s!"{fileName}: '{ctx}.args' must be a string or an array of strings"
  let env ← match tblGet tbl "env" with
    | none => pure ([] : List (String × String))
    | some ev =>
      parseStringTable fileName s!"runtimes.{name}.env" ev (allowEmptyVal := true) (isEnv := true)
  let jit ← match tblGet tbl "jit" with
    | none                => pure none
    | some (.boolean _ b) => pure (some b)
    | some _              => throw s!"{fileName}: '{ctx}.jit' must be a boolean"
  return { exe, args, env, jit }

/-- Parse `[runtimes]` supporting string executable aliases (`cpython = "/path/to/python"` or
    `"uv:3.15"`), structured `[runtimes.<name>]` `uv` tables (`python = ...`, inheriting `[uv]`
    defaults), and structured command runtime tables (`exe = ...`, optional `args`/`env`/`jit`). -/
def parseRuntimesSection (fileName : String) (v : Value) (uvDefaults : UvDefaults := {}) :
    Except String (List (String × String) × List (String × UvRuntimeSpec) × List (String × CommandRuntimeSpec)) := do
  let some tbl := asTable? v
    | throw s!"{fileName}: 'runtimes' must be a table"
  let mut aliases : Array (String × String) := #[]
  let mut uvRts : Array (String × UvRuntimeSpec) := #[]
  let mut cmdRts : Array (String × CommandRuntimeSpec) := #[]
  let mut seen : Array String := #[]
  for (rawKey, val) in tbl.items do
    let keyStr ← match rawKey with
      | .str .anonymous s => pure s
      | _                 => throw s!"{fileName}: 'runtimes' keys must be simple strings (quote keys containing dots)"
    let k := keyStr.trimAscii.copy
    if k.isEmpty then throw s!"{fileName}: 'runtimes' keys must be non-empty"
    if k.contains '\x00' then throw s!"{fileName}: 'runtimes' key '{k}' cannot contain NUL"
    if k.contains '[' || k.contains ']' then
      throw s!"{fileName}: 'runtimes' key '{k}' cannot contain '[' or ']'"
    if seen.contains k then throw s!"{fileName}: 'runtimes' has duplicate key '{k}'"
    seen := seen.push k
    match val with
    | .string _ str =>
      if str.contains '\x00' then throw s!"{fileName}: 'runtimes.{k}' cannot contain NUL"
      let trimmed := str.trimAscii.copy
      if trimmed.isEmpty then throw s!"{fileName}: 'runtimes.{k}' must be a non-empty string"
      if trimmed.startsWith "uv:" && !trimmed.contains "${" && !trimmed.contains "{" then
        if let some rawSpec ← parseInlineUvRuntimeSpec trimmed then
          let spec ← rawSpec.applyDefaults uvDefaults
          uvRts := uvRts.push (k, spec)
        else
          aliases := aliases.push (k, trimmed)
      else
        aliases := aliases.push (k, trimmed)
    | .table _ subTbl =>
      let hasPy := (tblGet subTbl "python").isSome
      let hasExe := (tblGet subTbl "exe").isSome
      if hasPy && hasExe then
        throw s!"{fileName}: [runtimes.{k}] cannot set both 'python' (uv runtime) and 'exe' (command runtime)"
      else if hasExe then
        let spec ← parseCmdRuntimeTable fileName k subTbl
        cmdRts := cmdRts.push (k, spec)
      else if hasPy then
        let spec ← parseUvRuntimeTable fileName k subTbl uvDefaults
        uvRts := uvRts.push (k, spec)
      else
        throw s!"{fileName}: [runtimes.{k}] must set either 'python' (uv runtime) or 'exe' (command runtime)"
    | _ =>
      throw s!"{fileName}: 'runtimes.{k}' must be a string or a runtime table"
  return (aliases.toList, uvRts.toList, cmdRts.toList)

def parseMatrixExtrasItem (fileName ctx : String) (v : Value) :
    Except String MatrixExtrasOpt := do
  match v with
  | .string _ s =>
    let t := s.trimAscii.copy
    if t.contains '\x00' then throw s!"{fileName}: {ctx} extras entry cannot contain NUL"
    if t.isEmpty then return { extras := [], allExtras := false }
    if t == "*" then return { extras := [], allExtras := true }
    let mut exs : Array String := #[]
    for part in t.splitOn "," do
      let ex := part.trimAscii.copy
      if ex.isEmpty || ex.startsWith "-" || ex.any (fun c => c == ' ' || c == '\t' || c == '\n' || c == '*') then
        throw s!"{fileName}: {ctx} invalid extra name '{ex}'"
      if !exs.contains ex then exs := exs.push ex
    return { extras := exs.toList, allExtras := false }
  | .array _ xs =>
    if xs.isEmpty then return { extras := [], allExtras := false }
    let mut exs : Array String := #[]
    let mut sawStar := false
    for x in xs do
      let some s := asStr? x
        | throw s!"{fileName}: {ctx} extras array elements must be strings"
      let ex := s.trimAscii.copy
      if ex.isEmpty || ex.contains '\x00' || ex.startsWith "-" || hasWhitespace ex then
        throw s!"{fileName}: {ctx} invalid extra name '{ex}'"
      if ex == "*" then sawStar := true
      else if ex.contains '*' then
        throw s!"{fileName}: {ctx} invalid extra name '{ex}'"
      else if !exs.contains ex then exs := exs.push ex
    if sawStar && !exs.isEmpty then
      throw s!"{fileName}: {ctx} cannot mix '*' with named extras in one extras option"
    return if sawStar then { extras := [], allExtras := true } else { extras := exs.toList, allExtras := false }
  | _ => throw s!"{fileName}: {ctx} each 'extras' element must be an array of strings (e.g. [], [\"format\"]) or a string"

def parseMatrixAxisStrings (fileName fieldName : String) (v : Value)
    (allowEmpty : Bool := false) : Except String (List String) := do
  let .array _ xs := v
    | throw s!"{fileName}: '{fieldName}' must be a non-empty array"
  if xs.isEmpty then
    throw s!"{fileName}: '{fieldName}' must be a non-empty array"
  let mut out : Array String := Array.emptyWithCapacity xs.size
  for x in xs do
    let s ← match x with
      | .string _ str => pure str
      | .integer _ n =>
        if n >= 0 then pure (toString n)
        else throw s!"{fileName}: '{fieldName}' integers must be non-negative"
      | _ => throw s!"{fileName}: '{fieldName}' elements must be strings or non-negative integers"
    if s.contains '\x00' then
      throw s!"{fileName}: '{fieldName}' elements cannot contain NUL"
    let stored := if allowEmpty then s else s.trimAscii.copy
    if !allowEmpty && stored.isEmpty then
      throw s!"{fileName}: '{fieldName}' cannot contain empty strings"
    if !out.contains stored then out := out.push stored
  return out.toList

def parseMatrixExcludeRule (fileName ctx : String) (v : Value) :
    Except String MatrixExcludeRule := do
  let some tbl := asTable? v
    | throw s!"{fileName}: {ctx}.exclude entries must be tables"
  if tbl.items.isEmpty then
    throw s!"{fileName}: {ctx}.exclude entry cannot be empty"
  let mut runtime? : Option String := none
  let mut extras? : Option MatrixExtrasOpt := none
  let mut args? : Option String := none
  let mut envKvs : Array (String × String) := #[]
  let mut varsKvs : Array (String × String) := #[]
  for (rawKey, val) in tbl.items do
    let keyStr ← match rawKey with
      | .str .anonymous s => pure s
      | _ => throw s!"{fileName}: {ctx}.exclude keys must be simple strings"
    let k := keyStr.trimAscii.copy
    if k == "runtime" then
      let some s := asStr? val
        | throw s!"{fileName}: {ctx}.exclude 'runtime' must be a string"
      runtime? := some s.trimAscii.copy
    else if k == "extras" then
      let ex ← parseMatrixExtrasItem fileName s!"{ctx}.exclude" val
      extras? := some ex.canonical
    else if k == "args" then
      let some s := asStr? val
        | throw s!"{fileName}: {ctx}.exclude 'args' must be a string"
      args? := some s
    else if k == "env" then
      let kvs ← parseStringTable fileName s!"{ctx}.exclude.env" val (allowEmptyVal := true) (isEnv := true)
      envKvs := kvs.toArray
    else
      if varsKvs.any (·.1 == k) then
        throw s!"{fileName}: {ctx}.exclude has duplicate key '{k}'"
      let sv ← match val with
        | .string _ s  => pure s.trimAscii.copy
        | .integer _ n =>
          if n >= 0 then pure (toString n)
          else throw s!"{fileName}: {ctx}.exclude.{k} integers must be non-negative"
        | _ => throw s!"{fileName}: {ctx}.exclude.{k} must be a string or non-negative integer"
      varsKvs := varsKvs.push (k, sv)
  return { runtime?, extras?, args?, env := envKvs.toList, vars := varsKvs.toList }

def parseMatrixTable (fileName ctx : String) (v : Value)
    (externalRuntimes : List String := []) : Except String MatrixSpec := do
  let some tbl := asTable? v
    | throw s!"{fileName}: '{ctx}' must be a table"
  if tbl.items.isEmpty then
    throw s!"{fileName}: '{ctx}' cannot be empty"
  let mut runtimes : List String := []
  let mut extras : List MatrixExtrasOpt := []
  let mut args : List String := []
  let mut envAxes : Array (String × List String) := #[]
  let mut varAxes : Array (String × List String) := #[]
  let mut exclude : Array MatrixExcludeRule := #[]
  for (rawKey, val) in tbl.items do
    let keyStr ← match rawKey with
      | .str .anonymous s => pure s
      | _ => throw s!"{fileName}: {ctx} keys must be simple strings"
    let k := keyStr.trimAscii.copy
    if k.isEmpty || k.contains '\x00' then
      throw s!"{fileName}: {ctx} has invalid axis key '{k}'"
    if k == "runtime" then
      runtimes ← parseMatrixAxisStrings fileName s!"{ctx}.runtime" val (allowEmpty := false)
    else if k == "extras" then
      let .array _ exs := val
        | throw s!"{fileName}: '{ctx}.extras' must be a non-empty array of extras options (e.g. [[], [\"format\"]])"
      if exs.isEmpty then
        throw s!"{fileName}: '{ctx}.extras' must be a non-empty array"
      let mut outEx : Array MatrixExtrasOpt := Array.emptyWithCapacity exs.size
      for exVal in exs do
        let opt ← parseMatrixExtrasItem fileName ctx exVal
        let canon := opt.canonical
        if !outEx.contains canon then outEx := outEx.push canon
      extras := outEx.toList
    else if k == "args" then
      args ← parseMatrixAxisStrings fileName s!"{ctx}.args" val (allowEmpty := true)
    else if k == "env" then
      let some envTbl := asTable? val
        | throw s!"{fileName}: '{ctx}.env' must be a table mapping env var names to arrays of values"
      for (eKey, eVal) in envTbl.items do
        let ekStr ← match eKey with
          | .str .anonymous s => pure s
          | _ => throw s!"{fileName}: '{ctx}.env' keys must be simple strings"
        let ek := ekStr.trimAscii.copy
        if ek.isEmpty || ek.contains '=' || ek.contains '\x00' then
          throw s!"{fileName}: '{ctx}.env' has invalid variable name '{ek}'"
        checkUserEnvKey s!"{fileName}: '{ctx}.env'" ek
        if envAxes.any (·.1 == ek) then
          throw s!"{fileName}: '{ctx}.env' has duplicate variable name '{ek}'"
        let vals ← parseMatrixAxisStrings fileName s!"{ctx}.env.{ek}" eVal (allowEmpty := true)
        envAxes := envAxes.push (ek, vals)
    else if k == "exclude" then
      let .array _ rules := val
        | throw s!"{fileName}: '{ctx}.exclude' must be an array of tables"
      for rv in rules do
        exclude := exclude.push (← parseMatrixExcludeRule fileName ctx rv)
    else
      if k == "runtimes" then
        throw s!"{fileName}: {ctx} uses 'runtime' (singular), not 'runtimes'"
      if k == "repo_root" || k == "harness_root" || k == "runtime_exe" then
        throw s!"{fileName}: {ctx} cannot use reserved placeholder name '{k}' as a matrix axis"
      if varAxes.any (·.1 == k) then
        throw s!"{fileName}: {ctx} has duplicate axis '{k}'"
      let vals ← parseMatrixAxisStrings fileName s!"{ctx}.{k}" val (allowEmpty := false)
      varAxes := varAxes.push (k, vals)
  if runtimes.isEmpty && extras.isEmpty && args.isEmpty && envAxes.isEmpty && varAxes.isEmpty then
    throw s!"{fileName}: {ctx} must specify at least one matrix axis (runtime, extras, args, env, or custom variable)"
  for rt in runtimes do
    if rt.startsWith "uv:" then
      let _ ← parseInlineUvRuntimeSpec rt
    else if !rt.contains '/' && (rt.contains '[' || rt.contains ']') then
      throw s!"{fileName}: {ctx}.runtime entry '{rt}': bracketed '[extras]' syntax is not supported; use '{ctx}.extras = [...]' instead"
  let effRuntimes := if !runtimes.isEmpty then runtimes else externalRuntimes
  let hasRtAxis := !effRuntimes.isEmpty
  let hasTemplated (xs : List String) : Bool := xs.any fun s => s.contains "${" || s.contains "{"
  let isTemplated (s : String) : Bool := s.contains "${" || s.contains "{"
  for rule in exclude do
    if let some r := rule.runtime? then
      if !hasRtAxis then
        throw s!"{fileName}: {ctx}.exclude references 'runtime', which is not an axis of {ctx}"
      if !isTemplated r && !hasTemplated effRuntimes && !effRuntimes.contains r then
        throw s!"{fileName}: {ctx}.exclude references runtime '{r}', which is not in the runtime axis (available: {String.intercalate ", " effRuntimes})"
    if let some ex := rule.extras? then
      if extras.isEmpty then
        throw s!"{fileName}: {ctx}.exclude references 'extras', which is not an axis of {ctx}"
      if !extras.any (fun e => e.canonical == ex.canonical) then
        throw s!"{fileName}: {ctx}.exclude references {ex.display}, which is not in {ctx}.extras"
    if let some a := rule.args? then
      if args.isEmpty then
        throw s!"{fileName}: {ctx}.exclude references 'args', which is not an axis of {ctx}"
      if !isTemplated a && !hasTemplated args && !args.contains a then
        throw s!"{fileName}: {ctx}.exclude references args '{a}', which is not in {ctx}.args"
    for (ek, ev) in rule.env do
      match envAxes.find? (·.1 == ek) with
      | none =>
        throw s!"{fileName}: {ctx}.exclude.env references '{ek}', which is not an axis in {ctx}.env"
      | some (_, vals) =>
        if !isTemplated ev && !hasTemplated vals && !vals.contains ev then
          throw s!"{fileName}: {ctx}.exclude.env.{ek} references '{ev}', which is not in {ctx}.env.{ek}"
    for (vk, vv) in rule.vars do
      match varAxes.find? (·.1 == vk) with
      | none =>
        throw s!"{fileName}: {ctx}.exclude references '{vk}', which is not an axis of {ctx}"
      | some (_, vals) =>
        if !isTemplated vv && !hasTemplated vals && !vals.contains vv then
          throw s!"{fileName}: {ctx}.exclude.{vk} references '{vv}', which is not in {ctx}.{vk}"
  return { runtimes, extras, args, envAxes := envAxes.toList, varAxes := varAxes.toList, exclude := exclude.toList }

def normDir (dir : String) : System.FilePath :=
  if dir.isEmpty then ⟨"."⟩ else ⟨dir⟩

public def detectLanguage (dir : String := ".") : IO (String × Option String × Nat) := do
  let base := normDir dir
  let ex (rel : String) : IO Bool := (base / rel).pathExists
  if (← ex "lakefile.lean") || (← ex "lakefile.toml") then return ("lean4", some "lake build", 300)
  else if ← ex "Cargo.toml" then return ("rust", some "cargo build --release", 300)
  else if ← ex "go.mod" then return ("go", some "go build ./...", 300)
  else if (← ex "pyproject.toml") || (← ex "setup.py") then return ("python", none, 0)
  else if ← ex "package.json" then return ("typescript", none, 0)
  else if ← ex "Makefile" then return ("c", some "make", 300)
  else return ("unknown", none, 0)

def validateSharePaths (fileName : String) (paths : List String) :
    Except String (List String) := do
  let mut out : Array String := Array.emptyWithCapacity paths.length
  for raw in paths do
    if raw.contains '\x00' || raw.contains '\n' || raw.contains '\r' then
      throw s!"{fileName}: 'share_paths' entry cannot contain NUL or newline characters"
    let norm := (raw.dropEndWhile (· == '/')).copy
    if norm.isEmpty || norm.startsWith "/" || norm.startsWith "\\" then
      throw s!"{fileName}: 'share_paths' entry '{raw}' must be a relative path"
    let segs := norm.splitOn "/"
    if segs.any (fun s => s.isEmpty || s == "." || s == ".." || s == ".git" || s.contains '\\') then
      throw s!"{fileName}: 'share_paths' entry '{raw}' contains invalid path segment"
    if !out.contains norm then
      out := out.push norm
  return out.toList

/-- Expand brace-balanced `${VAR}` and `${VAR:-default}` references (including nested defaults like
    `${A:-${B:-{repo_root}/x}}`) alongside `{repo_root}` and manifest `[vars]` `{var}` placeholders
    on literal/default segments, without ever re-expanding `${...}`, `{repo_root}`, or `{var}`
    inside live environment variable values. -/
public def expandEnvAndVars (s : String) (repoRoot : String) (vars : List (String × String) := [])
    (fuel : Nat := 16) (lookupEnv : String → BaseIO (Option String) := IO.getEnv)
    (expandBraced : Bool := true) : IO String := do
  let bindings : List (String × String) := if expandBraced then ("repo_root", repoRoot) :: vars else []
  match fuel with
  | 0 => return if expandBraced then expandBracedPlaceholders s bindings else s
  | fuel' + 1 =>
    let chars := s.toList.toArray
    let n := chars.size
    let mut out : String := ""
    let mut lit : String := ""
    let flushLit (o l : String) : String :=
      if l.isEmpty then o else if expandBraced then o ++ expandBracedPlaceholders l bindings else o ++ l
    let mut i : Nat := 0
    while i < n do
      if i + 1 < n && chars[i]! == '$' && chars[i + 1]! == '{' then
        let mut j := i + 2
        let mut depth : Nat := 1
        while j < n && depth > 0 do
          if chars[j]! == '{' then depth := depth + 1
          else if chars[j]! == '}' then depth := depth - 1
          if depth > 0 then j := j + 1
        if depth == 0 && j < n then
          let inner := String.ofList ((chars.extract (i + 2) j).toList)
          let (varName, defVal?, hasColonDash) :=
            match inner.splitOn ":-" with
            | v :: rest :: more => (v, some (String.intercalate ":-" (rest :: more)), true)
            | _                 => (inner, none, false)
          if isEnvVarName varName then
            out := flushLit out lit
            lit := ""
            let envVal? ← lookupEnv varName
            let replacement ←
              if hasColonDash then
                match envVal? with
                | some v =>
                  if v.isEmpty then expandEnvAndVars (defVal?.getD "") repoRoot vars fuel' lookupEnv expandBraced
                  else pure v
                | none => expandEnvAndVars (defVal?.getD "") repoRoot vars fuel' lookupEnv expandBraced
              else
                pure (envVal?.getD "")
            out := out ++ replacement
            i := j + 1
          else
            lit := lit.push chars[i]!
            i := i + 1
        else
          lit := lit.push chars[i]!
          i := i + 1
      else
        lit := lit.push chars[i]!
        i := i + 1
    return flushLit out lit

def expandEnvAndVarsChecked (s : String) (repoRoot : String)
    (vars : List (String × String)) (fileName fieldCtx : String)
    (lookupEnv : String → BaseIO (Option String)) (expandBraced : Bool := true) :
    IO (Except String String) := do
  let errRef ← IO.mkRef (none : Option String)
  let guardedLookup (varName : String) : BaseIO (Option String) := do
    let v? ← lookupEnv varName
    match v? with
    | some v =>
      if containsPlaceholder v "harness_root" then
        errRef.modify fun e => e <|>
          some s!"{fileName}: '{fieldCtx}' expanded value cannot inject '\{harness_root}' from environment variable '{varName}'"
      if !expandBraced then
        for ph in ["runtime", "runtime_exe", "repo_root"] ++ vars.map Prod.fst do
          if containsPlaceholder v ph then
            errRef.modify fun e => e <|>
              some s!"{fileName}: '{fieldCtx}' expanded value cannot inject '\{{ph}}' from environment variable '{varName}'"
      return some v
    | none => return none
  let ev ← expandEnvAndVars s repoRoot vars 16 guardedLookup expandBraced
  if let some e ← errRef.get then return .error e
  if ev.contains '\x00' then
    return .error s!"{fileName}: '{fieldCtx}' expanded value cannot contain NUL"
  return .ok ev

def expandCheckedKvList (pairs : List (String × String)) (ctxPrefix : String)
    (expChecked : String → String → IO (Except String String)) :
    IO (Except String (List (String × String))) := do
  let mut out : Array (String × String) := Array.emptyWithCapacity pairs.length
  for (k, v) in pairs do
    match ← expChecked s!"{ctxPrefix}.{k}" v with
    | .ok ev   => out := out.push (k, ev)
    | .error e => return .error e
  return .ok out.toList

def expandMatrixPlaceholders (m : MatrixSpec) (ctx : String)
    (expChecked : String → String → IO (Except String String)) : IO (Except String MatrixSpec) := do
  let expandAxes (axes : List (String × List String)) (pfx : String) :
      IO (Except String (List (String × List String))) := do
    let mut out : Array (String × List String) := Array.emptyWithCapacity axes.length
    for (k, vs) in axes do
      let mut vsOut : Array String := Array.emptyWithCapacity vs.length
      for v in vs do
        match ← expChecked s!"{pfx}.{k}" v with
        | .ok ev   => vsOut := vsOut.push ev
        | .error e => return .error e
      out := out.push (k, vsOut.toList)
    return .ok out.toList
  let envOut ← match ← expandAxes m.envAxes s!"{ctx}.env" with
    | .ok xs   => pure xs
    | .error e => return .error e
  let varOut ← match ← expandAxes m.varAxes ctx with
    | .ok xs   => pure xs
    | .error e => return .error e
  let mut argsOut : Array String := Array.emptyWithCapacity m.args.length
  for a in m.args do
    match ← expChecked s!"{ctx}.args" a with
    | .ok ea   => argsOut := argsOut.push ea
    | .error e => return .error e
  let mut exclOut : Array MatrixExcludeRule := Array.emptyWithCapacity m.exclude.length
  for r in m.exclude do
    let eEnv ← match ← expandCheckedKvList r.env s!"{ctx}.exclude.env" expChecked with
      | .ok xs   => pure xs
      | .error e => return .error e
    let eVars ← match ← expandCheckedKvList r.vars s!"{ctx}.exclude" expChecked with
      | .ok xs   => pure xs
      | .error e => return .error e
    let eArgs? ← match r.args? with
      | none   => pure none
      | some a =>
        match ← expChecked s!"{ctx}.exclude.args" a with
        | .ok ea   => pure (some ea)
        | .error e => return .error e
    exclOut := exclOut.push { r with env := eEnv, vars := eVars, args? := eArgs? }
  return .ok { m with args := argsOut.toList, envAxes := envOut, varAxes := varOut, exclude := exclOut.toList }

def expandUvOptionFields (fileName ctx : String)
    (expChecked : String → String → IO (Except String String))
    (pythonPreference : Option String) (extras groups packages : List String) :
    IO (Except String (Option String × List String × List String × List String)) := do
  let pref? ← match pythonPreference with
    | none   => pure none
    | some p =>
      match ← expChecked s!"{ctx}.python_preference" p with
      | .error e => return .error e
      | .ok ep   =>
        match validateUvPythonPreference fileName ctx ep with
        | .ok x    => pure (some x)
        | .error e => return .error e
  let mut exs : Array String := Array.emptyWithCapacity extras.length
  for ex in extras do
    match ← expChecked s!"{ctx}.extras" ex with
    | .error e => return .error e
    | .ok eex  =>
      match validateUvArgEntry fileName ctx "extras" eex with
      | .ok x    => if !exs.contains x then exs := exs.push x
      | .error e => return .error e
  let mut grps : Array String := Array.emptyWithCapacity groups.length
  for g in groups do
    match ← expChecked s!"{ctx}.groups" g with
    | .error e => return .error e
    | .ok eg   =>
      match validateUvArgEntry fileName ctx "groups" eg with
      | .ok x    => if !grps.contains x then grps := grps.push x
      | .error e => return .error e
  let mut pkgs : Array String := Array.emptyWithCapacity packages.length
  for p in packages do
    match ← expChecked s!"{ctx}.packages" p with
    | .error e => return .error e
    | .ok ep   =>
      match validateUvPackageEntry fileName ctx ep with
      | .ok x    => if !pkgs.contains x then pkgs := pkgs.push x
      | .error e => return .error e
  return .ok (pref?, exs.toList, grps.toList, pkgs.toList)

/-- Expand `[vars]` sequentially first (`${ENV:-default}`, `{repo_root}`, and earlier `[vars]`),
    then expand `${ENV:-default}` + `{repo_root}` + `[vars]` across `[uv]`, `[runtimes]`,
    `[matrix]`, and `[env]` values, re-validating expanded runtime specs (preventing empty or
    `-`-prefixed CLI flag injection from env vars) and rejecting any `{harness_root}` injected
    from environment variables, while recording `repoRoot` + expanded `vars` on `Config` so
    `{repo_root}` and `{var}` inside `command`/`build_cmd`/`[[verify]]` expand per-token in a
    single pass after `splitArgv`. -/
public def Config.expandPlaceholders (cfg : Config) (repoRoot : String)
    (fileName : String := "melpomene.toml")
    (lookupEnv : String → BaseIO (Option String) := IO.getEnv) : IO (Except String Config) := do
  let mut expandedVars : Array (String × String) := Array.emptyWithCapacity cfg.vars.length
  for (k, v) in cfg.vars do
    match ← expandEnvAndVarsChecked v repoRoot expandedVars.toList fileName s!"vars.{k}" lookupEnv with
    | .ok ev   => expandedVars := expandedVars.push (k, ev)
    | .error e => return .error e
  let varsList := expandedVars.toList
  let expChecked (fieldCtx v : String) : IO (Except String String) :=
    expandEnvAndVarsChecked v repoRoot varsList fileName fieldCtx lookupEnv
  let (defPref?, defExs, defGrps, defPkgs) ←
    match ← expandUvOptionFields fileName "[uv]" expChecked
        cfg.uvDefaults.pythonPreference cfg.uvDefaults.extras cfg.uvDefaults.groups cfg.uvDefaults.packages with
    | .ok x    => pure x
    | .error e => return .error e
  let uvDefaults' : UvDefaults := {
    cfg.uvDefaults with
    pythonPreference := defPref?
    extras := defExs
    groups := defGrps
    packages := defPkgs
  }
  let mut rts : Array (String × String) := #[]
  let mut uvRts : Array (String × UvRuntimeSpec) := #[]
  for (k, v) in cfg.runtimeAliases do
    let expanded ← match ← expChecked s!"runtimes.{k}" v with
      | .ok ev   => pure ev.trimAscii.copy
      | .error e => return .error e
    if expanded.isEmpty then
      return .error s!"{fileName}: 'runtimes.{k}' expanded to an invalid empty or NUL-containing string"
    if expanded.startsWith "uv:" then
      match parseInlineUvRuntimeSpec expanded with
      | .error e => return .error s!"{fileName}: 'runtimes.{k}': {e}"
      | .ok (some rawSpec) =>
        match rawSpec.applyDefaults uvDefaults' with
        | .ok spec => uvRts := uvRts.push (k, spec)
        | .error e => return .error s!"{fileName}: 'runtimes.{k}': {e}"
      | .ok none => rts := rts.push (k, expanded)
    else
      rts := rts.push (k, expanded)
  for (k, s) in cfg.uvRuntimes do
    let ctx := s!"[runtimes.{k}]"
    let rawPy ← match ← expChecked s!"{ctx}.python" s.python with
      | .ok ev   => pure ev
      | .error e => return .error e
    let py ← match validateUvPythonSpec fileName ctx rawPy with
      | .ok x    => pure x
      | .error e => return .error e
    let (pref?, exs, grps, pkgs) ←
      match ← expandUvOptionFields fileName ctx expChecked s.pythonPreference s.extras s.groups s.packages with
      | .ok x    => pure x
      | .error e => return .error e
    uvRts := uvRts.push (k, {
      s with
      python := py
      pythonPreference := pref?
      extras := exs
      groups := grps
      packages := pkgs
    })
  let mut cmdRts : Array (String × CommandRuntimeSpec) := #[]
  for (k, s) in cfg.cmdRuntimes do
    let ctx := s!"[runtimes.{k}]"
    let expExe ← match ← expChecked s!"{ctx}.exe" s.exe with
      | .ok ev   => pure ev.trimAscii.copy
      | .error e => return .error e
    if expExe.isEmpty then
      return .error s!"{fileName}: '{ctx}.exe' expanded to an invalid empty string"
    if expExe.startsWith "uv:" then
      return .error s!"{fileName}: '{ctx}.exe' expanded to a 'uv:' spec (use 'python = ...' for uv-managed runtimes)"
    let mut expArgs : Array String := Array.emptyWithCapacity s.args.length
    for a in s.args do
      match ← expChecked s!"{ctx}.args" a with
      | .ok ea   => expArgs := expArgs.push ea
      | .error e => return .error e
    let expEnv ← match ← expandCheckedKvList s.env s!"runtimes.{k}.env" expChecked with
      | .ok xs   => pure xs
      | .error e => return .error e
    cmdRts := cmdRts.push (k, { s with exe := expExe, args := expArgs.toList, env := expEnv })
  let cfgMatrix'? ← match cfg.matrix? with
    | none   => pure none
    | some m =>
      match ← expandMatrixPlaceholders m "matrix" expChecked with
      | .ok m'   => pure (some m')
      | .error e => return .error e
  let gEnv ← match ← expandCheckedKvList cfg.env "env" expChecked with
    | .ok xs   => pure xs
    | .error e => return .error e
  let mut benches : Array BenchmarkSpec := Array.emptyWithCapacity cfg.benchmarks.length
  for b in cfg.benchmarks do
    let bEnv ← match ← expandCheckedKvList b.env s!"benchmarks.{b.id}.env" expChecked with
      | .ok xs   => pure xs
      | .error e => return .error e
    let bMat'? ← match b.matrix? with
      | none   => pure none
      | some m =>
        match ← expandMatrixPlaceholders m s!"benchmarks.{b.id}.matrix" expChecked with
        | .ok m'   => pure (some m')
        | .error e => return .error e
    benches := benches.push { b with env := bEnv, matrix? := bMat'? }
  let expVerifyEnvChecked (fieldCtx v : String) : IO (Except String String) :=
    expandEnvAndVarsChecked v repoRoot varsList fileName fieldCtx lookupEnv (expandBraced := false)
  let mut verifies : Array VerifySpec := Array.emptyWithCapacity cfg.verify.length
  for v in cfg.verify do
    let vEnv ← match ← expandCheckedKvList v.env s!"verify.{v.name.getD v.command}.env" expVerifyEnvChecked with
      | .ok xs   => pure xs
      | .error e => return .error e
    verifies := verifies.push { v with env := vEnv }
  return .ok {
    cfg with
    repoRoot
    vars := varsList
    uvDefaults := uvDefaults'
    matrix? := cfgMatrix'?
    runtimeAliases := rts.toList
    uvRuntimes := uvRts.toList
    cmdRuntimes := cmdRts.toList
    env := gEnv
    benchmarks := benches.toList
    verify := verifies.toList
  }

def parsePosNatField (fileName fieldName : String) (v : Value) : Except String Nat :=
  match asNat? v with
  | some n =>
    if n > 0 then .ok n
    else .error s!"{fileName}: '{fieldName}' must be a positive integer"
  | none => .error s!"{fileName}: '{fieldName}' must be a positive integer"

def parseMetricField (fileName fieldName : String) (v : Value) : Except String CompareMetric :=
  match asStr? v with
  | some s =>
    match CompareMetric.parse? s with
    | some m => .ok m
    | none   => .error s!"{fileName}: '{fieldName}' must be one of wall, instructions, cycles, user, minor-faults (got '{s}')"
  | none => .error s!"{fileName}: '{fieldName}' must be a string (wall, instructions, cycles, user, or minor-faults)"

public def parseTomlString (input : String) (fileName : String := "melpomene.toml")
    (defaultFloorBps : Nat := 0) (defaultLang : String := "unknown")
    (defaultBuild : Option String := none) : IO (Except String Config) := do
  let ictx := Parser.mkInputContext input fileName
  match ← (loadToml ictx).toBaseIO with
  | .error log =>
    let msgs ← log.toList.mapM (·.toString)
    return .error (String.intercalate "; " msgs)
  | .ok t =>
    if let .error e := checkAllowedKeys fileName "top-level config" t
        ["build_cmd", "build_timeout_seconds", "share_caches", "warm_worktrees", "share_paths", "owned_prefixes", "min_stack_mb", "vars", "uv", "matrix", "runtimes", "env", "objectives", "benchmarks", "verify"] then
      return .error e
    let buildCmd ← match tblGet t "build_cmd" with
      | none                   => pure defaultBuild
      | some (.string _ s)     => pure (if s.trimAscii.isEmpty then none else some s)
      | some (.boolean _ false) => pure none
      | some _                 => return .error s!"{fileName}: 'build_cmd' must be a string or false"
    let buildTimeoutSeconds ← match tblGet t "build_timeout_seconds" with
      | none   => pure none
      | some v =>
        match parsePosNatField fileName "build_timeout_seconds" v with
        | .ok n    => pure (some n)
        | .error e => return .error e
    let shareCaches ← match tblGet t "share_caches" with
      | none                => pure true
      | some (.boolean _ b) => pure b
      | some _              => return .error s!"{fileName}: 'share_caches' must be a boolean"
    let warmWorktrees ← match tblGet t "warm_worktrees" with
      | none                => pure false
      | some (.boolean _ b) => pure b
      | some _              => return .error s!"{fileName}: 'warm_worktrees' must be a boolean"
    let sharePaths ← match tblGet t "share_paths" with
      | none   => pure ([] : List String)
      | some v =>
        match parseStrListStrict fileName "share_paths" v >>= validateSharePaths fileName with
        | .ok xs   => pure xs
        | .error e => return .error e
    let owned ← match tblGet t "owned_prefixes" with
      | none   => pure ([] : List String)
      | some v =>
        match parseStrListStrict fileName "owned_prefixes" v with
        | .ok xs   => pure xs
        | .error e => return .error e
    let topMinStackMb ← match tblGet t "min_stack_mb" with
      | none   => pure none
      | some v =>
        match parsePosNatField fileName "min_stack_mb" v with
        | .ok n    => pure (some n)
        | .error e => return .error e
    let topVars ← match tblGet t "vars" with
      | none    => pure ([] : List (String × String))
      | some vv =>
        match parseVarsTable fileName vv with
        | .ok xs   => pure xs
        | .error e => return .error e
    let uvDefaults ← match tblGet t "uv" with
      | none    => pure ({} : UvDefaults)
      | some uv =>
        match parseUvDefaultsTable fileName uv with
        | .ok d    => pure d
        | .error e => return .error e
    let topMatrix? ← match tblGet t "matrix" with
      | none    => pure none
      | some mv =>
        match parseMatrixTable fileName "matrix" mv with
        | .ok m    =>
          if !m.extras.isEmpty && m.runtimes.isEmpty then
            return .error s!"{fileName}: [matrix] sets 'extras' without 'runtime'"
          pure (some m)
        | .error e => return .error e
    let (runtimeAliases, uvRuntimes, cmdRuntimes) ← match tblGet t "runtimes" with
      | none => pure (([] : List (String × String)), ([] : List (String × UvRuntimeSpec)), ([] : List (String × CommandRuntimeSpec)))
      | some rv =>
        match parseRuntimesSection fileName rv uvDefaults with
        | .ok xs   => pure xs
        | .error e => return .error e
    let globalEnv ← match tblGet t "env" with
      | none => pure ([] : List (String × String))
      | some ev =>
        match parseStringTable fileName "env" ev (allowEmptyVal := true) (isEnv := true) with
        | .ok xs   => pure xs
        | .error e => return .error e
    let (ropeBps, regBps, floorBps, maxMemBps, memFloorBytes, blocks, objMetric) ← match tblGet t "objectives" with
      | none => pure (100, 200, defaultFloorBps, 2500, 0, 32, CompareMetric.wall)
      | some ov =>
        let some objTbl := asTable? ov
          | return .error s!"{fileName}: 'objectives' must be a table"
        if let .error e := checkAllowedKeys fileName "[objectives]" objTbl
            ["rope_percent", "max_regression_percent", "layout_floor_percent", "max_memory_regression_pct", "memory_floor_mb", "blocks", "metric"] then
          return .error e
        let rope ← match parseBpsField fileName "objectives" objTbl "rope_percent" 100 with
          | .ok x => pure x | .error e => return .error e
        let reg ← match parseBpsField fileName "objectives" objTbl "max_regression_percent" 200 with
          | .ok x => pure x | .error e => return .error e
        let flr ← match parseBpsField fileName "objectives" objTbl "layout_floor_percent" defaultFloorBps with
          | .ok x => pure x | .error e => return .error e
        let mem ← match parseBpsField fileName "objectives" objTbl "max_memory_regression_pct" 2500 with
          | .ok x => pure x | .error e => return .error e
        let memFloor ← match parseMbToBytesField fileName "objectives" objTbl "memory_floor_mb" 0 with
          | .ok x => pure x | .error e => return .error e
        let blks ← match tblGet objTbl "blocks" with
          | none    => pure 32
          | some bv =>
            match parsePosNatField fileName "objectives.blocks" bv with
            | .ok n    => pure n
            | .error e => return .error e
        let met ← match tblGet objTbl "metric" with
          | none    => pure CompareMetric.wall
          | some mv =>
            match parseMetricField fileName "objectives.metric" mv with
            | .ok m    => pure m
            | .error e => return .error e
        pure (rope, reg, flr, mem, memFloor, blks, met)
    let mut benches : Array BenchmarkSpec := #[]
    match tblGet t "benchmarks" with
    | none => pure ()
    | some (.array _ xs) =>
      for v in xs do
        let some bt := asTable? v
          | return .error s!"{fileName}: each [[benchmarks]] entry must be a table"
        if let .error e := checkAllowedKeys fileName "[[benchmarks]]" bt
            ["id", "command", "default", "scales", "runtimes", "matrix", "jit", "suite", "seed_env", "timeout_seconds", "min_stack_mb", "blocks", "metric", "build_cmd", "build_timeout_seconds", "share_paths", "owned_prefixes", "rope_percent", "max_regression_percent", "layout_floor_percent", "max_memory_regression_pct", "memory_floor_mb", "env"] then
          return .error e
        let some rawId := tblGet bt "id" >>= asStr?
          | return .error s!"{fileName}: [[benchmarks]] entry missing string 'id'"
        let id := rawId.trimAscii.copy
        if id.isEmpty then
          return .error s!"{fileName}: [[benchmarks]] entry 'id' must be non-empty"
        if benches.any (·.id == id) then
          return .error s!"{fileName}: duplicate [[benchmarks]] id '{id}'"
        let some cmd := tblGet bt "command" >>= asStr?
          | return .error s!"{fileName}: [[benchmarks]] entry '{id}' missing string 'command'"
        if cmd.trimAscii.isEmpty then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'command' must be non-empty"
        let bDefault ← match tblGet bt "default" with
          | none                => pure true
          | some (.boolean _ b) => pure b
          | some _              =>
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'default' must be a boolean"
        let scales ← match tblGet bt "scales" with
          | none => pure ([] : List String)
          | some sv =>
            match parseScaleListStrict fileName s!"benchmarks.{id}.scales" sv with
            | .ok xs   => pure xs
            | .error e => return .error e
        let runtimes ← match tblGet bt "runtimes" with
          | none => pure ([] : List String)
          | some (.array _ rxs) =>
            let mut rts : Array String := Array.emptyWithCapacity rxs.size
            for rv in rxs do
              let some rs := asStr? rv
                | return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' elements must be strings"
              let trimmed := rs.trimAscii.copy
              if trimmed.isEmpty then
                return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' cannot contain empty strings"
              if rts.contains trimmed then
                return .error s!"{fileName}: [[benchmarks]] entry '{id}' has duplicate runtime '{trimmed}'"
              rts := rts.push trimmed
            pure rts.toList
          | some _ =>
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' must be an array of strings"
        if !runtimes.isEmpty && !containsPlaceholder cmd "runtime" then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'runtimes' but 'command' does not contain '\{runtime}'"
        for rt in runtimes do
          if rt.startsWith "uv:" then
            if let .error e := parseInlineUvRuntimeSpec rt then
              return .error s!"{fileName}: [[benchmarks]] entry '{id}': {e}"
          else if !rt.contains '/' && (rt.contains '[' || rt.contains ']') then
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' runtime '{rt}': bracketed '[extras]' syntax is not supported; use '[runtimes.<name>]' or '[benchmarks.matrix] extras = [...]' instead"
        let inheritedRuntimes : List String :=
          if !runtimes.isEmpty then runtimes
          else if containsPlaceholder cmd "runtime" then
            (topMatrix?.map (·.runtimes)).getD []
          else []
        let bMatrix? ← match tblGet bt "matrix" with
          | none    => pure none
          | some mv =>
            match parseMatrixTable fileName s!"benchmarks.{id}.matrix" mv (externalRuntimes := inheritedRuntimes) with
            | .ok m    => pure (some m)
            | .error e => return .error e
        if let some m := bMatrix? then
          if !runtimes.isEmpty && !m.runtimes.isEmpty then
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' cannot set both 'runtimes' and 'matrix.runtime'"
          if !m.runtimes.isEmpty && !containsPlaceholder cmd "runtime" then
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'matrix.runtime' but 'command' does not contain '\{runtime}'"
          if !m.extras.isEmpty && m.runtimes.isEmpty && inheritedRuntimes.isEmpty then
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'matrix.extras' without 'matrix.runtime', top-level '[matrix].runtime', or 'runtimes'"
          if !m.extras.isEmpty && !containsPlaceholder cmd "runtime" then
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'matrix.extras' but 'command' does not contain '\{runtime}'"
          for (vk, _) in m.varAxes do
            if !containsPlaceholder cmd vk then
              return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets matrix axis '{vk}' but 'command' does not contain '\{{vk}}'"
        let jit ← match tblGet bt "jit" with
          | none                => pure none
          | some (.boolean _ b) => pure (some b)
          | some _              => return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'jit' must be a boolean"
        let suite ← match tblGet bt "suite" with
          | none                => pure false
          | some (.boolean _ b) => pure b
          | some _              =>
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'suite' must be a boolean"
        let seedEnv? ← match tblGet bt "seed_env" with
          | none => pure (none : Option (List String))
          | some sv =>
            match parseStrListStrict fileName s!"benchmarks.{id}.seed_env" sv with
            | .error e => return .error e
            | .ok xs =>
              let mut out : Array String := Array.emptyWithCapacity xs.length
              for k in xs do
                if !isEnvVarName k then
                  return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'seed_env' contains invalid env var name '{k}'"
                -- `seed_env` lists target RNG env vars that mirror `MEL_SUITE_SEED`, so all
                -- `MEL_SUITE_*` keys (including `MEL_SUITE_SEED`) and `MEL_TIMING_FD` are invalid here.
                if let .error e := checkUserEnvKey
                    s!"{fileName}: [[benchmarks]] entry '{id}' 'seed_env'" k (allowSuiteTuning := false) then
                  return .error e
                if !out.contains k then out := out.push k
              pure (some out.toList)
        if seedEnv?.isSome && !suite then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'seed_env' on a non-suite benchmark"
        let timeoutSeconds ← match tblGet bt "timeout_seconds" with
          | none => pure none
          | some tv =>
            match parsePosNatField fileName s!"benchmarks.{id}.timeout_seconds" tv with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let bMinStackMb ← match tblGet bt "min_stack_mb" with
          | none    => pure none
          | some sv =>
            match parsePosNatField fileName s!"benchmarks.{id}.min_stack_mb" sv with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let bBlocks ← match tblGet bt "blocks" with
          | none    => pure none
          | some bv =>
            match parsePosNatField fileName s!"benchmarks.{id}.blocks" bv with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let bMetric ← match tblGet bt "metric" with
          | none    => pure none
          | some mv =>
            match parseMetricField fileName s!"benchmarks.{id}.metric" mv with
            | .ok m    => pure (some m)
            | .error e => return .error e
        if suite && bMetric.isSome && bMetric != some .wall then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' is a suite benchmark and cannot set non-wall metric '{(bMetric.getD .wall).asStr}' (suite benchmarks only support 'wall')"
        let bBuildCmd? ← match tblGet bt "build_cmd" with
          | none                    => pure none
          | some (.string _ s)      => pure (some (if s.trimAscii.isEmpty then none else some s))
          | some (.boolean _ false) => pure (some none)
          | some _                  => return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'build_cmd' must be a string or false"
        let bBuildTimeoutSeconds ← match tblGet bt "build_timeout_seconds" with
          | none   => pure none
          | some v =>
            match parsePosNatField fileName s!"benchmarks.{id}.build_timeout_seconds" v with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let bSharePaths ← match tblGet bt "share_paths" with
          | none   => pure ([] : List String)
          | some v =>
            match parseStrListStrict fileName s!"benchmarks.{id}.share_paths" v >>= validateSharePaths fileName with
            | .ok xs   => pure xs
            | .error e => return .error e
        let bOwnedPrefixes? ← match tblGet bt "owned_prefixes" with
          | none   => pure none
          | some v =>
            match parseStrListStrict fileName s!"benchmarks.{id}.owned_prefixes" v with
            | .ok xs   => pure (some xs)
            | .error e => return .error e
        let bRopeBps? ← match tblGet bt "rope_percent" with
          | none   => pure none
          | some v =>
            match asBps? v with
            | some bps => pure (some bps)
            | none     => return .error s!"{fileName}: 'benchmarks.{id}.rope_percent' must be a non-negative number"
        let bRegBps? ← match tblGet bt "max_regression_percent" with
          | none   => pure none
          | some v =>
            match asBps? v with
            | some bps => pure (some bps)
            | none     => return .error s!"{fileName}: 'benchmarks.{id}.max_regression_percent' must be a non-negative number"
        let bLayoutFloorBps? ← match tblGet bt "layout_floor_percent" with
          | none   => pure none
          | some v =>
            match asBps? v with
            | some bps => pure (some bps)
            | none     => return .error s!"{fileName}: 'benchmarks.{id}.layout_floor_percent' must be a non-negative number"
        let bMaxMemRegBps? ← match tblGet bt "max_memory_regression_pct" with
          | none   => pure none
          | some v =>
            match asBps? v with
            | some bps => pure (some bps)
            | none     => return .error s!"{fileName}: 'benchmarks.{id}.max_memory_regression_pct' must be a non-negative number"
        let bMemFloorBytes? ← match tblGet bt "memory_floor_mb" with
          | none   => pure none
          | some v =>
            match asMbToBytes? v with
            | some bytes => pure (some bytes)
            | none       => return .error s!"{fileName}: 'benchmarks.{id}.memory_floor_mb' must be a non-negative number (MiB)"
        let bEnv ← match tblGet bt "env" with
          | none => pure ([] : List (String × String))
          | some ev =>
            match parseStringTable fileName s!"benchmarks.{id}.env" ev (allowEmptyVal := true) (isEnv := true) with
            | .ok xs   => pure xs
            | .error e => return .error e
        benches := benches.push {
          id, command := cmd, default := bDefault, scales, runtimes, matrix? := bMatrix?, jit, suite, seedEnv?,
          timeoutSeconds, minStackMb := bMinStackMb, blocks := bBlocks, metric := bMetric,
          buildCmd? := bBuildCmd?, buildTimeoutSeconds := bBuildTimeoutSeconds,
          sharePaths := bSharePaths, ownedPrefixes? := bOwnedPrefixes?,
          ropeBps? := bRopeBps?, regBps? := bRegBps?,
          layoutFloorBps? := bLayoutFloorBps?, maxMemRegBps? := bMaxMemRegBps?,
          memFloorBytes? := bMemFloorBytes?, env := bEnv
        }
    | some _ => return .error s!"{fileName}: 'benchmarks' must be an array of tables"
    let mut verifies : Array VerifySpec := #[]
    match tblGet t "verify" with
    | none => pure ()
    | some (.array _ vxs) =>
      for vv in vxs do
        let some vt := asTable? vv
          | return .error s!"{fileName}: each [[verify]] entry must be a table"
        if let .error e := checkAllowedKeys fileName "[[verify]]" vt
            ["name", "command", "benchmarks", "timeout_seconds", "min_stack_mb", "env"] then
          return .error e
        let some vcmd := tblGet vt "command" >>= asStr?
          | return .error s!"{fileName}: [[verify]] entry missing string 'command'"
        if vcmd.trimAscii.isEmpty then
          return .error s!"{fileName}: [[verify]] entry 'command' must be non-empty"
        if containsPlaceholder vcmd "input" then
          return .error s!"{fileName}: [[verify]] entry 'command' cannot contain '\{input}'"
        let vname ← match tblGet vt "name" with
          | none => pure none
          | some (.string _ s) =>
            let trimmed := s.trimAscii
            pure (if trimmed.isEmpty then none else some trimmed.copy)
          | some _ => return .error s!"{fileName}: [[verify]] entry 'name' must be a string"
        let vBenchmarks ← match tblGet vt "benchmarks" with
          | none => pure ([] : List String)
          | some bv =>
            let xs ← match parseStrListStrict fileName s!"verify.{vname.getD vcmd}.benchmarks" bv with
              | .ok xs   => pure xs
              | .error e => return .error e
            if xs.isEmpty then
              return .error s!"{fileName}: 'verify.{vname.getD vcmd}.benchmarks' must be a non-empty array of benchmark ids"
            let mut dedup : Array String := Array.emptyWithCapacity xs.length
            let avail := String.intercalate ", " (benches.toList.map (·.id))
            for bid in xs do
              if !benches.any (·.id == bid) then
                return .error s!"{fileName}: [[verify]] entry '{vname.getD vcmd}' references unknown benchmark '{bid}' (available: {if avail.isEmpty then "none" else avail})"
              if !dedup.contains bid then dedup := dedup.push bid
            pure dedup.toList
        let timeoutSeconds ← match tblGet vt "timeout_seconds" with
          | none => pure none
          | some tv =>
            match parsePosNatField fileName s!"verify.{vname.getD vcmd}.timeout_seconds" tv with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let vMinStackMb ← match tblGet vt "min_stack_mb" with
          | none    => pure none
          | some sv =>
            match parsePosNatField fileName s!"verify.{vname.getD vcmd}.min_stack_mb" sv with
            | .ok n    => pure (some n)
            | .error e => return .error e
        let vEnv ← match tblGet vt "env" with
          | none => pure ([] : List (String × String))
          | some ev =>
            match parseStringTable fileName s!"verify.{vname.getD vcmd}.env" ev (allowEmptyVal := true) (isEnv := true) (allowSuiteTuning := false) with
            | .ok xs   => pure xs
            | .error e => return .error e
        verifies := verifies.push { name := vname, command := vcmd, benchmarks := vBenchmarks, timeoutSeconds, minStackMb := vMinStackMb, env := vEnv }
    | some _ => return .error s!"{fileName}: 'verify' must be an array of tables"
    return .ok {
      language := defaultLang
      buildCmd
      buildTimeoutSeconds
      shareCaches
      warmWorktrees
      sharePaths
      ownedPrefixes := owned
      vars := topVars
      uvDefaults
      matrix? := topMatrix?
      runtimeAliases
      uvRuntimes
      cmdRuntimes
      env := globalEnv
      benchmarks := benches.toList
      verify := verifies.toList
      minStackMb := topMinStackMb
      metric := objMetric
      ropeBps, regBps, layoutFloorBps := floorBps, maxMemRegBps := maxMemBps, memFloorBytes, blocks
    }

public def loadConfig (pathOpt : Option String := none) (dir : String := ".") : IO (Except String Config) := do
  let base := normDir dir
  let repoRoot ← try pure (← IO.FS.realPath base).toString catch _ => pure base.toString
  let (lang, buildCmd, floorBps) ← detectLanguage base.toString
  let path : System.FilePath := match pathOpt with
    | some p => ⟨p⟩
    | none   => base / "melpomene.toml"
  if ← path.pathExists then
    let text ← try IO.FS.readFile path
      catch e => return .error s!"failed to read config '{path}': {e}"
    match ← parseTomlString text path.toString floorBps lang buildCmd with
    | .ok cfg  => cfg.expandPlaceholders repoRoot path.toString
    | .error e => return .error e
  else if pathOpt.isSome then
    return .error s!"config file not found: {path}"
  else
    return .ok { language := lang, repoRoot, buildCmd, layoutFloorBps := floorBps }

end Melpomene.Config
