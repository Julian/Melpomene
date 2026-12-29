import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Melpomene.Exec

namespace Melpomene.Suite

open Lean Melpomene.Exec

/-- Parse `pattern` into lowercase `(includeAndClauses, excludeTerms)`.
    Commas separate OR clauses, `+` within a positive clause requires ALL subterms (AND),
    and a leading `!` excludes any target containing that substring.
    Examples: `"fhir"`, `"is_valid,contains"`, `"is_valid+openapi,!zuora"`, `"!sourcemeta"`. -/
def parseFilterClauses (pattern : String) : List (List String) × List String :=
  let parts := (pattern.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let neg := parts.filterMap fun p =>
    if p.startsWith "!" then
      let rest := (p.drop 1).trimAscii.toString.toLower
      if rest.isEmpty then none else some rest
    else none
  let pos := parts.filterMap fun p =>
    if p.startsWith "!" then none
    else
      let subs := (p.splitOn "+").map (·.trimAscii.toString.toLower) |>.filter (!·.isEmpty)
      if subs.isEmpty then none else some subs
  (pos, neg)

def hasEffectiveFilterTerms (pattern : String) : Bool :=
  let (pos, neg) := parseFilterClauses pattern
  !pos.isEmpty || !neg.isEmpty

/-- Match `target` against a comma-separated OR / `+`-AND / `!`-NOT case-insensitive substring filter. -/
def matchesFilter (pattern target : String) : Bool :=
  let tLow := target.toLower
  let (pos, neg) := parseFilterClauses pattern
  (pos.isEmpty || pos.any (fun clause => clause.all (fun term => tLow.contains term))) &&
  neg.all (fun n => !tLow.contains n)

/-- Derive a default group name from a case id (`foo[bar]` -> `foo`, `mod::fn` -> `mod`). -/
def deriveCaseGroup (caseId : String) : String :=
  match caseId.splitOn "[" with
  | pfx :: _ :: _ =>
    let t := pfx.trimAscii.toString
    if t.isEmpty then caseId else t
  | _ =>
    match caseId.splitOn "::" with
    | pfx :: _ :: _ =>
      let t := pfx.trimAscii.toString
      if t.isEmpty then caseId else t
    | _ => caseId

structure SuiteCaseSample where
  id        : String
  group     : String
  totalNs   : Nat
  iters     : Nat
  parity    : Option String := none
  extraInfo : Option String := none
  skipped   : Option String := none
  deriving Repr, BEq, Inhabited

def SuiteCaseSample.isActive (c : SuiteCaseSample) : Bool :=
  c.skipped.isNone

def SuiteCaseSample.nsPerIter (c : SuiteCaseSample) : Nat :=
  if c.iters == 0 then c.totalNs else c.totalNs / c.iters

structure SuiteRunResult where
  cases : Array SuiteCaseSample
  deriving Repr, BEq

private def jsonAsNatStrict? : Json → Option Nat
  | Json.num jn =>
    if jn.exponent == 0 && jn.mantissa >= 0 then some jn.mantissa.toNat else none
  | _ => none

private def jsonObjField? (j : Json) (key : String) : Option Json :=
  match j.getObjVal? key with
  | .ok v    => some v
  | .error _ => none

/-- Parse a suite protocol JSON payload (`{"cases": [...]}`) emitted to `MEL_SUITE_OUT`.
    Fails closed on malformed JSON, empty cases, duplicate case ids, negative/fractional timings,
    non-positive `iters`, or runs where every matched case was skipped. -/
def parseSuiteCaseJson (cj : Json) (idx : Nat := 0) : Except String SuiteCaseSample := do
  let Json.obj _ := cj
    | throw s!"suite case #{idx}: expected JSON object"
  let id ← match jsonObjField? cj "id" with
    | some (Json.str s) =>
      let t := s.trimAscii.toString
      if t.isEmpty then throw s!"suite case #{idx}: 'id' must be non-empty"
      else .ok t
    | _ => throw s!"suite case #{idx}: missing string 'id'"
  let group ← match jsonObjField? cj "group" with
    | none | some Json.null => .ok (deriveCaseGroup id)
    | some (Json.str s) =>
      let t := s.trimAscii.toString
      .ok (if t.isEmpty then deriveCaseGroup id else t)
    | some _ => throw s!"suite case '{id}': 'group' must be a string or null"
  let skipped ← match jsonObjField? cj "skipped" with
    | none | some Json.null | some (Json.bool false) => .ok none
    | some (Json.bool true) => .ok (some "skipped")
    | some (Json.str s) =>
      let t := s.trimAscii.toString
      .ok (some (if t.isEmpty then "skipped" else t))
    | some _ => throw s!"suite case '{id}': 'skipped' must be boolean, string, or null"
  if skipped.isSome then
    return { id, group, totalNs := 0, iters := 0, skipped }
  let totalNs ← match jsonObjField? cj "total_ns" with
    | some v =>
      match jsonAsNatStrict? v with
      | some n => .ok n
      | none   => throw s!"suite case '{id}': 'total_ns' must be a non-negative integer"
    | none => throw s!"suite case '{id}': missing integer 'total_ns'"
  let iters ← match jsonObjField? cj "iters" with
    | none | some Json.null => .ok 1
    | some v =>
      match jsonAsNatStrict? v with
      | some n =>
        if n > 0 then .ok n
        else throw s!"suite case '{id}': 'iters' must be a positive integer"
      | none => throw s!"suite case '{id}': 'iters' must be a positive integer"
  let parity : Option String := match jsonObjField? cj "parity" with
    | none | some Json.null => none
    | some other            => some other.compress
  let extraInfo : Option String := match jsonObjField? cj "extra_info" with
    | none | some Json.null => none
    | some other            => some other.compress
  return { id, group, totalNs, iters, parity, extraInfo, skipped := none }

def parseSuiteJson (raw : String) : Except String SuiteRunResult := do
  let doc ← match Json.parse raw with
    | .ok j    => .ok j
    | .error e => .error s!"invalid MEL_SUITE_OUT JSON: {e}"
  let casesJson ← match doc.getObjVal? "cases" with
    | .ok (Json.arr xs) => .ok xs
    | .ok _             => .error "MEL_SUITE_OUT 'cases' must be a JSON array"
    | .error _          => .error "MEL_SUITE_OUT JSON object missing 'cases' array"
  if casesJson.isEmpty then
    throw "suite produced 0 cases (check --filter pattern)"
  let mut out : Array SuiteCaseSample := Array.mkEmpty casesJson.size
  let mut seen : Std.HashSet String := {}
  let mut activeCount : Nat := 0
  for i in [0:casesJson.size] do
    let sample ← parseSuiteCaseJson casesJson[i]! i
    if seen.contains sample.id then
      throw s!"suite produced duplicate case id '{sample.id}'"
    seen := seen.insert sample.id
    if sample.isActive then activeCount := activeCount + 1
    out := out.push sample
  if activeCount == 0 then
    let ex := out[0]!
    throw s!"all {out.size} matched suite cases were skipped (e.g. {ex.id}: {ex.skipped.getD "skipped"})"
  return { cases := out }

def loadSuiteResultFile (path : String) : IO (Except String SuiteRunResult) := do
  let fp : System.FilePath := ⟨path⟩
  if !(← fp.pathExists) then
    return .error "suite command succeeded but did not write MEL_SUITE_OUT"
  let raw ← try IO.FS.readFile fp
    catch e => return .error s!"failed to read MEL_SUITE_OUT: {e}"
  return parseSuiteJson raw

/-- Verify exact case-set, group, skip-status, iteration-count, parity-digest, and `extra_info`
    parity between baseline and candidate suite runs (and against Block 0 `template?` when set).
    When `allowSkipIntersection = true` (used in cross-runtime `--base-runtime`/`--cand-runtime`
    comparisons), a case explicitly marked `skipped` on one runtime is intersected out as skipped
    on initial alignment (`template? = none`) while still requiring exact case-id sets and strict
    parity on all common active cases.
    Returns `(alignedBaseActive, alignedCandActive, alignedSkipped)` in canonical case order. -/
def checkSuitePairParity (base cand : SuiteRunResult)
    (template? : Option SuiteRunResult := none)
    (allowSkipIntersection : Bool := false) :
    Except String (Array SuiteCaseSample × Array SuiteCaseSample × Array SuiteCaseSample) := do
  let mut baseMap : Std.HashMap String SuiteCaseSample := {}
  for c in base.cases do baseMap := baseMap.insert c.id c
  let mut candMap : Std.HashMap String SuiteCaseSample := {}
  for c in cand.cases do candMap := candMap.insert c.id c
  let refCases := match template? with | some t => t.cases | none => base.cases
  if base.cases.size != cand.cases.size then
    throw s!"suite case count mismatch: baseline produced {base.cases.size}, candidate produced {cand.cases.size}"
  if let some t := template? then
    if base.cases.size != t.cases.size then
      throw s!"suite case count drifted across blocks (expected {t.cases.size}, got {base.cases.size})"
  let mut baseAct : Array SuiteCaseSample := Array.mkEmpty refCases.size
  let mut candAct : Array SuiteCaseSample := Array.mkEmpty refCases.size
  let mut skipped : Array SuiteCaseSample := #[]
  for r in refCases do
    let some b := baseMap.get? r.id
      | throw s!"suite case '{r.id}' missing in baseline"
    let some c := candMap.get? r.id
      | throw s!"suite case '{r.id}' missing in candidate"
    if b.group != c.group then
      throw s!"suite case '{r.id}' group mismatch ('{b.group}' vs '{c.group}')"
    if let some _ := template? then
      if b.group != r.group then
        throw s!"suite case '{r.id}' group drifted across blocks ('{r.group}' vs '{b.group}')"
      if allowSkipIntersection then
        let bothActive := b.isActive && c.isActive
        if bothActive != r.isActive then
          throw s!"suite case '{r.id}' skip status drifted across blocks"
        if !bothActive then
          let rBaseOnly := (r.skipped.map (·.startsWith "skipped on baseline: ")).getD false
          let rCandOnly := (r.skipped.map (·.startsWith "skipped on candidate: ")).getD false
          let bOnly := (!b.isActive && c.isActive) ||
            (!b.isActive && !c.isActive && (b.skipped.map (·.startsWith "skipped on baseline: ")).getD false)
          let cOnly := (b.isActive && !c.isActive) ||
            (!b.isActive && !c.isActive && (b.skipped.map (·.startsWith "skipped on candidate: ")).getD false)
          if bOnly != rBaseOnly || cOnly != rCandOnly then
            throw s!"suite case '{r.id}' skip side drifted across blocks"
      else
        if b.isActive != c.isActive then
          throw s!"suite case '{r.id}' skip status mismatch between baseline and candidate"
        if b.isActive != r.isActive then
          throw s!"suite case '{r.id}' skip status drifted across blocks"
    else
      if !allowSkipIntersection && b.isActive != c.isActive then
        throw s!"suite case '{r.id}' skip status mismatch between baseline and candidate"
    if b.isActive && c.isActive then
      if b.iters != c.iters then
        throw s!"suite case '{r.id}' iteration count mismatch ({b.iters} vs {c.iters})"
      if b.parity != c.parity then
        throw s!"suite case '{r.id}' parity mismatch ({b.parity.getD "null"} vs {c.parity.getD "null"})"
      if b.extraInfo != c.extraInfo then
        throw s!"suite case '{r.id}' extra_info mismatch between baseline and candidate"
      if let some _ := template? then
        if b.iters != r.iters then
          throw s!"suite case '{r.id}' iteration count drifted across blocks (expected {r.iters}, got {b.iters})"
        if b.parity != r.parity then
          throw s!"suite case '{r.id}' parity drifted across blocks (expected {r.parity.getD "null"}, got {b.parity.getD "null"})"
        if b.extraInfo != r.extraInfo then
          throw s!"suite case '{r.id}' extra_info drifted across blocks"
      baseAct := baseAct.push b
      candAct := candAct.push c
    else
      let skReason : Option String :=
        match b.skipped, c.skipped with
        | some rb, some rc => if rb == rc then some rb else some s!"baseline: {rb}; candidate: {rc}"
        | some rb, none    => some s!"skipped on baseline: {rb}"
        | none, some rc    => some s!"skipped on candidate: {rc}"
        | none, none       => r.skipped.orElse fun _ => some "skipped"
      skipped := skipped.push { b with totalNs := 0, iters := 0, skipped := skReason }
  if baseAct.isEmpty then
    throw "suite produced 0 active cases"
  return (baseAct, candAct, skipped)

/-- Write locked per-case iteration counts from Block 0 baseline warmup to `MEL_SUITE_CALIBRATION`. -/
def writeCalibrationFile (path : String) (baseActive : Array SuiteCaseSample) : IO Unit := do
  let obj := Json.mkObj (baseActive.toList.map fun c => (c.id, toJson c.iters))
  IO.FS.writeFile ⟨path⟩ obj.compress

/-- Environment keys managed by the suite protocol, scrubbed from `build_cmd`, `[[verify]]`,
    and user env overrides so Melpomene retains authoritative control. -/
def scrubSuiteEnvKeys : Array String :=
  #["MEL_SUITE_OUT", "MEL_SUITE_CALIBRATION", "MEL_SUITE_FILTER",
    "MEL_SUITE_WORKER", "MEL_SUITE_TIMEOUT_S", "MEL_SUITE_JIT",
    "MEL_SUITE_LIST", "MEL_SUITE_SMOKE", "MEL_SUITE_ACTIVE_ONLY",
    "MEL_SUITE_MIN_STACK_BYTES", "MEL_SUITE_STACK_RAISED"]

/-- Strip Melpomene-managed suite keys from a user/config env array so `[env]` entries cannot
    override `unsetEnv` or Melpomene-injected suite paths. -/
def stripSuiteEnv (env : Array (String × String)) : Array (String × String) :=
  env.filter fun (k, _) => !scrubSuiteEnvKeys.contains k

/-- Build `(env, unsetEnv)` for a suite execution (or suite live-profile capture), stripping any
    user-supplied `MEL_SUITE_*` entries, setting `MEL_SUITE_JIT=1` when `isJit = true`, and
    explicitly unsetting `MEL_SUITE_CALIBRATION`, `MEL_SUITE_FILTER` (when `none`),
    `MEL_SUITE_ACTIVE_ONLY` (when `false`), `MEL_SUITE_JIT` (when `false`), and worker/list/smoke
    keys so one-shot / profiler runs never accidentally enter worker RPC, list-only, or smoke mode. -/
def buildSuiteRunEnv (baseEnv : Array (String × String)) (outPath : String)
    (calPath? filter? : Option String) (activeOnly : Bool := false) (isJit : Bool := false) :
    Array (String × String) × Array String :=
  let clean := stripSuiteEnv baseEnv
  let env := clean ++ #[("MEL_SUITE_OUT", outPath)] ++
    (match calPath? with | some cp => #[("MEL_SUITE_CALIBRATION", cp)] | none => #[]) ++
    (match filter? with | some f => #[("MEL_SUITE_FILTER", f)] | none => #[]) ++
    (if activeOnly then #[("MEL_SUITE_ACTIVE_ONLY", "1")] else #[]) ++
    (if isJit then #[("MEL_SUITE_JIT", "1")] else #[])
  let unsetEnv :=
    #["MEL_SUITE_WORKER", "MEL_SUITE_TIMEOUT_S", "MEL_SUITE_LIST", "MEL_SUITE_SMOKE",
      "MEL_SUITE_MIN_STACK_BYTES", "MEL_SUITE_STACK_RAISED"] ++
    (if !isJit then #["MEL_SUITE_JIT"] else #[]) ++
    (if calPath?.isNone then #["MEL_SUITE_CALIBRATION"] else #[]) ++
    (if filter?.isNone then #["MEL_SUITE_FILTER"] else #[]) ++
    (if !activeOnly then #["MEL_SUITE_ACTIVE_ONLY"] else #[])
  (env, unsetEnv)

/-- Append CLI passthrough arguments after `--` in a `{py_suite}` argv (checking for an existing
    `--` separator ONLY strictly after the `{py_suite}` token so pre-suite wrappers like
    `env -- python3 {py_suite} bench.py` are handled properly). -/
def appendSuiteArgs (argv extraArgs : Array String) : Array String :=
  if extraArgs.isEmpty then argv
  else
    let hasPostSuiteSep := match argv.findIdx? (·.contains "{py_suite}") with
      | some idx => (argv.extract (idx + 1) argv.size).contains "--"
      | none     => argv.contains "--"
    if hasPostSuiteSep then argv ++ extraArgs
    else argv ++ #["--"] ++ extraArgs

/-- Bundled zero-dependency stdlib Python suite driver expanded for `{py_suite}`.
    Supports both one-shot (`MEL_SUITE_OUT`) and per-case hot-interleaved JSONL worker mode
    (`MEL_SUITE_WORKER=1`). Compiles a per-case monomorphic loop runner so PyPy's tracing JIT
    keeps distinct trace entry points per case and reuses the same loop PC across warmup,
    calibration, and measurement; uses `pypyjit.set_compile_hook` for JIT convergence warmup;
    freezes loaded fixtures out of cyclic GC (`gc.freeze()` on CPython); captures exact fd-1
    stdout hashes for parity; and enforces per-command `SIGALRM` timeouts. -/
def melPySuiteScript : String :=
  "import functools, gc, hashlib, importlib, importlib.machinery, importlib.util, json, math, os, pathlib, resource, signal, sys, tempfile, time, traceback, types\n" ++
  "_req_stack = int(os.environ.get('MEL_SUITE_MIN_STACK_BYTES', '0') or '0')\n" ++
  "if _req_stack > 0 and os.environ.get('MEL_SUITE_STACK_RAISED', '') != '1' and sys.executable:\n" ++
  "    try:\n" ++
  "        _soft, _hard = resource.getrlimit(resource.RLIMIT_STACK)\n" ++
  "        _target = _req_stack if _hard == resource.RLIM_INFINITY else min(_req_stack, _hard)\n" ++
  "        if _soft != resource.RLIM_INFINITY and _target > _soft:\n" ++
  "            resource.setrlimit(resource.RLIMIT_STACK, (_target, _hard))\n" ++
  "            os.environ['MEL_SUITE_STACK_RAISED'] = '1'\n" ++
  "            _orig = list(getattr(sys, 'orig_argv', []) or [])\n" ++
  "            _exec_argv = [sys.executable] + (_orig[1:] if len(_orig) > 1 else list(sys.argv))\n" ++
  "            os.execv(sys.executable, _exec_argv)\n" ++
  "    except Exception:\n" ++
  "        pass\n" ++
  "os.environ.pop('MEL_SUITE_STACK_RAISED', None)\n" ++
  "os.environ.pop('MEL_SUITE_MIN_STACK_BYTES', None)\n" ++
  "try:\n" ++
  "    import pypyjit as _pypyjit\n" ++
  "except ImportError:\n" ++
  "    _pypyjit = None\n" ++
  "_UNSET = object()\n" ++
  "def _parse_filter(raw):\n" ++
  "    pos, neg = [], []\n" ++
  "    for part in raw.split(','):\n" ++
  "        s = part.strip()\n" ++
  "        if not s:\n" ++
  "            continue\n" ++
  "        if s.startswith('!'):\n" ++
  "            r = s[1:].strip().lower()\n" ++
  "            if r:\n" ++
  "                neg.append(r)\n" ++
  "        else:\n" ++
  "            subs = [t.strip().lower() for t in s.split('+') if t.strip()]\n" ++
  "            if subs:\n" ++
  "                pos.append(subs)\n" ++
  "    return pos, neg\n" ++
  "def _compact_parity(val):\n" ++
  "    if val is None:\n" ++
  "        return None\n" ++
  "    s = str(val)\n" ++
  "    if len(s) > 256:\n" ++
  "        return 'sha256:' + hashlib.sha256(s.encode('utf-8', 'surrogatepass')).hexdigest()\n" ++
  "    return s\n" ++
  "def _peak_mem_bytes():\n" ++
  "    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss\n" ++
  "    return int(rss) if sys.platform == 'darwin' else int(rss) * 1024\n" ++
  "def _snapshot_closure(fn, memo=None, scope_globals=None):\n" ++
  "    if memo is None:\n" ++
  "        memo = {}\n" ++
  "    if isinstance(fn, functools.partial):\n" ++
  "        nf = _snapshot_closure(fn.func, memo, scope_globals)\n" ++
  "        if nf is fn.func:\n" ++
  "            return fn\n" ++
  "        return functools.partial(nf, *fn.args, **fn.keywords)\n" ++
  "    if isinstance(fn, types.MethodType):\n" ++
  "        nf = _snapshot_closure(fn.__func__, memo, scope_globals)\n" ++
  "        if nf is fn.__func__:\n" ++
  "            return fn\n" ++
  "        return types.MethodType(nf, fn.__self__)\n" ++
  "    if isinstance(fn, types.FunctionType) and getattr(fn, '__closure__', None):\n" ++
  "        if scope_globals is not None and fn.__globals__ is not scope_globals:\n" ++
  "            return fn\n" ++
  "        fid = id(fn)\n" ++
  "        if fid in memo:\n" ++
  "            return memo[fid]\n" ++
  "        sg = fn.__globals__ if scope_globals is None else scope_globals\n" ++
  "        try:\n" ++
  "            new_cells = []\n" ++
  "            fill = []\n" ++
  "            for c in fn.__closure__:\n" ++
  "                try:\n" ++
  "                    val = c.cell_contents\n" ++
  "                except ValueError:\n" ++
  "                    new_cells.append(c)\n" ++
  "                    continue\n" ++
  "                nc = types.CellType()\n" ++
  "                new_cells.append(nc)\n" ++
  "                fill.append((nc, val))\n" ++
  "            f2 = types.FunctionType(\n" ++
  "                fn.__code__, fn.__globals__, fn.__name__, fn.__defaults__,\n" ++
  "                tuple(new_cells),\n" ++
  "            )\n" ++
  "            memo[fid] = f2\n" ++
  "            for nc, val in fill:\n" ++
  "                if isinstance(val, (types.FunctionType, functools.partial, types.MethodType)):\n" ++
  "                    nc.cell_contents = _snapshot_closure(val, memo, sg)\n" ++
  "                else:\n" ++
  "                    nc.cell_contents = val\n" ++
  "            if fn.__kwdefaults__ is not None:\n" ++
  "                f2.__kwdefaults__ = dict(fn.__kwdefaults__)\n" ++
  "            if fn.__dict__:\n" ++
  "                f2.__dict__.update(fn.__dict__)\n" ++
  "            if getattr(fn, '__annotations__', None):\n" ++
  "                f2.__annotations__ = dict(fn.__annotations__)\n" ++
  "            tp = getattr(fn, '__type_params__', None)\n" ++
  "            if tp is not None:\n" ++
  "                try:\n" ++
  "                    f2.__type_params__ = tp\n" ++
  "                except (TypeError, AttributeError):\n" ++
  "                    pass\n" ++
  "            return f2\n" ++
  "        except (TypeError, ValueError, AttributeError):\n" ++
  "            return fn\n" ++
  "    return fn\n" ++
  "def _make_case_runner(fn, args, kwargs):\n" ++
  "    ns = {'_fn': fn}\n" ++
  "    if kwargs:\n" ++
  "        ns['_a'] = args; ns['_kw'] = kwargs\n" ++
  "        src = 'def _run(n):\\n    fn = _fn; a = _a; kw = _kw; r = None\\n    for _ in range(n):\\n        r = fn(*a, **kw)\\n    return r\\n'\n" ++
  "    elif not args:\n" ++
  "        src = 'def _run(n):\\n    fn = _fn; r = None\\n    for _ in range(n):\\n        r = fn()\\n    return r\\n'\n" ++
  "    elif len(args) == 1:\n" ++
  "        ns['_a0'] = args[0]\n" ++
  "        src = 'def _run(n):\\n    fn = _fn; a0 = _a0; r = None\\n    for _ in range(n):\\n        r = fn(a0)\\n    return r\\n'\n" ++
  "    elif len(args) == 2:\n" ++
  "        ns['_a0'] = args[0]; ns['_a1'] = args[1]\n" ++
  "        src = 'def _run(n):\\n    fn = _fn; a0 = _a0; a1 = _a1; r = None\\n    for _ in range(n):\\n        r = fn(a0, a1)\\n    return r\\n'\n" ++
  "    else:\n" ++
  "        ns['_a'] = args\n" ++
  "        src = 'def _run(n):\\n    fn = _fn; a = _a; r = None\\n    for _ in range(n):\\n        r = fn(*a)\\n    return r\\n'\n" ++
  "    exec(compile(src, __file__, 'exec'), ns)\n" ++
  "    return ns['_run']\n" ++
  "class SuiteContext:\n" ++
  "    def __init__(self, filter_str, cal_map, explicit_target_ns, max_warm_ns, register_only=False, list_only=False, smoke_only=False, extra_args=None, active_only=False):\n" ++
  "        self._pos, self._neg = _parse_filter(filter_str)\n" ++
  "        self._cal = cal_map\n" ++
  "        self._explicit_target_ns = explicit_target_ns\n" ++
  "        self._max_warm_ns = max_warm_ns\n" ++
  "        self._register_only = register_only\n" ++
  "        self._list_only = list_only\n" ++
  "        self._smoke_only = smoke_only\n" ++
  "        self._active_only = active_only\n" ++
  "        self.args = list(extra_args) if extra_args else []\n" ++
  "        self._is_jit = (sys.implementation.name in ('pypy', 'graalpy', 'jython') or os.environ.get('MEL_SUITE_JIT', '') == '1')\n" ++
  "        self._default_group = 'default'\n" ++
  "        self.results = []\n" ++
  "        self._specs = []\n" ++
  "        self._iters = {}\n" ++
  "        self._seen = set()\n" ++
  "        self._in_window = False\n" ++
  "        self._pypy_loop_thr = 1055\n" ++
  "        self._pypy_fn_thr = 1650\n" ++
  "        if _pypyjit is not None:\n" ++
  "            try:\n" ++
  "                _defs = getattr(_pypyjit, 'defaults', None) or {}\n" ++
  "                self._pypy_loop_thr = max(1050, int(_defs.get('threshold', 1039)) + 16)\n" ++
  "                self._pypy_fn_thr = max(1650, int(_defs.get('function_threshold', 1619)) + 31)\n" ++
  "            except Exception:\n" ++
  "                self._pypy_loop_thr = 1055\n" ++
  "                self._pypy_fn_thr = 1650\n" ++
  "        tfd = os.environ.get('MEL_TIMING_FD', '')\n" ++
  "        try:\n" ++
  "            parsed_fd = int(tfd) if tfd else -1\n" ++
  "            self._timing_fd = parsed_fd if parsed_fd >= 3 else -1\n" ++
  "        except ValueError:\n" ++
  "            self._timing_fd = -1\n" ++
  "    def _target_ns(self, active_count):\n" ++
  "        if self._explicit_target_ns is not None:\n" ++
  "            return self._explicit_target_ns\n" ++
  "        if self._register_only:\n" ++
  "            return 5_000_000\n" ++
  "        return 5_000_000 if active_count >= 20 else 10_000_000\n" ++
  "    def _full_id(self, name, group):\n" ++
  "        grp = (self._default_group if group is None else str(group)).strip()\n" ++
  "        if not grp:\n" ++
  "            grp = self._default_group.strip() or 'suite'\n" ++
  "        nm = '' if name is None else str(name).strip()\n" ++
  "        if not nm or nm == grp:\n" ++
  "            return grp, grp\n" ++
  "        if nm.startswith(f'{grp}['):\n" ++
  "            return nm, grp\n" ++
  "        return f'{grp}[{nm}]', grp\n" ++
  "    def selected(self, name, *, group=None):\n" ++
  "        full_id, _ = self._full_id(name, group)\n" ++
  "        low = full_id.lower()\n" ++
  "        if self._pos and not any(all(t in low for t in clause) for clause in self._pos):\n" ++
  "            return False\n" ++
  "        if any(n in low for n in self._neg):\n" ++
  "            return False\n" ++
  "        return True\n" ++
  "    def _emit_ready(self):\n" ++
  "        if not self._in_window and self._timing_fd >= 3:\n" ++
  "            self._in_window = True\n" ++
  "            try:\n" ++
  "                os.write(self._timing_fd, b'READY\\n')\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "    def _emit_done(self):\n" ++
  "        if self._in_window and self._timing_fd >= 3:\n" ++
  "            self._in_window = False\n" ++
  "            try:\n" ++
  "                os.write(self._timing_fd, b'DONE\\n')\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "    def _check_expect(self, full_id, res, expect):\n" ++
  "        if expect is _UNSET:\n" ++
  "            return\n" ++
  "        if expect is None or isinstance(expect, bool):\n" ++
  "            ok = (res is expect)\n" ++
  "        elif isinstance(res, bool):\n" ++
  "            ok = False\n" ++
  "        else:\n" ++
  "            ok = (res == expect)\n" ++
  "        if not ok:\n" ++
  "            raise AssertionError(f'{full_id}: expected {expect!r}, got {res!r}')\n" ++
  "    def _warmup_case(self, full_id, run, expect, warmup, locked_iters=None):\n" ++
  "        if warmup is not None:\n" ++
  "            w = max(0, int(warmup))\n" ++
  "            if w > 0:\n" ++
  "                self._check_expect(full_id, run(w), expect)\n" ++
  "            return None\n" ++
  "        if not self._is_jit:\n" ++
  "            # Match baseline calibration warmup symmetrically on non-JIT workers so both sides\n" ++
  "            # cross CPython PEP 659 bytecode specialization thresholds and warm freelists.\n" ++
  "            n_warm = max(1, int(locked_iters)) if locked_iters is not None else 1\n" ++
  "            self._check_expect(full_id, run(n_warm), expect)\n" ++
  "            return None\n" ++
  "        # JIT convergence warmup using the case's own monomorphic runner:\n" ++
  "        # wait for 3 consecutive compile-free windows within 8% after crossing\n" ++
  "        # call/time thresholds so bridges finish compiling before timed rounds begin.\n" ++
  "        ctr = [0]\n" ++
  "        if _pypyjit is not None:\n" ++
  "            def _hook(_info):\n" ++
  "                ctr[0] += 1\n" ++
  "            try:\n" ++
  "                _pypyjit.set_compile_hook(_hook, operations=False)\n" ++
  "            except TypeError:\n" ++
  "                _pypyjit.set_compile_hook(_hook)\n" ++
  "        try:\n" ++
  "            w0 = time.perf_counter_ns()\n" ++
  "            res = run(1)\n" ++
  "            t2 = time.perf_counter_ns()\n" ++
  "            self._check_expect(full_id, res, expect)\n" ++
  "            first_dt = t2 - w0\n" ++
  "            if first_dt >= self._max_warm_ns:\n" ++
  "                return float(max(1, first_dt))\n" ++
  "            wcalls = 1\n" ++
  "            batch = 1\n" ++
  "            quiet = 0\n" ++
  "            rates = []\n" ++
  "            last_rate = float(max(1, first_dt))\n" ++
  "            while True:\n" ++
  "                rem = self._max_warm_ns - (time.perf_counter_ns() - w0)\n" ++
  "                if rem <= 0:\n" ++
  "                    break\n" ++
  "                if last_rate > 0:\n" ++
  "                    if batch > 1 and last_rate * batch > rem:\n" ++
  "                        batch = max(1, int(rem / last_rate))\n" ++
  "                    if batch == 1 and wcalls >= 2 and last_rate > rem * 1.25:\n" ++
  "                        break\n" ++
  "                c0 = ctr[0]\n" ++
  "                wt0 = time.perf_counter_ns()\n" ++
  "                res = run(batch)\n" ++
  "                wdt = time.perf_counter_ns() - wt0\n" ++
  "                wcalls += batch\n" ++
  "                if wdt > 0:\n" ++
  "                    last_rate = wdt / batch\n" ++
  "                if ctr[0] > c0:\n" ++
  "                    quiet = 0\n" ++
  "                    rates.clear()\n" ++
  "                elif wdt >= 5_000_000 or batch >= 1_000_000:\n" ++
  "                    quiet += 1\n" ++
  "                    rates.append(wdt / batch if wdt > 0 else 1.0 / batch)\n" ++
  "                elapsed = time.perf_counter_ns() - w0\n" ++
  "                # On PyPy, require crossing function_threshold (1619+) whenever reachable within\n" ++
  "                # max_warm_ns (never settling early at loop_thr simply because an inner loop\n" ++
  "                # compiled at call #50), smoothly settling at loop_thr (1039+) when\n" ++
  "                # function_threshold would exceed max_warm_ns, and only bailing early at\n" ++
  "                # 250-300ms on genuinely slow cases (>= 10 ms/call) so 2-8 ms/call interpreted\n" ++
  "                # loops that speed up 5x once JIT-compiled are never cut short.\n" ++
  "                if _pypyjit is None:\n" ++
  "                    ready_ok = (wcalls >= 2000 or elapsed >= 200_000_000)\n" ++
  "                else:\n" ++
  "                    est_to_fn = last_rate * max(0, self._pypy_fn_thr - wcalls)\n" ++
  "                    if wcalls >= self._pypy_fn_thr:\n" ++
  "                        ready_ok = True\n" ++
  "                    elif wcalls >= self._pypy_loop_thr:\n" ++
  "                        ready_ok = (elapsed + est_to_fn > self._max_warm_ns)\n" ++
  "                    elif last_rate >= 10_000_000:\n" ++
  "                        ready_ok = (elapsed >= (250_000_000 if ctr[0] > 0 else 300_000_000))\n" ++
  "                    else:\n" ++
  "                        ready_ok = False\n" ++
  "                if quiet >= 3 and ready_ok:\n" ++
  "                    tail = sorted(rates[-3:])\n" ++
  "                    if tail[1] > 0 and (tail[2] - tail[0]) <= tail[1] * 0.08:\n" ++
  "                        break\n" ++
  "                if wdt < 6_000_000:\n" ++
  "                    if wdt <= 0:\n" ++
  "                        batch = min(1_000_000, batch * 8)\n" ++
  "                    else:\n" ++
  "                        batch = min(1_000_000, max(batch + 1, int(batch * 8_000_000 / wdt)))\n" ++
  "                elif wdt > 25_000_000 and batch > 1:\n" ++
  "                    batch = max(1, batch // 2)\n" ++
  "            self._check_expect(full_id, res, expect)\n" ++
  "            if rates:\n" ++
  "                return float(rates[-1])\n" ++
  "            return float(max(1.0, last_rate))\n" ++
  "        finally:\n" ++
  "            if _pypyjit is not None:\n" ++
  "                _pypyjit.set_compile_hook(None)\n" ++
  "    def _calibrate_iters(self, full_id, run, iters, target_ns, warm_rate_ns=None):\n" ++
  "        cal_key = full_id.strip()\n" ++
  "        if cal_key in self._cal:\n" ++
  "            n = max(1, int(self._cal[cal_key]))\n" ++
  "            est = (warm_rate_ns * n) if warm_rate_ns is not None else float(target_ns)\n" ++
  "            return n, est\n" ++
  "        if iters is not None:\n" ++
  "            n = max(1, int(iters))\n" ++
  "            if warm_rate_ns is not None:\n" ++
  "                return n, warm_rate_ns * n\n" ++
  "            t0 = time.perf_counter_ns()\n" ++
  "            run(n)\n" ++
  "            return n, float(max(1, time.perf_counter_ns() - t0))\n" ++
  "        if warm_rate_ns is not None and warm_rate_ns > 0:\n" ++
  "            n = max(1, min(1_000_000, int(target_ns / warm_rate_ns)))\n" ++
  "            return n, warm_rate_ns * n\n" ++
  "        n = 1\n" ++
  "        last_dt = float(target_ns)\n" ++
  "        for _ in range(12):\n" ++
  "            t0 = time.perf_counter_ns()\n" ++
  "            run(n)\n" ++
  "            dt = time.perf_counter_ns() - t0\n" ++
  "            last_dt = float(max(1, dt))\n" ++
  "            if dt >= target_ns:\n" ++
  "                break\n" ++
  "            if dt <= 0:\n" ++
  "                n_next = min(1_000_000, n * 10)\n" ++
  "            elif dt >= target_ns // 2:\n" ++
  "                n_next = min(1_000_000, max(n, int(n * target_ns / dt)))\n" ++
  "                last_dt = last_dt * (n_next / max(1, n))\n" ++
  "                n = n_next\n" ++
  "                break\n" ++
  "            else:\n" ++
  "                est = int(n * target_ns / dt)\n" ++
  "                n_next = min(1_000_000, min(n * 10, max(n * 2, est)))\n" ++
  "            last_dt = last_dt * (n_next / max(1, n))\n" ++
  "            n = n_next\n" ++
  "            if n >= 1_000_000:\n" ++
  "                break\n" ++
  "        return n, last_dt\n" ++
  "    def _time_case(self, full_id, grp, run, expect, parity, extra_info, n):\n" ++
  "        t0 = time.perf_counter_ns()\n" ++
  "        res = run(n)\n" ++
  "        dt = time.perf_counter_ns() - t0\n" ++
  "        self._check_expect(full_id, res, expect)\n" ++
  "        if parity is not _UNSET:\n" ++
  "            p_val = _compact_parity(parity)\n" ++
  "        elif expect is not _UNSET:\n" ++
  "            p_val = _compact_parity(repr(res))\n" ++
  "        else:\n" ++
  "            p_val = None\n" ++
  "        entry = {'id': full_id, 'group': grp, 'total_ns': int(dt), 'iters': int(n)}\n" ++
  "        if p_val is not None:\n" ++
  "            entry['parity'] = p_val\n" ++
  "        if extra_info is not None:\n" ++
  "            entry['extra_info'] = extra_info\n" ++
  "        return entry, res\n" ++
  "    def skip(self, name, reason='skipped', *, group=None):\n" ++
  "        full_id, grp = self._full_id(name, group)\n" ++
  "        if not self.selected(name, group=group):\n" ++
  "            return\n" ++
  "        if full_id in self._seen:\n" ++
  "            raise ValueError(f'duplicate suite case id: {full_id}')\n" ++
  "        self._seen.add(full_id)\n" ++
  "        entry = {'id': full_id, 'group': grp, 'skipped': str(reason) or 'skipped'}\n" ++
  "        if self._register_only:\n" ++
  "            self._specs.append(('skip', entry))\n" ++
  "        else:\n" ++
  "            self.results.append(entry)\n" ++
  "    def case(self, name, fn, /, *args, group=None, expect=_UNSET, parity=_UNSET, iters=None, warmup=None, extra_info=None, **kwargs):\n" ++
  "        full_id, grp = self._full_id(name, group)\n" ++
  "        if not self.selected(name, group=group):\n" ++
  "            return None\n" ++
  "        if full_id in self._seen:\n" ++
  "            raise ValueError(f'duplicate suite case id: {full_id}')\n" ++
  "        self._seen.add(full_id)\n" ++
  "        if self._list_only:\n" ++
  "            self._specs.append(('case', (full_id, grp, None, _UNSET, _UNSET, iters, warmup, extra_info)))\n" ++
  "            return None\n" ++
  "        if self._smoke_only:\n" ++
  "            run = _make_case_runner(fn, args, kwargs)\n" ++
  "            entry, res = self._time_case(full_id, grp, run, expect, parity, extra_info, 1)\n" ++
  "            self.results.append(entry)\n" ++
  "            return res\n" ++
  "        if self._active_only and self._cal and full_id.strip() not in self._cal:\n" ++
  "            entry = {'id': full_id, 'group': grp, 'skipped': 'excluded by calibration'}\n" ++
  "            if self._register_only:\n" ++
  "                self._specs.append(('skip', entry))\n" ++
  "            else:\n" ++
  "                self.results.append(entry)\n" ++
  "            return None\n" ++
  "        snap_fn = _snapshot_closure(fn) if self._register_only else fn\n" ++
  "        run = _make_case_runner(snap_fn, args, kwargs)\n" ++
  "        if self._register_only:\n" ++
  "            res = run(1)\n" ++
  "            self._check_expect(full_id, res, expect)\n" ++
  "            self._specs.append(('case', (full_id, grp, run, expect, parity, iters, warmup, extra_info)))\n" ++
  "            return res\n" ++
  "        locked = self._cal.get(full_id.strip())\n" ++
  "        warm_rate = self._warmup_case(full_id, run, expect, warmup, locked_iters=locked)\n" ++
  "        n, _ = self._calibrate_iters(full_id, run, iters, self._target_ns(1), warm_rate)\n" ++
  "        self._emit_ready()\n" ++
  "        try:\n" ++
  "            entry, res = self._time_case(full_id, grp, run, expect, parity, extra_info, n)\n" ++
  "        finally:\n" ++
  "            self._emit_done()\n" ++
  "        self.results.append(entry)\n" ++
  "        return res\n" ++
  "    def run_profile_contiguous(self):\n" ++
  "        active_cnt = sum(1 for k, _ in self._specs if k == 'case')\n" ++
  "        target_ns = self._target_ns(active_cnt)\n" ++
  "        for idx, (kind, data) in enumerate(self._specs):\n" ++
  "            if kind != 'case':\n" ++
  "                continue\n" ++
  "            full_id, _, run, expect, _, iters, warmup, _ = data\n" ++
  "            locked = self._cal.get(full_id.strip())\n" ++
  "            warm_rate = self._warmup_case(full_id, run, expect, warmup, locked_iters=locked)\n" ++
  "            if locked is not None:\n" ++
  "                self._iters[idx] = max(1, int(locked))\n" ++
  "            else:\n" ++
  "                n, _ = self._calibrate_iters(full_id, run, iters, target_ns, warm_rate)\n" ++
  "                self._iters[idx] = n\n" ++
  "        gc.collect()\n" ++
  "        self._emit_ready()\n" ++
  "        try:\n" ++
  "            for idx, (kind, data) in enumerate(self._specs):\n" ++
  "                if kind == 'skip':\n" ++
  "                    self.results.append(data)\n" ++
  "                else:\n" ++
  "                    full_id, grp, run, expect, parity, _, _, extra_info = data\n" ++
  "                    entry, _ = self._time_case(full_id, grp, run, expect, parity, extra_info, self._iters[idx])\n" ++
  "                    self.results.append(entry)\n" ++
  "        finally:\n" ++
  "            self._emit_done()\n" ++
  "    def worker_init_meta(self):\n" ++
  "        meta = []\n" ++
  "        for kind, data in self._specs:\n" ++
  "            if kind == 'skip':\n" ++
  "                meta.append({'id': data['id'], 'group': data['group'], 'skipped': data['skipped']})\n" ++
  "            else:\n" ++
  "                meta.append({'id': data[0], 'group': data[1], 'skipped': None})\n" ++
  "        return meta\n" ++
  "    def worker_warm_case(self, idx, locked_iters, parity_only=False):\n" ++
  "        kind, data = self._specs[idx]\n" ++
  "        if kind != 'case':\n" ++
  "            raise ValueError(f'cannot warm skipped spec index {idx}')\n" ++
  "        full_id, _, run, expect, _, iters, warmup, _ = data\n" ++
  "        if parity_only and locked_iters is not None:\n" ++
  "            n = max(1, int(locked_iters))\n" ++
  "            self._iters[idx] = n\n" ++
  "            return n, 1, 1\n" ++
  "        active_cnt = sum(1 for k, _ in self._specs if k == 'case')\n" ++
  "        target_ns = self._target_ns(active_cnt)\n" ++
  "        warm_rate = self._warmup_case(full_id, run, expect, warmup, locked_iters=locked_iters)\n" ++
  "        if locked_iters is not None:\n" ++
  "            n = max(1, int(locked_iters))\n" ++
  "            est_ns = (warm_rate * n) if warm_rate is not None else float(target_ns)\n" ++
  "        else:\n" ++
  "            n, est_ns = self._calibrate_iters(full_id, run, iters, target_ns, warm_rate)\n" ++
  "        self._iters[idx] = n\n" ++
  "        rounds = 3 if est_ns <= 10_000_000 else (2 if est_ns <= 30_000_000 else 1)\n" ++
  "        gc.collect()\n" ++
  "        return n, rounds, max(1, int(est_ns * rounds))\n" ++
  "    def worker_run_case(self, idx):\n" ++
  "        kind, data = self._specs[idx]\n" ++
  "        if kind != 'case':\n" ++
  "            raise ValueError(f'cannot run skipped spec index {idx}')\n" ++
  "        full_id, grp, run, expect, parity, _, _, extra_info = data\n" ++
  "        n = self._iters[idx]\n" ++
  "        ru0 = resource.getrusage(resource.RUSAGE_SELF)\n" ++
  "        entry, _ = self._time_case(full_id, grp, run, expect, parity, extra_info, n)\n" ++
  "        ru1 = resource.getrusage(resource.RUSAGE_SELF)\n" ++
  "        u_ns = max(0, int((ru1.ru_utime - ru0.ru_utime) * 1_000_000_000))\n" ++
  "        s_ns = max(0, int((ru1.ru_stime - ru0.ru_stime) * 1_000_000_000))\n" ++
  "        return entry, u_ns, s_ns\n" ++
  "def _prefer_p_cores():\n" ++
  "    if sys.platform != 'darwin':\n" ++
  "        return\n" ++
  "    try:\n" ++
  "        import ctypes\n" ++
  "        libc = ctypes.CDLL(None)\n" ++
  "        gp = libc.getpriority\n" ++
  "        gp.argtypes = [ctypes.c_int, ctypes.c_uint]\n" ++
  "        gp.restype = ctypes.c_int\n" ++
  "        sp = libc.setpriority\n" ++
  "        sp.argtypes = [ctypes.c_int, ctypes.c_uint, ctypes.c_int]\n" ++
  "        sp.restype = ctypes.c_int\n" ++
  "        if gp(4, 0) > 0:\n" ++
  "            sp(4, 0, 0)\n" ++
  "        fn = libc.pthread_set_qos_class_self_np\n" ++
  "        fn.argtypes = [ctypes.c_uint, ctypes.c_int]\n" ++
  "        fn.restype = ctypes.c_int\n" ++
  "        fn(0x21, 0)\n" ++
  "    except BaseException:\n" ++
  "        pass\n" ++
  "def _discover_files(paths):\n" ++
  "    files = []\n" ++
  "    for raw in paths:\n" ++
  "        p = pathlib.Path(raw)\n" ++
  "        if p.is_dir():\n" ++
  "            files.extend(sorted(p.glob('bench_*.py')))\n" ++
  "        elif p.is_file():\n" ++
  "            files.append(p)\n" ++
  "        else:\n" ++
  "            raise FileNotFoundError(f'benchmark path not found: {raw}')\n" ++
  "    return files\n" ++
  "def _insert_after_pythonpath(dir_path, insert_idx):\n" ++
  "    if dir_path in sys.path:\n" ++
  "        return insert_idx\n" ++
  "    sys.path.insert(insert_idx, dir_path)\n" ++
  "    return insert_idx + 1\n" ++
  "_HARNESS_PKG_NAMES = frozenset(('bench', 'benches', 'benchmark', 'benchmarks', 'perf', 'perfs', 'harness', 'harnesses'))\n" ++
  "class _HarnessSubpkgFinder:\n" ++
  "    def __init__(self, prefix, root_dir):\n" ++
  "        self._prefix = prefix\n" ++
  "        self._root = pathlib.Path(root_dir)\n" ++
  "    def find_spec(self, fullname, path=None, target=None):\n" ++
  "        if fullname != self._prefix and not fullname.startswith(self._prefix + '.'):\n" ++
  "            return None\n" ++
  "        rel = fullname[len(self._prefix):].lstrip('.')\n" ++
  "        parts = rel.split('.') if rel else []\n" ++
  "        base = self._root.joinpath(*parts) if parts else self._root\n" ++
  "        init_py = base / '__init__.py'\n" ++
  "        if base.is_dir() and init_py.is_file():\n" ++
  "            return importlib.util.spec_from_file_location(fullname, str(init_py), submodule_search_locations=[str(base)])\n" ++
  "        mod_py = base.with_suffix('.py')\n" ++
  "        if parts and mod_py.is_file():\n" ++
  "            return importlib.util.spec_from_file_location(fullname, str(mod_py))\n" ++
  "        if base.is_dir():\n" ++
  "            spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)\n" ++
  "            spec.submodule_search_locations = [str(base)]\n" ++
  "            return spec\n" ++
  "        return None\n" ++
  "_PROJECT_ROOT_MARKERS = ('.git', 'pyproject.toml', 'setup.py', 'setup.cfg', 'melpomene.toml')\n" ++
  "def _is_project_root(d):\n" ++
  "    for m in _PROJECT_ROOT_MARKERS:\n" ++
  "        if (d / m).exists():\n" ++
  "            return True\n" ++
  "    return False\n" ++
  "def _resolve_pkg_chain(b_real):\n" ++
  "    # Walk upward through regular packages AND PEP 420 namespace directories (including nested\n" ++
  "    # subpackages like `benchmarks/sub/` or `mypkg/benchmarks/sub/`) until a project root or\n" ++
  "    # non-identifier boundary. When a project root (or `<root>/src`) is reached, keep the entire\n" ++
  "    # PEP 420 namespace chain under it; otherwise trim non-package non-harness ancestors.\n" ++
  "    chain = []\n" ++
  "    cur = b_real\n" ++
  "    found_root = False\n" ++
  "    for _ in range(32):\n" ++
  "        if _is_project_root(cur):\n" ++
  "            found_root = True\n" ++
  "            break\n" ++
  "        if cur.name == 'src' and not (cur / '__init__.py').is_file() and cur.parent != cur and _is_project_root(cur.parent):\n" ++
  "            found_root = True\n" ++
  "            break\n" ++
  "        if not cur.name or not cur.name.isidentifier():\n" ++
  "            break\n" ++
  "        chain.append((cur.name, cur))\n" ++
  "        if cur.parent == cur:\n" ++
  "            break\n" ++
  "        cur = cur.parent\n" ++
  "    chain.reverse()\n" ++
  "    if not found_root:\n" ++
  "        while chain and not (chain[0][1] / '__init__.py').is_file() and chain[0][0].lower() not in _HARNESS_PKG_NAMES:\n" ++
  "            chain.pop(0)\n" ++
  "    if not chain:\n" ++
  "        return [], []\n" ++
  "    return [n for n, _ in chain], [d for _, d in chain]\n" ++
  "def _install_harness_subpkg_finder(bench_dir, installed):\n" ++
  "    try:\n" ++
  "        cwd_real = pathlib.Path(os.getcwd()).resolve()\n" ++
  "        b_real = pathlib.Path(bench_dir).resolve()\n" ++
  "        parts, dirs = _resolve_pkg_chain(b_real)\n" ++
  "        if not parts:\n" ++
  "            return ''\n" ++
  "        full_prefix = '.'.join(parts)\n" ++
  "        # Only install external finder when harness lives outside os.getcwd() (i.e. --harness-from).\n" ++
  "        try:\n" ++
  "            b_real.relative_to(cwd_real)\n" ++
  "            return full_prefix\n" ++
  "        except ValueError:\n" ++
  "            pass\n" ++
  "        # Mount dedicated harness packages (`benchmarks`, `benches`, etc.) at their outermost\n" ++
  "        # harness component ahead of sys.path so nested subpackages, PEP 420 namespace dirs,\n" ++
  "        # and sibling/parent helper imports (`from .. import common`) all load from the harness\n" ++
  "        # ref without shadowing the library package under test. Also register a low-priority\n" ++
  "        # fallback at the top-level package root so newly added PEP 420 namespace harness trees\n" ++
  "        # (absent in base) resolve cleanly while existing library modules still load from cwd.\n" ++
  "        h_idx = None\n" ++
  "        for i, p in enumerate(parts):\n" ++
  "            if p.lower() in _HARNESS_PKG_NAMES:\n" ++
  "                h_idx = i\n" ++
  "                break\n" ++
  "        if h_idx is not None:\n" ++
  "            mount_prefix = '.'.join(parts[:h_idx + 1])\n" ++
  "            mount_root = str(dirs[h_idx])\n" ++
  "            if ('hi', mount_prefix) not in installed:\n" ++
  "                installed.add(('hi', mount_prefix))\n" ++
  "                sys.meta_path.insert(0, _HarnessSubpkgFinder(mount_prefix, mount_root))\n" ++
  "            if h_idx > 0 and not (dirs[h_idx - 1] / '__init__.py').is_file():\n" ++
  "                short_prefix = parts[h_idx]\n" ++
  "                if ('hi', short_prefix) not in installed:\n" ++
  "                    installed.add(('hi', short_prefix))\n" ++
  "                    sys.meta_path.insert(0, _HarnessSubpkgFinder(short_prefix, mount_root))\n" ++
  "        top_prefix = parts[0]\n" ++
  "        top_root = str(dirs[0])\n" ++
  "        if ('lo', top_prefix) not in installed:\n" ++
  "            installed.add(('lo', top_prefix))\n" ++
  "            sys.meta_path.append(_HarnessSubpkgFinder(top_prefix, top_root))\n" ++
  "        return full_prefix\n" ++
  "    except BaseException:\n" ++
  "        return ''\n" ++
  "def _load_and_run_modules(files, ctx, insert_idx):\n" ++
  "    is_native_uv = (os.environ.get('MEL_UV_NATIVE', '') == '1')\n" ++
  "    if is_native_uv:\n" ++
  "        cwd_real = os.path.realpath(os.getcwd())\n" ++
  "        if not any(os.path.realpath(p) == cwd_real for p in sys.path if p):\n" ++
  "            sys.path.append(cwd_real)\n" ++
  "    else:\n" ++
  "        insert_idx = _insert_after_pythonpath(os.getcwd(), insert_idx)\n" ++
  "    installed_pkgs = set()\n" ++
  "    for idx, path in enumerate(files):\n" ++
  "        parent = str(path.resolve().parent)\n" ++
  "        pkg_prefix = _install_harness_subpkg_finder(parent, installed_pkgs)\n" ++
  "        if is_native_uv:\n" ++
  "            if not any(os.path.realpath(p) == parent for p in sys.path if p):\n" ++
  "                sys.path.append(parent)\n" ++
  "        else:\n" ++
  "            insert_idx = _insert_after_pythonpath(parent, insert_idx)\n" ++
  "        mod_name = f'_mel_suite_{idx}_{path.stem}'\n" ++
  "        if pkg_prefix:\n" ++
  "            try:\n" ++
  "                importlib.import_module(pkg_prefix)\n" ++
  "                mod_name = f'{pkg_prefix}._mel_suite_{idx}_{path.stem}'\n" ++
  "            except BaseException:\n" ++
  "                pkg_prefix = ''\n" ++
  "        spec = importlib.util.spec_from_file_location(mod_name, str(path))\n" ++
  "        if spec is None or spec.loader is None:\n" ++
  "            raise RuntimeError(f'failed to load benchmark module: {path}')\n" ++
  "        mod = importlib.util.module_from_spec(spec)\n" ++
  "        if pkg_prefix:\n" ++
  "            mod.__package__ = pkg_prefix\n" ++
  "        sys.modules[mod_name] = mod\n" ++
  "        spec.loader.exec_module(mod)\n" ++
  "        fns = []\n" ++
  "        for attr, val in vars(mod).items():\n" ++
  "            if attr.startswith('bench_') and callable(val) and getattr(val, '__module__', None) == mod_name:\n" ++
  "                line = getattr(getattr(val, '__code__', None), 'co_firstlineno', 0)\n" ++
  "                fns.append((line, attr, val))\n" ++
  "        fns.sort()\n" ++
  "        for _, attr, fn in fns:\n" ++
  "            ctx._default_group = attr\n" ++
  "            fn(ctx)\n" ++
  "def _read_cap(cap_f):\n" ++
  "    sys.stdout.flush()\n" ++
  "    cap_f.seek(0)\n" ++
  "    data = cap_f.read()\n" ++
  "    return hashlib.sha256(data).hexdigest(), len(data), data[:256].decode('utf-8', 'replace')\n" ++
  "def _reset_cap(cap_f):\n" ++
  "    sys.stdout.flush()\n" ++
  "    cap_f.seek(0)\n" ++
  "    cap_f.truncate(0)\n" ++
  "def _run_worker(files, filter_str, explicit_target_ns, max_warm_ns, insert_idx, extra_args=None):\n" ++
  "    rpc_in = os.fdopen(os.dup(0), 'r', encoding='utf-8')\n" ++
  "    rpc_out = os.fdopen(os.dup(1), 'w', encoding='utf-8', buffering=1)\n" ++
  "    devnull_fd = os.open(os.devnull, os.O_RDONLY)\n" ++
  "    os.dup2(devnull_fd, 0)\n" ++
  "    os.close(devnull_fd)\n" ++
  "    devnull_w_fd = os.open(os.devnull, os.O_WRONLY)\n" ++
  "    cap_f = tempfile.TemporaryFile()\n" ++
  "    os.dup2(cap_f.fileno(), 1)\n" ++
  "    list_only = os.environ.get('MEL_SUITE_LIST', '') == '1'\n" ++
  "    smoke_only = os.environ.get('MEL_SUITE_SMOKE', '') == '1'\n" ++
  "    def _send(obj):\n" ++
  "        rpc_out.write(json.dumps(obj, allow_nan=False) + '\\n')\n" ++
  "        rpc_out.flush()\n" ++
  "    try:\n" ++
  "        ctx = SuiteContext(filter_str, {}, explicit_target_ns, max_warm_ns, register_only=not smoke_only, list_only=list_only, smoke_only=smoke_only, extra_args=extra_args)\n" ++
  "        _load_and_run_modules(files, ctx, insert_idx)\n" ++
  "        if smoke_only:\n" ++
  "            shash, slen, sprev = _read_cap(cap_f)\n" ++
  "            _send({'ok': True, 'pid': os.getpid(), 'cases': ctx.results, 'stdout_sha256': shash, 'stdout_len': slen, 'stdout_preview': sprev})\n" ++
  "            return\n" ++
  "        if not list_only:\n" ++
  "            gc.collect()\n" ++
  "            if hasattr(gc, 'freeze'):\n" ++
  "                gc.freeze()\n" ++
  "        ihash, ilen, iprev = _read_cap(cap_f)\n" ++
  "        _send({'ok': True, 'pid': os.getpid(), 'cases': ctx.worker_init_meta(), 'stdout_sha256': ihash, 'stdout_len': ilen, 'stdout_preview': iprev})\n" ++
  "        if list_only:\n" ++
  "            return\n" ++
  "        for raw_line in rpc_in:\n" ++
  "            line = raw_line.strip()\n" ++
  "            if not line:\n" ++
  "                continue\n" ++
  "            req = json.loads(line)\n" ++
  "            cmd = req.get('cmd', '')\n" ++
  "            if cmd == 'quit':\n" ++
  "                break\n" ++
  "            if cmd == 'warm_case':\n" ++
  "                sys.stdout.flush()\n" ++
  "                os.dup2(devnull_w_fd, 1)\n" ++
  "                idx = int(req['idx'])\n" ++
  "                n, rnds, est_wave_ns = ctx.worker_warm_case(idx, req.get('iters'), bool(req.get('parity_only', False)))\n" ++
  "                sys.stdout.flush()\n" ++
  "                os.dup2(cap_f.fileno(), 1)\n" ++
  "                _send({'ok': True, 'iters': int(n), 'rounds': int(rnds), 'est_ns': int(est_wave_ns)})\n" ++
  "            elif cmd == 'run_case':\n" ++
  "                os.dup2(cap_f.fileno(), 1)\n" ++
  "                _reset_cap(cap_f)\n" ++
  "                idx = int(req['idx'])\n" ++
  "                entry, u_ns, s_ns = ctx.worker_run_case(idx)\n" ++
  "                ohash, olen, oprev = _read_cap(cap_f)\n" ++
  "                _send({'ok': True, 'case': entry, 'user_ns': u_ns, 'sys_ns': s_ns, 'peak_mem_bytes': _peak_mem_bytes(), 'stdout_sha256': ohash, 'stdout_len': olen, 'stdout_preview': oprev})\n" ++
  "            else:\n" ++
  "                raise ValueError(f'unknown worker command: {cmd!r}')\n" ++
  "    except BaseException as exc:\n" ++
  "        if isinstance(exc, KeyboardInterrupt):\n" ++
  "            raise\n" ++
  "        tb = traceback.format_exc()\n" ++
  "        try:\n" ++
  "            _send({'ok': False, 'error': tb[-2000:]})\n" ++
  "        except BaseException:\n" ++
  "            pass\n" ++
  "        raise SystemExit(1)\n" ++
  "    finally:\n" ++
  "        try:\n" ++
  "            os.close(devnull_w_fd)\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "        cap_f.close()\n" ++
  "        rpc_in.close()\n" ++
  "        rpc_out.close()\n" ++
  "def main():\n" ++
  "    _prefer_p_cores()\n" ++
  "    if len(sys.argv) < 2:\n" ++
  "        raise SystemExit('usage: mel_py_suite.py <bench_file_or_dir>...')\n" ++
  "    self_dir = os.path.dirname(os.path.realpath(__file__))\n" ++
  "    if sys.path and os.path.realpath(sys.path[0]) == self_dir:\n" ++
  "        sys.path.pop(0)\n" ++
  "    py_env_count = len([p for p in os.environ.get('PYTHONPATH', '').split(os.pathsep) if p])\n" ++
  "    insert_idx = min(py_env_count, len(sys.path))\n" ++
  "    filter_str = os.environ.get('MEL_SUITE_FILTER', '')\n" ++
  "    raw_target = os.environ.get('MEL_SUITE_TARGET_MS', '')\n" ++
  "    explicit_target_ns = None\n" ++
  "    if raw_target:\n" ++
  "        try:\n" ++
  "            fv = float(raw_target)\n" ++
  "            if math.isfinite(fv):\n" ++
  "                explicit_target_ns = max(1_000_000, min(10_000_000_000, int(fv * 1_000_000)))\n" ++
  "        except (ValueError, OverflowError):\n" ++
  "            explicit_target_ns = None\n" ++
  "    warm_ms = 2000.0\n" ++
  "    try:\n" ++
  "        wv = float(os.environ.get('MEL_SUITE_WARMUP_MS', '2000'))\n" ++
  "        if math.isfinite(wv):\n" ++
  "            warm_ms = wv\n" ++
  "    except (ValueError, OverflowError):\n" ++
  "        warm_ms = 2000.0\n" ++
  "    max_warm_ns = max(50_000_000, min(10_000_000_000, int(warm_ms * 1_000_000)))\n" ++
  "    raw_argv = sys.argv[1:]\n" ++
  "    if '--' in raw_argv:\n" ++
  "        sep_idx = raw_argv.index('--')\n" ++
  "        path_args = raw_argv[:sep_idx]\n" ++
  "        extra_args = raw_argv[sep_idx + 1:]\n" ++
  "    else:\n" ++
  "        path_args = raw_argv\n" ++
  "        extra_args = []\n" ++
  "    if not path_args:\n" ++
  "        raise SystemExit('usage: mel_py_suite.py <bench_file_or_dir>... [-- <script_args>...]')\n" ++
  "    sys.argv = [sys.argv[0], *extra_args]\n" ++
  "    files = _discover_files(path_args)\n" ++
  "    if not files:\n" ++
  "        raise SystemExit('no bench_*.py files found')\n" ++
  "    if os.environ.get('MEL_SUITE_WORKER', '') == '1':\n" ++
  "        _run_worker(files, filter_str, explicit_target_ns, max_warm_ns, insert_idx, extra_args=extra_args)\n" ++
  "        return\n" ++
  "    cal_path = os.environ.get('MEL_SUITE_CALIBRATION', '')\n" ++
  "    cal_map = {}\n" ++
  "    if cal_path:\n" ++
  "        with open(cal_path, 'r', encoding='utf-8') as f:\n" ++
  "            loaded = json.load(f)\n" ++
  "        if not isinstance(loaded, dict):\n" ++
  "            raise ValueError('MEL_SUITE_CALIBRATION must be a JSON object')\n" ++
  "        cal_map = loaded\n" ++
  "    # When MEL_TIMING_FD is set (live profiling), load all fixtures and warm all cases\n" ++
  "    # first so ONLY timed loops execute inside a single contiguous [READY, DONE] window.\n" ++
  "    use_contiguous = bool(os.environ.get('MEL_TIMING_FD', ''))\n" ++
  "    active_only = (os.environ.get('MEL_SUITE_ACTIVE_ONLY', '') == '1')\n" ++
  "    ctx = SuiteContext(filter_str, cal_map, explicit_target_ns, max_warm_ns, register_only=use_contiguous, extra_args=extra_args, active_only=active_only)\n" ++
  "    try:\n" ++
  "        _load_and_run_modules(files, ctx, insert_idx)\n" ++
  "        if use_contiguous:\n" ++
  "            gc.collect()\n" ++
  "            if hasattr(gc, 'freeze'):\n" ++
  "                gc.freeze()\n" ++
  "            ctx.run_profile_contiguous()\n" ++
  "    finally:\n" ++
  "        ctx._emit_done()\n" ++
  "    out_path = os.environ.get('MEL_SUITE_OUT', '')\n" ++
  "    if out_path:\n" ++
  "        tmp = f'{out_path}.{os.getpid()}.tmp'\n" ++
  "        try:\n" ++
  "            with open(tmp, 'w', encoding='utf-8') as f:\n" ++
  "                json.dump({'cases': ctx.results}, f, allow_nan=False)\n" ++
  "            os.replace(tmp, out_path)\n" ++
  "        except BaseException:\n" ++
  "            try:\n" ++
  "                os.unlink(tmp)\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "            raise\n" ++
  "    else:\n" ++
  "        for r in ctx.results:\n" ++
  "            if r.get('skipped') is not None:\n" ++
  "                print(f\"{r['id']:50s} SKIPPED ({r['skipped']})\")\n" ++
  "            else:\n" ++
  "                ms = (r['total_ns'] / max(1, r['iters'])) / 1e6\n" ++
  "                print(f\"{r['id']:50s} {ms:10.3f} ms/iter  (iters={r['iters']})\")\n" ++
  "if __name__ == '__main__':\n" ++
  "    main()\n"

/-- If either command contains `{py_suite}`, materialize Melpomene's bundled Python suite driver
    into a temporary directory for the duration of `k` and substitute `{py_suite}`. -/
def withPySuiteArgvPair (argvB argvC : Array String)
    (k : Array String → Array String → IO α) : IO α := do
  let need := argvB.any (·.contains "{py_suite}") || argvC.any (·.contains "{py_suite}")
  if !need then
    k argvB argvC
  else
    IO.FS.withTempDir fun dir => do
      let scriptPath := (dir / "mel_py_suite.py").toString
      IO.FS.writeFile ⟨scriptPath⟩ melPySuiteScript
      k (argvB.map (·.replace "{py_suite}" scriptPath))
        (argvC.map (·.replace "{py_suite}" scriptPath))

def withPySuiteArgv (argv : Array String) (k : Array String → IO α) : IO α :=
  withPySuiteArgvPair argv #[] fun a _ => k a

/-- Execute a single suite run writing to `outPath` (deleting any stale file beforehand).
    When `calPath? = none`, explicitly unsets `MEL_SUITE_CALIBRATION` so Block 0 warmup
    calibrates cleanly regardless of parent shell environment. -/
def runSuiteOnce (argv : Array String) (cwd : String) (outPath : String)
    (calPath? filter? : Option String) (baseEnv : Array (String × String))
    (tag : String := "") (phase : String := "") (timeoutMs : Nat := 300000)
    (isJit : Bool := false) (minStackBytes : Nat := 0) :
    IO (Except String (ExecResult × SuiteRunResult)) := do
  try IO.FS.removeFile ⟨outPath⟩ catch _ => pure ()
  let (env, unsetEnv) := buildSuiteRunEnv baseEnv outPath calPath? filter? (isJit := isJit)
  let res ← execTimed argv cwd timeoutMs env unsetEnv (timingPipe := false) (minStackBytes := minStackBytes)
  let pfx := if tag.isEmpty then "" else s!"{tag} "
  if !res.succeeded then
    return .error s!"{pfx}command failed{phase} {res.errSummary}"
  match ← loadSuiteResultFile outPath with
  | .ok sr   => return .ok (res, sr)
  | .error e => return .error s!"{pfx}suite output error{phase}: {e}"

/-- Execute a baseline/candidate suite pair in randomized order with locked calibration. -/
def runSuiteRandomizedPair (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (outB outC : String) (calPath? filter? : Option String)
    (baseTag candTag phase : String)
    (envB envC : Array (String × String)) (timeoutMs : Nat := 300000)
    (isJitB : Bool := false) (isJitC : Bool := false) (minStackBytes : Nat := 0) :
    IO (Except String (ExecResult × SuiteRunResult × ExecResult × SuiteRunResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let (eC, sC) ← match ← runSuiteOnce argvC cwdC outC calPath? filter? envC candTag phase timeoutMs isJitC minStackBytes with
      | .ok x    => pure x
      | .error e => return .error e
    let (eB, sB) ← match ← runSuiteOnce argvB cwdB outB calPath? filter? envB baseTag phase timeoutMs isJitB minStackBytes with
      | .ok x    => pure x
      | .error e => return .error e
    return .ok (eB, sB, eC, sC)
  else
    let (eB, sB) ← match ← runSuiteOnce argvB cwdB outB calPath? filter? envB baseTag phase timeoutMs isJitB minStackBytes with
      | .ok x    => pure x
      | .error e => return .error e
    let (eC, sC) ← match ← runSuiteOnce argvC cwdC outC calPath? filter? envC candTag phase timeoutMs isJitC minStackBytes with
      | .ok x    => pure x
      | .error e => return .error e
    return .ok (eB, sB, eC, sC)

/-! ### Independent-Wave Case-Interleaved Suite Worker Client -/

structure SuiteWorkerCaseMeta where
  id      : String
  group   : String
  skipped : Option String := none
  deriving Repr, BEq, Inhabited

private structure PendingSuiteWorker where
  handle    : WorkerHandle
  tag       : String
  timeoutMs : Nat

structure SuiteWorker where
  handle         : WorkerHandle
  pid            : UInt32
  tag            : String
  timeoutMs      : Nat
  initCases      : Array SuiteWorkerCaseMeta
  initStdoutHash : String
  initStdoutLen  : Nat

private structure WarmCaseReply where
  iters  : Nat
  rounds : Nat
  estNs  : Nat

private structure RunCaseReply where
  sample       : SuiteCaseSample
  userNs       : Nat
  sysNs        : Nat
  peakMemBytes : Nat
  stdoutSha256 : String
  stdoutLen    : Nat

structure SuiteWaveCal where
  itersById         : Std.HashMap String Nat
  roundsById        : Std.HashMap String Nat
  weightBaseNs      : Array Nat
  singleRoundActive : Array SuiteCaseSample
  skipped           : Array SuiteCaseSample
  template          : SuiteRunResult

structure SuiteWaveResult where
  baseSuite      : SuiteRunResult
  candSuite      : SuiteRunResult
  baseWall       : Nat
  candWall       : Nat
  baseMem        : Nat
  candMem        : Nat
  basePCore            : Option Nat
  candPCore            : Option Nat
  baseCasePCoreDeltas  : Array (Option (Nat × Nat)) := #[]
  candCasePCoreDeltas  : Array (Option (Nat × Nat)) := #[]
  cal                  : SuiteWaveCal
  baseRoundNs    : Array (Array Nat)
  candRoundNs    : Array (Array Nat)

structure SuiteSingleResult where
  active             : Array SuiteCaseSample
  skipped            : Array SuiteCaseSample
  caseTotals         : Array (Array Nat)
  casePCoreDeltas    : Array (Option (Nat × Nat)) := #[]
  repWallNs          : Array Nat := #[]
  wallNs             : Nat
  userNs             : Nat
  sysNs              : Nat
  peakMemBytes       : Nat
  instructions?      : Option Nat := none
  cycles?            : Option Nat := none
  pCoreInstructions? : Option Nat := none
  pCoreCycles?       : Option Nat := none

private def formatCloseTail (rc : Int) (errTxt : String) : String :=
  let cleaned := errTxt.trimAscii.toString
  let tail := if cleaned.length <= 1200 then cleaned else "...\n" ++ (cleaned.drop (cleaned.length - 1200)).toString
  if tail.isEmpty then s!"(exit={rc})" else s!"(exit={rc}): {tail}"

private def PendingSuiteWorker.abort (p : PendingSuiteWorker) : IO Unit := do
  let _ ← workerClose p.handle 0

def SuiteWorker.abort (w : SuiteWorker) : IO Unit := do
  let _ ← workerClose w.handle 0

def SuiteWorker.close (w : SuiteWorker) : IO Unit := do
  let _ ← workerWriteLine w.handle "{\"cmd\":\"quit\"}" 2000
  let _ ← workerClose w.handle 2000

private def parseInitCases (doc : Json) (allowEmpty : Bool := false) :
    Except String (Array SuiteWorkerCaseMeta) := do
  let casesJson ← match doc.getObjVal? "cases" with
    | .ok (Json.arr xs) => .ok xs
    | _                 => .error "worker init JSON missing 'cases' array"
  if casesJson.isEmpty then
    if allowEmpty then return #[]
    throw "suite produced 0 cases (check --filter pattern)"
  let mut out : Array SuiteWorkerCaseMeta := Array.mkEmpty casesJson.size
  let mut seen : Std.HashSet String := {}
  let mut activeCnt : Nat := 0
  for i in [0:casesJson.size] do
    let cj := casesJson[i]!
    let id ← match jsonObjField? cj "id" with
      | some (Json.str s) =>
        let t := s.trimAscii.toString
        if t.isEmpty then throw s!"suite case #{i}: 'id' must be non-empty"
        else .ok t
      | _ => throw s!"suite case #{i}: missing string 'id'"
    if seen.contains id then
      throw s!"suite produced duplicate case id '{id}'"
    seen := seen.insert id
    let group ← match jsonObjField? cj "group" with
      | none | some Json.null => .ok (deriveCaseGroup id)
      | some (Json.str s) =>
        let t := s.trimAscii.toString
        .ok (if t.isEmpty then deriveCaseGroup id else t)
      | some _ => throw s!"suite case '{id}': 'group' must be a string or null"
    let skipped ← match jsonObjField? cj "skipped" with
      | none | some Json.null | some (Json.bool false) => .ok none
      | some (Json.bool true) => .ok (some "skipped")
      | some (Json.str s) =>
        let t := s.trimAscii.toString
        .ok (some (if t.isEmpty then "skipped" else t))
      | some _ => throw s!"suite case '{id}': 'skipped' must be boolean, string, or null"
    if skipped.isNone then activeCnt := activeCnt + 1
    out := out.push { id, group, skipped }
  if activeCnt == 0 then
    if allowEmpty then return out
    let ex := out[0]!
    throw s!"all {out.size} matched suite cases were skipped (e.g. {ex.id}: {ex.skipped.getD "skipped"})"
  return out

private def spawnPendingWorker (argv : Array String) (cwd : String) (filter? : Option String)
    (baseEnv : Array (String × String)) (tag : String) (timeoutMs : Nat) (isJit : Bool := false)
    (listOnly : Bool := false) (smokeOnly : Bool := false) (minStackBytes : Nat := 0) :
    IO (Except String PendingSuiteWorker) := do
  if argv.isEmpty || argv[0]!.isEmpty then
    return .error s!"{tag}: empty worker command"
  let clean := stripSuiteEnv baseEnv
  let mut setEnv : Array (String × String) := clean.push ("MEL_SUITE_WORKER", "1")
  let mut unsetEnv : Array String := #["MEL_SUITE_OUT", "MEL_SUITE_CALIBRATION", "MEL_TIMING_FD", "MEL_SUITE_TIMEOUT_S", "MEL_SUITE_STACK_RAISED"]
  if minStackBytes > 0 then setEnv := setEnv.push ("MEL_SUITE_MIN_STACK_BYTES", toString minStackBytes)
  else unsetEnv := unsetEnv.push "MEL_SUITE_MIN_STACK_BYTES"
  if isJit then setEnv := setEnv.push ("MEL_SUITE_JIT", "1")
  else unsetEnv := unsetEnv.push "MEL_SUITE_JIT"
  if listOnly then setEnv := setEnv.push ("MEL_SUITE_LIST", "1")
  else unsetEnv := unsetEnv.push "MEL_SUITE_LIST"
  if smokeOnly then setEnv := setEnv.push ("MEL_SUITE_SMOKE", "1")
  else unsetEnv := unsetEnv.push "MEL_SUITE_SMOKE"
  match filter? with
  | some f => setEnv := setEnv.push ("MEL_SUITE_FILTER", f)
  | none   => unsetEnv := unsetEnv.push "MEL_SUITE_FILTER"
  match ← workerSpawn argv cwd setEnv unsetEnv with
  | .error e => return .error s!"{tag} worker spawn failed: {e}"
  | .ok handle => return .ok { handle, tag, timeoutMs }

private def fmtTimeoutMs (ms : Nat) : String :=
  if ms >= 1000 && ms % 1000 == 0 then s!"{ms / 1000} s"
  else if ms >= 1000 then s!"{ms / 1000}.{(ms % 1000) / 100} s"
  else s!"{ms} ms"

private def finishPendingWorker (p : PendingSuiteWorker) (allowEmpty : Bool := false) :
    IO (Except String SuiteWorker) := do
  let rawLine ← match ← workerReadLine p.handle p.timeoutMs with
    | .line s => pure s
    | .timedOut =>
      let (rc, errTxt) ← workerClose p.handle 0
      return .error s!"{p.tag} worker timed out during init after {fmtTimeoutMs p.timeoutMs} {formatCloseTail rc errTxt}"
    | .lineTooLong =>
      p.abort
      return .error s!"{p.tag} worker init output exceeded 4 MiB line cap"
    | .eof =>
      let (rc, errTxt) ← workerClose p.handle 500
      return .error s!"{p.tag} worker failed during init {formatCloseTail rc errTxt}"
  let trimmed := rawLine.trimAscii.toString
  if trimmed.isEmpty then
    let (rc, errTxt) ← workerClose p.handle 500
    return .error s!"{p.tag} worker failed during init {formatCloseTail rc errTxt}"
  let doc ← match Json.parse trimmed with
    | .ok j => pure j
    | .error e =>
      p.abort
      return .error s!"{p.tag} worker init returned invalid JSON: {e}"
  if jsonObjField? doc "ok" != some (Json.bool true) then
    let errMsg := match jsonObjField? doc "error" with | some (Json.str s) => s | _ => trimmed
    p.abort
    return .error s!"{p.tag} worker failed during init: {errMsg}"
  let initCases ← match parseInitCases doc allowEmpty with
    | .ok cs   => pure cs
    | .error e =>
      p.abort
      return .error s!"{p.tag} suite init error: {e}"
  let pid ← do
    let pC ← workerPid p.handle
    if pC > 0 then pure pC
    else pure (match jsonObjField? doc "pid" >>= jsonAsNatStrict? with | some n => UInt32.ofNat n | none => 0)
  let ihash := match jsonObjField? doc "stdout_sha256" with | some (Json.str s) => s | _ => ""
  let ilen := (jsonObjField? doc "stdout_len" >>= jsonAsNatStrict?).getD 0
  return .ok {
    handle := p.handle, pid, tag := p.tag, timeoutMs := p.timeoutMs,
    initCases, initStdoutHash := ihash, initStdoutLen := ilen
  }

def SuiteWorker.spawn (argv : Array String) (cwd : String) (filter? : Option String)
    (baseEnv : Array (String × String)) (tag : String) (timeoutMs : Nat := 300000)
    (isJit : Bool := false) (allowEmpty : Bool := false) (listOnly : Bool := false)
    (minStackBytes : Nat := 0) :
    IO (Except String SuiteWorker) := do
  match ← spawnPendingWorker argv cwd filter? baseEnv tag timeoutMs isJit listOnly false minStackBytes with
  | .error e => return .error e
  | .ok p    => finishPendingWorker p allowEmpty

private def SuiteWorker.writeCmd (w : SuiteWorker) (req : Json) (phase : String) :
    IO (Except String Unit) := do
  let ok ← workerWriteLine w.handle req.compress (min w.timeoutMs 30000)
  if !ok then
    let (rc, errTxt) ← workerClose w.handle 500
    return .error s!"{w.tag} worker write failed{phase} {formatCloseTail rc errTxt}"
  return .ok ()

private def SuiteWorker.readReplyJson (w : SuiteWorker) (phase : String) :
    IO (Except String Json) := do
  let rawLine ← match ← workerReadLine w.handle w.timeoutMs with
    | .line s => pure s
    | .timedOut =>
      let (rc, errTxt) ← workerClose w.handle 0
      return .error s!"{w.tag} worker timed out{phase} after {fmtTimeoutMs w.timeoutMs} {formatCloseTail rc errTxt}"
    | .lineTooLong =>
      w.abort
      return .error s!"{w.tag} worker reply exceeded 4 MiB line cap{phase}"
    | .eof =>
      let (rc, errTxt) ← workerClose w.handle 500
      return .error s!"{w.tag} worker terminated unexpectedly{phase} {formatCloseTail rc errTxt}"
  let trimmed := rawLine.trimAscii.toString
  if trimmed.isEmpty then
    let (rc, errTxt) ← workerClose w.handle 500
    return .error s!"{w.tag} worker terminated unexpectedly{phase} {formatCloseTail rc errTxt}"
  let doc ← match Json.parse trimmed with
    | .ok j    => pure j
    | .error e => return .error s!"{w.tag} worker returned invalid JSON{phase}: {e}"
  if jsonObjField? doc "ok" != some (Json.bool true) then
    let errMsg := match jsonObjField? doc "error" with | some (Json.str s) => s | _ => trimmed
    return .error s!"{w.tag} worker failed{phase}: {errMsg}"
  return .ok doc

private def SuiteWorker.writeWarmCase (w : SuiteWorker) (idx : Nat) (iters? : Option Nat)
    (parityOnly : Bool := false) :
    IO (Except String Unit) :=
  let itJson := match iters? with | some n => toJson n | none => Json.null
  w.writeCmd (Json.mkObj [
    ("cmd", Json.str "warm_case"), ("idx", toJson idx),
    ("iters", itJson), ("parity_only", Json.bool parityOnly)
  ]) " during warmup"

private def SuiteWorker.readWarmCase (w : SuiteWorker) : IO (Except String WarmCaseReply) := do
  let doc ← match ← w.readReplyJson " during warmup" with
    | .ok j    => pure j
    | .error e => return .error e
  let some iters := jsonObjField? doc "iters" >>= jsonAsNatStrict?
    | return .error s!"{w.tag} worker warmup missing integer 'iters'"
  if iters == 0 then
    return .error s!"{w.tag} worker warmup returned zero 'iters'"
  let rounds := max 1 ((jsonObjField? doc "rounds" >>= jsonAsNatStrict?).getD 1)
  let estNs := max 1 ((jsonObjField? doc "est_ns" >>= jsonAsNatStrict?).getD 1)
  return .ok { iters, rounds, estNs }

private def SuiteWorker.runCase (w : SuiteWorker) (idx : Nat) : IO (Except String RunCaseReply) := do
  if let .error e := ← w.writeCmd (Json.mkObj [("cmd", Json.str "run_case"), ("idx", toJson idx)]) "" then
    return .error e
  let doc ← match ← w.readReplyJson "" with
    | .ok j    => pure j
    | .error e => return .error e
  let some cj := jsonObjField? doc "case"
    | return .error s!"{w.tag} worker run_case missing 'case' object"
  let sample ← match parseSuiteCaseJson cj idx with
    | .ok s    => pure s
    | .error e => return .error s!"{w.tag} suite output error: {e}"
  let userNs := (jsonObjField? doc "user_ns" >>= jsonAsNatStrict?).getD 0
  let sysNs := (jsonObjField? doc "sys_ns" >>= jsonAsNatStrict?).getD 0
  let peakMem := (jsonObjField? doc "peak_mem_bytes" >>= jsonAsNatStrict?).getD 0
  let ohash := match jsonObjField? doc "stdout_sha256" with | some (Json.str s) => s | _ => ""
  let olen := (jsonObjField? doc "stdout_len" >>= jsonAsNatStrict?).getD 0
  return .ok { sample, userNs, sysNs, peakMemBytes := peakMem, stdoutSha256 := ohash, stdoutLen := olen }

private def checkDigestParity (hashA : String) (lenA : Nat) (hashB : String) (lenB : Nat)
    (ctx : String := "") : Except String Unit :=
  if hashA == hashB && lenA == lenB then .ok ()
  else .error s!"stdout differs between baseline and candidate{ctx}"

private def withPairedHashSeed (envB envC : Array (String × String)) :
    IO (Array (String × String) × Array (String × String)) := do
  let hasNonEmpty (env : Array (String × String)) : Bool :=
    env.any fun (k, v) => k == "PYTHONHASHSEED" && !v.trimAscii.isEmpty
  let hasInParent := (← IO.getEnv "PYTHONHASHSEED").map (fun v => !v.trimAscii.isEmpty) |>.getD false
  if hasNonEmpty envB || hasNonEmpty envC || hasInParent then
    return (envB, envC)
  let seed ← IO.rand 1 2147483647
  let kv := ("PYTHONHASHSEED", toString seed)
  return (envB.push kv, envC.push kv)

/-- Align baseline and candidate worker case metadata by `id`, returning
    `(alignedActivePairs, alignedSkipped)` or a parity mismatch reason. When
    `allowSkipIntersection = true` (cross-runtime comparisons), cases explicitly skipped by one
    runtime are intersected out as skipped on initial alignment (`template? = none`). -/
private def alignWorkerInitCases (bCases cCases : Array SuiteWorkerCaseMeta)
    (template? : Option SuiteRunResult) (allowSkipIntersection : Bool := false) :
    Except String (Array (Nat × Nat × SuiteWorkerCaseMeta) × Array SuiteCaseSample) := do
  if bCases.size != cCases.size then
    throw s!"suite case count mismatch: baseline produced {bCases.size}, candidate produced {cCases.size}"
  let mut bMap : Std.HashMap String (Nat × SuiteWorkerCaseMeta) := {}
  for i in [0:bCases.size] do
    bMap := bMap.insert bCases[i]!.id (i, bCases[i]!)
  let mut cMap : Std.HashMap String (Nat × SuiteWorkerCaseMeta) := {}
  for i in [0:cCases.size] do
    cMap := cMap.insert cCases[i]!.id (i, cCases[i]!)
  let orderIds : Array String := match template? with
    | some t => t.cases.map (·.id)
    | none   => bCases.map (·.id)
  if let some t := template? then
    if bCases.size != t.cases.size then
      throw s!"suite case count drifted across blocks (expected {t.cases.size}, got {bCases.size})"
  let tmplCaseMap : Std.HashMap String SuiteCaseSample := match template? with
    | none => {}
    | some t => t.cases.foldl (fun m c => m.insert c.id c) {}
  let mut actPairs : Array (Nat × Nat × SuiteWorkerCaseMeta) := Array.mkEmpty orderIds.size
  let mut skipped : Array SuiteCaseSample := #[]
  for cid in orderIds do
    let some (bIdx, bMeta) := bMap.get? cid
      | throw s!"suite case '{cid}' missing in baseline"
    let some (cIdx, cMeta) := cMap.get? cid
      | throw s!"suite case '{cid}' missing in candidate"
    if bMeta.group != cMeta.group then
      throw s!"suite case '{cid}' group mismatch ('{bMeta.group}' vs '{cMeta.group}')"
    let bothActive := bMeta.skipped.isNone && cMeta.skipped.isNone
    if let some _ := template? then
      let expActive := (tmplCaseMap.get? cid).map (·.isActive) |>.getD false
      if !allowSkipIntersection && bMeta.skipped.isSome != cMeta.skipped.isSome then
        throw s!"suite case '{cid}' skip status mismatch between baseline and candidate"
      if bothActive != expActive then
        throw s!"suite case '{cid}' skip status drifted across blocks"
      if allowSkipIntersection && !bothActive then
        let rSkipped := (tmplCaseMap.get? cid).bind (·.skipped)
        let rBaseOnly := (rSkipped.map (·.startsWith "skipped on baseline: ")).getD false
        let rCandOnly := (rSkipped.map (·.startsWith "skipped on candidate: ")).getD false
        let bOnly := bMeta.skipped.isSome && cMeta.skipped.isNone
        let cOnly := bMeta.skipped.isNone && cMeta.skipped.isSome
        if bOnly != rBaseOnly || cOnly != rCandOnly then
          throw s!"suite case '{cid}' skip side drifted across blocks"
    else
      if !allowSkipIntersection && bMeta.skipped.isSome != cMeta.skipped.isSome then
        throw s!"suite case '{cid}' skip status mismatch between baseline and candidate"
    if bothActive then
      actPairs := actPairs.push (bIdx, cIdx, bMeta)
    else
      let skReason : Option String :=
        match bMeta.skipped, cMeta.skipped with
        | some rb, some rc => if rb == rc then some rb else some s!"baseline: {rb}; candidate: {rc}"
        | some rb, none    => some s!"skipped on baseline: {rb}"
        | none, some rc    => some s!"skipped on candidate: {rc}"
        | none, none       => some "skipped"
      skipped := skipped.push { id := bMeta.id, group := bMeta.group, totalNs := 0, iters := 0, skipped := skReason }
  if actPairs.isEmpty then
    throw "suite produced 0 active cases"
  return (actPairs, skipped)

/-- Separate Wave-0 calibration pass for paired `{py_suite}` comparisons: locks `iters`, `rounds`,
    and independent `weightBaseNs` from baseline, verifies full init & per-case parity against
    candidate up front, and discards the calibration wave so all `uMax` measured waves run with
    symmetric parallel warmup and independent aggregate weights. -/
def calibratePairedSuiteWave
    (argvB : Array String) (cwdB : String) (envB0 : Array (String × String)) (baseTag : String)
    (argvC : Array String) (cwdC : String) (envC0 : Array (String × String)) (candTag : String)
    (filter? : Option String) (timeoutMs : Nat) (isJitB : Bool := false)
    (onCaseProgress : Nat → Nat → IO Unit := fun _ _ => pure ())
    (isJitC : Bool := isJitB)
    (allowSkipIntersection : Bool := false)
    (minStackBytes : Nat := 0) :
    IO (Except String (Except String SuiteWaveCal)) := do
  let (envB, envC) ← withPairedHashSeed envB0 envC0
  let pB ← match ← spawnPendingWorker argvB cwdB filter? envB baseTag timeoutMs isJitB false false minStackBytes with
    | .ok p    => pure p
    | .error e => return .error e
  let pC ← match ← spawnPendingWorker argvC cwdC filter? envC candTag timeoutMs isJitC false false minStackBytes with
    | .ok p    => pure p
    | .error e => pB.abort; return .error e
  let wB ← match ← finishPendingWorker pB with
    | .ok w    => pure w
    | .error e => pC.abort; return .error e
  let wC ← match ← finishPendingWorker pC with
    | .ok w    => pure w
    | .error e => wB.abort; return .error e
  let cleanExitRef ← IO.mkRef false
  try
    if let .error rsn := checkDigestParity wB.initStdoutHash wB.initStdoutLen wC.initStdoutHash wC.initStdoutLen " during init" then
      return .ok (.error rsn)
    let (actPairs, skippedCases) ← match alignWorkerInitCases wB.initCases wC.initCases none allowSkipIntersection with
      | .ok x      => pure x
      | .error rsn => return .ok (.error rsn)
    let m := actPairs.size
    let mut itersById : Std.HashMap String Nat := {}
    let mut roundsById : Std.HashMap String Nat := {}
    let mut weightBaseNs : Array Nat := Array.mkEmpty m
    let mut singleRoundActive : Array SuiteCaseSample := Array.mkEmpty m
    let mut waveTemplateActive : Array SuiteCaseSample := Array.mkEmpty m
    for pos in [0:m] do
      let (bIdx, cIdx, cm) := actPairs[pos]!
      if let .error e := ← wB.writeWarmCase bIdx none false then return .error e
      let rB ← match ← wB.readWarmCase with | .ok x => pure x | .error e => return .error e
      if let .error e := ← wC.writeWarmCase cIdx (some rB.iters) true then return .error e
      let _ ← match ← wC.readWarmCase with | .ok x => pure x | .error e => return .error e
      let repB ← match ← wB.runCase bIdx with | .ok x => pure x | .error e => return .error e
      let repC ← match ← wC.runCase cIdx with | .ok x => pure x | .error e => return .error e
      if let .error rsn := checkDigestParity repB.stdoutSha256 repB.stdoutLen repC.stdoutSha256 repC.stdoutLen s!" in '{cm.id}'" then
        return .ok (.error rsn)
      let sB := repB.sample; let sC := repC.sample
      if sB.iters != rB.iters || sC.iters != rB.iters then
        return .ok (.error s!"suite case '{cm.id}' iteration count mismatch ({sB.iters} vs {sC.iters}, expected {rB.iters})")
      if sB.parity != sC.parity then
        return .ok (.error s!"suite case '{cm.id}' parity mismatch ({sB.parity.getD "null"} vs {sC.parity.getD "null"})")
      if sB.extraInfo != sC.extraInfo then
        return .ok (.error s!"suite case '{cm.id}' extra_info mismatch between baseline and candidate")
      itersById := itersById.insert cm.id rB.iters
      roundsById := roundsById.insert cm.id rB.rounds
      weightBaseNs := weightBaseNs.push (max 1 (sB.totalNs * rB.rounds))
      singleRoundActive := singleRoundActive.push { sB with iters := rB.iters }
      waveTemplateActive := waveTemplateActive.push { sB with iters := rB.iters * rB.rounds }
      onCaseProgress (pos + 1) m
    let tmpl : SuiteRunResult := { cases := waveTemplateActive ++ skippedCases }
    cleanExitRef.set true
    return .ok (.ok {
      itersById, roundsById, weightBaseNs, singleRoundActive, skipped := skippedCases, template := tmpl
    })
  finally
    if ← cleanExitRef.get then
      wB.close
      wC.close
    else
      wB.abort
      wC.abort

/-- Run one completely independent paired `{py_suite}` wave: spawns a fresh `(baseline, candidate)`
    worker pair in parallel with a shared random `PYTHONHASHSEED`, warms each case (in parallel
    when calibration is locked), runs `K` randomized interleaved hot rounds per case while JIT
    traces and CPU caches remain hot, accumulates exact unbiased wave sums (`total_ns`, `iters`)
    and timed-only Apple Silicon P-core deltas, and closes both worker processes in `finally`.
    Parity failures return `.ok (.error reason)`. -/
def runPairedSuiteWave
    (argvB : Array String) (cwdB : String) (envB0 : Array (String × String)) (baseTag : String)
    (argvC : Array String) (cwdC : String) (envC0 : Array (String × String)) (candTag : String)
    (filter? : Option String) (timeoutMs : Nat) (isJitB : Bool := false)
    (prevCal? : Option SuiteWaveCal := none)
    (overrideRounds? : Option Nat := none)
    (onCaseProgress : Nat → Nat → IO Unit := fun _ _ => pure ())
    (isJitC : Bool := isJitB)
    (allowSkipIntersection : Bool := false)
    (minStackBytes : Nat := 0) :
    IO (Except String (Except String SuiteWaveResult)) := do
  let (envB, envC) ← withPairedHashSeed envB0 envC0
  -- Spawn both workers before reading either init line so module imports run in parallel.
  let pB ← match ← spawnPendingWorker argvB cwdB filter? envB baseTag timeoutMs isJitB false false minStackBytes with
    | .ok p    => pure p
    | .error e => return .error e
  let pC ← match ← spawnPendingWorker argvC cwdC filter? envC candTag timeoutMs isJitC false false minStackBytes with
    | .ok p    => pure p
    | .error e =>
      pB.abort
      return .error e
  let wB ← match ← finishPendingWorker pB with
    | .ok w    => pure w
    | .error e =>
      pC.abort
      return .error e
  let wC ← match ← finishPendingWorker pC with
    | .ok w    => pure w
    | .error e =>
      wB.abort
      return .error e
  let cleanExitRef ← IO.mkRef false
  try
    if let .error rsn := checkDigestParity wB.initStdoutHash wB.initStdoutLen wC.initStdoutHash wC.initStdoutLen " during init" then
      return .ok (.error rsn)
    let (actPairs, skippedCases) ← match alignWorkerInitCases wB.initCases wC.initCases (prevCal?.map (·.template)) allowSkipIntersection with
      | .ok x      => pure x
      | .error rsn => return .ok (.error rsn)

    let m := actPairs.size
    let mut itersById : Std.HashMap String Nat := prevCal?.map (·.itersById) |>.getD {}
    let mut roundsById : Std.HashMap String Nat := prevCal?.map (·.roundsById) |>.getD {}
    let mut baseActive : Array SuiteCaseSample := Array.mkEmpty m
    let mut candActive : Array SuiteCaseSample := Array.mkEmpty m
    let mut singleRoundActive : Array SuiteCaseSample := Array.mkEmpty m
    let mut weightBaseNs : Array Nat := Array.mkEmpty m
    let mut baseRoundNs : Array (Array Nat) := Array.mkEmpty m
    let mut candRoundNs : Array (Array Nat) := Array.mkEmpty m
    let mut baseCasePCoreDeltas : Array (Option (Nat × Nat)) := Array.mkEmpty m
    let mut candCasePCoreDeltas : Array (Option (Nat × Nat)) := Array.mkEmpty m
    let mut baseWallSum : Nat := 0
    let mut candWallSum : Nat := 0
    let mut basePeakMem : Nat := 0
    let mut candPeakMem : Nat := 0
    let mut dCycB : Nat := 0; let mut dPCycB : Nat := 0; let mut hasPCoreB : Bool := false
    let mut dCycC : Nat := 0; let mut dPCycC : Nat := 0; let mut hasPCoreC : Bool := false

    for pos in [0:m] do
      let (bIdx, cIdx, cm) := actPairs[pos]!
      let lockedIters? := itersById.get? cm.id
      let (warmB, _) ←
        match lockedIters? with
        | none =>
          if let .error e := ← wB.writeWarmCase bIdx none then return .error e
          let rB ← match ← wB.readWarmCase with | .ok x => pure x | .error e => return .error e
          if let .error e := ← wC.writeWarmCase cIdx (some rB.iters) then return .error e
          let rC ← match ← wC.readWarmCase with | .ok x => pure x | .error e => return .error e
          pure (rB, rC)
        | some n =>
          -- Once iterations are locked, warm baseline and candidate in parallel on separate cores.
          if let .error e := ← wB.writeWarmCase bIdx (some n) then return .error e
          if let .error e := ← wC.writeWarmCase cIdx (some n) then return .error e
          let rB ← match ← wB.readWarmCase with | .ok x => pure x | .error e => return .error e
          let rC ← match ← wC.readWarmCase with | .ok x => pure x | .error e => return .error e
          pure (rB, rC)
      let lockedN := lockedIters?.getD warmB.iters
      if lockedIters?.isNone then
        itersById := itersById.insert cm.id lockedN
      let lockedK := match overrideRounds? with
        | some r => max 1 r
        | none   => roundsById.getD cm.id warmB.rounds
      if roundsById.get? cm.id |>.isNone then
        roundsById := roundsById.insert cm.id lockedK
      weightBaseNs := weightBaseNs.push (max 1 warmB.estNs)

      -- Sample Apple Silicon P-core rusage strictly around the sequential timed rounds.
      let ruB0 ← if wB.pid > 0 then pidRusage wB.pid else pure {}
      let ruC0 ← if wC.pid > 0 then pidRusage wC.pid else pure {}
      let mut sumNsB : Nat := 0; let mut sumNsC : Nat := 0
      let mut sumItB : Nat := 0; let mut sumItC : Nat := 0
      let mut rNsB : Array Nat := Array.mkEmpty lockedK
      let mut rNsC : Array Nat := Array.mkEmpty lockedK
      let mut firstB? : Option SuiteCaseSample := none
      let mut firstC? : Option SuiteCaseSample := none
      for _ in [0:lockedK] do
        let flip := (← IO.rand 0 1) == 1
        let (repB, repC) ←
          if flip then
            let rc ← match ← wC.runCase cIdx with | .ok x => pure x | .error e => return .error e
            let rb ← match ← wB.runCase bIdx with | .ok x => pure x | .error e => return .error e
            pure (rb, rc)
          else
            let rb ← match ← wB.runCase bIdx with | .ok x => pure x | .error e => return .error e
            let rc ← match ← wC.runCase cIdx with | .ok x => pure x | .error e => return .error e
            pure (rb, rc)
        if let .error rsn := checkDigestParity repB.stdoutSha256 repB.stdoutLen repC.stdoutSha256 repC.stdoutLen s!" in '{cm.id}'" then
          return .ok (.error rsn)
        let sB := repB.sample; let sC := repC.sample
        if sB.iters != lockedN || sC.iters != lockedN then
          return .ok (.error s!"suite case '{cm.id}' iteration count mismatch ({sB.iters} vs {sC.iters}, expected {lockedN})")
        if sB.parity != sC.parity then
          return .ok (.error s!"suite case '{cm.id}' parity mismatch ({sB.parity.getD "null"} vs {sC.parity.getD "null"})")
        if sB.extraInfo != sC.extraInfo then
          return .ok (.error s!"suite case '{cm.id}' extra_info mismatch between baseline and candidate")
        if let some fb := firstB? then
          if sB.parity != fb.parity then
            return .ok (.error s!"suite case '{cm.id}' parity drifted across rounds ({fb.parity.getD "null"} vs {sB.parity.getD "null"})")
          if sB.extraInfo != fb.extraInfo then
            return .ok (.error s!"suite case '{cm.id}' extra_info drifted across rounds")
        else
          firstB? := some sB
          firstC? := some sC
        sumNsB := sumNsB + sB.totalNs; sumNsC := sumNsC + sC.totalNs
        sumItB := sumItB + sB.iters; sumItC := sumItC + sC.iters
        rNsB := rNsB.push sB.totalNs; rNsC := rNsC.push sC.totalNs
        basePeakMem := max basePeakMem repB.peakMemBytes
        candPeakMem := max candPeakMem repC.peakMemBytes
      let ruB1 ← if wB.pid > 0 then pidRusage wB.pid else pure {}
      let ruC1 ← if wC.pid > 0 then pidRusage wC.pid else pure {}
      basePeakMem := max basePeakMem ruB1.peakMemBytes
      candPeakMem := max candPeakMem ruC1.peakMemBytes
      let mut caseDeltaB? : Option (Nat × Nat) := none
      let mut caseDeltaC? : Option (Nat × Nat) := none
      if let (some c1, some p1) := (ruB1.cycles, ruB1.pCoreCycles) then
        let c0 := ruB0.cycles.getD 0
        let p0 := ruB0.pCoreCycles.getD 0
        if c1 > c0 && p1 >= p0 then
          let cDCycB := c1 - c0
          let cDPCycB := p1 - p0
          hasPCoreB := true
          dCycB := dCycB + cDCycB
          dPCycB := dPCycB + cDPCycB
          caseDeltaB? := some (cDCycB, cDPCycB)
      if let (some c1, some p1) := (ruC1.cycles, ruC1.pCoreCycles) then
        let c0 := ruC0.cycles.getD 0
        let p0 := ruC0.pCoreCycles.getD 0
        if c1 > c0 && p1 >= p0 then
          let cDCycC := c1 - c0
          let cDPCycC := p1 - p0
          hasPCoreC := true
          dCycC := dCycC + cDCycC
          dPCycC := dPCycC + cDPCycC
          caseDeltaC? := some (cDCycC, cDPCycC)
      baseCasePCoreDeltas := baseCasePCoreDeltas.push caseDeltaB?
      candCasePCoreDeltas := candCasePCoreDeltas.push caseDeltaC?

      let fb := firstB?.getD { id := cm.id, group := cm.group, totalNs := 0, iters := lockedN }
      let fc := firstC?.getD { id := cm.id, group := cm.group, totalNs := 0, iters := lockedN }
      baseActive := baseActive.push { fb with totalNs := sumNsB, iters := sumItB }
      candActive := candActive.push { fc with totalNs := sumNsC, iters := sumItC }
      singleRoundActive := singleRoundActive.push { fb with iters := lockedN }
      baseRoundNs := baseRoundNs.push rNsB
      candRoundNs := candRoundNs.push rNsC
      baseWallSum := baseWallSum + sumNsB
      candWallSum := candWallSum + sumNsC
      onCaseProgress (pos + 1) m

    let baseSuite : SuiteRunResult := { cases := baseActive ++ skippedCases }
    let candSuite : SuiteRunResult := { cases := candActive ++ skippedCases }
    let basePCore? := if hasPCoreB && dCycB > 0 then some (min 10000 ((dPCycB * 10000) / dCycB)) else none
    let candPCore? := if hasPCoreC && dCycC > 0 then some (min 10000 ((dPCycC * 10000) / dCycC)) else none
    let cal : SuiteWaveCal := match prevCal? with
      | some c => c
      | none   => { itersById, roundsById, weightBaseNs, singleRoundActive, skipped := skippedCases, template := baseSuite }
    cleanExitRef.set true
    return .ok (.ok {
      baseSuite, candSuite, baseWall := baseWallSum, candWall := candWallSum,
      baseMem := basePeakMem, candMem := candPeakMem,
      basePCore := basePCore?, candPCore := candPCore?,
      baseCasePCoreDeltas, candCasePCoreDeltas,
      cal, baseRoundNs, candRoundNs
    })
  finally
    if ← cleanExitRef.get then
      wB.close
      wC.close
    else
      wB.abort
      wC.abort

/-- Single-process `{py_suite}` worker session for `diagnose --suite`: warms each case once with
    its monomorphic runner, runs `reps` hot timed rounds per case, and captures timed-only hardware
    instruction/cycle and Apple Silicon P-core deltas. -/
def runSingleSuiteWorker (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (reps : Nat) (timeoutMs : Nat := 300000) (isJit : Bool := false)
    (minStackBytes : Nat := 0) :
    IO (Except String SuiteSingleResult) := do
  let w ← match ← SuiteWorker.spawn argv cwd filter? env "diagnose" timeoutMs isJit false false minStackBytes with
    | .ok x    => pure x
    | .error e => return .error e
  let cleanExitRef ← IO.mkRef false
  try
    let mut activeMeta : Array (Nat × SuiteWorkerCaseMeta) := #[]
    let mut skipped : Array SuiteCaseSample := #[]
    for i in [0:w.initCases.size] do
      let cm := w.initCases[i]!
      if cm.skipped.isNone then activeMeta := activeMeta.push (i, cm)
      else skipped := skipped.push { id := cm.id, group := cm.group, totalNs := 0, iters := 0, skipped := cm.skipped }
    let mut refActive : Array SuiteCaseSample := Array.mkEmpty activeMeta.size
    let mut caseTotals : Array (Array Nat) := Array.mkEmpty activeMeta.size
    let mut casePCoreDeltas : Array (Option (Nat × Nat)) := Array.mkEmpty activeMeta.size
    let mut userSum : Nat := 0
    let mut sysSum : Nat := 0
    let mut peakMem : Nat := 0
    let mut dInst : Nat := 0; let mut dCyc : Nat := 0
    let mut dPInst : Nat := 0; let mut dPCyc : Nat := 0; let mut hasPCore : Bool := false
    let nReps := max 1 reps
    let mut repWalls : Array Nat := Array.replicate nReps 0
    for (idx, cm) in activeMeta do
      if let .error e := ← w.writeWarmCase idx none then return .error e
      let warm ← match ← w.readWarmCase with | .ok x => pure x | .error e => return .error e
      let ru0 ← if w.pid > 0 then pidRusage w.pid else pure {}
      let mut totals : Array Nat := Array.mkEmpty nReps
      let mut first? : Option SuiteCaseSample := none
      for repIdx in [0:nReps] do
        let rep ← match ← w.runCase idx with | .ok x => pure x | .error e => return .error e
        if rep.sample.iters != warm.iters then
          return .error s!"suite case '{cm.id}' iteration count drifted across reps"
        if let some f := first? then
          if rep.sample.parity != f.parity then
            return .error s!"suite case '{cm.id}' parity drifted across reps"
          if rep.sample.extraInfo != f.extraInfo then
            return .error s!"suite case '{cm.id}' extra_info drifted across reps"
        else
          first? := some rep.sample
        totals := totals.push rep.sample.totalNs
        repWalls := repWalls.modify repIdx (· + rep.sample.totalNs)
        userSum := userSum + rep.userNs
        sysSum := sysSum + rep.sysNs
        peakMem := max peakMem rep.peakMemBytes
      let ru1 ← if w.pid > 0 then pidRusage w.pid else pure {}
      peakMem := max peakMem ru1.peakMemBytes
      if let some i1 := ru1.instructions then
        let i0 := ru0.instructions.getD 0
        if i1 > i0 then dInst := dInst + (i1 - i0)
      if let some c1 := ru1.cycles then
        let c0 := ru0.cycles.getD 0
        if c1 > c0 then dCyc := dCyc + (c1 - c0)
      let mut caseDelta? : Option (Nat × Nat) := none
      if let (some c1, some p1) := (ru1.cycles, ru1.pCoreCycles) then
        let c0 := ru0.cycles.getD 0
        let p0 := ru0.pCoreCycles.getD 0
        if c1 > c0 && p1 >= p0 then
          hasPCore := true
          let cDCyc := c1 - c0
          let cDPCyc := p1 - p0
          dPCyc := dPCyc + cDPCyc
          caseDelta? := some (cDCyc, cDPCyc)
          if let some pi1 := ru1.pCoreInstructions then
            let pi0 := ru0.pCoreInstructions.getD 0
            if pi1 >= pi0 then dPInst := dPInst + (pi1 - pi0)
      refActive := refActive.push (first?.getD { id := cm.id, group := cm.group, totalNs := 0, iters := warm.iters })
      caseTotals := caseTotals.push totals
      casePCoreDeltas := casePCoreDeltas.push caseDelta?
    let sortedWalls := repWalls.qsort (· < ·)
    let medWall :=
      if sortedWalls.isEmpty then 0
      else if sortedWalls.size % 2 == 1 then sortedWalls[sortedWalls.size / 2]!
      else (sortedWalls[sortedWalls.size / 2 - 1]! + sortedWalls[sortedWalls.size / 2]!) / 2
    cleanExitRef.set true
    return .ok {
      active := refActive, skipped, caseTotals, casePCoreDeltas, repWallNs := repWalls,
      wallNs := medWall, userNs := userSum / nReps, sysNs := sysSum / nReps,
      peakMemBytes := peakMem,
      instructions? := if dInst > 0 then some (dInst / nReps) else none,
      cycles? := if dCyc > 0 then some (dCyc / nReps) else none,
      pCoreInstructions? := if hasPCore && dInst > 0 then some (dPInst / nReps) else none,
      pCoreCycles? := if hasPCore && dCyc > 0 then some (dPCyc / nReps) else none
    }
  finally
    if ← cleanExitRef.get then w.close else w.abort

/-- List all matched active and skipped suite cases by running `{py_suite}` worker init in
    zero-execution `MEL_SUITE_LIST=1` mode (never executes benchmark bodies or `gc.freeze()`). -/
def listSuiteWorkerCases (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (timeoutMs : Nat := 300000) (minStackBytes : Nat := 0) :
    IO (Except String (Array SuiteWorkerCaseMeta)) := do
  let w ← match ← SuiteWorker.spawn argv cwd filter? env "list" timeoutMs false
      (allowEmpty := true) (listOnly := true) (minStackBytes := minStackBytes) with
    | .ok x    => pure x
    | .error e => return .error e
  let cases := w.initCases
  w.close
  return .ok cases

structure SuiteSmokeResult where
  suite      : SuiteRunResult
  stdoutHash : String
  stdoutLen  : Nat
  deriving Repr

/-- Execute every matched `{py_suite}` case once (`iters = 1`, checking `expect`, recording
    `parity`/`extra_info`, and hashing stdout) with zero warmup or timing loops. -/
def runSuiteSmokeSingle (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (tag : String := "smoke") (timeoutMs : Nat := 300000)
    (minStackBytes : Nat := 0) :
    IO (Except String SuiteSmokeResult) := do
  let p ← match ← spawnPendingWorker argv cwd filter? env tag timeoutMs false
      (listOnly := false) (smokeOnly := true) (minStackBytes := minStackBytes) with
    | .ok x    => pure x
    | .error e => return .error e
  let rawLine ← match ← workerReadLine p.handle p.timeoutMs with
    | .line s => pure s
    | .timedOut =>
      let (rc, errTxt) ← workerClose p.handle 0
      return .error s!"{tag} smoke worker timed out after {fmtTimeoutMs p.timeoutMs} {formatCloseTail rc errTxt}"
    | .lineTooLong =>
      p.abort
      return .error s!"{tag} smoke worker output exceeded 4 MiB line cap"
    | .eof =>
      let (rc, errTxt) ← workerClose p.handle 500
      return .error s!"{tag} smoke worker failed {formatCloseTail rc errTxt}"
  let _ ← workerClose p.handle 500
  let trimmed := rawLine.trimAscii.toString
  if trimmed.isEmpty then
    return .error s!"{tag} smoke worker produced empty output"
  let doc ← match Json.parse trimmed with
    | .ok j    => pure j
    | .error e => return .error s!"{tag} smoke worker returned invalid JSON: {e}"
  if jsonObjField? doc "ok" != some (Json.bool true) then
    let errMsg := match jsonObjField? doc "error" with | some (Json.str s) => s | _ => trimmed
    return .error s!"{tag} smoke check failed: {errMsg}"
  let sr ← match parseSuiteJson trimmed with
    | .ok x    => pure x
    | .error e => return .error s!"{tag} smoke suite error: {e}"
  let shash := match jsonObjField? doc "stdout_sha256" with | some (Json.str s) => s | _ => ""
  let slen := (jsonObjField? doc "stdout_len" >>= jsonAsNatStrict?).getD 0
  return .ok { suite := sr, stdoutHash := shash, stdoutLen := slen }

/-- Run paired `{py_suite}` smoke validation across baseline and candidate (1 iteration per
    matched case, verifying `expect`, case-set parity, `parity`/`extra_info`, and stdout parity).
    Returns `.ok (.ok (activeCases, skippedCases))` on match, `.ok (.error reason)` on
    `PARITY_MISMATCH`, or `.error msg` on runtime/exec failure. -/
def runSuiteSmokePaired (argvB : Array String) (cwdB : String) (envB0 : Array (String × String))
    (tagB : String) (argvC : Array String) (cwdC : String) (envC0 : Array (String × String))
    (tagC : String) (filter? : Option String) (timeoutMs : Nat := 300000)
    (allowSkipIntersection : Bool := false) (minStackBytes : Nat := 0) :
    IO (Except String (Except String (Array SuiteCaseSample × Array SuiteCaseSample))) := do
  let (envB, envC) ← withPairedHashSeed envB0 envC0
  let smB ← match ← runSuiteSmokeSingle argvB cwdB filter? envB tagB timeoutMs minStackBytes with
    | .ok x    => pure x
    | .error e => return .error e
  let smC ← match ← runSuiteSmokeSingle argvC cwdC filter? envC tagC timeoutMs minStackBytes with
    | .ok x    => pure x
    | .error e => return .error e
  if smB.stdoutHash != smC.stdoutHash || smB.stdoutLen != smC.stdoutLen then
    return .ok (.error s!"smoke stdout mismatch ({smB.stdoutLen} B vs {smC.stdoutLen} B)")
  match checkSuitePairParity smB.suite smC.suite none allowSkipIntersection with
  | .error rsn          => return .ok (.error rsn)
  | .ok (bAct, _, sk)   => return .ok (.ok (bAct, sk))

end Melpomene.Suite
