import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Melpomene.Exec

namespace Melpomene.Suite

open Lean Melpomene.Exec

/-- Parse `pattern` into lowercase `(includes, excludes)` clauses. -/
def parseFilterClauses (pattern : String) : List String × List String :=
  let parts := (pattern.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let neg := parts.filterMap fun p =>
    if p.startsWith "!" then
      let rest := (p.drop 1).trimAscii.toString.toLower
      if rest.isEmpty then none else some rest
    else none
  let pos := parts.filterMap fun p =>
    if p.startsWith "!" then none else some p.toLower
  (pos, neg)

def hasEffectiveFilterTerms (pattern : String) : Bool :=
  let (pos, neg) := parseFilterClauses pattern
  !pos.isEmpty || !neg.isEmpty

/-- Match `target` against a comma-separated include/`!exclude` case-insensitive substring filter.
    Examples: `"fhir"`, `"is_valid,contains"`, `"!sourcemeta"`, `"is_valid,!fhir"`. -/
def matchesFilter (pattern target : String) : Bool :=
  let tLow := target.toLower
  let (pos, neg) := parseFilterClauses pattern
  (pos.isEmpty || pos.any (fun p => tLow.contains p)) &&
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
    let cj := casesJson[i]!
    let Json.obj _ := cj
      | throw s!"suite case #{i}: expected JSON object"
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
    if skipped.isSome then
      out := out.push { id, group, totalNs := 0, iters := 0, skipped }
    else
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
      activeCount := activeCount + 1
      out := out.push { id, group, totalNs, iters, parity, extraInfo, skipped := none }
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
    Returns `(alignedBaseActive, alignedCandActive, alignedSkipped)` in canonical case order. -/
def checkSuitePairParity (base cand : SuiteRunResult)
    (template? : Option SuiteRunResult := none) :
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
    if b.isActive != c.isActive then
      throw s!"suite case '{r.id}' skip status mismatch between baseline and candidate"
    if let some _ := template? then
      if b.group != r.group then
        throw s!"suite case '{r.id}' group drifted across blocks ('{r.group}' vs '{b.group}')"
      if b.isActive != r.isActive then
        throw s!"suite case '{r.id}' skip status drifted across blocks"
    if b.isActive then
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
      skipped := skipped.push b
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
  #["MEL_SUITE_OUT", "MEL_SUITE_CALIBRATION", "MEL_SUITE_FILTER"]

/-- Strip Melpomene-managed suite keys from a user/config env array so `[env]` entries cannot
    override `unsetEnv` or Melpomene-injected suite paths. -/
def stripSuiteEnv (env : Array (String × String)) : Array (String × String) :=
  env.filter fun (k, _) => !scrubSuiteEnvKeys.contains k

/-- Build `(env, unsetEnv)` for a suite execution (or suite live-profile capture), stripping any
    user-supplied `MEL_SUITE_*` entries and explicitly unsetting `MEL_SUITE_CALIBRATION` and
    `MEL_SUITE_FILTER` whenever `calPath?` / `filter?` are `none`. -/
def buildSuiteRunEnv (baseEnv : Array (String × String)) (outPath : String)
    (calPath? filter? : Option String) : Array (String × String) × Array String :=
  let clean := stripSuiteEnv baseEnv
  let env := clean ++ #[("MEL_SUITE_OUT", outPath)] ++
    (match calPath? with | some cp => #[("MEL_SUITE_CALIBRATION", cp)] | none => #[]) ++
    (match filter? with | some f => #[("MEL_SUITE_FILTER", f)] | none => #[])
  let unsetEnv :=
    (if calPath?.isNone then #["MEL_SUITE_CALIBRATION"] else #[]) ++
    (if filter?.isNone then #["MEL_SUITE_FILTER"] else #[])
  (env, unsetEnv)

/-- Bundled zero-dependency stdlib Python suite driver expanded for `{py_suite}`.
    Discovers `bench_*.py` modules and `bench_*(b)` callables, applies `MEL_SUITE_FILTER`
    before expensive setup (`b.selected(...)`), calibrates or locks iterations via
    `MEL_SUITE_CALIBRATION`, warms up CPython/PyPy JITs, signals optional `MEL_TIMING_FD`
    (`READY` before the first timed loop, `DONE` on exit, skipping startup/imports/discovery),
    and writes atomic strict RFC-8259 `MEL_SUITE_OUT` JSON. -/
def melPySuiteScript : String :=
  "import gc, hashlib, importlib.util, json, os, pathlib, sys, time\n" ++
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
  "            pos.append(s.lower())\n" ++
  "    return pos, neg\n" ++
  "def _compact_parity(val):\n" ++
  "    if val is None:\n" ++
  "        return None\n" ++
  "    s = str(val)\n" ++
  "    if len(s) > 256:\n" ++
  "        return 'sha256:' + hashlib.sha256(s.encode('utf-8', 'surrogatepass')).hexdigest()\n" ++
  "    return s\n" ++
  "class SuiteContext:\n" ++
  "    def __init__(self, filter_str, cal_map, target_ns):\n" ++
  "        self._pos, self._neg = _parse_filter(filter_str)\n" ++
  "        self._cal = cal_map\n" ++
  "        self._target_ns = target_ns\n" ++
  "        self._is_pypy = (sys.implementation.name == 'pypy')\n" ++
  "        self._default_group = 'default'\n" ++
  "        self.results = []\n" ++
  "        self._seen = set()\n" ++
  "        self._ready_sent = False\n" ++
  "        tfd = os.environ.get('MEL_TIMING_FD', '')\n" ++
  "        try:\n" ++
  "            parsed_fd = int(tfd) if tfd else -1\n" ++
  "            self._timing_fd = parsed_fd if parsed_fd >= 3 else -1\n" ++
  "        except ValueError:\n" ++
  "            self._timing_fd = -1\n" ++
  "    def _full_id(self, name, group):\n" ++
  "        grp = self._default_group if group is None else str(group)\n" ++
  "        nm = '' if name is None else str(name)\n" ++
  "        if not nm or nm == grp:\n" ++
  "            return grp, grp\n" ++
  "        if nm.startswith(f'{grp}['):\n" ++
  "            return nm, grp\n" ++
  "        return f'{grp}[{nm}]', grp\n" ++
  "    def selected(self, name, *, group=None):\n" ++
  "        full_id, _ = self._full_id(name, group)\n" ++
  "        low = full_id.lower()\n" ++
  "        if self._pos and not any(p in low for p in self._pos):\n" ++
  "            return False\n" ++
  "        if any(n in low for n in self._neg):\n" ++
  "            return False\n" ++
  "        return True\n" ++
  "    def _emit_ready(self):\n" ++
  "        if not self._ready_sent and self._timing_fd >= 3:\n" ++
  "            self._ready_sent = True\n" ++
  "            try:\n" ++
  "                os.write(self._timing_fd, b'READY\\n')\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "    def _emit_done(self):\n" ++
  "        if self._ready_sent and self._timing_fd >= 3:\n" ++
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
  "    def skip(self, name, reason='skipped', *, group=None):\n" ++
  "        full_id, grp = self._full_id(name, group)\n" ++
  "        if not self.selected(name, group=group):\n" ++
  "            return\n" ++
  "        if full_id in self._seen:\n" ++
  "            raise ValueError(f'duplicate suite case id: {full_id}')\n" ++
  "        self._seen.add(full_id)\n" ++
  "        self.results.append({'id': full_id, 'group': grp, 'skipped': str(reason) or 'skipped'})\n" ++
  "    def case(self, name, fn, *args, group=None, expect=_UNSET, parity=_UNSET, iters=None, warmup=None, extra_info=None, **kwargs):\n" ++
  "        full_id, grp = self._full_id(name, group)\n" ++
  "        if not self.selected(name, group=group):\n" ++
  "            return None\n" ++
  "        if full_id in self._seen:\n" ++
  "            raise ValueError(f'duplicate suite case id: {full_id}')\n" ++
  "        self._seen.add(full_id)\n" ++
  "        def _call():\n" ++
  "            if kwargs:\n" ++
  "                return fn(*args, **kwargs)\n" ++
  "            if args:\n" ++
  "                return fn(*args)\n" ++
  "            return fn()\n" ++
  "        if warmup is not None:\n" ++
  "            for _ in range(max(0, int(warmup))):\n" ++
  "                self._check_expect(full_id, _call(), expect)\n" ++
  "        elif self._is_pypy:\n" ++
  "            w0 = time.perf_counter_ns()\n" ++
  "            wcalls = 0\n" ++
  "            while wcalls < 2 or (wcalls < 2000 and (time.perf_counter_ns() - w0) < 25_000_000):\n" ++
  "                self._check_expect(full_id, _call(), expect)\n" ++
  "                wcalls += 1\n" ++
  "        else:\n" ++
  "            self._check_expect(full_id, _call(), expect)\n" ++
  "        if full_id in self._cal:\n" ++
  "            n = max(1, int(self._cal[full_id]))\n" ++
  "        elif iters is not None:\n" ++
  "            n = max(1, int(iters))\n" ++
  "        else:\n" ++
  "            n = 1\n" ++
  "            for _ in range(12):\n" ++
  "                t0 = time.perf_counter_ns()\n" ++
  "                for _ in range(n):\n" ++
  "                    _call()\n" ++
  "                dt = time.perf_counter_ns() - t0\n" ++
  "                if dt >= self._target_ns:\n" ++
  "                    break\n" ++
  "                if dt <= 0:\n" ++
  "                    n_next = min(1_000_000, n * 10)\n" ++
  "                elif dt >= self._target_ns // 2:\n" ++
  "                    n = min(1_000_000, max(n, int(n * self._target_ns / dt)))\n" ++
  "                    break\n" ++
  "                else:\n" ++
  "                    est = int(n * self._target_ns / dt)\n" ++
  "                    n_next = min(1_000_000, min(n * 10, max(n * 2, est)))\n" ++
  "                n = n_next\n" ++
  "                if n >= 1_000_000:\n" ++
  "                    break\n" ++
  "        gc.collect()\n" ++
  "        self._emit_ready()\n" ++
  "        res = None\n" ++
  "        t0 = time.perf_counter_ns()\n" ++
  "        if kwargs:\n" ++
  "            for _ in range(n):\n" ++
  "                res = fn(*args, **kwargs)\n" ++
  "        elif args:\n" ++
  "            for _ in range(n):\n" ++
  "                res = fn(*args)\n" ++
  "        else:\n" ++
  "            for _ in range(n):\n" ++
  "                res = fn()\n" ++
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
  "        self.results.append(entry)\n" ++
  "        return res\n" ++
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
  "def main():\n" ++
  "    if len(sys.argv) < 2:\n" ++
  "        raise SystemExit('usage: mel_py_suite.py <bench_file_or_dir>...')\n" ++
  "    self_dir = os.path.dirname(os.path.realpath(__file__))\n" ++
  "    if sys.path and os.path.realpath(sys.path[0]) == self_dir:\n" ++
  "        sys.path.pop(0)\n" ++
  "    py_env_count = len([p for p in os.environ.get('PYTHONPATH', '').split(os.pathsep) if p])\n" ++
  "    insert_idx = min(py_env_count, len(sys.path))\n" ++
  "    filter_str = os.environ.get('MEL_SUITE_FILTER', '')\n" ++
  "    cal_path = os.environ.get('MEL_SUITE_CALIBRATION', '')\n" ++
  "    cal_map = {}\n" ++
  "    if cal_path:\n" ++
  "        with open(cal_path, 'r', encoding='utf-8') as f:\n" ++
  "            loaded = json.load(f)\n" ++
  "        if not isinstance(loaded, dict):\n" ++
  "            raise ValueError('MEL_SUITE_CALIBRATION must be a JSON object')\n" ++
  "        cal_map = loaded\n" ++
  "    try:\n" ++
  "        target_ms = float(os.environ.get('MEL_SUITE_TARGET_MS', '10'))\n" ++
  "    except ValueError:\n" ++
  "        target_ms = 10.0\n" ++
  "    target_ns = max(1_000_000, min(10_000_000_000, int(target_ms * 1_000_000)))\n" ++
  "    ctx = SuiteContext(filter_str, cal_map, target_ns)\n" ++
  "    files = _discover_files(sys.argv[1:])\n" ++
  "    if not files:\n" ++
  "        raise SystemExit('no bench_*.py files found')\n" ++
  "    try:\n" ++
  "        insert_idx = _insert_after_pythonpath(os.getcwd(), insert_idx)\n" ++
  "        for idx, path in enumerate(files):\n" ++
  "            parent = str(path.resolve().parent)\n" ++
  "            insert_idx = _insert_after_pythonpath(parent, insert_idx)\n" ++
  "            mod_name = f'_mel_suite_{idx}_{path.stem}'\n" ++
  "            spec = importlib.util.spec_from_file_location(mod_name, str(path))\n" ++
  "            if spec is None or spec.loader is None:\n" ++
  "                raise RuntimeError(f'failed to load benchmark module: {path}')\n" ++
  "            mod = importlib.util.module_from_spec(spec)\n" ++
  "            sys.modules[mod_name] = mod\n" ++
  "            spec.loader.exec_module(mod)\n" ++
  "            fns = []\n" ++
  "            for attr, val in vars(mod).items():\n" ++
  "                if attr.startswith('bench_') and callable(val) and getattr(val, '__module__', None) == mod_name:\n" ++
  "                    line = getattr(getattr(val, '__code__', None), 'co_firstlineno', 0)\n" ++
  "                    fns.append((line, attr, val))\n" ++
  "            fns.sort()\n" ++
  "            for _, attr, fn in fns:\n" ++
  "                ctx._default_group = attr\n" ++
  "                fn(ctx)\n" ++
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
    (tag : String := "") (phase : String := "") (timeoutMs : Nat := 300000) :
    IO (Except String (ExecResult × SuiteRunResult)) := do
  try IO.FS.removeFile ⟨outPath⟩ catch _ => pure ()
  let (env, unsetEnv) := buildSuiteRunEnv baseEnv outPath calPath? filter?
  let res ← execTimed argv cwd timeoutMs env unsetEnv (timingPipe := false)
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
    (envB envC : Array (String × String)) (timeoutMs : Nat := 300000) :
    IO (Except String (ExecResult × SuiteRunResult × ExecResult × SuiteRunResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let (eC, sC) ← match ← runSuiteOnce argvC cwdC outC calPath? filter? envC candTag phase timeoutMs with
      | .ok x    => pure x
      | .error e => return .error e
    let (eB, sB) ← match ← runSuiteOnce argvB cwdB outB calPath? filter? envB baseTag phase timeoutMs with
      | .ok x    => pure x
      | .error e => return .error e
    return .ok (eB, sB, eC, sC)
  else
    let (eB, sB) ← match ← runSuiteOnce argvB cwdB outB calPath? filter? envB baseTag phase timeoutMs with
      | .ok x    => pure x
      | .error e => return .error e
    let (eC, sC) ← match ← runSuiteOnce argvC cwdC outC calPath? filter? envC candTag phase timeoutMs with
      | .ok x    => pure x
      | .error e => return .error e
    return .ok (eB, sB, eC, sC)

end Melpomene.Suite
