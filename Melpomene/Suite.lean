module

public import Lean.Data.Json
public import Std.Data.HashMap
import Std.Data.HashSet
public import Melpomene.Exec
public import Melpomene.Format

namespace Melpomene.Suite

open Lean Melpomene.Exec Melpomene.Format

/-- Parse `pattern` into lowercase `(includeAndClauses, excludeTerms)`.
    Commas separate OR clauses, `+` within a positive clause requires ALL subterms (AND),
    and a leading `!` excludes any target containing that substring.
    Examples: `"fhir"`, `"is_valid,contains"`, `"is_valid+openapi,!zuora"`, `"!sourcemeta"`. -/
public def parseFilterClauses (pattern : String) : List (List String) × List String :=
  let parts := (pattern.splitOn ",").filterMap fun s =>
    let t := s.trimAscii
    if t.isEmpty then none else some t
  let neg := parts.filterMap fun p =>
    if p.startsWith "!" then
      let rest := (p.drop 1).trimAscii
      if rest.isEmpty then none else some rest.copy.toLower
    else none
  let pos := parts.filterMap fun p =>
    if p.startsWith "!" then none
    else
      let subs := (p.copy.splitOn "+").filterMap fun s =>
        let t := s.trimAscii
        if t.isEmpty then none else some t.copy.toLower
      if subs.isEmpty then none else some subs
  (pos, neg)

public def hasEffectiveFilterTerms (pattern : String) : Bool :=
  let (pos, neg) := parseFilterClauses pattern
  !pos.isEmpty || !neg.isEmpty

/-- Match `target` against a comma-separated OR / `+`-AND / `!`-NOT case-insensitive substring filter. -/
public def matchesFilter (pattern target : String) : Bool :=
  let tLow := target.toLower
  let (pos, neg) := parseFilterClauses pattern
  (pos.isEmpty || pos.any (fun clause => clause.all (fun term => tLow.contains term))) &&
  neg.all (fun n => !tLow.contains n)

/-- Derive a default group name from a case id (`foo[bar]` -> `foo`, `mod::fn` -> `mod`). -/
public def deriveCaseGroup (caseId : String) : String :=
  match caseId.splitOn "[" with
  | pfx :: _ :: _ =>
    let t := pfx.trimAscii
    if t.isEmpty then caseId else t.copy
  | _ =>
    match caseId.splitOn "::" with
    | pfx :: _ :: _ =>
      let t := pfx.trimAscii
      if t.isEmpty then caseId else t.copy
    | _ => caseId

public structure SuiteCaseSample where
  id           : String
  group        : String
  totalNs      : Nat
  iters        : Nat
  parity       : Option String := none
  extraInfo    : Option String := none
  diagnostics? : Option DiagnosticsEntries := none
  skipped      : Option String := none
  deriving Repr, BEq, Inhabited

public def SuiteCaseSample.isActive (c : SuiteCaseSample) : Bool :=
  c.skipped.isNone

public structure SuiteRunResult where
  cases : Array SuiteCaseSample
  deriving Repr, BEq

def jsonAsNatStrict? : Json → Option Nat
  | Json.num jn =>
    if jn.exponent == 0 && jn.mantissa >= 0 then some jn.mantissa.toNat else none
  | _ => none

def jsonObjField? (j : Json) (key : String) : Option Json :=
  (j.getObjVal? key).toOption

def parseOptPosNatField (j : Json) (key ctx : String) : Except String (Option Nat) :=
  match jsonObjField? j key with
  | none | some Json.null => .ok none
  | some v =>
    match jsonAsNatStrict? v with
    | some n =>
      if n > 0 then .ok (some n)
      else .error s!"{ctx}: '{key}' must be a positive integer"
    | none => .error s!"{ctx}: '{key}' must be a positive integer"

def parseOptNatField (j : Json) (key ctx : String) : Except String (Option Nat) :=
  match jsonObjField? j key with
  | none | some Json.null => .ok none
  | some v =>
    match jsonAsNatStrict? v with
    | some n => .ok (some n)
    | none   => .error s!"{ctx}: '{key}' must be a non-negative integer"

def parseOptBoolField (j : Json) (key ctx : String) : Except String (Option Bool) :=
  match jsonObjField? j key with
  | none | some Json.null => .ok none
  | some (Json.bool b)    => .ok (some b)
  | some _                => .error s!"{ctx}: '{key}' must be a boolean or null"

def parseOptScalarJsonField (j : Json) (key : String) : Option String :=
  match jsonObjField? j key with
  | none | some Json.null => none
  | some other            => some other.compress

def parseOptDiagnosticsField (j : Json) (ctx : String) :
    Except String (Option DiagnosticsEntries) :=
  match jsonObjField? j "diagnostics" with
  | none   => .ok none
  | some v => parseDiagnosticsJson ctx v

def parseOptStdoutDigest (doc : Json) (ctx : String) :
    Except String (Option (String × Nat)) := do
  let hashVal := jsonObjField? doc "stdout_sha256"
  let lenVal := jsonObjField? doc "stdout_len"
  let hasH := match hashVal with | none | some Json.null => false | _ => true
  let hasL := match lenVal with | none | some Json.null => false | _ => true
  if !hasH && !hasL then return none
  if hasH != hasL then
    throw s!"{ctx}: 'stdout_sha256' and 'stdout_len' must both be provided or both omitted"
  let some (Json.str h) := hashVal
    | throw s!"{ctx}: 'stdout_sha256' must be a string"
  let some l := lenVal >>= jsonAsNatStrict?
    | throw s!"{ctx}: 'stdout_len' must be a non-negative integer"
  return some (h, l)

def parseCaseMetaFields (cj : Json) (idx : Nat) :
    Except String (String × String × Option String) := do
  let Json.obj _ := cj
    | throw s!"suite case #{idx}: expected JSON object"
  let id ← match jsonObjField? cj "id" with
    | some (Json.str s) =>
      let t := s.trimAscii
      if t.isEmpty then throw s!"suite case #{idx}: 'id' must be non-empty"
      else .ok t.copy
    | _ => throw s!"suite case #{idx}: missing string 'id'"
  let group ← match jsonObjField? cj "group" with
    | none | some Json.null => .ok (deriveCaseGroup id)
    | some (Json.str s) =>
      let t := s.trimAscii
      .ok (if t.isEmpty then deriveCaseGroup id else t.copy)
    | some _ => throw s!"suite case '{id}': 'group' must be a string or null"
  let skipped ← match jsonObjField? cj "skipped" with
    | none | some Json.null | some (Json.bool false) => .ok none
    | some (Json.bool true) => .ok (some "skipped")
    | some (Json.str s) =>
      let t := s.trimAscii
      .ok (some (if t.isEmpty then "skipped" else t.copy))
    | some _ => throw s!"suite case '{id}': 'skipped' must be boolean, string, or null"
  return (id, group, skipped)

/-- Verify skip-status parity (and cross-block skip-status / skip-side stability against `tmpl?`)
    between baseline and candidate. Returns `.ok none` when both sides are active, or
    `.ok (some reason)` when skipped (or intersected out when `allowSkipIntersection = true`). -/
def checkSkipParityAndReason (cid : String) (bSkipped cSkipped : Option String)
    (tmpl? : Option (Bool × Option String)) (allowSkipIntersection : Bool) :
    Except String (Option String) := do
  let bActive := bSkipped.isNone
  let cActive := cSkipped.isNone
  let bothActive := bActive && cActive
  match tmpl? with
  | some (rActive, rSkipped) =>
    if allowSkipIntersection then
      if bothActive != rActive then
        throw s!"suite case '{cid}' skip status drifted across blocks"
      if !bothActive then
        let rBaseOnly := (rSkipped.map (·.startsWith "skipped on baseline: ")).getD false
        let rCandOnly := (rSkipped.map (·.startsWith "skipped on candidate: ")).getD false
        let bOnly := (!bActive && cActive) ||
          (!bActive && !cActive && (bSkipped.map (·.startsWith "skipped on baseline: ")).getD false)
        let cOnly := (bActive && !cActive) ||
          (!bActive && !cActive && (bSkipped.map (·.startsWith "skipped on candidate: ")).getD false)
        if bOnly != rBaseOnly || cOnly != rCandOnly then
          throw s!"suite case '{cid}' skip side drifted across blocks"
    else
      if bActive != cActive then
        throw s!"suite case '{cid}' skip status mismatch between baseline and candidate"
      if bActive != rActive then
        throw s!"suite case '{cid}' skip status drifted across blocks"
  | none =>
    if !allowSkipIntersection && bActive != cActive then
      throw s!"suite case '{cid}' skip status mismatch between baseline and candidate"
  if bothActive then
    return none
  let skReason : String :=
    match bSkipped, cSkipped with
    | some rb, some rc => if rb == rc then rb else s!"baseline: {rb}; candidate: {rc}"
    | some rb, none    => s!"skipped on baseline: {rb}"
    | none, some rc    => s!"skipped on candidate: {rc}"
    | none, none       => (tmpl?.bind Prod.snd).getD "skipped"
  return some skReason

/-- Generic pair alignment by `id` shared by `checkSuitePairParity` and `alignWorkerInitCases`,
    verifying count, membership, group parity, across-block count/group drift, and skip parity. -/
def alignSuiteItemsById {α β : Type}
    (baseItems candItems : Array α)
    (getId getGroup : α → String) (getSkip : α → Option String)
    (template? : Option SuiteRunResult) (allowSkipIntersection : Bool)
    (onActive : String → α → α → Option SuiteCaseSample → Except String β)
    (onSkipped : α → String → SuiteCaseSample) :
    Except String (Array β × Array SuiteCaseSample) := do
  if baseItems.size != candItems.size then
    throw s!"suite case count mismatch: baseline produced {baseItems.size}, candidate produced {candItems.size}"
  if let some t := template? then
    if baseItems.size != t.cases.size then
      throw s!"suite case count drifted across blocks (expected {t.cases.size}, got {baseItems.size})"
  let mut bMap : Std.HashMap String α := {}
  for c in baseItems do bMap := bMap.insert (getId c) c
  let mut cMap : Std.HashMap String α := {}
  for c in candItems do cMap := cMap.insert (getId c) c
  let orderIds : Array String := match template? with
    | some t => t.cases.map (·.id)
    | none   => baseItems.map getId
  let tmplMap : Std.HashMap String SuiteCaseSample := match template? with
    | none   => {}
    | some t => t.cases.foldl (fun m c => m.insert c.id c) {}
  let mut act : Array β := Array.emptyWithCapacity orderIds.size
  let mut skipped : Array SuiteCaseSample := #[]
  for cid in orderIds do
    let some b := bMap.get? cid
      | throw s!"suite case '{cid}' missing in baseline"
    let some c := cMap.get? cid
      | throw s!"suite case '{cid}' missing in candidate"
    if getGroup b != getGroup c then
      throw s!"suite case '{cid}' group mismatch ('{getGroup b}' vs '{getGroup c}')"
    let tc? := tmplMap.get? cid
    if let some tc := tc? then
      if getGroup b != tc.group then
        throw s!"suite case '{cid}' group drifted across blocks ('{tc.group}' vs '{getGroup b}')"
    let tmplSkip? := template?.map fun _ =>
      (tc?.map (·.isActive) |>.getD false, tc?.bind (·.skipped))
    match ← checkSkipParityAndReason cid (getSkip b) (getSkip c) tmplSkip? allowSkipIntersection with
    | none =>
      act := act.push (← onActive cid b c tc?)
    | some skReason =>
      skipped := skipped.push (onSkipped b skReason)
  if act.isEmpty then
    throw "suite produced 0 active cases"
  return (act, skipped)

/-- Verify exact case-set, group, skip-status, iteration-count, parity-digest, and `extra_info`
    parity between baseline and candidate suite runs (and against Block 0 `template?` when set).
    Non-gating `diagnostics` are intentionally NOT parity-checked.
    Returns `(alignedBaseActive, alignedCandActive, alignedSkipped)` in canonical case order. -/
public def checkSuitePairParity (base cand : SuiteRunResult)
    (template? : Option SuiteRunResult := none)
    (allowSkipIntersection : Bool := false) :
    Except String (Array SuiteCaseSample × Array SuiteCaseSample × Array SuiteCaseSample) := do
  let (pairs, skipped) ← alignSuiteItemsById base.cases cand.cases
    (·.id) (·.group) (·.skipped) template? allowSkipIntersection
    (fun cid b c tc? => do
      if b.iters != c.iters then
        throw s!"suite case '{cid}' iteration count mismatch ({b.iters} vs {c.iters})"
      if b.parity != c.parity then
        throw s!"suite case '{cid}' parity mismatch ({b.parity.getD "null"} vs {c.parity.getD "null"})"
      if b.extraInfo != c.extraInfo then
        throw s!"suite case '{cid}' extra_info mismatch between baseline and candidate"
      if let some r := tc? then
        if b.iters != r.iters then
          throw s!"suite case '{cid}' iteration count drifted across blocks (expected {r.iters}, got {b.iters})"
        if b.parity != r.parity then
          throw s!"suite case '{cid}' parity drifted across blocks (expected {r.parity.getD "null"}, got {b.parity.getD "null"})"
        if b.extraInfo != r.extraInfo then
          throw s!"suite case '{cid}' extra_info drifted across blocks"
      return (b, c))
    (fun b skReason => { b with totalNs := 0, iters := 0, skipped := some skReason })
  return (pairs.map Prod.fst, pairs.map Prod.snd, skipped)

/-- Environment keys managed by the suite protocol, scrubbed from user env overrides so Melpomene
    retains authoritative control (`MEL_SUITE_SEED` is intentionally preserved here so user `[env]`
    seed pins work, and scrubbed separately for `build_cmd` and `[[verify]]`). -/
public def scrubSuiteEnvKeys : Array String :=
  #["MEL_SUITE_FILTER", "MEL_SUITE_WORKER", "MEL_SUITE_PROTOCOL", "MEL_SUITE_JIT", "MEL_SUITE_LIST",
    "MEL_SUITE_OUT", "MEL_SUITE_CALIBRATION", "MEL_SUITE_SMOKE", "MEL_SUITE_ACTIVE_ONLY"]

/-- Suite env keys scrubbed from `build_cmd` and `[[verify]]` (also includes `MEL_SUITE_SEED`). -/
public def scrubBuildAndVerifySuiteEnvKeys : Array String :=
  scrubSuiteEnvKeys.push "MEL_SUITE_SEED"

/-- Strip Melpomene-managed suite keys from a user/config env array so `[env]` entries cannot
    override `unsetEnv` or Melpomene-injected suite keys. -/
public def stripSuiteEnv (env : Array (String × String)) : Array (String × String) :=
  env.filter fun (k, _) => !scrubSuiteEnvKeys.contains k

/-- Strip Melpomene-managed suite keys including `MEL_SUITE_SEED` for `build_cmd` / `[[verify]]`. -/
public def stripBuildAndVerifySuiteEnv (env : Array (String × String)) : Array (String × String) :=
  env.filter fun (k, _) => !scrubBuildAndVerifySuiteEnvKeys.contains k

/-! ### Language-Agnostic Suite Worker Protocol v1 -/

public def suiteProtocolVersion : Nat := 1

/-- Optional runtime hints reported by a worker in its `init` reply. -/
public structure SuiteRuntimeHints where
  jit?          : Option Bool := none
  jitMinIters?  : Option Nat := none
  jitLoopIters? : Option Nat := none
  minWarmIters? : Option Nat := none
  minWarmMs?    : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Optional per-case execution hints declared by a worker in `init.cases[*]`. -/
public structure SuiteCaseHints where
  cold         : Bool := false
  iters?       : Option Nat := none
  minIters?    : Option Nat := none
  maxIters?    : Option Nat := none
  warmupIters? : Option Nat := none
  maxWarmupMs? : Option Nat := none
  rounds?      : Option Nat := none
  targetMs?    : Option Nat := none
  deriving Repr, BEq, Inhabited

public structure SuiteWorkerCaseMeta where
  workerIdx    : Nat := 0
  id           : String
  group        : String
  skipped      : Option String := none
  hints        : SuiteCaseHints := {}
  extraInfo?   : Option String := none
  diagnostics? : Option DiagnosticsEntries := none
  deriving Repr, BEq, Inhabited

/-- Per-case replay metadata retained after timing for deterministic JSONL live profiling. -/
public structure SuiteProfileCase where
  workerIdx  : Nat
  id         : String
  iters      : Nat
  warmIters  : Nat
  maxIters   : Nat := 1000000
  cold       : Bool := false
  estCycleNs : Nat := 0
  deriving Repr, BEq, Inhabited

structure PendingSuiteWorker where
  handle    : WorkerHandle
  tag       : String
  timeoutMs : Nat
  seed      : Nat

public structure SuiteWorker where
  handle           : WorkerHandle
  pid              : UInt32
  tag              : String
  timeoutMs        : Nat
  seed             : Nat
  hasGc            : Bool := false
  hasTimingFd      : Bool := false
  runtime          : SuiteRuntimeHints := {}
  initJitEpoch?    : Option Nat := none
  initCases        : Array SuiteWorkerCaseMeta
  initStdoutDigest : Option (String × Nat) := none

structure SuiteRunReply where
  totalNs      : Nat
  iters        : Nat
  rpcWallNs    : Nat
  parity?      : Option String := none
  extraInfo?   : Option String := none
  diagnostics? : Option DiagnosticsEntries := none
  jitEpoch?    : Option Nat := none
  userNs?      : Option Nat := none
  sysNs?       : Option Nat := none
  peakMem?     : Option Nat := none
  stdoutDigest : Option (String × Nat) := none

structure WarmResult where
  warmRateNs?    : Option Float := none
  totalWarmIters : Nat := 0
  lastJitEpoch?  : Option Nat := none

public structure SuiteWaveCal where
  itersById         : Std.HashMap String Nat
  roundsById        : Std.HashMap String Nat
  weightBaseNs      : Array Nat
  singleRoundActive : Array SuiteCaseSample
  skipped           : Array SuiteCaseSample
  template          : SuiteRunResult
  effIsJitB         : Bool := false
  effIsJitC         : Bool := false
  hasGcB            : Bool := false
  hasGcC            : Bool := false
  hasTimingFdB      : Bool := false
  hasTimingFdC      : Bool := false
  seed              : Nat := 1
  profileCasesB     : Array SuiteProfileCase := #[]
  profileCasesC     : Array SuiteProfileCase := #[]
  maxCaseCycleNs    : Array Nat := #[]

public structure SuiteWaveResult where
  baseSuite           : SuiteRunResult
  candSuite           : SuiteRunResult
  baseWall            : Nat
  candWall            : Nat
  baseMem             : Nat
  candMem             : Nat
  basePCore           : Option Nat
  candPCore           : Option Nat
  baseCasePCoreDeltas : Array (Option (Nat × Nat)) := #[]
  candCasePCoreDeltas : Array (Option (Nat × Nat)) := #[]
  cal                 : SuiteWaveCal
  baseRoundNs         : Array (Array Nat)
  candRoundNs         : Array (Array Nat)

public structure SuiteSingleResult where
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
  effIsJit           : Bool := false
  hasGc              : Bool := false
  hasTimingFd        : Bool := false
  seed               : Nat := 1
  profileCases       : Array SuiteProfileCase := #[]

/-- Lookup `key` in a benchmark env overlay (last entry wins), falling back to parent `IO.getEnv`. -/
def lookupEnvOverlay (env : Array (String × String)) (key : String) : IO (Option String) := do
  let mut found : Option String := none
  for (k, v) in env do
    if k == key then found := some v
  match found with
  | some v => return some v
  | none   => IO.getEnv key

def parseSeedString (raw ctx : String) : Except String Nat :=
  let t := raw.trimAscii.copy
  match t.toNat? with
  | some n =>
    if n >= 1 && n <= 2147483647 then .ok n
    else .error s!"{ctx}: MEL_SUITE_SEED must be an integer in [1, 2147483647], got '{t}'"
  | none => .error s!"{ctx}: MEL_SUITE_SEED must be an integer in [1, 2147483647], got '{t}'"

/-- Resolve the per-wave positive 31-bit suite seed (`MEL_SUITE_SEED`) across `(envB, envC)` and
    parent environment, validating any pinned value fail-closed or generating a fresh random seed. -/
public def resolvePairedSuiteSeed (envB envC : Array (String × String)) : IO (Except String Nat) := do
  let lastNonEmpty (env : Array (String × String)) : Option String :=
    env.foldl (fun acc (k, v) =>
      if k == "MEL_SUITE_SEED" then
        let t := v.trimAscii
        if t.isEmpty then none else some t.copy
      else acc) none
  let pinB := lastNonEmpty envB
  let pinC := lastNonEmpty envC
  match pinB, pinC with
  | some sb, some sc =>
    match parseSeedString sb "baseline", parseSeedString sc "candidate" with
    | .ok nb, .ok nc =>
      if nb == nc then return .ok nb
      else return .error s!"MEL_SUITE_SEED differs between baseline ({nb}) and candidate ({nc})"
    | .error e, _ | _, .error e => return .error e
  | some sb, none => return parseSeedString sb "baseline"
  | none, some sc => return parseSeedString sc "candidate"
  | none, none =>
    match ← IO.getEnv "MEL_SUITE_SEED" with
    | some p =>
      let t := p.trimAscii
      if t.isEmpty then return .ok (← IO.rand 1 2147483647)
      else return parseSeedString t.copy "environment"
    | none => return .ok (← IO.rand 1 2147483647)

public def resolveSingleSuiteSeed (env : Array (String × String)) : IO (Except String Nat) :=
  resolvePairedSuiteSeed env env

/-- Peel a leading POSIX `env` wrapper (`env`, `/usr/bin/env`, flags like `-i`/`-u VAR`/`-C DIR`,
    `--`, and `KEY=VAL` assignments) to inspect the effective executable and remaining args. -/
def unwrapEnvWrapper (argv : Array String) : Array String := Id.run do
  let some exe := argv[0]? | return argv
  let base0 := ((exe.splitOn "/").getLast?.getD exe).toLower
  let base := if base0.endsWith ".exe" then (base0.dropEnd 4).copy else base0
  if base != "env" then return argv
  let mut i : Nat := 1
  while i < argv.size do
    let tok := argv[i]!
    if tok == "--" then
      i := i + 1
      break
    else if tok == "-u" || tok == "-C" || tok == "--unset" || tok == "--chdir" then
      i := i + 2
    else if tok.startsWith "-" && tok != "-" then
      i := i + 1
    else if tok.contains '=' && !tok.startsWith "=" then
      i := i + 1
    else
      break
  return argv.extract i argv.size

/-- True when `argv` invokes a Python interpreter or `mel-suite` CLI (including via `env` or
    `uv run`), so Melpomene automatically mirrors `MEL_SUITE_SEED` into `PYTHONHASHSEED` unless
    the benchmark explicitly overrides `seed_env` (e.g. `seed_env = []`) or pins `PYTHONHASHSEED`. -/
public def isPythonSuiteArgv (argv : Array String) : Bool :=
  let eff := unwrapEnvWrapper argv
  match eff[0]? with
  | none => false
  | some exe =>
    let isPyName (tok : String) : Bool :=
      let base0 := ((tok.splitOn "/").getLast?.getD tok).toLower
      let base := if base0.endsWith ".exe" then (base0.dropEnd 4).copy else base0
      base == "python" || base == "python3" || base == "python3t" ||
      base == "python3-dbg" || base == "python3d" || base.startsWith "python3." ||
      base == "pypy" || base == "pypy3" || base.startsWith "pypy3." ||
      base == "graalpy" || base.startsWith "graalpy3" || base == "mel-suite"
    let isUvPy : Bool :=
      let base0 := ((exe.splitOn "/").getLast?.getD exe).toLower
      let base := if base0.endsWith ".exe" then (base0.dropEnd 4).copy else base0
      base == "uv" && (eff.extract 1 eff.size).any fun a =>
        isPyName a || a == "mel_suite" || a.endsWith ".py"
    isPyName exe || isUvPy

/-- Resolve effective `seed_env` keys for a suite worker: explicit `seed_env` overrides (including
    `some #[]` opt-out) take precedence; when omitted (`none`), Python workers default to
    `#["PYTHONHASHSEED"]`. -/
public def effectiveSeedEnvKeys (argv : Array String) (seedEnvKeys? : Option (Array String)) : Array String :=
  match seedEnvKeys? with
  | some keys => keys
  | none      => if isPythonSuiteArgv argv then #["PYTHONHASHSEED"] else #[]

/-- Build `(setEnv, unsetEnv)` for a Worker Protocol v1 process (used identically by worker runs,
    `--list`, `--smoke`, and deterministic JSONL replay live profiling). -/
public def buildWorkerEnv (baseEnv : Array (String × String)) (seed : Nat)
    (seedEnvKeys : Array String) (filter? : Option String) (isJit : Bool)
    (mode : String := "bench") (keepTimingFd : Bool := false)
    (extraUnset : Array String := #[]) :
    IO (Array (String × String) × Array String) := do
  let clean := stripSuiteEnv baseEnv
  let mut setEnv : Array (String × String) := clean
  let hasEnvKey (env : Array (String × String)) (key : String) : Bool :=
    let lastVal := env.foldl (fun acc (k, v) => if k == key then some v else acc) none
    (lastVal.map fun v => !v.trimAscii.isEmpty).getD false
  if !hasEnvKey setEnv "MEL_SUITE_SEED" then
    setEnv := setEnv.push ("MEL_SUITE_SEED", toString seed)
  for sk in seedEnvKeys do
    if sk != "MEL_SUITE_SEED" && !hasEnvKey setEnv sk then
      let hasParent := (← IO.getEnv sk).map (fun v => !v.trimAscii.isEmpty) |>.getD false
      if !hasParent then
        setEnv := setEnv.push (sk, toString seed)
  setEnv := setEnv.push ("MEL_SUITE_WORKER", "1")
  setEnv := setEnv.push ("MEL_SUITE_PROTOCOL", toString suiteProtocolVersion)
  let mut unsetEnv : Array String := extraUnset
  if !keepTimingFd then
    unsetEnv := unsetEnv.push "MEL_TIMING_FD"
  if isJit then setEnv := setEnv.push ("MEL_SUITE_JIT", "1")
  else unsetEnv := unsetEnv.push "MEL_SUITE_JIT"
  if mode == "list" then setEnv := setEnv.push ("MEL_SUITE_LIST", "1")
  else unsetEnv := unsetEnv.push "MEL_SUITE_LIST"
  match filter? with
  | some f => setEnv := setEnv.push ("MEL_SUITE_FILTER", f)
  | none   => unsetEnv := unsetEnv.push "MEL_SUITE_FILTER"
  return (setEnv, unsetEnv)

/-- Parse a non-negative decimal millisecond string (e.g. `"5"`, `"2.5"`, `"2000"`) into nanoseconds,
    clamped to `[loMs, hiMs]`. -/
def parseMsToClampedNs? (raw : String) (loMs hiMs : Nat) : Option Nat :=
  let t := raw.trimAscii
  if t.isEmpty then none
  else
    let clamp (ns : Nat) : Nat := max (loMs * 1_000_000) (min (hiMs * 1_000_000) ns)
    match t.copy.splitOn "." with
    | [whole] => whole.toNat?.map fun w => clamp (w * 1_000_000)
    | [whole, frac] =>
      let w? := if whole.isEmpty then some 0 else whole.toNat?
      match w? with
      | none => none
      | some w =>
        if !frac.all Char.isDigit then none
        else
          let frac6 := ((frac ++ "000000").take 6).copy
          frac6.toNat?.map fun f => clamp (w * 1_000_000 + f)
    | _ => none

def resolveSuiteTargetNs (env : Array (String × String)) : IO Nat := do
  match ← lookupEnvOverlay env "MEL_SUITE_TARGET_MS" with
  | some raw => return (parseMsToClampedNs? raw 1 60000).getD 5_000_000
  | none     => return 5_000_000

def resolveSuiteWarmupNs (env : Array (String × String)) : IO Nat := do
  match ← lookupEnvOverlay env "MEL_SUITE_WARMUP_MS" with
  | some raw => return (parseMsToClampedNs? raw 50 30000).getD 2_000_000_000
  | none     => return 2_000_000_000

/-- Best-effort Linux `/proc/<pid>/status` `VmHWM` reader (returns bytes; no-op on macOS or when
    `/proc` is unavailable) so zero-unsafe Linux workers get `peak_mem_bytes` automatically. -/
def readProcVmHwmBytes? (pid : UInt32) : IO (Option Nat) := do
  if pid == 0 then return none
  let path : System.FilePath := ⟨s!"/proc/{pid}/status"⟩
  if !(← path.pathExists) then return none
  try
    let content ← IO.FS.readFile path
    for line in content.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        let rest := (line.drop 6).trimAscii.copy
        let numStr := (rest.takeWhile Char.isDigit).copy
        if let some kb := numStr.toNat? then
          return some (kb * 1024)
    return none
  catch _ => return none

def effectivePeakMemBytes (pid : UInt32) (ru : PidRusage) (workerPeak? : Option Nat) : IO Nat := do
  let basePeak := max (workerPeak?.getD 0) ru.peakMemBytes
  if basePeak > 0 then return basePeak
  return (← readProcVmHwmBytes? pid).getD 0

def formatCloseTail (rc : Int) (errTxt : String) : String :=
  let cleaned := errTxt.trimAscii
  if cleaned.isEmpty then s!"(exit={rc})"
  else
    let cleanedStr := cleaned.copy
    let tail := if cleanedStr.length <= 1200 then cleanedStr else "...\n" ++ (cleanedStr.drop (cleanedStr.length - 1200)).copy
    s!"(exit={rc}): {tail}"

def PendingSuiteWorker.abort (p : PendingSuiteWorker) : IO Unit := do
  let _ ← workerClose p.handle 0

public def SuiteWorker.abort (w : SuiteWorker) : IO Unit := do
  let _ ← workerClose w.handle 0

public def SuiteWorker.close (w : SuiteWorker) (graceMs : Nat := 1000) : IO Unit := do
  let _ ← workerWriteLine w.handle "{\"cmd\":\"quit\"}" (min graceMs 2000)
  let _ ← workerClose w.handle graceMs

/-- Gracefully close a pair of healthy workers concurrently (sending `quit` to both before waiting). -/
def closeWorkerPairGraceful (wB wC : SuiteWorker) (graceMs : Nat := 500) : IO Unit := do
  let _ ← workerWriteLine wB.handle "{\"cmd\":\"quit\"}" (min graceMs 2000)
  let _ ← workerWriteLine wC.handle "{\"cmd\":\"quit\"}" (min graceMs 2000)
  let _ ← workerClose wB.handle graceMs
  let _ ← workerClose wC.handle graceMs

def parseCaseHints (cj : Json) (ctx : String) : Except String SuiteCaseHints := do
  let cold := (← parseOptBoolField cj "cold" ctx).getD false
  let rawIters? ← parseOptPosNatField cj "iters" ctx
  let minIters? ← parseOptPosNatField cj "min_iters" ctx
  let maxIters? ← parseOptPosNatField cj "max_iters" ctx
  let rawWarm? ← parseOptNatField cj "warmup_iters" ctx
  let maxWarmupMs? ← parseOptPosNatField cj "max_warmup_ms" ctx
  let rawRounds? ← parseOptPosNatField cj "rounds" ctx
  let targetMs? ← parseOptPosNatField cj "target_ms" ctx
  let iters? := rawIters? <|> (if cold then some 1 else none)
  let warmupIters? := rawWarm? <|> (if cold then some 0 else none)
  let rounds? := rawRounds? <|> (if cold then some 1 else none)
  if let (some lo, some hi) := (minIters?, maxIters?) then
    if lo > hi then
      throw s!"{ctx}: 'min_iters' ({lo}) cannot exceed 'max_iters' ({hi})"
  if let some n := iters? then
    if let some lo := minIters? then
      if n < lo then
        throw s!"{ctx}: 'iters' ({n}) is below 'min_iters' ({lo})"
    if let some hi := maxIters? then
      if n > hi then
        throw s!"{ctx}: 'iters' ({n}) exceeds 'max_iters' ({hi})"
  return { cold, iters?, minIters?, maxIters?, warmupIters?, maxWarmupMs?, rounds?, targetMs? }

def parseRuntimeHints (doc : Json) : Except String SuiteRuntimeHints := do
  match jsonObjField? doc "runtime" with
  | none | some Json.null => return {}
  | some rj =>
    let Json.obj _ := rj
      | throw "worker init 'runtime' must be a JSON object or null"
    let jit? ← parseOptBoolField rj "jit" "worker init runtime"
    let jitMinIters? ← parseOptPosNatField rj "jit_min_iters" "worker init runtime"
    let jitLoopIters? ← parseOptPosNatField rj "jit_loop_iters" "worker init runtime"
    let minWarmIters? ← parseOptNatField rj "min_warm_iters" "worker init runtime"
    let minWarmMs? ← parseOptNatField rj "min_warm_ms" "worker init runtime"
    return { jit?, jitMinIters?, jitLoopIters?, minWarmIters?, minWarmMs? }

def parseCapabilities (doc : Json) : Except String (Array String) := do
  match jsonObjField? doc "capabilities" with
  | none | some Json.null => return #[]
  | some (Json.arr xs) =>
    let mut out : Array String := Array.emptyWithCapacity xs.size
    for x in xs do
      match x with
      | Json.str s => out := out.push s
      | _          => throw "worker init 'capabilities' entries must be strings"
    return out
  | some _ => throw "worker init 'capabilities' must be an array of strings"

/-- Parse and validate worker `init` cases, then apply `filter?` authoritatively while preserving
    each case's original 0-based `workerIdx` in the worker's own case table. -/
public def parseInitCases (doc : Json) (filter? : Option String := none) (allowEmpty : Bool := false) :
    Except String (Array SuiteWorkerCaseMeta) := do
  let casesJson ← match doc.getObjVal? "cases" with
    | .ok (Json.arr xs) => .ok xs
    | _                 => .error "worker init JSON missing 'cases' array"
  let mut allCases : Array SuiteWorkerCaseMeta := Array.emptyWithCapacity casesJson.size
  let mut seen : Std.HashSet String := {}
  for i in 0...<casesJson.size do
    let cj := casesJson[i]!
    let (id, group, skipped) ← parseCaseMetaFields cj i
    if seen.contains id then
      throw s!"suite produced duplicate case id '{id}'"
    seen := seen.insert id
    let ctx := s!"suite case '{id}'"
    let hints ← parseCaseHints cj ctx
    let extraInfo? := parseOptScalarJsonField cj "extra_info"
    let diagnostics? ← parseOptDiagnosticsField cj ctx
    allCases := allCases.push {
      workerIdx := i, id, group, skipped, hints, extraInfo?, diagnostics?
    }
  let filtered := match filter? with
    | none     => allCases
    | some pat =>
      if hasEffectiveFilterTerms pat then allCases.filter fun c => matchesFilter pat c.id
      else allCases
  if filtered.isEmpty then
    if allowEmpty then return #[]
    throw "suite produced 0 cases (check --filter pattern)"
  let activeCnt := filtered.foldl (fun n c => if c.skipped.isNone then n + 1 else n) 0
  if activeCnt == 0 then
    if allowEmpty then return filtered
    let ex := filtered[0]!
    throw s!"all {filtered.size} matched suite cases were skipped (e.g. {ex.id}: {ex.skipped.getD "skipped"})"
  return filtered

def buildInitRequest (mode : String) (filter? : Option String) (isJit : Bool) (seed : Nat) : Json :=
  Json.mkObj [
    ("cmd", Json.str "init"),
    ("protocol", toJson suiteProtocolVersion),
    ("mode", Json.str mode),
    ("filter", match filter? with | some f => Json.str f | none => Json.null),
    ("jit", Json.bool isJit),
    ("seed", toJson seed)
  ]

def spawnPendingWorker (argv : Array String) (cwd : String) (filter? : Option String)
    (baseEnv : Array (String × String)) (seed : Nat) (seedEnvKeys? : Option (Array String))
    (tag : String) (timeoutMs : Nat) (isJit : Bool := false)
    (mode : String := "bench") (minStackBytes : Nat := 0)
    (extraUnset : Array String := #[]) :
    IO (Except String PendingSuiteWorker) := do
  if argv.isEmpty || argv[0]!.isEmpty then
    return .error s!"{tag}: empty worker command"
  let effSeedKeys := effectiveSeedEnvKeys argv seedEnvKeys?
  let (setEnv, unsetEnv) ← buildWorkerEnv baseEnv seed effSeedKeys filter? isJit mode (keepTimingFd := false) extraUnset
  match ← workerSpawn argv cwd setEnv unsetEnv minStackBytes with
  | .error e => return .error s!"{tag} worker spawn failed: {e}"
  | .ok handle =>
    let initReq := buildInitRequest mode filter? isJit seed
    let ok ← workerWriteLine handle initReq.compress (min timeoutMs 30000)
    if !ok then
      let (rc, errTxt) ← workerClose handle 500
      return .error s!"{tag} worker write failed during init {formatCloseTail rc errTxt}"
    return .ok { handle, tag, timeoutMs, seed }

def fmtTimeoutMs (ms : Nat) : String :=
  if ms >= 1000 && ms % 1000 == 0 then s!"{ms / 1000} s"
  else if ms >= 1000 then s!"{ms / 1000}.{(ms % 1000) / 100} s"
  else s!"{ms} ms"

def readWorkerJsonLine (handle : WorkerHandle) (tag : String) (timeoutMs : Nat)
    (phase : String) (abortOnBadJson : Bool := false) :
    IO (Except String (String × Json)) := do
  let rawLine ← match ← workerReadLine handle timeoutMs with
    | .line s => pure s
    | .timedOut =>
      let (rc, errTxt) ← workerClose handle 0
      return .error s!"{tag} worker timed out{phase} after {fmtTimeoutMs timeoutMs} {formatCloseTail rc errTxt}"
    | .lineTooLong =>
      let _ ← workerClose handle 0
      return .error s!"{tag} worker output exceeded 4 MiB line cap{phase}"
    | .eof =>
      let (rc, errTxt) ← workerClose handle 500
      return .error s!"{tag} worker failed{phase} {formatCloseTail rc errTxt}"
  let trimmedSlice := rawLine.trimAscii
  if trimmedSlice.isEmpty then
    let (rc, errTxt) ← workerClose handle 500
    return .error s!"{tag} worker failed{phase} {formatCloseTail rc errTxt}"
  let trimmed := trimmedSlice.copy
  let doc ← match Json.parse trimmed with
    | .ok j    => pure j
    | .error e =>
      if abortOnBadJson then let _ ← workerClose handle 0
      let snippet := if trimmed.length <= 160 then trimmed else (trimmed.take 157).copy ++ "..."
      return .error s!"{tag} worker wrote non-JSON to stdout{phase} (route logs to stderr): \"{snippet}\" ({e})"
  match doc with
  | Json.obj _ => pure ()
  | _ =>
    if abortOnBadJson then let _ ← workerClose handle 0
    return .error s!"{tag} worker reply{phase} must be a JSON object"
  let explicitFail :=
    match jsonObjField? doc "ok" with
    | some (Json.bool false) => true
    | some (Json.bool true) | some Json.null | none => false
    | some _ => true
  let hasErrField :=
    match jsonObjField? doc "error" with
    | none | some Json.null => false
    | some _                => true
  if explicitFail || hasErrField then
    let errMsg := match jsonObjField? doc "error" with | some (Json.str s) => s | _ => trimmed
    if abortOnBadJson then let _ ← workerClose handle 0
    return .error s!"{tag} worker failed{phase}: {errMsg}"
  return .ok (trimmed, doc)

def finishPendingWorker (p : PendingSuiteWorker) (filter? : Option String := none)
    (allowEmpty : Bool := false) : IO (Except String SuiteWorker) := do
  let (_, doc) ← match ← readWorkerJsonLine p.handle p.tag p.timeoutMs " during init" (abortOnBadJson := true) with
    | .ok x    => pure x
    | .error e => return .error e
  match jsonObjField? doc "protocol" with
  | some pv =>
    match jsonAsNatStrict? pv with
    | some n =>
      if n != suiteProtocolVersion then
        p.abort
        return .error s!"{p.tag} suite init error: unsupported worker protocol version {n} (expected {suiteProtocolVersion})"
    | none =>
      p.abort
      return .error s!"{p.tag} suite init error: 'protocol' must be an integer"
  | none =>
    p.abort
    return .error s!"{p.tag} suite init error: missing required integer 'protocol' field (expected {suiteProtocolVersion})"
  let caps ← match parseCapabilities doc with
    | .ok cs   => pure cs
    | .error e => p.abort; return .error s!"{p.tag} suite init error: {e}"
  let runtime ← match parseRuntimeHints doc with
    | .ok rt   => pure rt
    | .error e => p.abort; return .error s!"{p.tag} suite init error: {e}"
  let initJitEpoch? ← match parseOptNatField doc "jit_epoch" "worker init" with
    | .ok ep   => pure ep
    | .error e => p.abort; return .error s!"{p.tag} suite init error: {e}"
  let initStdoutDigest ← match parseOptStdoutDigest doc "worker init" with
    | .ok d    => pure d
    | .error e => p.abort; return .error s!"{p.tag} suite init error: {e}"
  let initCases ← match parseInitCases doc filter? allowEmpty with
    | .ok cs   => pure cs
    | .error e =>
      p.abort
      return .error s!"{p.tag} suite init error: {e}"
  let pid ← do
    let pC ← workerPid p.handle
    if pC > 0 then pure pC
    else pure (match jsonObjField? doc "pid" >>= jsonAsNatStrict? with | some n => UInt32.ofNat n | none => 0)
  return .ok {
    handle := p.handle, pid, tag := p.tag, timeoutMs := p.timeoutMs, seed := p.seed,
    hasGc := caps.contains "gc",
    hasTimingFd := caps.contains "timing_fd",
    runtime, initJitEpoch?, initCases, initStdoutDigest
  }

public def SuiteWorker.spawn (argv : Array String) (cwd : String) (filter? : Option String)
    (baseEnv : Array (String × String)) (tag : String) (timeoutMs : Nat := 300000)
    (isJit : Bool := false) (allowEmpty : Bool := false) (mode : String := "bench")
    (minStackBytes : Nat := 0) (seedEnvKeys? : Option (Array String) := none)
    (extraUnset : Array String := #[]) :
    IO (Except String SuiteWorker) := do
  let seed ← match ← resolveSingleSuiteSeed baseEnv with
    | .ok s    => pure s
    | .error e => return .error e
  match ← spawnPendingWorker argv cwd filter? baseEnv seed seedEnvKeys? tag timeoutMs isJit mode minStackBytes extraUnset with
  | .error e => return .error e
  | .ok p    => finishPendingWorker p filter? allowEmpty

def SuiteWorker.writeCmd (w : SuiteWorker) (req : Json) (phase : String) :
    IO (Except String Unit) := do
  let ok ← workerWriteLine w.handle req.compress (min w.timeoutMs 30000)
  if !ok then
    let (rc, errTxt) ← workerClose w.handle 500
    return .error s!"{w.tag} worker write failed{phase} {formatCloseTail rc errTxt}"
  return .ok ()

def SuiteWorker.readReplyJson (w : SuiteWorker) (phase : String) :
    IO (Except String Json) := do
  match ← readWorkerJsonLine w.handle w.tag w.timeoutMs phase with
  | .ok (_, doc) => return .ok doc
  | .error e     => return .error e

def SuiteWorker.gc (w : SuiteWorker) : IO (Except String Unit) := do
  if !w.hasGc then return .ok ()
  if let .error e := ← w.writeCmd (Json.mkObj [("cmd", Json.str "gc")]) " during gc" then
    return .error e
  let _ ← match ← w.readReplyJson " during gc" with
    | .ok _    => pure ()
    | .error e => return .error e
  return .ok ()

def buildRunRequest (workerIdx : Nat) (caseId : String) (iters : Nat)
    (phase : String) (round? : Option Nat := none) : Json :=
  let base : List (String × Json) := [
    ("cmd", Json.str "run"),
    ("idx", toJson workerIdx),
    ("id", Json.str caseId),
    ("iters", toJson iters),
    ("phase", Json.str phase)
  ]
  let rnd := match round? with
    | some r => [("round", toJson r)]
    | none   => []
  Json.mkObj (base ++ rnd)

def SuiteWorker.runCase (w : SuiteWorker) (cm : SuiteWorkerCaseMeta)
    (iters : Nat) (phase : String) (round? : Option Nat := none) :
    IO (Except String SuiteRunReply) := do
  let phaseLabel := if phase == "measure" then "" else s!" during {phase}"
  let t0 ← IO.monoNanosNow
  if let .error e := ← w.writeCmd (buildRunRequest cm.workerIdx cm.id iters phase round?) phaseLabel then
    return .error e
  let doc ← match ← w.readReplyJson phaseLabel with
    | .ok j    => pure j
    | .error e => return .error e
  let t1 ← IO.monoNanosNow
  let rpcWallNs := if t1 > t0 then t1 - t0 else 0
  let ctx := s!"{w.tag} suite case '{cm.id}'"
  let totalNs ← match jsonObjField? doc "total_ns" with
    | some v =>
      match jsonAsNatStrict? v with
      | some n => pure n
      | none   => return .error s!"{ctx}: 'total_ns' must be a non-negative integer"
    | none => return .error s!"{ctx}: missing integer 'total_ns'"
  let replyIters ← match jsonObjField? doc "iters" with
    | some v =>
      match jsonAsNatStrict? v with
      | some n =>
        if n != iters then
          return .error s!"{ctx}: worker returned iters={n} (requested {iters})"
        pure n
      | none => return .error s!"{ctx}: 'iters' must be a positive integer"
    | none => return .error s!"{ctx}: missing integer 'iters'"
  let parity? := parseOptScalarJsonField doc "parity"
  let runExtra? := parseOptScalarJsonField doc "extra_info"
  let extraInfo? := runExtra? <|> cm.extraInfo?
  let runDiag? ← match parseOptDiagnosticsField doc ctx with
    | .ok d    => pure d
    | .error e => return .error e
  let diagnostics? ← match mergeDiagnostics cm.diagnostics? runDiag? ctx with
    | .ok d    => pure d
    | .error e => return .error e
  let jitEpoch? ← match parseOptNatField doc "jit_epoch" ctx with
    | .ok v    => pure v
    | .error e => return .error e
  let userNs? ← match parseOptNatField doc "user_ns" ctx with
    | .ok v    => pure v
    | .error e => return .error e
  let sysNs? ← match parseOptNatField doc "sys_ns" ctx with
    | .ok v    => pure v
    | .error e => return .error e
  let peakMem? ← match parseOptNatField doc "peak_mem_bytes" ctx with
    | .ok v    => pure v
    | .error e => return .error e
  let stdoutDigest ← match parseOptStdoutDigest doc ctx with
    | .ok d    => pure d
    | .error e => return .error e
  return .ok {
    totalNs, iters := replyIters, rpcWallNs,
    parity?, extraInfo?, diagnostics?, jitEpoch?,
    userNs?, sysNs?, peakMem?, stdoutDigest
  }

def SuiteRunReply.toSample (cm : SuiteWorkerCaseMeta) (rep : SuiteRunReply) : SuiteCaseSample :=
  { id := cm.id, group := cm.group, totalNs := rep.totalNs, iters := rep.iters,
    parity := rep.parity?, extraInfo := rep.extraInfo?, diagnostics? := rep.diagnostics?, skipped := none }

def resolveEffIsJit (explicitJit? : Option Bool) (workerJit? : Option Bool)
    (detectedIsJit : Bool) : Bool :=
  (explicitJit? <|> workerJit?).getD detectedIsJit

def effectiveCaseBounds (h : SuiteCaseHints) : Nat × Nat :=
  let lo := h.minIters?.getD 1
  let hi := h.maxIters?.getD (max 1_000_000 (h.iters?.getD 1))
  (lo, max lo hi)

/-- Single-worker adaptive warmup engine (AOT & JIT), shared directly by single-worker runs and
    invoked concurrently via `IO.asTask (prio := .dedicated)` for paired waves. -/
def warmWorkerCase (w : SuiteWorker) (cm : SuiteWorkerCaseMeta)
    (effIsJit : Bool) (lockedIters? : Option Nat) (estPerIterNs? : Option Nat)
    (defaultWarmupNs : Nat) (minIters maxIters : Nat)
    (initEpoch? : Option Nat := none) : IO (Except String WarmResult) := do
  -- 1. Explicit `warmup_iters` (never clamped up to minIters; 0 skips warmup completely)
  if let some wTarget := cm.hints.warmupIters? then
    if wTarget == 0 then
      return .ok { warmRateNs? := none, totalWarmIters := 0, lastJitEpoch? := initEpoch? }
    let mut rem := wTarget
    let mut lastRate : Float := 0.0
    let mut lastEp := initEpoch?
    while rem > 0 do
      let step := min rem maxIters
      let rep ← match ← w.runCase cm step "warm" none with
        | .ok x    => pure x
        | .error e => return .error e
      lastRate := Float.ofNat rep.totalNs / Float.ofNat step
      lastEp := rep.jitEpoch? <|> lastEp
      rem := rem - step
    return .ok { warmRateNs? := some lastRate, totalWarmIters := wTarget, lastJitEpoch? := lastEp }

  -- 2. Non-JIT warmup (AOT / CPython PEP 659 specialization)
  if !effIsJit then
    let minWarm := w.runtime.minWarmIters?.getD 0
    match lockedIters? with
    | some lockedN =>
      let nWarm :=
        if estPerIterNs?.getD 0 < 1_000_000 && minWarm > lockedN then
          max minIters (min maxIters minWarm)
        else
          max minIters (min maxIters lockedN)
      let rep ← match ← w.runCase cm nWarm "warm" none with
        | .ok x    => pure x
        | .error e => return .error e
      let rate := Float.ofNat rep.totalNs / Float.ofNat nWarm
      return .ok {
        warmRateNs? := some rate, totalWarmIters := nWarm,
        lastJitEpoch? := rep.jitEpoch? <|> initEpoch?
      }
    | none =>
      let rep1 ← match ← w.runCase cm minIters "warm" none with
        | .ok x    => pure x
        | .error e => return .error e
      let mut totalW := minIters
      let mut lastRate := Float.ofNat rep1.totalNs / Float.ofNat minIters
      let mut lastEp := rep1.jitEpoch? <|> initEpoch?
      if rep1.totalNs < 1_000_000 && rep1.rpcWallNs < 5_000_000 && minWarm > minIters then
        let step2 := min maxIters minWarm
        let rep2 ← match ← w.runCase cm step2 "warm" none with
          | .ok x    => pure x
          | .error e => return .error e
        totalW := totalW + step2
        lastRate := Float.ofNat rep2.totalNs / Float.ofNat step2
        lastEp := rep2.jitEpoch? <|> lastEp
      return .ok { warmRateNs? := some lastRate, totalWarmIters := totalW, lastJitEpoch? := lastEp }

  -- 3. Adaptive JIT convergence warmup (HotSpot C2 / PyPy / V8 / JSC / Julia / custom JITs)
  let maxWarmNs := (cm.hints.maxWarmupMs?.map (· * 1_000_000)).getD defaultWarmupNs
  let jitMinIters := w.runtime.jitMinIters?.getD 2000
  let jitLoopIters := w.runtime.jitLoopIters?.getD (min jitMinIters 1000)
  let minWarmNs := (w.runtime.minWarmMs?.getD 200) * 1_000_000
  let mut w0 ← IO.monoNanosNow
  let rep1 ← match ← w.runCase cm minIters "warm" none with
    | .ok x    => pure x
    | .error e => return .error e
  let firstDt := rep1.totalNs
  let mut hasOracle := w.initJitEpoch?.isSome || rep1.jitEpoch?.isSome
  let mut sawEpochBump : Bool := match initEpoch?, rep1.jitEpoch? with
    | some p, some c => decide (c > p)
    | _, _           => false
  let mut lastEp := rep1.jitEpoch? <|> initEpoch?
  let mut wcalls := minIters
  let mut invocations := 1
  let mut lastRate := Float.ofNat firstDt / Float.ofNat minIters
  let cliffCap := max (3 * maxWarmNs) 5_000_000_000
  if firstDt >= cliffCap || rep1.rpcWallNs >= cliffCap then
    return .ok { warmRateNs? := some lastRate, totalWarmIters := wcalls, lastJitEpoch? := lastEp }

  -- Two-probe cliff detector (Julia LLVM / cold classload first-call spike)
  let rep2 ← match ← w.runCase cm minIters "warm" none with
    | .ok x    => pure x
    | .error e => return .error e
  let secondDt := rep2.totalNs
  wcalls := wcalls + minIters
  invocations := invocations + 1
  hasOracle := hasOracle || rep2.jitEpoch?.isSome
  if (match lastEp, rep2.jitEpoch? with | some p, some c => decide (c > p) | _, _ => false) then
    sawEpochBump := true
  lastEp := rep2.jitEpoch? <|> lastEp
  lastRate := Float.ofNat secondDt / Float.ofNat minIters
  let mut lastWallRate := max lastRate (Float.ofNat rep2.rpcWallNs / Float.ofNat minIters)
  if firstDt >= 50_000_000 && secondDt * 5 < firstDt then
    w0 ← IO.monoNanosNow

  let growBatch (curBatch dt : Nat) : Nat :=
    let grown :=
      if dt == 0 then curBatch * 8
      else
        let targetF := min (Float.ofNat maxIters) (Float.floor (Float.ofNat curBatch * 8_000_000.0 / Float.ofNat dt))
        max (curBatch + 1) (min (curBatch * 8) targetF.toUInt64.toNat)
    max minIters (min maxIters grown)
  let mut batch :=
    if secondDt < 6_000_000 && rep2.rpcWallNs < 25_000_000 then growBatch minIters secondDt else minIters
  let mut quiet : Nat := 0
  let mut rates : Array Float := #[]
  let mut wallRates : Array Float := #[]
  for _ in 0...<5000 do
    let now ← IO.monoNanosNow
    let elapsed0 := if now > w0 then now - w0 else 0
    if elapsed0 >= maxWarmNs then break
    let rem := maxWarmNs - elapsed0
    if lastWallRate > 0.0 then
      if batch > minIters && lastWallRate * Float.ofNat batch > Float.ofNat rem then
        batch := max minIters (min maxIters (Float.floor (Float.ofNat rem / lastWallRate)).toUInt64.toNat)
      if batch == minIters && wcalls >= 2 * minIters && lastWallRate * Float.ofNat minIters > Float.ofNat rem * 1.25 then
        break
    let rep ← match ← w.runCase cm batch "warm" none with
      | .ok x    => pure x
      | .error e => return .error e
    let dt := rep.totalNs
    wcalls := wcalls + batch
    invocations := invocations + 1
    hasOracle := hasOracle || rep.jitEpoch?.isSome
    let compiled : Bool := match lastEp, rep.jitEpoch? with
      | some p, some c => decide (c > p)
      | _, _           => false
    lastEp := rep.jitEpoch? <|> lastEp
    let rate := Float.ofNat dt / Float.ofNat batch
    let wallRate := max rate (Float.ofNat rep.rpcWallNs / Float.ofNat batch)
    lastRate := rate
    lastWallRate := wallRate
    if compiled then
      sawEpochBump := true
      quiet := 0
      rates := #[]
      wallRates := #[]
    else if dt >= 5_000_000 || batch >= maxIters || rep.rpcWallNs >= 25_000_000 then
      quiet := quiet + 1
      rates := rates.push rate
      wallRates := wallRates.push wallRate
    let needQuiet := if lastRate >= 50_000_000.0 then 2 else 3
    let tol := if lastRate >= 50_000_000.0 then 0.10 else 0.08
    -- Use the minimum wall rate over the last `needQuiet` steady batches so a single OS/IPC stall
    -- cannot falsely flip `loopUnreachable` and exit JIT warmup prematurely.
    let stableEffRate :=
      if wallRates.size >= needQuiet then
        let wTail := wallRates.extract (wallRates.size - needQuiet) wallRates.size
        wTail.foldl (fun acc x => min acc x) wTail[0]!
      else
        lastRate
    let now2 ← IO.monoNanosNow
    let elapsed := if now2 > w0 then now2 - w0 else 0
    let remToMin := if wcalls >= jitMinIters then 0 else jitMinIters - wcalls
    let remToLoop := if wcalls >= jitLoopIters then 0 else jitLoopIters - wcalls
    let estToMin := stableEffRate * Float.ofNat remToMin
    let loopUnreachable :=
      remToLoop > 0 && Float.ofNat elapsed + stableEffRate * Float.ofNat remToLoop > Float.ofNat maxWarmNs
    let slowFloorNs := max minWarmNs (if sawEpochBump then 250_000_000 else 300_000_000)
    let readyOk :=
      if wcalls >= jitMinIters && invocations >= 5 then
        hasOracle || elapsed >= minWarmNs
      else if wcalls >= jitLoopIters && invocations >= 5 then
        Float.ofNat elapsed + estToMin > Float.ofNat maxWarmNs
      else if lastRate >= 10_000_000.0 || loopUnreachable then
        invocations >= 3 && elapsed >= slowFloorNs
      else
        false
    if readyOk && quiet >= needQuiet && rates.size >= needQuiet then
      let tail := (rates.extract (rates.size - needQuiet) rates.size).qsort (· < ·)
      let lo := tail[0]!
      let hi := tail[tail.size - 1]!
      let med := tail[tail.size / 2]!
      if (hi == 0.0 && lo == 0.0) || (med > 0.0 && (hi - lo) <= med * tol) then
        break
    if dt < 6_000_000 && rep.rpcWallNs < 25_000_000 then
      batch := growBatch batch dt
    else if (dt > 25_000_000 || rep.rpcWallNs > 50_000_000) && batch > minIters then
      batch := max minIters (batch / 2)
  let finalRate := if rates.isEmpty then lastRate else rates[rates.size - 1]!
  return .ok { warmRateNs? := some finalRate, totalWarmIters := wcalls, lastJitEpoch? := lastEp }

/-- Calibrate measured `iters` for a single case using bounded geometric probes and a parent
    `rpcWallNs` guardrail so untimed cold-cache setup never causes round duration explosion. -/
def calibrateWorkerCase (w : SuiteWorker) (cm : SuiteWorkerCaseMeta)
    (warm : WarmResult) (defaultTargetNs : Nat) (minIters maxIters : Nat) :
    IO (Except String (Nat × Option Nat)) := do
  if let some fixedN := cm.hints.iters? then
    return .ok (fixedN, warm.lastJitEpoch?)
  let targetNs := (cm.hints.targetMs?.map (· * 1_000_000)).getD defaultTargetNs
  let maxRpcWallNs := max 50_000_000 (5 * targetNs)
  let mut n := minIters
  if let some r := warm.warmRateNs? then
    if r > 0.0 then
      let estF := min (Float.ofNat maxIters) (Float.floor (Float.ofNat targetNs / r))
      let est := estF.toUInt64.toNat
      let jumpCap :=
        if warm.totalWarmIters > 0 && r * Float.ofNat warm.totalWarmIters >= 1_000_000.0 then
          max 10 (warm.totalWarmIters * 10)
        else
          max 10 (minIters * 10)
      n := max minIters (min maxIters (min jumpCap est))
  let mut lastEp := warm.lastJitEpoch?
  for _ in 0...<12 do
    let rep ← match ← w.runCase cm n "calibrate" none with
      | .ok x    => pure x
      | .error e => return .error e
    lastEp := rep.jitEpoch? <|> lastEp
    if rep.rpcWallNs >= maxRpcWallNs then
      if rep.rpcWallNs > maxRpcWallNs && n > minIters then
        n := max minIters ((n * maxRpcWallNs) / rep.rpcWallNs)
      break
    if rep.totalNs >= targetNs || n >= maxIters then
      break
    if rep.totalNs == 0 then
      n := min maxIters (n * 10)
    else if rep.totalNs >= targetNs / 2 then
      n := max minIters (min maxIters (max n ((n * targetNs) / rep.totalNs)))
      break
    else
      let est := (n * targetNs) / rep.totalNs
      n := max minIters (min maxIters (min (n * 10) (max (n * 2) est)))
  return .ok (n, lastEp)

def chooseCaseRounds (explicitRounds? : Option Nat) (effNs : Nat) : Nat :=
  match explicitRounds? with
  | some r => max 1 r
  | none   => if effNs <= 10_000_000 then 3 else if effNs <= 30_000_000 then 2 else 1

/-- Verify optional stdout-digest parity between baseline and candidate, normalizing empty
    captures (`stdout_len = 0`) to `none` so cross-language comparisons between workers that
    capture empty stdout and workers that omit stdout fields succeed without spurious mismatches,
    while any non-empty stdout difference still fails closed. -/
def checkDigestParity (dA dB : Option (String × Nat)) (ctx : String := "") :
    Except String Unit :=
  let norm : Option (String × Nat) → Option (String × Nat)
    | some (_, 0) => none
    | other       => other
  match norm dA, norm dB with
  | none, none => .ok ()
  | some (hA, lA), some (hB, lB) =>
    if hA == hB && lA == lB then .ok ()
    else .error s!"stdout differs between baseline and candidate{ctx} ({lA} B vs {lB} B)"
  | some (_, lA), none =>
    .error s!"stdout differs between baseline and candidate{ctx} ({lA} B vs 0 B)"
  | none, some (_, lB) =>
    .error s!"stdout differs between baseline and candidate{ctx} (0 B vs {lB} B)"

/-- Aligned active case pair across baseline and candidate workers, carrying both sides' original
    `SuiteWorkerCaseMeta` (preserving per-side `workerIdx` and intersected calibration bounds). -/
structure AlignedCasePair where
  baseMeta  : SuiteWorkerCaseMeta
  candMeta  : SuiteWorkerCaseMeta
  minIters  : Nat
  maxIters  : Nat

/-- Align baseline and candidate worker case metadata by `id`, verifying group, skip-status,
    and hint parity (`iters`, `rounds`, and non-empty intersected `[min_iters, max_iters]`). -/
def alignWorkerInitCases (bCases cCases : Array SuiteWorkerCaseMeta)
    (template? : Option SuiteRunResult) (allowSkipIntersection : Bool := false) :
    Except String (Array AlignedCasePair × Array SuiteCaseSample) :=
  alignSuiteItemsById bCases cCases (·.id) (·.group) (·.skipped) template? allowSkipIntersection
    (fun cid bMeta cMeta _ => do
      if bMeta.hints.iters? != cMeta.hints.iters? then
        throw s!"suite case '{cid}' locked 'iters' mismatch between baseline and candidate ({bMeta.hints.iters?} vs {cMeta.hints.iters?})"
      if bMeta.hints.rounds? != cMeta.hints.rounds? then
        throw s!"suite case '{cid}' 'rounds' mismatch between baseline and candidate ({bMeta.hints.rounds?} vs {cMeta.hints.rounds?})"
      let (bLo, bHi) := effectiveCaseBounds bMeta.hints
      let (cLo, cHi) := effectiveCaseBounds cMeta.hints
      let minIters := max bLo cLo
      let maxIters := min bHi cHi
      if minIters > maxIters then
        throw s!"suite case '{cid}' has disjoint calibration bounds between baseline ([{bLo}, {bHi}]) and candidate ([{cLo}, {cHi}])"
      return { baseMeta := bMeta, candMeta := cMeta, minIters, maxIters })
    (fun bMeta skReason => {
      id := bMeta.id, group := bMeta.group, totalNs := 0, iters := 0,
      extraInfo := bMeta.extraInfo?, diagnostics? := bMeta.diagnostics?, skipped := some skReason
    })

def pCoreCycleDelta? (ru0 ru1 : PidRusage) : Option (Nat × Nat) :=
  match ru1.cycles, ru1.pCoreCycles with
  | some c1, some p1 =>
    let c0 := ru0.cycles.getD 0
    let p0 := ru0.pCoreCycles.getD 0
    if c1 > c0 && p1 >= p0 then some (c1 - c0, p1 - p0) else none
  | _, _ => none

/-- Spawn a paired `(baseline, candidate)` suite worker pair in parallel with a shared random
    `MEL_SUITE_SEED` (+ optional `seedEnvKeys`), verify init stdout-digest and case-metadata
    parity, run `body`, and gracefully close both workers on normal exit OR `PARITY_MISMATCH`
    (reserving `SIGKILL` `abort` strictly for timeouts, I/O errors, and protocol failures). -/
def withPairedSuiteWorkers
    (argvB : Array String) (cwdB : String) (envB0 : Array (String × String)) (baseTag : String)
    (argvC : Array String) (cwdC : String) (envC0 : Array (String × String)) (candTag : String)
    (filter? : Option String) (timeoutMs : Nat) (isJitB isJitC : Bool)
    (mode : String) (template? : Option SuiteRunResult) (allowSkipIntersection : Bool)
    (minStackBytes : Nat) (seedEnvKeysB? seedEnvKeysC? : Option (Array String))
    (body : SuiteWorker → SuiteWorker → Array AlignedCasePair →
      Array SuiteCaseSample → IO (Except String (Except String α)))
    (unsetB : Array String := #[]) (unsetC : Array String := #[]) :
    IO (Except String (Except String α)) := do
  let seed ← match ← resolvePairedSuiteSeed envB0 envC0 with
    | .ok s    => pure s
    | .error e => return .error e
  -- Spawn and send `init` to both workers before reading either reply so startup runs in parallel.
  let pB ← match ← spawnPendingWorker argvB cwdB filter? envB0 seed seedEnvKeysB? baseTag timeoutMs isJitB mode minStackBytes unsetB with
    | .ok p    => pure p
    | .error e => return .error e
  let pC ← match ← spawnPendingWorker argvC cwdC filter? envC0 seed seedEnvKeysC? candTag timeoutMs isJitC mode minStackBytes unsetC with
    | .ok p    => pure p
    | .error e => pB.abort; return .error e
  let wB ← match ← finishPendingWorker pB filter? with
    | .ok w    => pure w
    | .error e => pC.abort; return .error e
  let wC ← match ← finishPendingWorker pC filter? with
    | .ok w    => pure w
    | .error e => wB.abort; return .error e
  let gracefulExitRef ← IO.mkRef false
  try
    if let .error rsn := checkDigestParity wB.initStdoutDigest wC.initStdoutDigest " during init" then
      gracefulExitRef.set true
      return .ok (.error rsn)
    let (actPairs, skippedCases) ← match alignWorkerInitCases wB.initCases wC.initCases template? allowSkipIntersection with
      | .ok x      => pure x
      | .error rsn =>
        gracefulExitRef.set true
        return .ok (.error rsn)
    let res ← body wB wC actPairs skippedCases
    -- Both normal success (.ok (.ok _)) and healthy parity mismatch (.ok (.error _)) exit gracefully.
    if let .ok _ := res then
      gracefulExitRef.set true
    return res
  finally
    if ← gracefulExitRef.get then
      closeWorkerPairGraceful wB wC 500
    else
      wB.abort
      wC.abort

def checkPairedCaseReply (caseId : String) (expectedIters : Nat)
    (repB repC : SuiteRunReply) : Except String Unit := do
  checkDigestParity repB.stdoutDigest repC.stdoutDigest s!" in '{caseId}'"
  if repB.iters != expectedIters || repC.iters != expectedIters then
    throw s!"suite case '{caseId}' iteration count mismatch ({repB.iters} vs {repC.iters}, expected {expectedIters})"
  if repB.parity? != repC.parity? then
    throw s!"suite case '{caseId}' parity mismatch ({repB.parity?.getD "null"} vs {repC.parity?.getD "null"})"
  if repB.extraInfo? != repC.extraInfo? then
    throw s!"suite case '{caseId}' extra_info mismatch between baseline and candidate"

def checkIntraWaveDrift (caseId unitLabel : String)
    (first sample : SuiteCaseSample) : Except String Unit := do
  if sample.parity != first.parity then
    throw s!"suite case '{caseId}' parity drifted across {unitLabel} ({first.parity.getD "null"} vs {sample.parity.getD "null"})"
  if sample.extraInfo != first.extraInfo then
    throw s!"suite case '{caseId}' extra_info drifted across {unitLabel}"

/-- Trigger optional `gc` concurrently on baseline and candidate workers. -/
def gcWorkerPair (wB wC : SuiteWorker) : IO (Except String Unit) := do
  if !wB.hasGc && !wC.hasGc then return .ok ()
  let tB ← IO.asTask (prio := .dedicated) wB.gc
  let tC ← IO.asTask (prio := .dedicated) wC.gc
  match ← IO.wait tB, ← IO.wait tC with
  | .ok (.ok ()), .ok (.ok ()) => return .ok ()
  | .ok (.error e), _          => return .error e
  | _, .ok (.error e)          => return .error e
  | .error e, _                => return .error s!"{wB.tag} gc task error: {e}"
  | _, .error e                => return .error s!"{wC.tag} gc task error: {e}"

/-- Warm baseline, calibrate and lock `iters`, and warm candidate symmetrically for an uncalibrated
    paired case (shared between `calibratePairedSuiteWave` and Wave 0 of `runPairedSuiteWave`). -/
def warmAndCalibratePairedCase (wB wC : SuiteWorker) (ap : AlignedCasePair)
    (effIsJitB effIsJitC : Bool) (targetNsB warmNsB warmNsC : Nat) (epB? epC? : Option Nat) :
    IO (Except String (Nat × WarmResult × WarmResult × Option Nat × Option Nat)) := do
  let warmB ← match ← warmWorkerCase wB ap.baseMeta effIsJitB none none warmNsB ap.minIters ap.maxIters epB? with
    | .ok x    => pure x
    | .error e => return .error e
  let (lockedN, epB1?) ← match ← calibrateWorkerCase wB ap.baseMeta warmB targetNsB ap.minIters ap.maxIters with
    | .ok x    => pure x
    | .error e => return .error e
  let estPerIter? := warmB.warmRateNs?.map fun r => (Float.floor r).toUInt64.toNat
  let warmC ← match ← warmWorkerCase wC ap.candMeta effIsJitC (some lockedN) estPerIter? warmNsC ap.minIters ap.maxIters epC? with
    | .ok x    => pure x
    | .error e => return .error e
  return .ok (lockedN, warmB, warmC, epB1?, warmC.lastJitEpoch?)

/-- Warm baseline and candidate concurrently on dedicated tasks using the single `warmWorkerCase`
    state machine (zero duplicated warmup code, true parallel execution for heterogeneous runtimes). -/
def warmPairedCaseConcurrent
    (wB wC : SuiteWorker) (ap : AlignedCasePair)
    (effIsJitB effIsJitC : Bool) (lockedIters : Nat) (estPerIterNs? : Option Nat)
    (warmNsB warmNsC : Nat) (epB? epC? : Option Nat) :
    IO (Except String (WarmResult × WarmResult)) := do
  let tB ← IO.asTask (prio := .dedicated) (warmWorkerCase wB ap.baseMeta effIsJitB (some lockedIters) estPerIterNs? warmNsB ap.minIters ap.maxIters epB?)
  let tC ← IO.asTask (prio := .dedicated) (warmWorkerCase wC ap.candMeta effIsJitC (some lockedIters) estPerIterNs? warmNsC ap.minIters ap.maxIters epC?)
  let rB := (← IO.wait tB)
  let rC := (← IO.wait tC)
  match rB, rC with
  | .ok (.ok wb), .ok (.ok wc) => return .ok (wb, wc)
  | .ok (.error e), _          => return .error e
  | _, .ok (.error e)          => return .error e
  | .error e, _                => return .error s!"{wB.tag} warmup task error: {e}"
  | _, .error e                => return .error s!"{wC.tag} warmup task error: {e}"

/-- Separate Wave-0 calibration pass for paired worker comparisons: warms baseline, calibrates and
    locks `iters` (with `rpcWallNs` guardrail), warms candidate symmetrically, runs optional `gc`,
    verifies full init & per-case parity, locks `rounds`, and captures per-side replay profiling
    metadata and effective JIT flags. -/
public def calibratePairedSuiteWave
    (argvB : Array String) (cwdB : String) (envB0 : Array (String × String)) (baseTag : String)
    (argvC : Array String) (cwdC : String) (envC0 : Array (String × String)) (candTag : String)
    (filter? : Option String) (timeoutMs : Nat) (isJitB : Bool := false)
    (onCaseProgress : Nat → Nat → IO Unit := fun _ _ => pure ())
    (isJitC : Bool := isJitB)
    (allowSkipIntersection : Bool := false)
    (minStackBytes : Nat := 0)
    (explicitJitB? : Option Bool := none)
    (explicitJitC? : Option Bool := explicitJitB?)
    (seedEnvKeysB? : Option (Array String) := none)
    (seedEnvKeysC? : Option (Array String) := seedEnvKeysB?)
    (unsetB : Array String := #[]) (unsetC : Array String := #[]) :
    IO (Except String (Except String SuiteWaveCal)) := do
  let targetNsB ← resolveSuiteTargetNs envB0
  let warmNsB ← resolveSuiteWarmupNs envB0
  let warmNsC ← resolveSuiteWarmupNs envC0
  withPairedSuiteWorkers argvB cwdB envB0 baseTag argvC cwdC envC0 candTag
    filter? timeoutMs isJitB isJitC "bench" none allowSkipIntersection minStackBytes
    seedEnvKeysB? seedEnvKeysC?
    (unsetB := unsetB) (unsetC := unsetC)
    fun wB wC actPairs skippedCases => do
      let effIsJitB := resolveEffIsJit explicitJitB? wB.runtime.jit? isJitB
      let effIsJitC := resolveEffIsJit explicitJitC? wC.runtime.jit? isJitC
      let m := actPairs.size
      let mut itersById : Std.HashMap String Nat := {}
      let mut roundsById : Std.HashMap String Nat := {}
      let mut weightBaseNs : Array Nat := Array.emptyWithCapacity m
      let mut singleRoundActive : Array SuiteCaseSample := Array.emptyWithCapacity m
      let mut waveTemplateActive : Array SuiteCaseSample := Array.emptyWithCapacity m
      let mut profileCasesB : Array SuiteProfileCase := Array.emptyWithCapacity m
      let mut profileCasesC : Array SuiteProfileCase := Array.emptyWithCapacity m
      let mut maxCaseCycleNs : Array Nat := Array.emptyWithCapacity m
      let mut epB? := wB.initJitEpoch?
      let mut epC? := wC.initJitEpoch?
      let mut pos : Nat := 0
      for ap in actPairs do
        let bm := ap.baseMeta; let cm := ap.candMeta
        let (lockedN, warmB, warmC, epB1?, epC1?) ←
          match ← warmAndCalibratePairedCase wB wC ap effIsJitB effIsJitC targetNsB warmNsB warmNsC epB? epC? with
          | .ok x    => pure x
          | .error e => return .error e
        epB? := epB1?; epC? := epC1?
        if let .error e := ← gcWorkerPair wB wC then return .error e
        let repB ← match ← wB.runCase bm lockedN "measure" (some 0) with | .ok x => pure x | .error e => return .error e
        let repC ← match ← wC.runCase cm lockedN "measure" (some 0) with | .ok x => pure x | .error e => return .error e
        epB? := repB.jitEpoch? <|> epB?
        epC? := repC.jitEpoch? <|> epC?
        if let .error rsn := checkPairedCaseReply bm.id lockedN repB repC then
          return .ok (.error rsn)
        let sB := repB.toSample bm
        let effCycleNs := max (max repB.totalNs repC.totalNs) (max repB.rpcWallNs repC.rpcWallNs)
        let rounds := chooseCaseRounds bm.hints.rounds? effCycleNs
        itersById := itersById.insert bm.id lockedN
        roundsById := roundsById.insert bm.id rounds
        weightBaseNs := weightBaseNs.push (max 1 (sB.totalNs * rounds))
        singleRoundActive := singleRoundActive.push { sB with iters := lockedN }
        waveTemplateActive := waveTemplateActive.push { sB with iters := lockedN * rounds }
        profileCasesB := profileCasesB.push {
          workerIdx := bm.workerIdx, id := bm.id, iters := lockedN,
          warmIters := warmB.totalWarmIters, maxIters := ap.maxIters,
          cold := bm.hints.cold, estCycleNs := max repB.totalNs repB.rpcWallNs
        }
        profileCasesC := profileCasesC.push {
          workerIdx := cm.workerIdx, id := cm.id, iters := lockedN,
          warmIters := warmC.totalWarmIters, maxIters := ap.maxIters,
          cold := cm.hints.cold, estCycleNs := max repC.totalNs repC.rpcWallNs
        }
        maxCaseCycleNs := maxCaseCycleNs.push effCycleNs
        pos := pos + 1
        onCaseProgress pos m
      let tmpl : SuiteRunResult := { cases := waveTemplateActive ++ skippedCases }
      return .ok (.ok {
        itersById, roundsById, weightBaseNs, singleRoundActive, skipped := skippedCases, template := tmpl,
        effIsJitB, effIsJitC,
        hasGcB := wB.hasGc, hasGcC := wC.hasGc,
        hasTimingFdB := wB.hasTimingFd, hasTimingFdC := wC.hasTimingFd,
        seed := wB.seed, profileCasesB, profileCasesC, maxCaseCycleNs
      })

/-- Run one completely independent paired suite worker wave: spawns a fresh `(baseline, candidate)`
    worker pair in parallel with a shared random `MEL_SUITE_SEED`, warms each case concurrently on
    dedicated tasks, triggers optional pre-measurement `gc` before `pidRusage`, runs `K` randomized
    interleaved hot rounds per case, retains last-round non-gating `diagnostics`, accumulates exact
    unbiased wave sums and timed-only Apple Silicon P-core deltas, and closes both workers cleanly. -/
public def runPairedSuiteWave
    (argvB : Array String) (cwdB : String) (envB0 : Array (String × String)) (baseTag : String)
    (argvC : Array String) (cwdC : String) (envC0 : Array (String × String)) (candTag : String)
    (filter? : Option String) (timeoutMs : Nat) (isJitB : Bool := false)
    (prevCal? : Option SuiteWaveCal := none)
    (overrideRounds? : Option Nat := none)
    (onCaseProgress : Nat → Nat → IO Unit := fun _ _ => pure ())
    (isJitC : Bool := isJitB)
    (allowSkipIntersection : Bool := false)
    (minStackBytes : Nat := 0)
    (explicitJitB? : Option Bool := none)
    (explicitJitC? : Option Bool := explicitJitB?)
    (seedEnvKeysB? : Option (Array String) := none)
    (seedEnvKeysC? : Option (Array String) := seedEnvKeysB?)
    (unsetB : Array String := #[]) (unsetC : Array String := #[]) :
    IO (Except String (Except String SuiteWaveResult)) := do
  let targetNsB ← resolveSuiteTargetNs envB0
  let warmNsB ← resolveSuiteWarmupNs envB0
  let warmNsC ← resolveSuiteWarmupNs envC0
  withPairedSuiteWorkers argvB cwdB envB0 baseTag argvC cwdC envC0 candTag
    filter? timeoutMs isJitB isJitC "bench" (prevCal?.map (·.template)) allowSkipIntersection
    minStackBytes seedEnvKeysB? seedEnvKeysC?
    (unsetB := unsetB) (unsetC := unsetC)
    fun wB wC actPairs skippedCases => do
      let effIsJitB := resolveEffIsJit explicitJitB? wB.runtime.jit? isJitB
      let effIsJitC := resolveEffIsJit explicitJitC? wC.runtime.jit? isJitC
      let m := actPairs.size
      let mut itersById : Std.HashMap String Nat := prevCal?.map (·.itersById) |>.getD {}
      let mut roundsById : Std.HashMap String Nat := prevCal?.map (·.roundsById) |>.getD {}
      let prevEstById : Std.HashMap String Nat := match prevCal? with
        | none => {}
        | some pc => pc.singleRoundActive.foldl (fun acc c =>
            acc.insert c.id (if c.iters > 0 then c.totalNs / c.iters else 0)) {}
      let mut baseActive : Array SuiteCaseSample := Array.emptyWithCapacity m
      let mut candActive : Array SuiteCaseSample := Array.emptyWithCapacity m
      let mut singleRoundActive : Array SuiteCaseSample := Array.emptyWithCapacity m
      let mut weightBaseNs : Array Nat := Array.emptyWithCapacity m
      let mut baseRoundNs : Array (Array Nat) := Array.emptyWithCapacity m
      let mut candRoundNs : Array (Array Nat) := Array.emptyWithCapacity m
      let mut baseCasePCoreDeltas : Array (Option (Nat × Nat)) := Array.emptyWithCapacity m
      let mut candCasePCoreDeltas : Array (Option (Nat × Nat)) := Array.emptyWithCapacity m
      let mut profileCasesB : Array SuiteProfileCase := Array.emptyWithCapacity m
      let mut profileCasesC : Array SuiteProfileCase := Array.emptyWithCapacity m
      let mut maxCaseCycleNs : Array Nat := Array.emptyWithCapacity m
      let mut baseWallSum : Nat := 0
      let mut candWallSum : Nat := 0
      let mut basePeakMem : Nat := 0
      let mut candPeakMem : Nat := 0
      let mut dCycB : Nat := 0; let mut dPCycB : Nat := 0; let mut hasPCoreB : Bool := false
      let mut dCycC : Nat := 0; let mut dPCycC : Nat := 0; let mut hasPCoreC : Bool := false
      let mut epB? := wB.initJitEpoch?
      let mut epC? := wC.initJitEpoch?

      let mut pos : Nat := 0
      for ap in actPairs do
        let bm := ap.baseMeta; let cm := ap.candMeta
        let lockedIters? := itersById.get? bm.id
        let (lockedN, warmB, warmC) ← match lockedIters? with
          | none =>
            let (n, wb, wc, epB1?, epC1?) ←
              match ← warmAndCalibratePairedCase wB wC ap effIsJitB effIsJitC targetNsB warmNsB warmNsC epB? epC? with
              | .ok x    => pure x
              | .error e => return .error e
            epB? := epB1?; epC? := epC1?
            pure (n, wb, wc)
          | some n =>
            let est? := prevEstById.get? bm.id
            let (wb, wc) ← match ← warmPairedCaseConcurrent wB wC ap effIsJitB effIsJitC n est? warmNsB warmNsC epB? epC? with
              | .ok x    => pure x
              | .error e => return .error e
            epB? := wb.lastJitEpoch?
            epC? := wc.lastJitEpoch?
            pure (n, wb, wc)
        if lockedIters?.isNone then
          itersById := itersById.insert bm.id lockedN
        if let .error e := ← gcWorkerPair wB wC then return .error e
        let estRoundNs := match warmB.warmRateNs? with
          | some r => max 1 (Float.floor (r * Float.ofNat lockedN)).toUInt64.toNat
          | none   => targetNsB
        let lockedK := match overrideRounds? with
          | some r => max 1 r
          | none   => roundsById.getD bm.id (chooseCaseRounds bm.hints.rounds? estRoundNs)
        if (roundsById.get? bm.id).isNone then
          roundsById := roundsById.insert bm.id lockedK

        -- Sample Apple Silicon P-core rusage strictly around the sequential timed rounds.
        let ruB0 ← if wB.pid > 0 then pidRusage wB.pid else pure {}
        let ruC0 ← if wC.pid > 0 then pidRusage wC.pid else pure {}
        let mut sumNsB : Nat := 0; let mut sumNsC : Nat := 0
        let mut sumItB : Nat := 0; let mut sumItC : Nat := 0
        let mut rNsB : Array Nat := Array.emptyWithCapacity lockedK
        let mut rNsC : Array Nat := Array.emptyWithCapacity lockedK
        let mut firstB? : Option SuiteCaseSample := none
        let mut firstC? : Option SuiteCaseSample := none
        let mut lastDiagB? : Option DiagnosticsEntries := bm.diagnostics?
        let mut lastDiagC? : Option DiagnosticsEntries := cm.diagnostics?
        let mut lastCycleB : Nat := 0
        let mut lastCycleC : Nat := 0
        for roundIdx in 0...<lockedK do
          let flip := (← IO.rand 0 1) == 1
          let (repB, repC) ←
            if flip then
              let rc ← match ← wC.runCase cm lockedN "measure" (some roundIdx) with | .ok x => pure x | .error e => return .error e
              let rb ← match ← wB.runCase bm lockedN "measure" (some roundIdx) with | .ok x => pure x | .error e => return .error e
              pure (rb, rc)
            else
              let rb ← match ← wB.runCase bm lockedN "measure" (some roundIdx) with | .ok x => pure x | .error e => return .error e
              let rc ← match ← wC.runCase cm lockedN "measure" (some roundIdx) with | .ok x => pure x | .error e => return .error e
              pure (rb, rc)
          epB? := repB.jitEpoch? <|> epB?
          epC? := repC.jitEpoch? <|> epC?
          if let .error rsn := checkPairedCaseReply bm.id lockedN repB repC then
            return .ok (.error rsn)
          let sB := repB.toSample bm; let sC := repC.toSample cm
          if let some fb := firstB? then
            if let .error rsn := checkIntraWaveDrift bm.id "rounds" fb sB then
              return .ok (.error rsn)
          else
            firstB? := some sB
            firstC? := some sC
          lastDiagB? := sB.diagnostics?
          lastDiagC? := sC.diagnostics?
          lastCycleB := max repB.totalNs repB.rpcWallNs
          lastCycleC := max repC.totalNs repC.rpcWallNs
          sumNsB := sumNsB + sB.totalNs; sumNsC := sumNsC + sC.totalNs
          sumItB := sumItB + sB.iters; sumItC := sumItC + sC.iters
          rNsB := rNsB.push sB.totalNs; rNsC := rNsC.push sC.totalNs
          basePeakMem := max basePeakMem (repB.peakMem?.getD 0)
          candPeakMem := max candPeakMem (repC.peakMem?.getD 0)
        let ruB1 ← if wB.pid > 0 then pidRusage wB.pid else pure {}
        let ruC1 ← if wC.pid > 0 then pidRusage wC.pid else pure {}
        basePeakMem := max basePeakMem (← effectivePeakMemBytes wB.pid ruB1 (if basePeakMem > 0 then some basePeakMem else none))
        candPeakMem := max candPeakMem (← effectivePeakMemBytes wC.pid ruC1 (if candPeakMem > 0 then some candPeakMem else none))
        let caseDeltaB? := pCoreCycleDelta? ruB0 ruB1
        if let some (cDCycB, cDPCycB) := caseDeltaB? then
          hasPCoreB := true; dCycB := dCycB + cDCycB; dPCycB := dPCycB + cDPCycB
        let caseDeltaC? := pCoreCycleDelta? ruC0 ruC1
        if let some (cDCycC, cDPCycC) := caseDeltaC? then
          hasPCoreC := true; dCycC := dCycC + cDCycC; dPCycC := dPCycC + cDPCycC
        baseCasePCoreDeltas := baseCasePCoreDeltas.push caseDeltaB?
        candCasePCoreDeltas := candCasePCoreDeltas.push caseDeltaC?

        let fb := firstB?.getD { id := bm.id, group := bm.group, totalNs := 0, iters := lockedN }
        let fc := firstC?.getD { id := cm.id, group := cm.group, totalNs := 0, iters := lockedN }
        weightBaseNs := weightBaseNs.push (max 1 sumNsB)
        baseActive := baseActive.push { fb with totalNs := sumNsB, iters := sumItB, diagnostics? := lastDiagB? }
        candActive := candActive.push { fc with totalNs := sumNsC, iters := sumItC, diagnostics? := lastDiagC? }
        singleRoundActive := singleRoundActive.push { fb with iters := lockedN, diagnostics? := lastDiagB? }
        profileCasesB := profileCasesB.push {
          workerIdx := bm.workerIdx, id := bm.id, iters := lockedN,
          warmIters := warmB.totalWarmIters, maxIters := ap.maxIters,
          cold := bm.hints.cold, estCycleNs := lastCycleB
        }
        profileCasesC := profileCasesC.push {
          workerIdx := cm.workerIdx, id := cm.id, iters := lockedN,
          warmIters := warmC.totalWarmIters, maxIters := ap.maxIters,
          cold := cm.hints.cold, estCycleNs := lastCycleC
        }
        maxCaseCycleNs := maxCaseCycleNs.push (max lastCycleB lastCycleC)
        baseRoundNs := baseRoundNs.push rNsB
        candRoundNs := candRoundNs.push rNsC
        baseWallSum := baseWallSum + sumNsB
        candWallSum := candWallSum + sumNsC
        pos := pos + 1
        onCaseProgress pos m

      let baseSuite : SuiteRunResult := { cases := baseActive ++ skippedCases }
      let candSuite : SuiteRunResult := { cases := candActive ++ skippedCases }
      let basePCore? := if hasPCoreB && dCycB > 0 then some (min 10000 ((dPCycB * 10000) / dCycB)) else none
      let candPCore? := if hasPCoreC && dCycC > 0 then some (min 10000 ((dPCycC * 10000) / dCycC)) else none
      let cal : SuiteWaveCal := match prevCal? with
        | some c => c
        | none   => {
            itersById, roundsById, weightBaseNs, singleRoundActive, skipped := skippedCases,
            template := baseSuite, effIsJitB, effIsJitC,
            hasGcB := wB.hasGc, hasGcC := wC.hasGc,
            hasTimingFdB := wB.hasTimingFd, hasTimingFdC := wC.hasTimingFd,
            seed := wB.seed, profileCasesB, profileCasesC, maxCaseCycleNs
          }
      return .ok (.ok {
        baseSuite, candSuite, baseWall := baseWallSum, candWall := candWallSum,
        baseMem := basePeakMem, candMem := candPeakMem,
        basePCore := basePCore?, candPCore := candPCore?,
        baseCasePCoreDeltas, candCasePCoreDeltas,
        cal, baseRoundNs, candRoundNs
      })

/-- Single-process worker session for `diagnose`: warms & calibrates each matched case, triggers
    optional pre-measurement `gc`, runs `reps` hot timed rounds per case, computes OS `pidRusage`
    fallbacks whenever worker omits `user_ns`/`sys_ns`/`peak_mem_bytes`, and retains replay metadata. -/
public def runSingleSuiteWorker (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (reps : Nat) (timeoutMs : Nat := 300000) (isJit : Bool := false)
    (minStackBytes : Nat := 0) (explicitJit? : Option Bool := none)
    (seedEnvKeys? : Option (Array String) := none) (extraUnset : Array String := #[]) :
    IO (Except String SuiteSingleResult) := do
  let targetNs ← resolveSuiteTargetNs env
  let warmNs ← resolveSuiteWarmupNs env
  let w ← match ← SuiteWorker.spawn argv cwd filter? env "diagnose" timeoutMs isJit false "bench" minStackBytes seedEnvKeys? extraUnset with
    | .ok x    => pure x
    | .error e => return .error e
  let effIsJit := resolveEffIsJit explicitJit? w.runtime.jit? isJit
  let gracefulExitRef ← IO.mkRef false
  try
    let mut activeMeta : Array SuiteWorkerCaseMeta := #[]
    let mut skipped : Array SuiteCaseSample := #[]
    for cm in w.initCases do
      if cm.skipped.isNone then activeMeta := activeMeta.push cm
      else skipped := skipped.push {
        id := cm.id, group := cm.group, totalNs := 0, iters := 0,
        extraInfo := cm.extraInfo?, diagnostics? := cm.diagnostics?, skipped := cm.skipped
      }
    let mut refActive : Array SuiteCaseSample := Array.emptyWithCapacity activeMeta.size
    let mut caseTotals : Array (Array Nat) := Array.emptyWithCapacity activeMeta.size
    let mut casePCoreDeltas : Array (Option (Nat × Nat)) := Array.emptyWithCapacity activeMeta.size
    let mut profileCases : Array SuiteProfileCase := Array.emptyWithCapacity activeMeta.size
    let mut userSum : Nat := 0
    let mut sysSum : Nat := 0
    let mut peakMem : Nat := 0
    let mut dInst : Nat := 0; let mut dCyc : Nat := 0
    let mut dPInst : Nat := 0; let mut dPCyc : Nat := 0; let mut hasPCore : Bool := false
    let nReps := max 1 reps
    let mut repWalls : Array Nat := Array.replicate nReps 0
    let mut lastEp? := w.initJitEpoch?
    for cm in activeMeta do
      let (minIters, maxIters) := effectiveCaseBounds cm.hints
      let warm ← match ← warmWorkerCase w cm effIsJit none none warmNs minIters maxIters lastEp? with
        | .ok x    => pure x
        | .error e => return .error e
      let (lockedN, ep1?) ← match ← calibrateWorkerCase w cm warm targetNs minIters maxIters with
        | .ok x    => pure x
        | .error e => return .error e
      lastEp? := ep1?
      if let .error e := ← w.gc then return .error e
      let ru0 ← if w.pid > 0 then pidRusage w.pid else pure {}
      let mut totals : Array Nat := Array.emptyWithCapacity nReps
      let mut first? : Option SuiteCaseSample := none
      let mut lastDiag? : Option DiagnosticsEntries := cm.diagnostics?
      let mut workerUserCount : Nat := 0
      let mut workerSysCount : Nat := 0
      let mut caseWorkerUser : Nat := 0
      let mut caseWorkerSys : Nat := 0
      let mut lastCycleNs : Nat := 0
      for repIdx in 0...<nReps do
        let rep ← match ← w.runCase cm lockedN "measure" (some repIdx) with
          | .ok x    => pure x
          | .error e => return .error e
        lastEp? := rep.jitEpoch? <|> lastEp?
        let sample := rep.toSample cm
        if let some f := first? then
          if let .error rsn := checkIntraWaveDrift cm.id "reps" f sample then
            gracefulExitRef.set true
            return .error rsn
        else
          first? := some sample
        lastDiag? := sample.diagnostics?
        lastCycleNs := max rep.totalNs rep.rpcWallNs
        totals := totals.push sample.totalNs
        repWalls := repWalls.modify repIdx (· + sample.totalNs)
        if let some u := rep.userNs? then
          workerUserCount := workerUserCount + 1; caseWorkerUser := caseWorkerUser + u
        if let some s := rep.sysNs? then
          workerSysCount := workerSysCount + 1; caseWorkerSys := caseWorkerSys + s
        peakMem := max peakMem (rep.peakMem?.getD 0)
      let ru1 ← if w.pid > 0 then pidRusage w.pid else pure {}
      if workerUserCount == nReps then
        userSum := userSum + caseWorkerUser
      else if ru1.userNs >= ru0.userNs then
        userSum := userSum + (ru1.userNs - ru0.userNs)
      if workerSysCount == nReps then
        sysSum := sysSum + caseWorkerSys
      else if ru1.sysNs >= ru0.sysNs then
        sysSum := sysSum + (ru1.sysNs - ru0.sysNs)
      peakMem := max peakMem (← effectivePeakMemBytes w.pid ru1 (if peakMem > 0 then some peakMem else none))
      if let some i1 := ru1.instructions then
        let i0 := ru0.instructions.getD 0
        if i1 > i0 then dInst := dInst + (i1 - i0)
      if let some c1 := ru1.cycles then
        let c0 := ru0.cycles.getD 0
        if c1 > c0 then dCyc := dCyc + (c1 - c0)
      let caseDelta? := pCoreCycleDelta? ru0 ru1
      if let some (_, cDPCyc) := caseDelta? then
        hasPCore := true
        dPCyc := dPCyc + cDPCyc
        if let some pi1 := ru1.pCoreInstructions then
          let pi0 := ru0.pCoreInstructions.getD 0
          if pi1 >= pi0 then dPInst := dPInst + (pi1 - pi0)
      let baseRef := first?.getD { id := cm.id, group := cm.group, totalNs := 0, iters := lockedN }
      refActive := refActive.push { baseRef with diagnostics? := lastDiag? }
      caseTotals := caseTotals.push totals
      casePCoreDeltas := casePCoreDeltas.push caseDelta?
      profileCases := profileCases.push {
        workerIdx := cm.workerIdx, id := cm.id, iters := lockedN,
        warmIters := warm.totalWarmIters, maxIters, cold := cm.hints.cold, estCycleNs := lastCycleNs
      }
    let sortedWalls := repWalls.qsort (· < ·)
    let medWall := if sortedWalls.isEmpty then 0 else sortedWalls[sortedWalls.size / 2]!
    gracefulExitRef.set true
    return .ok {
      active := refActive, skipped, caseTotals, casePCoreDeltas, repWallNs := repWalls,
      wallNs := medWall, userNs := userSum / nReps, sysNs := sysSum / nReps,
      peakMemBytes := peakMem,
      instructions? := if dInst > 0 then some (dInst / nReps) else none,
      cycles? := if dCyc > 0 then some (dCyc / nReps) else none,
      pCoreInstructions? := if hasPCore && dInst > 0 then some (dPInst / nReps) else none,
      pCoreCycles? := if hasPCore && dCyc > 0 then some (dPCyc / nReps) else none,
      effIsJit, hasGc := w.hasGc, hasTimingFd := w.hasTimingFd,
      seed := w.seed, profileCases
    }
  finally
    if ← gracefulExitRef.get then w.close else w.abort

/-- List all matched active and skipped suite cases by sending `init(mode="list")`, applying
    `matchesFilter` authoritatively, and closing gracefully with `quit`. -/
public def listSuiteWorkerCases (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (timeoutMs : Nat := 300000) (minStackBytes : Nat := 0)
    (seedEnvKeys? : Option (Array String) := none) (extraUnset : Array String := #[]) :
    IO (Except String (Array SuiteWorkerCaseMeta)) := do
  let w ← match ← SuiteWorker.spawn argv cwd filter? env "list" timeoutMs false
      (allowEmpty := true) (mode := "list") (minStackBytes := minStackBytes)
      (seedEnvKeys? := seedEnvKeys?) (extraUnset := extraUnset) with
    | .ok x    => pure x
    | .error e => return .error e
  let cases := w.initCases
  w.close 500
  return .ok cases

public structure SuiteSmokeResult where
  suite : SuiteRunResult
  deriving Repr

/-- Execute every matched active case once (`iters = 1`, `phase = "smoke"`, ignoring `iters` /
    `min_iters` hints) over the standard Worker Protocol v1 `run` RPC. -/
public def runSuiteSmokeSingle (argv : Array String) (cwd : String) (filter? : Option String)
    (env : Array (String × String)) (tag : String := "smoke") (timeoutMs : Nat := 300000)
    (minStackBytes : Nat := 0) (seedEnvKeys? : Option (Array String) := none)
    (extraUnset : Array String := #[]) :
    IO (Except String SuiteSmokeResult) := do
  let w ← match ← SuiteWorker.spawn argv cwd filter? env tag timeoutMs false
      (allowEmpty := false) (mode := "smoke") (minStackBytes := minStackBytes)
      (seedEnvKeys? := seedEnvKeys?) (extraUnset := extraUnset) with
    | .ok x    => pure x
    | .error e => return .error e
  let gracefulExitRef ← IO.mkRef false
  try
    let mut out : Array SuiteCaseSample := Array.emptyWithCapacity w.initCases.size
    for cm in w.initCases do
      if cm.skipped.isSome then
        out := out.push {
          id := cm.id, group := cm.group, totalNs := 0, iters := 0,
          extraInfo := cm.extraInfo?, diagnostics? := cm.diagnostics?, skipped := cm.skipped
        }
      else
        let rep ← match ← w.runCase cm 1 "smoke" none with
          | .ok x    => pure x
          | .error e => return .error e
        out := out.push (rep.toSample cm)
    gracefulExitRef.set true
    return .ok { suite := { cases := out } }
  finally
    if ← gracefulExitRef.get then w.close 500 else w.abort

/-- Run paired worker smoke validation across baseline and candidate (`iters = 1`, `phase = "smoke"`
    per matched active case, verifying init & per-case parity, optional stdout digest parity, and
    gracefully closing both workers on match or `PARITY_MISMATCH`). -/
public def runSuiteSmokePaired (argvB : Array String) (cwdB : String) (envB0 : Array (String × String))
    (tagB : String) (argvC : Array String) (cwdC : String) (envC0 : Array (String × String))
    (tagC : String) (filter? : Option String) (timeoutMs : Nat := 300000)
    (allowSkipIntersection : Bool := false) (minStackBytes : Nat := 0)
    (seedEnvKeysB? : Option (Array String) := none) (seedEnvKeysC? : Option (Array String) := seedEnvKeysB?)
    (unsetB : Array String := #[]) (unsetC : Array String := #[]) :
    IO (Except String (Except String (Array SuiteCaseSample × Array SuiteCaseSample))) :=
  withPairedSuiteWorkers argvB cwdB envB0 tagB argvC cwdC envC0 tagC
    filter? timeoutMs false false "smoke" none allowSkipIntersection minStackBytes
    seedEnvKeysB? seedEnvKeysC?
    (unsetB := unsetB) (unsetC := unsetC)
    fun wB wC actPairs skippedCases => do
      let mut actOut : Array SuiteCaseSample := Array.emptyWithCapacity actPairs.size
      for ap in actPairs do
        let repB ← match ← wB.runCase ap.baseMeta 1 "smoke" none with | .ok x => pure x | .error e => return .error e
        let repC ← match ← wC.runCase ap.candMeta 1 "smoke" none with | .ok x => pure x | .error e => return .error e
        if let .error rsn := checkPairedCaseReply ap.baseMeta.id 1 repB repC then
          return .ok (.error rsn)
        actOut := actOut.push (repB.toSample ap.baseMeta)
      return .ok (.ok (actOut, skippedCases))

/-- Choose a safe measured round count `R` for deterministic JSONL replay live profiling so one
    worker launch packs enough steady-state samples per case (~100 ms/case, floored at 1 s and
    capped at 2 s total) while keeping cold-cache fixtures smoothly bounded (1–5 rounds, ~100 ms). -/
public def chooseReplayMeasureRounds (cycleNsPerCase : Array Nat) (allCold : Bool := false) : Nat :=
  let cycleSum := cycleNsPerCase.foldl (· + ·) 0
  if cycleSum == 0 then 10
  else if allCold then
    max 1 (min 5 (100_000_000 / cycleSum))
  else
    let targetNs := min 2_000_000_000 (max 1_000_000_000 (cycleNsPerCase.size * 100_000_000))
    max 1 (min 200 (targetNs / cycleSum))

/-- Build a deterministic JSONL stdin replay script (`init`, all warmup runs, optional `gc`,
    contiguous measured rounds, `quit`) for live profiling any Worker Protocol v1 binary under
    `samply`, `perf`, `xctrace`, `python`, `jvm`, `jfr`, or `asprof`. -/
public def buildProfileReplayScript (cases : Array SuiteProfileCase) (filter? : Option String)
    (isJit hasGc : Bool) (seed measureRounds : Nat) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push (buildInitRequest "bench" filter? isJit seed).compress
  for c in cases do
    let mut rem := c.warmIters
    let cap := max 1 c.maxIters
    while rem > 0 do
      let step := min rem cap
      lines := lines.push (buildRunRequest c.workerIdx c.id step "warm" none).compress
      rem := rem - step
  if hasGc then
    lines := lines.push (Json.mkObj [("cmd", Json.str "gc")]).compress
  let rounds := max 1 measureRounds
  for c in cases do
    for r in 0...<rounds do
      lines := lines.push (buildRunRequest c.workerIdx c.id c.iters "measure" (some r)).compress
  lines := lines.push (Json.mkObj [("cmd", Json.str "quit")]).compress
  return String.intercalate "\n" lines.toList ++ "\n"

end Melpomene.Suite
