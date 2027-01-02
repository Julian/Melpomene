module

public import Lean.Data.Json
public import Melpomene.Stats
public import Melpomene.Format
import Std.Data.HashMap
import Std.Time
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Git
import Melpomene.Suite

namespace Melpomene.Store

open Lean (Json ToJson toJson)
open Melpomene.Exec
open Melpomene.Config
open Melpomene.Stats
open Melpomene.Suite
open Melpomene.Format

public def baselineSchemaVersion : Nat := 1

public structure SavedCaseStat where
  id                : String
  group             : String
  iters             : Nat
  perIterNs         : Nat
  medianPerIterNs?  : Option Nat := none
  minPerIterNs?     : Option Nat := none
  iqrPerIterNs?     : Option Nat := none
  parity?           : Option String := none
  extraInfo?        : Option String := none
  diagnostics?      : Option DiagnosticsEntries := none
  deriving Repr, BEq

public structure SavedBaseline where
  schemaVersion  : Nat := baselineSchemaVersion
  name           : String
  createdEpochS  : Int
  gitSha?        : Option String := none
  gitDirty?      : Option Bool := none
  os             : String := ""
  arch           : String := ""
  benchmarkId?   : Option String := none
  runtime?       : Option String := none
  extras?        : Option (Array String) := none
  allExtras?     : Option Bool := none
  runtimeSpec?   : Option String := none
  input?         : Option String := none
  cmd?           : Option String := none
  timingMode?    : Option String := none
  suiteMode      : Bool := false
  filter?        : Option String := none
  suiteArgs      : Array String := #[]
  extraArgs      : Array String := #[]
  extraEnv       : Array (String × String) := #[]
  verdict?       : Option String := none
  verdictReason? : Option String := none
  metric?        : Option String := none
  wallNs            : Nat := 0
  medianWallNs?     : Option Nat := none
  minWallNs?        : Option Nat := none
  iqrWallNs?        : Option Nat := none
  userNs?           : Option Nat := none
  sysNs?            : Option Nat := none
  peakMemBytes      : Nat := 0
  instructions?     : Option Nat := none
  cycles?           : Option Nat := none
  pCoreShareBps?    : Option Nat := none
  ipcX100?          : Option Nat := none
  minorFaults?      : Option Nat := none
  majorFaults?      : Option Nat := none
  volCtxSwitches?   : Option Nat := none
  involCtxSwitches? : Option Nat := none
  cases             : Array SavedCaseStat := #[]
  skippedCases   : Array (String × String × String) := #[]
  deriving Repr, BEq, Inhabited

public structure BaselineCaseDiff where
  id               : String
  group            : String
  baseNs           : Nat
  candNs           : Nat
  factor           : Float
  deltaBps         : Int
  baseDiagnostics? : Option DiagnosticsEntries := none
  candDiagnostics? : Option DiagnosticsEntries := none
  deriving Repr, Inhabited

public structure BaselineDiffReport where
  baseSnap         : SavedBaseline
  candSnap         : SavedBaseline
  suiteMode        : Bool
  baseWallNs       : Nat
  candWallNs       : Nat
  wallFactor       : Float
  wallDeltaBps     : Int
  memDeltaBps      : Int
  geoCount         : Nat := 0
  overallGeoFactor : Option Float := none
  minFactor        : Option Float := none
  maxFactor        : Option Float := none
  groups           : Array SuiteGroupSummary := #[]
  cases            : Array BaselineCaseDiff := #[]
  onlyInBase       : Array String := #[]
  onlyInCand       : Array String := #[]
  warnings         : Array String := #[]

/-- Validate a saved baseline name: non-empty, ≤ 128 chars, starts with ASCII alphanumeric,
    contains only `[A-Za-z0-9._-]`, and never contains `..` (preventing path traversal). -/
public def validateBaselineName (name : String) : Except String Unit := do
  if name.isEmpty then
    throw "baseline name must be non-empty"
  if name.length > 128 then
    throw s!"baseline name '{name}' exceeds 128 characters"
  let cs := name.toList
  let first := cs.head!
  if !(first.isAlphanum && first.toNat < 128) then
    throw s!"invalid baseline name '{name}': must start with an ASCII letter or digit"
  let validChar (c : Char) : Bool :=
    c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-' || c == '.')
  if !cs.all validChar then
    throw s!"invalid baseline name '{name}': only ASCII letters, digits, '.', '_', and '-' are allowed"
  if name.contains ".." then
    throw s!"invalid baseline name '{name}': '..' is not allowed"

public def baselinesDir (anchor : String) : System.FilePath :=
  let base := if anchor.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchor
  base / ".melpomene" / "baselines"

public def baselinePath (anchor name : String) : Except String System.FilePath := do
  validateBaselineName name
  return baselinesDir anchor / s!"{name}.json"

public def currentEpochSeconds : IO Int := do
  let ts ← Std.Time.Timestamp.now
  return ts.toSecondsSinceUnixEpoch.toInt

/-- Query current git `HEAD` SHA and dirty working-tree flag under `dir` (returns `(none, none)`
    outside a git repository), using hardened git flags and scrubbed repo-local `GIT_*` env vars
    so `git bisect` / `git rebase -x` and repository hooks cannot hijack or pollute snapshot metadata. -/
public def captureGitSnapshotMeta (dir : String) : IO (Option String × Option Bool) := do
  let cwd := if dir.isEmpty then "." else dir
  let shaR ← Melpomene.Git.runGitHardened #["rev-parse", "HEAD"] cwd 5000
  if !shaR.succeeded then return (none, none)
  let sha := shaR.stdout.trimAscii
  if sha.isEmpty then return (none, none)
  let stR ← Melpomene.Git.runGitHardened #["status", "--porcelain", "--untracked-files=no"] cwd 5000
  let dirty? := if stR.succeeded then some (!stR.stdout.trimAscii.isEmpty) else none
  return (some sha.copy, dirty?)

def optField {α : Type} [ToJson α] (key : String) : Option α → List (String × Json)
  | some v => [(key, toJson v)]
  | none   => []

def savedCaseToJson (c : SavedCaseStat) : Json :=
  let base : List (String × Json) := [
    ("id", Json.str c.id),
    ("group", Json.str c.group),
    ("iters", toJson c.iters),
    ("per_iter_ns", toJson c.perIterNs)
  ]
  let opt : List (String × Json) :=
    optField "median_per_iter_ns" c.medianPerIterNs? ++
    optField "min_per_iter_ns" c.minPerIterNs? ++
    optField "iqr_per_iter_ns" c.iqrPerIterNs? ++
    optField "parity" c.parity? ++
    optField "extra_info" c.extraInfo? ++
    optField "diagnostics" (c.diagnostics?.map diagnosticsToJson)
  Json.mkObj (base ++ opt)

public def SavedBaseline.toJsonObj (s : SavedBaseline) : Json :=
  let base : List (String × Json) := [
    ("schema_version", toJson s.schemaVersion),
    ("name", Json.str s.name),
    ("created_epoch_s", toJson s.createdEpochS),
    ("os", Json.str s.os),
    ("arch", Json.str s.arch),
    ("suite_mode", Json.bool s.suiteMode),
    ("wall_ns", toJson s.wallNs),
    ("peak_mem_bytes", toJson s.peakMemBytes)
  ]
  let opt : List (String × Json) :=
    optField "git_sha" s.gitSha? ++
    optField "git_dirty" s.gitDirty? ++
    optField "benchmark_id" s.benchmarkId? ++
    optField "runtime" s.runtime? ++
    optField "extras" (s.extras?.map fun xs => Json.arr (xs.map Json.str)) ++
    optField "all_extras" s.allExtras? ++
    optField "runtime_spec" s.runtimeSpec? ++
    optField "input" s.input? ++
    optField "cmd" s.cmd? ++
    optField "timing_mode" s.timingMode? ++
    optField "filter" s.filter? ++
    (if !s.suiteArgs.isEmpty then [("suite_args", Json.arr (s.suiteArgs.map Json.str))] else []) ++
    (if !s.extraArgs.isEmpty then [("extra_args", Json.arr (s.extraArgs.map Json.str))] else []) ++
    (if !s.extraEnv.isEmpty then [("extra_env", Json.mkObj (s.extraEnv.toList.map fun (k, v) => (k, Json.str v)))] else []) ++
    optField "verdict" s.verdict? ++
    optField "verdict_reason" s.verdictReason? ++
    optField "metric" (s.metric?.filter (· != "wall")) ++
    optField "median_wall_ns" s.medianWallNs? ++
    optField "min_wall_ns" s.minWallNs? ++
    optField "iqr_wall_ns" s.iqrWallNs? ++
    optField "user_ns" s.userNs? ++
    optField "sys_ns" s.sysNs? ++
    optField "instructions" s.instructions? ++
    optField "cycles" s.cycles? ++
    optField "p_core_share_bps" s.pCoreShareBps? ++
    optField "ipc_x100" s.ipcX100? ++
    optField "minor_faults" s.minorFaults? ++
    optField "major_faults" s.majorFaults? ++
    optField "vol_ctx_switches" s.volCtxSwitches? ++
    optField "invol_ctx_switches" s.involCtxSwitches? ++
    (if s.suiteMode || !s.cases.isEmpty then [("cases", Json.arr (s.cases.map savedCaseToJson))] else []) ++
    (if !s.skippedCases.isEmpty then
       [("skipped", Json.arr (s.skippedCases.map fun (sid, grp, rsn) => suiteSkippedToJson sid grp rsn))]
     else [])
  Json.mkObj (base ++ opt)

def jsonField? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

def jsonStr? (j : Json) (k : String) : Option String :=
  match jsonField? j k with | some (Json.str s) => some s | _ => none

def jsonOptScalarStr? (j : Json) (k : String) : Option String :=
  match jsonField? j k with
  | none | some Json.null => none
  | some (Json.str s)     => some s
  | some other            => some other.compress

def jsonOptStrStrict (j : Json) (k : String) : Except String (Option String) :=
  match jsonField? j k with
  | none | some Json.null => .ok none
  | some (Json.str s)     => .ok (some s)
  | some _                => .error s!"baseline JSON field '{k}' must be a string"

def jsonOptBoolStrict (j : Json) (k : String) : Except String (Option Bool) :=
  match jsonField? j k with
  | none | some Json.null => .ok none
  | some (Json.bool b)    => .ok (some b)
  | some _                => .error s!"baseline JSON field '{k}' must be a boolean"

def jsonIntStrict (j : Json) (k : String) : Except String (Option Int) :=
  match jsonField? j k with
  | none | some Json.null => .ok none
  | some (Json.num n)     =>
    if n.exponent == 0 then .ok (some n.mantissa)
    else .error s!"baseline JSON field '{k}' must be an integer"
  | some _                => .error s!"baseline JSON field '{k}' must be an integer"

def jsonOptNatStrict (j : Json) (k : String) : Except String (Option Nat) := do
  match ← jsonIntStrict j k with
  | none   => return none
  | some i =>
    if i >= 0 then return some i.toNat
    else throw s!"baseline JSON field '{k}' must be a non-negative integer"

def jsonOptStrArrOptionStrict (j : Json) (k : String) : Except String (Option (Array String)) := do
  match jsonField? j k with
  | none | some Json.null => return none
  | some (Json.arr xs) =>
    let mut out : Array String := Array.emptyWithCapacity xs.size
    for x in xs do
      match x with
      | Json.str s => out := out.push s
      | _          => throw s!"baseline JSON field '{k}' elements must be strings"
    return some out
  | some _ => throw s!"baseline JSON field '{k}' must be an array of strings"

def jsonOptStrArrStrict (j : Json) (k : String) : Except String (Array String) := do
  return (← jsonOptStrArrOptionStrict j k).getD #[]

def jsonOptStrMapStrict (j : Json) (k : String) : Except String (Array (String × String)) := do
  match jsonField? j k with
  | none | some Json.null => return #[]
  | some (Json.obj m) =>
    let mut out : Array (String × String) := #[]
    for (ek, ev) in m.toArray do
      match ev with
      | Json.str s => out := out.push (ek, s)
      | _          => throw s!"baseline JSON field '{k}.{ek}' must be a string"
    return out.qsort fun a b => a.1 < b.1
  | some _ => throw s!"baseline JSON field '{k}' must be an object of strings"

def parseSavedCase (j : Json) : Except String SavedCaseStat := do
  let some id := jsonStr? j "id" | throw "saved case missing string 'id'"
  if id.trimAscii.isEmpty then throw "saved case 'id' must be non-empty"
  let group := ((← jsonOptStrStrict j "group").getD (deriveCaseGroup id))
  let iters := (← jsonOptNatStrict j "iters").getD 1
  if iters == 0 then throw s!"saved case '{id}' has invalid 'iters' = 0"
  let some perIterNs := ← jsonOptNatStrict j "per_iter_ns" | throw s!"saved case '{id}' missing integer 'per_iter_ns'"
  let parity? := jsonOptScalarStr? j "parity"
  let extraInfo? := jsonOptScalarStr? j "extra_info"
  let diagnostics? ← match jsonField? j "diagnostics" with
    | none   => pure none
    | some v => parseDiagnosticsJson s!"saved case '{id}'" v
  return {
    id, group, iters, perIterNs,
    medianPerIterNs? := ← jsonOptNatStrict j "median_per_iter_ns",
    minPerIterNs? := ← jsonOptNatStrict j "min_per_iter_ns",
    iqrPerIterNs? := ← jsonOptNatStrict j "iqr_per_iter_ns",
    parity?, extraInfo?, diagnostics?
  }

public def parseSavedBaseline (raw : String) : Except String SavedBaseline := do
  let doc ← Json.parse raw |>.mapError (s!"invalid baseline JSON: " ++ ·)
  let some ver := ← jsonOptNatStrict doc "schema_version" | throw "baseline JSON missing 'schema_version'"
  if ver != baselineSchemaVersion then
    throw s!"unsupported baseline schema_version {ver} (expected {baselineSchemaVersion})"
  let some name := jsonStr? doc "name" | throw "baseline JSON missing string 'name'"
  validateBaselineName name
  let some createdEpochS := ← jsonIntStrict doc "created_epoch_s" | throw "baseline JSON missing integer 'created_epoch_s'"
  let suiteMode := (← jsonOptBoolStrict doc "suite_mode").getD false
  let wallNs := (← jsonOptNatStrict doc "wall_ns").getD 0
  let peakMemBytes := (← jsonOptNatStrict doc "peak_mem_bytes").getD 0
  let mut cases : Array SavedCaseStat := #[]
  let mut seenIds : Std.HashMap String Bool := {}
  if let some cJson := jsonField? doc "cases" then
    let arr ← match cJson with
      | Json.arr a => pure a
      | _          => throw "baseline JSON 'cases' must be an array"
    for item in arr do
      let c ← parseSavedCase item
      if seenIds.contains c.id then
        throw s!"baseline JSON contains duplicate case id '{c.id}'"
      seenIds := seenIds.insert c.id true
      cases := cases.push c
  let mut skippedCases : Array (String × String × String) := #[]
  if let some sJson := jsonField? doc "skipped" then
    let arr ← match sJson with
      | Json.arr a => pure a
      | _          => throw "baseline JSON 'skipped' must be an array"
    for item in arr do
      let some sid := jsonStr? item "id" | throw "baseline JSON skipped entry missing string 'id'"
      let grp := (← jsonOptStrStrict item "group").getD (deriveCaseGroup sid)
      let rsn := ((← jsonOptStrStrict item "reason") <|> jsonStr? item "skipped").getD "skipped"
      skippedCases := skippedCases.push (sid, grp, rsn)
  return {
    schemaVersion := ver, name, createdEpochS,
    gitSha? := ← jsonOptStrStrict doc "git_sha",
    gitDirty? := ← jsonOptBoolStrict doc "git_dirty",
    os := (← jsonOptStrStrict doc "os").getD "",
    arch := (← jsonOptStrStrict doc "arch").getD "",
    benchmarkId? := ← jsonOptStrStrict doc "benchmark_id",
    runtime? := ← jsonOptStrStrict doc "runtime",
    extras? := ← jsonOptStrArrOptionStrict doc "extras",
    allExtras? := ← jsonOptBoolStrict doc "all_extras",
    runtimeSpec? := ← jsonOptStrStrict doc "runtime_spec",
    input? := ← jsonOptStrStrict doc "input",
    cmd? := ← jsonOptStrStrict doc "cmd",
    timingMode? := ← jsonOptStrStrict doc "timing_mode",
    suiteMode,
    filter? := ← jsonOptStrStrict doc "filter",
    suiteArgs := ← jsonOptStrArrStrict doc "suite_args",
    extraArgs := ← jsonOptStrArrStrict doc "extra_args",
    extraEnv := ← jsonOptStrMapStrict doc "extra_env",
    verdict? := ← jsonOptStrStrict doc "verdict",
    verdictReason? := ← jsonOptStrStrict doc "verdict_reason",
    metric? := ← jsonOptStrStrict doc "metric",
    wallNs,
    medianWallNs? := ← jsonOptNatStrict doc "median_wall_ns",
    minWallNs? := ← jsonOptNatStrict doc "min_wall_ns",
    iqrWallNs? := ← jsonOptNatStrict doc "iqr_wall_ns",
    userNs? := ← jsonOptNatStrict doc "user_ns",
    sysNs? := ← jsonOptNatStrict doc "sys_ns",
    peakMemBytes,
    instructions? := ← jsonOptNatStrict doc "instructions",
    cycles? := ← jsonOptNatStrict doc "cycles",
    pCoreShareBps? := ← jsonOptNatStrict doc "p_core_share_bps",
    ipcX100? := ← jsonOptNatStrict doc "ipc_x100",
    minorFaults? := ← jsonOptNatStrict doc "minor_faults",
    majorFaults? := ← jsonOptNatStrict doc "major_faults",
    volCtxSwitches? := ← jsonOptNatStrict doc "vol_ctx_switches",
    involCtxSwitches? := ← jsonOptNatStrict doc "invol_ctx_switches",
    cases, skippedCases
  }

/-- Verify `<anchor>/.melpomene` and `<anchor>/.melpomene/baselines` are real directories (never
    symlinks or regular files), creating them step-by-step when `createIfMissing = true` and
    handling concurrent `mkdir` `EEXIST` races safely. -/
def ensureStoreDirsSafe (anchor : String) (createIfMissing : Bool) :
    IO (Except String System.FilePath) := do
  let base := if anchor.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchor
  let melDir := base / ".melpomene"
  let bDir := melDir / "baselines"
  let ensureOne (d : System.FilePath) : IO (Except String Unit) :=
    ensureDirRaceSafe d createIfMissing s!"refusing to access store: '{d}' is not a real directory"
  if let .error e := ← ensureOne melDir then return .error e
  if let .error e := ← ensureOne bDir then return .error e
  return .ok bDir

/-- Check up front (before running a long benchmark) that `name` is valid, the store directories
    are not symlinks, and `dst` is not a non-regular entry or an existing baseline unless
    `overwrite = true`. -/
public def checkSaveBaselinePrecondition (anchor name : String) (overwrite : Bool) : IO (Except String Unit) := do
  let dst ← match baselinePath anchor name with
    | .error e => return .error e
    | .ok p    => pure p
  if let .error e := ← ensureStoreDirsSafe anchor (createIfMissing := false) then
    return .error e
  match ← lstatType? dst with
  | none => return .ok ()
  | some .file =>
    if !overwrite then
      return .error s!"baseline '{name}' already exists at '{dst}' (pass --overwrite to replace)"
    return .ok ()
  | some _ =>
    return .error s!"refusing to overwrite non-regular baseline target '{dst}'"

/-- Persist a baseline snapshot atomically under `<anchor>/.melpomene/baselines/<name>.json`,
    refusing non-regular targets and using kernel-enforced `hardLink` (`EEXIST`) / `renameIfNew`
    when `overwrite = false` (preventing concurrent `--save` clobbers). -/
public def saveBaseline (anchor : String) (snap : SavedBaseline) (overwrite : Bool := false) :
    IO (Except String System.FilePath) := do
  let dst ← match baselinePath anchor snap.name with
    | .ok p    => pure p
    | .error e => return .error e
  let dir ← match ← ensureStoreDirsSafe anchor (createIfMissing := true) with
    | .ok d    => pure d
    | .error e => return .error e
  let payload := (snap.toJsonObj.pretty ++ "\n").toUTF8
  match ← writeFileAtomicLocked dir.toString s!"{snap.name}.json" payload overwrite with
  | .ok               => return .ok dst
  | .alreadyExists    => return .error s!"baseline '{snap.name}' already exists at '{dst}' (pass --overwrite to replace)"
  | .nonRegularTarget => return .error s!"refusing to overwrite non-regular baseline target '{dst}'"
  | .ioError msg      => return .error s!"failed to save baseline '{snap.name}': {msg}"

public def loadBaseline (anchor name : String) : IO (Except String SavedBaseline) := do
  let p ← match baselinePath anchor name with
    | .ok x    => pure x
    | .error e => return .error e
  if let .error e := ← ensureStoreDirsSafe anchor (createIfMissing := false) then
    return .error e
  match ← lstatType? p with
  | none => return .error s!"saved baseline '{name}' not found (expected '{p}')"
  | some .file => pure ()
  | some _ => return .error s!"refusing to read non-regular baseline entry '{p}'"
  try
    let raw ← IO.FS.readFile p
    match parseSavedBaseline raw with
    | .error e => return .error e
    | .ok snap =>
      if snap.name != name then
        return .error s!"baseline file '{p}' has mismatched internal name '{snap.name}' (expected '{name}')"
      return .ok snap
  catch e =>
    return .error s!"failed to read baseline '{name}': {e}"

/-- List valid saved baselines under `<anchor>/.melpomene/baselines/`, returning both the sorted
    snapshots and the filenames of any skipped unreadable, name-mismatched, or corrupt `.json` files. -/
public def listBaselinesWithDiagnostics (anchor : String) :
    IO (Except String (Array SavedBaseline × Array String)) := do
  let dir ← match ← ensureStoreDirsSafe anchor (createIfMissing := false) with
    | .ok d    => pure d
    | .error e => return .error e
  if (← lstatType? dir) != some .dir then return .ok (#[], #[])
  try
    let entries ← dir.readDir
    let mut out : Array SavedBaseline := #[]
    let mut skippedCorrupt : Array String := #[]
    for entry in entries do
      let fn := entry.fileName
      if fn.startsWith "." || !fn.endsWith ".json" then continue
      if (← lstatType? entry.path) != some .file then continue
      let raw ← try IO.FS.readFile entry.path
        catch e =>
          IO.eprintln s!"warning: skipping unreadable baseline '{entry.path}': {e}"
          skippedCorrupt := skippedCorrupt.push fn
          continue
      let stem := (fn.dropEnd 5).copy
      match parseSavedBaseline raw with
      | .ok s    =>
        if s.name != stem then
          IO.eprintln s!"warning: skipping baseline '{entry.path}': internal name '{s.name}' does not match filename '{stem}'"
          skippedCorrupt := skippedCorrupt.push fn
        else
          out := out.push s
      | .error e =>
        IO.eprintln s!"warning: skipping corrupt baseline '{entry.path}': {e}"
        skippedCorrupt := skippedCorrupt.push fn
    let sorted := out.qsort fun a b =>
      if a.createdEpochS != b.createdEpochS then a.createdEpochS < b.createdEpochS
      else a.name < b.name
    return .ok (sorted, skippedCorrupt.qsort (· < ·))
  catch e =>
    return .error s!"failed to list baselines in '{dir}': {e}"

public def deleteBaseline (anchor name : String) : IO (Except String Unit) := do
  let p ← match baselinePath anchor name with
    | .ok x    => pure x
    | .error e => return .error e
  if let .error e := ← ensureStoreDirsSafe anchor (createIfMissing := false) then
    return .error e
  match ← lstatType? p with
  | none => return .error s!"saved baseline '{name}' not found"
  | some .file =>
    try
      IO.FS.removeFile p
      return .ok ()
    catch e =>
      return .error s!"failed to delete baseline '{name}': {e}"
  | some _ =>
    return .error s!"refusing to delete non-regular baseline entry '{p}'"

def caseMetricNs (c : SavedCaseStat) (preferMedian : Bool) : Nat :=
  if preferMedian then c.medianPerIterNs?.getD c.perIterNs else c.perIterNs

def fmtSuiteArgsSummary (args : Array String) : String :=
  if args.isEmpty then "none" else String.intercalate " " args.toList

def fmtExtraEnvSummary (env : Array (String × String)) : String :=
  if env.isEmpty then "none"
  else String.intercalate "," (env.toList.map fun (k, v) => s!"{k}={v}")

public def diffBaselines (a b : SavedBaseline) (filter? : Option String := none) :
    Except String BaselineDiffReport := do
  if a.suiteMode != b.suiteMode then
    throw s!"cannot diff suite snapshot '{a.name}' against non-suite snapshot '{b.name}'"
  let mut warnings : Array String := #[]
  if !a.os.isEmpty && !b.os.isEmpty && (a.os != b.os || a.arch != b.arch) then
    warnings := warnings.push s!"host differs ({a.os}/{a.arch} vs {b.os}/{b.arch})"
  if a.runtime? != b.runtime? then
    warnings := warnings.push s!"runtime differs ({a.runtime?.getD "unspecified"} vs {b.runtime?.getD "unspecified"})"
  let normEx (s : SavedBaseline) : MatrixExtrasOpt :=
    ({ allExtras := s.allExtras? == some true, extras := (s.extras?.getD #[]).toList } : MatrixExtrasOpt).canonical
  let nxA := normEx a
  let nxB := normEx b
  if nxA != nxB then
    warnings := warnings.push s!"extras differ ({nxA.tag} vs {nxB.tag})"
  if a.runtimeSpec? != b.runtimeSpec? then
    warnings := warnings.push s!"runtime spec differs ({a.runtimeSpec?.getD "unspecified"} vs {b.runtimeSpec?.getD "unspecified"})"
  if a.benchmarkId? != b.benchmarkId? then
    warnings := warnings.push s!"benchmark id differs ({a.benchmarkId?.getD "unspecified"} vs {b.benchmarkId?.getD "unspecified"})"
  if a.input? != b.input? then
    warnings := warnings.push s!"input differs ({a.input?.getD "unspecified"} vs {b.input?.getD "unspecified"})"
  if a.cmd? != b.cmd? then
    warnings := warnings.push s!"command differs ({a.cmd?.getD "unspecified"} vs {b.cmd?.getD "unspecified"})"
  if a.timingMode? != b.timingMode? then
    warnings := warnings.push s!"timing mode differs ({a.timingMode?.getD "unspecified"} vs {b.timingMode?.getD "unspecified"})"
  if a.filter? != b.filter? then
    warnings := warnings.push s!"suite filter differs ({a.filter?.getD "none"} vs {b.filter?.getD "none"})"
  if a.suiteArgs != b.suiteArgs then
    warnings := warnings.push s!"suite args differ ({fmtSuiteArgsSummary a.suiteArgs} vs {fmtSuiteArgsSummary b.suiteArgs})"
  if a.extraArgs != b.extraArgs then
    warnings := warnings.push s!"extra args differ ({fmtSuiteArgsSummary a.extraArgs} vs {fmtSuiteArgsSummary b.extraArgs})"
  if a.extraEnv != b.extraEnv then
    warnings := warnings.push s!"extra env differs ({fmtExtraEnvSummary a.extraEnv} vs {fmtExtraEnvSummary b.extraEnv})"
  if a.gitDirty? == some true then
    warnings := warnings.push s!"baseline '{a.name}' was captured from a dirty working tree"
  if b.gitDirty? == some true then
    warnings := warnings.push s!"candidate '{b.name}' was captured from a dirty working tree"
  if let some pw := pCoreSkewWarning? a.pCoreShareBps? b.pCoreShareBps? then
    warnings := warnings.push pw
  if let some iw := involCtxSkewWarning? a.involCtxSwitches? b.involCtxSwitches? then
    warnings := warnings.push iw
  let memDeltaBps : Int := relDeltaBps a.peakMemBytes b.peakMemBytes
  let useWallMed := a.medianWallNs?.isSome && b.medianWallNs?.isSome
  let baseWall := if useWallMed then a.medianWallNs?.getD a.wallNs else a.wallNs
  let candWall := if useWallMed then b.medianWallNs?.getD b.wallNs else b.wallNs
  let wallFactor := speedupRatio baseWall candWall
  let wallDeltaBps := relDeltaBps baseWall candWall
  if !a.suiteMode then
    if filter?.isSome then
      throw "--filter requires suite snapshots"
    if let some iqrA := a.iqrWallNs? then
      if baseWall > 0 && iqrA * 100 >= baseWall * 15 then
        warnings := warnings.push s!"high timing variance in '{a.name}' (IQR {fmtFixed2 (divRound (iqrA * 10000) baseWall)}% of timing)"
    if let some iqrB := b.iqrWallNs? then
      if candWall > 0 && iqrB * 100 >= candWall * 15 then
        warnings := warnings.push s!"high timing variance in '{b.name}' (IQR {fmtFixed2 (divRound (iqrB * 10000) candWall)}% of timing)"
    return {
      baseSnap := a, candSnap := b, suiteMode := false,
      baseWallNs := baseWall, candWallNs := candWall,
      wallFactor, wallDeltaBps, memDeltaBps, warnings
    }
  let keep (cid : String) : Bool := match filter? with
    | none     => true
    | some pat => matchesFilter pat cid
  let aCases := a.cases.filter (fun c => keep c.id)
  let bCases := b.cases.filter (fun c => keep c.id)
  let mut bMap : Std.HashMap String SavedCaseStat := {}
  for c in bCases do bMap := bMap.insert c.id c
  let mut aSeen : Std.HashMap String Bool := {}
  let mut diffs : Array BaselineCaseDiff := #[]
  let mut onlyInBase : Array String := #[]
  let mut gmPairs : Array (Nat × Nat) := #[]
  let mut grpItems : Array (String × Nat × Nat) := #[]
  let mut minFac? : Option Float := none
  let mut maxFac? : Option Float := none
  let mut parityDiffs : Array String := #[]
  let mut extraInfoDiffs : Array String := #[]
  let mut itersDiffs : Array String := #[]
  let mut highVarCases : Array String := #[]
  for ca in aCases do
    if aSeen.contains ca.id then continue
    aSeen := aSeen.insert ca.id true
    match bMap.get? ca.id with
    | none => onlyInBase := onlyInBase.push ca.id
    | some cb =>
      let useMed := ca.medianPerIterNs?.isSome && cb.medianPerIterNs?.isSome
      let bNs := caseMetricNs ca useMed
      let cNs := caseMetricNs cb useMed
      let fac := speedupRatio bNs cNs
      let dBps := relDeltaBps bNs cNs
      if ca.parity? != cb.parity? then parityDiffs := parityDiffs.push ca.id
      if ca.extraInfo? != cb.extraInfo? then extraInfoDiffs := extraInfoDiffs.push ca.id
      if ca.iters != cb.iters then itersDiffs := itersDiffs.push s!"{ca.id} ({ca.iters} vs {cb.iters})"
      let highVarA := match ca.iqrPerIterNs? with | some q => bNs > 0 && q * 100 >= bNs * 15 | none => false
      let highVarB := match cb.iqrPerIterNs? with | some q => cNs > 0 && q * 100 >= cNs * 15 | none => false
      if highVarA || highVarB then highVarCases := highVarCases.push ca.id
      if bNs > 0 && cNs > 0 then
        gmPairs := gmPairs.push (bNs, cNs)
        grpItems := grpItems.push (ca.group, bNs, cNs)
        minFac? := some (match minFac? with | some cur => min cur fac | none => fac)
        maxFac? := some (match maxFac? with | some cur => max cur fac | none => fac)
      diffs := diffs.push {
        id := ca.id, group := ca.group, baseNs := bNs, candNs := cNs, factor := fac, deltaBps := dBps,
        baseDiagnostics? := ca.diagnostics?, candDiagnostics? := cb.diagnostics?
      }
  let mut onlyInCand : Array String := #[]
  let mut cSeen : Std.HashMap String Bool := {}
  for cb in bCases do
    if !aSeen.contains cb.id && !cSeen.contains cb.id then
      cSeen := cSeen.insert cb.id true
      onlyInCand := onlyInCand.push cb.id
  if diffs.isEmpty then
    throw s!"no matching suite cases in common between '{a.name}' and '{b.name}'"
  if !parityDiffs.isEmpty then
    warnings := warnings.push s!"case parity differs on {parityDiffs.size} matched {plural parityDiffs.size "case" "cases"}: {fmtTruncatedList parityDiffs 4}"
  if !extraInfoDiffs.isEmpty then
    warnings := warnings.push s!"case metadata differs on {extraInfoDiffs.size} matched {plural extraInfoDiffs.size "case" "cases"}: {fmtTruncatedList extraInfoDiffs 4}"
  if !itersDiffs.isEmpty then
    warnings := warnings.push s!"calibration iters differ on {itersDiffs.size} matched {plural itersDiffs.size "case" "cases"}: {fmtTruncatedList itersDiffs 4}"
  if !highVarCases.isEmpty then
    warnings := warnings.push s!"high per-case variance (IQR >= 15%) on {highVarCases.size} matched {plural highVarCases.size "case" "cases"}: {fmtTruncatedList highVarCases 4}"
  if !onlyInBase.isEmpty || !onlyInCand.isEmpty then
    warnings := warnings.push s!"suite case sets differ ({onlyInBase.size} only in '{a.name}', {onlyInCand.size} only in '{b.name}'); whole-suite wall time and peak RSS reflect different workloads"
  else if filter?.isSome && (aCases.size < a.cases.size || bCases.size < b.cases.size) then
    warnings := warnings.push "filtered subset diff; whole-suite wall time and peak RSS reflect full saved snapshots"
  return {
    baseSnap := a, candSnap := b, suiteMode := true,
    baseWallNs := baseWall, candWallNs := candWall,
    wallFactor, wallDeltaBps, memDeltaBps,
    geoCount := gmPairs.size,
    overallGeoFactor := geoMeanFactor gmPairs.toList,
    minFactor := minFac?, maxFactor := maxFac?,
    groups := computeGroupRollups grpItems,
    cases := diffs, onlyInBase, onlyInCand, warnings
  }

def shortShaStr (sha? : Option String) (dirty? : Option Bool) : String :=
  match sha? with
  | none => "-"
  | some s =>
    let sh := (s.take 8).copy
    if dirty? == some true then s!"{sh}*" else sh

public def printBaselineList (snaps : Array SavedBaseline) (jsonMode : Bool)
    (skippedCorrupt : Array String := #[]) : IO Unit := do
  if jsonMode then
    let arr := snaps.map SavedBaseline.toJsonObj
    IO.println <| (Json.mkObj [
      ("command", Json.str "store"),
      ("action", Json.str "list"),
      ("baselines", Json.arr arr),
      ("skipped_corrupt", Json.arr (skippedCorrupt.map Json.str))
    ]).pretty
    return
  if snaps.isEmpty then
    IO.println "No saved baselines found (save one with `mel diagnose --save <name>` or `mel compare --save <name>`)."
    return
  let nameW := min 36 (colWidth 8 (snaps.map SavedBaseline.name))
  let rtW := min 16 (colWidth 7 (snaps.map fun s => s.runtime?.getD "-"))
  let caseStrs := snaps.map fun s => if s.suiteMode then toString s.cases.size else "1"
  let wallStrs := snaps.map fun s => if s.wallNs > 0 then fmtDurationNs s.wallNs else "-"
  let rssStrs := snaps.map fun s => if s.peakMemBytes > 0 then fmtBytes s.peakMemBytes else "-"
  let caseW := colWidth 5 caseStrs
  let wallW := colWidth 4 wallStrs
  let rssW := colWidth 8 rssStrs
  IO.println s!"Saved Baselines ({snaps.size}):"
  IO.println s!"  {padRight "Name" nameW}  {padRight "Git" 10}  {padRight "Runtime" rtW}  {padLeft "Cases" caseW}  {padLeft "Wall" wallW}  {padLeft "Peak RSS" rssW}"
  for i in 0...<snaps.size do
    let s := snaps[i]!
    let shaS := shortShaStr s.gitSha? s.gitDirty?
    let rtS := s.runtime?.getD "-"
    IO.println s!"  {truncRight s.name nameW}  {padRight shaS 10}  {truncRight rtS rtW}  {padLeft caseStrs[i]! caseW}  {padLeft wallStrs[i]! wallW}  {padLeft rssStrs[i]! rssW}"

public def printBaselineShow (s : SavedBaseline) (filter? : Option String) (jsonMode : Bool) : IO Unit := do
  let keptCases := match filter? with
    | none     => s.cases
    | some pat => s.cases.filter (fun c => matchesFilter pat c.id)
  let keptSkipped := match filter? with
    | none     => s.skippedCases
    | some pat => s.skippedCases.filter (fun (sid, _, _) => matchesFilter pat sid)
  if jsonMode then
    let obj := SavedBaseline.toJsonObj { s with cases := keptCases, skippedCases := keptSkipped }
    IO.println <| (Json.mkObj [("command", Json.str "store"), ("action", Json.str "show"),
                               ("baseline", obj)]).pretty
    return
  let shaS := shortShaStr s.gitSha? s.gitDirty?
  let rtTag := match s.runtime? with | some r => s!" | runtime={r}" | none => ""
  let exTag :=
    if s.allExtras? == some true then " | extras=all"
    else match s.extras? with
      | some xs => if xs.isEmpty then " | extras=none" else s!" | extras={String.intercalate "," xs.toList}"
      | none    => ""
  let bTag := match s.benchmarkId? with | some b => s!" | bench={b}" | none => ""
  let hostTag := if s.os.isEmpty && s.arch.isEmpty then "" else s!", {s.os}/{s.arch}"
  IO.println s!"Saved Baseline '{s.name}' (git={shaS}{bTag}{rtTag}{exTag}{hostTag})"
  let rsPart := match s.runtimeSpec? with | some rs => s!"spec={rs}" | none => ""
  let fPart := match s.filter? with | some f => s!"filter={f}" | none => ""
  let aPart := if s.suiteArgs.isEmpty then "" else s!"args={fmtSuiteArgsSummary s.suiteArgs}"
  let eaPart := if s.extraArgs.isEmpty then "" else s!"extra_args={fmtSuiteArgsSummary s.extraArgs}"
  let eePart := if s.extraEnv.isEmpty then "" else s!"extra_env={fmtExtraEnvSummary s.extraEnv}"
  let iPart := match s.input? with | some inp => s!"input={inp}" | none => ""
  let cPart := match s.cmd? with | some c => s!"cmd={c}" | none => ""
  let tPart := match s.timingMode? with | some tm => s!"timing={tm}" | none => ""
  let metaParts := [rsPart, fPart, aPart, eaPart, eePart, iPart, cPart, tPart].filter (!·.isEmpty)
  if !metaParts.isEmpty then
    IO.println s!"  Workload: {String.intercalate " | " metaParts}"
  if let some v := s.verdict? then
    let rStr := match s.verdictReason? with | some r => s!" ({fmtVerdictReason r})" | none => ""
    let mStr := match s.metric? with | some m => if m != "wall" then s!" [metric: {m}]" else "" | none => ""
    IO.println s!"  Verdict:  {v}{rStr}{mStr}"
  if s.wallNs > 0 || s.peakMemBytes > 0 then
    let timeLbl := if s.timingMode? == some "steady_state" then "Steady-state" else "Wall"
    let wStr := if s.wallNs > 0 then fmtDurationNs s.wallNs else "n/a"
    let distPart :=
      if s.suiteMode then ""
      else
        let medP := match s.medianWallNs? with
          | some m => if m > 0 && m != s.wallNs then s!"median {fmtDurationNs m}" else ""
          | none   => ""
        let iqrP := match s.iqrWallNs? with
          | some q => if q > 0 then s!"IQR {fmtDurationNs q}" else ""
          | none   => ""
        let dp := [medP, iqrP].filter (!·.isEmpty)
        if dp.isEmpty then "" else s!" ({String.intercalate ", " dp})"
    let rStr := if s.peakMemBytes > 0 then fmtBytes s.peakMemBytes else "n/a"
    let ipcPart := match s.ipcX100? with | some ipc => s!" | IPC {fmtFixed2 ipc}" | none => ""
    let pPart := match s.pCoreShareBps? with | some p => s!" | P-core {fmtFixed2 p}%" | none => ""
    IO.println s!"  {timeLbl}: {wStr}{distPart} | Peak RSS: {rStr}{ipcPart}{pPart}"
    let instPart := match s.instructions? with | some n => s!"{fmtCountShort n} inst" | none => ""
    let cycPart := match s.cycles? with | some n => s!"{fmtCountShort n} cyc" | none => ""
    let cpuParts := [instPart, cycPart].filter (!·.isEmpty)
    if !cpuParts.isEmpty then
      IO.println s!"  CPU:  {String.intercalate ", " cpuParts}"
    if let some osLine := fmtSingleRusageLine? s.minorFaults? s.majorFaults? s.volCtxSwitches? s.involCtxSwitches? then
      IO.println s!"  OS:   {osLine}"
  if s.suiteMode then
    let sorted := keptCases.qsort (fun a b => a.perIterNs > b.perIterNs)
    IO.println s!"  Suite Cases ({sorted.size} active, slowest per-iter first):"
    if sorted.isEmpty then
      IO.println "    (none)"
    else
      for c in sorted do
        let medTag := match c.medianPerIterNs? with
          | some m => if m != c.perIterNs then s!", median={fmtDurationNs m}/iter" else ""
          | none   => ""
        IO.println s!"    {c.id}: {fmtDurationNs c.perIterNs}/iter (iters={c.iters}{medTag})"
        if let some d := c.diagnostics? then
          IO.println s!"      diag: {fmtDiagnosticsInline d (verbose := false)}"
    printSkippedCases keptSkipped (verbose := true)

public def printBaselineDiff (rep : BaselineDiffReport) (verbose jsonMode : Bool) : IO Unit := do
  if jsonMode then
    let casesJson := rep.cases.map fun c =>
      Json.mkObj ([
        ("id", Json.str c.id), ("group", Json.str c.group),
        ("base_ns_per_iter", toJson c.baseNs), ("cand_ns_per_iter", toJson c.candNs),
        ("factor", jsonFloat c.factor), ("delta_bps", toJson c.deltaBps)
      ] ++ diagnosticsPairJsonFields c.baseDiagnostics? c.candDiagnostics?)
    let mut fields : List (String × Json) := [
      ("command", Json.str "store"), ("action", Json.str "diff"),
      ("offline_snapshot_diff", Json.bool true),
      ("base_name", Json.str rep.baseSnap.name), ("cand_name", Json.str rep.candSnap.name),
      ("suite_mode", Json.bool rep.suiteMode),
      ("base_wall_ns", toJson rep.baseWallNs), ("cand_wall_ns", toJson rep.candWallNs),
      ("wall_factor", jsonFloat rep.wallFactor), ("wall_delta_bps", toJson rep.wallDeltaBps),
      ("base_peak_mem_bytes", toJson rep.baseSnap.peakMemBytes),
      ("cand_peak_mem_bytes", toJson rep.candSnap.peakMemBytes),
      ("mem_delta_bps", toJson rep.memDeltaBps)
    ] ++ pairTelemetryJsonFields
      rep.baseSnap.userNs? rep.candSnap.userNs? rep.baseSnap.sysNs? rep.candSnap.sysNs?
      rep.baseSnap.instructions? rep.candSnap.instructions? rep.baseSnap.cycles? rep.candSnap.cycles?
      rep.baseSnap.ipcX100? rep.candSnap.ipcX100?
      rep.baseSnap.minorFaults? rep.candSnap.minorFaults? rep.baseSnap.majorFaults? rep.candSnap.majorFaults?
      rep.baseSnap.volCtxSwitches? rep.candSnap.volCtxSwitches? rep.baseSnap.involCtxSwitches? rep.candSnap.involCtxSwitches?
    if let some gm := rep.overallGeoFactor then
      let geoDelta :=
        if rep.geoCount == 1 && rep.cases.size == 1 then rep.cases[0]!.deltaBps
        else factorToDeltaBps gm
      fields := fields ++ [("overall_geo_mean_factor", jsonFloat gm),
                           ("overall_geo_mean_delta_bps", toJson geoDelta)]
    if rep.suiteMode then
      fields := fields ++ [
        ("matched_cases", toJson rep.cases.size),
        ("groups", Json.arr (rep.groups.map suiteGroupToJson)),
        ("cases", Json.arr casesJson)
      ]
    if !rep.onlyInBase.isEmpty then
      fields := fields ++ [("only_in_base", Json.arr (rep.onlyInBase.map Json.str))]
    if !rep.onlyInCand.isEmpty then
      fields := fields ++ [("only_in_cand", Json.arr (rep.onlyInCand.map Json.str))]
    if !rep.warnings.isEmpty then
      fields := fields ++ [("warnings", Json.arr (rep.warnings.map Json.str))]
    IO.println <| (Json.mkObj fields).pretty
    return
  let bSha := shortShaStr rep.baseSnap.gitSha? rep.baseSnap.gitDirty?
  let cSha := shortShaStr rep.candSnap.gitSha? rep.candSnap.gitDirty?
  IO.println s!"Offline Snapshot Diff: '{rep.baseSnap.name}' ({bSha}) -> '{rep.candSnap.name}' ({cSha}) [not an interleaved A/B certification]"
  for w in rep.warnings do
    IO.println s!"  Warning: {w}"
  let bothSteady :=
    rep.baseSnap.timingMode? == some "steady_state" &&
    rep.candSnap.timingMode? == some "steady_state"
  let printFootTelemetry (lblW : Nat) : IO Unit := do
    if rep.baseSnap.peakMemBytes > 0 || rep.candSnap.peakMemBytes > 0 then
      IO.println s!"  {padRight "Peak RSS:" lblW} {fmtBytes rep.baseSnap.peakMemBytes} -> {fmtBytes rep.candSnap.peakMemBytes} ({fmtPeakRssDelta rep.baseSnap.peakMemBytes rep.memDeltaBps})"
    if let some cpuLine := fmtPairCpuLine? rep.baseSnap.instructions? rep.candSnap.instructions? rep.baseSnap.cycles? rep.candSnap.cycles? rep.baseSnap.ipcX100? rep.candSnap.ipcX100? then
      IO.println s!"  {padRight "CPU:" lblW} {cpuLine}"
    if let some osLine := fmtPairRusageLine? rep.baseSnap.minorFaults? rep.candSnap.minorFaults? rep.baseSnap.majorFaults? rep.candSnap.majorFaults? rep.baseSnap.volCtxSwitches? rep.candSnap.volCtxSwitches? rep.baseSnap.involCtxSwitches? rep.candSnap.involCtxSwitches? then
      IO.println s!"  {padRight "OS:" lblW} {osLine}"
  if !rep.suiteMode then
    let lblW := if bothSteady then 13 else 9
    let timeLbl := padRight (if bothSteady then "Steady-state:" else "Wall:") lblW
    IO.println s!"  {timeLbl} {fmtDurationNs rep.baseWallNs} -> {fmtDurationNs rep.candWallNs} ({fmtTimeDeltaWithFactor rep.baseWallNs rep.wallDeltaBps rep.wallFactor})"
    printFootTelemetry lblW
  else
    if rep.cases.size == 1 then
      let c := rep.cases[0]!
      IO.println s!"  Case: {c.id}: {fmtDurationNs c.baseNs} -> {fmtDurationNs c.candNs}/iter ({fmtTimeDeltaWithFactor c.baseNs c.deltaBps c.factor})"
    else
      if let some gm := rep.overallGeoFactor then
        let rangeS := match rep.minFactor, rep.maxFactor with
          | some lo, some hi => if rep.geoCount > 1 then s!" {fmtDeltaRange lo hi}" else ""
          | _, _             => ""
        IO.println s!"  Suite geomean (n={rep.geoCount}): {fmtDeltaParenFactor (factorToDeltaBps gm) gm}{rangeS}"
      printGroupRollups rep.groups
      let shifts := (rep.cases.filter fun c => c.baseNs > 0 && c.deltaBps.natAbs >= 300).qsort
        (fun a b => a.deltaBps.natAbs > b.deltaBps.natAbs)
      printHighlightBucket s!"Largest shifts (top {min 10 shifts.size} of {shifts.size} >=3%):" shifts fun c =>
        s!"    {c.id}: {fmtDurationNs c.baseNs} -> {fmtDurationNs c.candNs}/iter ({fmtTimeDeltaWithFactor c.baseNs c.deltaBps c.factor})"
    if verbose && rep.cases.size > 1 then
      let rows : Array CaseTableRow := rep.cases.map fun c =>
        { id := c.id
          baseStr := fmtDurationNs c.baseNs
          candStr := fmtDurationNs c.candNs
          deltaStr := fmtTimeDeltaBps c.baseNs c.deltaBps c.factor
          facStr := fmtFactor c.factor }
      printCaseTable s!"All matched cases ({rep.cases.size}, per-iter):" rows (showMedians := false) (showCerts := false)
    printDiagnosticsChanges (rep.cases.map fun c => (c.id, diffDiagnostics c.baseDiagnostics? c.candDiagnostics?)) verbose
    if !rep.onlyInBase.isEmpty then
      IO.println s!"  Only in '{rep.baseSnap.name}' ({rep.onlyInBase.size}): {fmtTruncatedList rep.onlyInBase 5}"
    if !rep.onlyInCand.isEmpty then
      IO.println s!"  Only in '{rep.candSnap.name}' ({rep.onlyInCand.size}): {fmtTruncatedList rep.onlyInCand 5}"
    printFootTelemetry 9

end Melpomene.Store
