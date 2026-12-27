import Lake.Toml

namespace Melpomene.Config

open Lean Lake.Toml

structure BenchmarkSpec where
  id       : String
  command  : String
  scales   : List String := []
  runtimes : List String := []
  jit      : Option Bool := none
  env      : List (String × String) := []
  deriving Repr, BEq

structure VerifySpec where
  name           : Option String := none
  command        : String
  timeoutSeconds : Option Nat := none
  env            : List (String × String) := []
  deriving Repr, BEq

/-- True when a runtime name/path refers to a JIT runtime (e.g. `pypy3`, `graalpy`, `node`,
    `java`, `luajit`, `julia`, `rpylean`), requiring a higher minimum block count (`≥ 32`)
    to stabilize across-invocation JIT variance. -/
def runtimeLooksLikeJit (rt : String) : Bool :=
  let trimmed := rt.trimAscii.toString
  let base := ((System.FilePath.mk trimmed).fileName.getD trimmed).toLower
  let hasVerOrExact (pfx : String) : Bool :=
    base == pfx ||
    (base.startsWith pfx &&
      match (base.drop pfx.length).front? with
      | some c => c.isDigit || c == '.' || c == '-'
      | none   => false)
  base.startsWith "pypy" || base.startsWith "graalpy" || base.startsWith "jython" ||
  base == "nodejs" || hasVerOrExact "node" || base == "bun" || base == "deno" ||
  hasVerOrExact "java" || hasVerOrExact "luajit" || hasVerOrExact "julia" ||
  base.startsWith "rpylean"

def BenchmarkSpec.isJitFor (b : BenchmarkSpec) (rt? : Option String := none) : Bool :=
  match b.jit with
  | some j => j
  | none   =>
    match rt? with
    | some rt => runtimeLooksLikeJit rt
    | none    =>
      let exe := (b.command.trimAsciiStart.toString.splitOn " ").headD ""
      runtimeLooksLikeJit exe

structure Config where
  language       : String := "unknown"
  buildCmd       : Option String := none
  shareCaches    : Bool := true
  ownedPrefixes  : List String := []
  runtimeAliases : List (String × String) := []
  env            : List (String × String) := []
  benchmarks     : List BenchmarkSpec := []
  verify         : List VerifySpec := []
  ropeBps        : Nat := 100
  regBps         : Nat := 200
  layoutFloorBps : Nat := 0
  maxMemRegBps   : Nat := 2500
  blocks         : Nat := 32
  deriving Repr, BEq

def Config.lookupRuntimeAlias (cfg : Config) (name : String) : Option String :=
  cfg.runtimeAliases.find? (·.1 == name) |>.map Prod.snd

private def tblGet (t : Table) (k : String) : Option Value :=
  t.find? (Name.mkSimple k)

private def asStr? : Value → Option String
  | .string _ s => some s | _ => none

private def asNat? : Value → Option Nat
  | .integer _ n => if n >= 0 then some n.toNat else none | _ => none

private def asBps? : Value → Option Nat
  | .float _ f   => if !f.isNaN && !f.isInf && f >= 0.0 then some (f * 100.0 + 0.5).toUInt64.toNat else none
  | .integer _ n => if n >= 0 then some (n.toNat * 100) else none
  | _            => none

private def asStrList (v : Value) : List String :=
  match v with
  | .array _ xs => xs.toList.filterMap asStr?
  | _           => []

private def asScaleList (v : Value) : List String :=
  match v with
  | .array _ xs =>
    xs.toList.filterMap fun
      | .string _ s  => some s
      | .integer _ n => if n >= 0 then some (toString n) else none
      | _            => none
  | _ => []

private def asTable? : Value → Option Table
  | .table _ t => some t | _ => none

private def parseStringTable (fileName sectionName : String) (v : Value)
    (allowEmptyVal : Bool := true) (isEnv : Bool := false) :
    Except String (List (String × String)) := do
  let some tbl := asTable? v
    | throw s!"{fileName}: '{sectionName}' must be a table of strings"
  let mut out : Array (String × String) := Array.mkEmpty tbl.items.size
  for (rawKey, val) in tbl.items do
    let keyStr ← match rawKey with
      | .str .anonymous s => pure s
      | _                 => throw s!"{fileName}: '{sectionName}' keys must be simple strings (quote keys containing dots)"
    let k := keyStr.trimAscii.toString
    if k.isEmpty then
      throw s!"{fileName}: '{sectionName}' keys must be non-empty"
    if k.contains '\x00' then
      throw s!"{fileName}: '{sectionName}' key '{k}' cannot contain NUL"
    if isEnv && k.contains '=' then
      throw s!"{fileName}: '{sectionName}' key '{k}' cannot contain '='"
    if out.any (·.1 == k) then
      throw s!"{fileName}: '{sectionName}' has duplicate key '{k}'"
    let s ← match val with
      | .string _ str => pure str
      | .table _ _    => throw s!"{fileName}: '{sectionName}.{k}' must be a string (quote keys containing dots)"
      | _             => throw s!"{fileName}: '{sectionName}.{k}' must be a string"
    if s.contains '\x00' then
      throw s!"{fileName}: '{sectionName}.{k}' cannot contain NUL"
    let storedVal := if allowEmptyVal then s else s.trimAscii.toString
    if !allowEmptyVal && storedVal.isEmpty then
      throw s!"{fileName}: '{sectionName}.{k}' must be a non-empty string"
    out := out.push (k, storedVal)
  return out.toList

private def normDir (dir : String) : System.FilePath :=
  if dir.isEmpty then ⟨"."⟩ else ⟨dir⟩

def detectLanguage (dir : String := ".") : IO (String × Option String × Nat) := do
  let base := normDir dir
  let ex (rel : String) : IO Bool := (base / rel).pathExists
  if (← ex "lakefile.lean") || (← ex "lakefile.toml") then return ("lean4", some "lake build", 300)
  else if ← ex "Cargo.toml" then return ("rust", some "cargo build --release", 300)
  else if ← ex "go.mod" then return ("go", some "go build ./...", 300)
  else if (← ex "pyproject.toml") || (← ex "setup.py") then return ("python", none, 0)
  else if ← ex "package.json" then return ("typescript", none, 0)
  else if ← ex "Makefile" then return ("c", some "make", 300)
  else return ("unknown", none, 0)

def parseTomlString (input : String) (fileName : String := "melpomene.toml")
    (defaultFloorBps : Nat := 0) (defaultLang : String := "unknown")
    (defaultBuild : Option String := none) : IO (Except String Config) := do
  let ictx := Parser.mkInputContext input fileName
  match ← (loadToml ictx).toBaseIO with
  | .error log =>
    let msgs ← log.toList.mapM (·.toString)
    return .error (String.intercalate "; " msgs)
  | .ok t =>
    let buildCmd ← match tblGet t "build_cmd" with
      | none                   => pure defaultBuild
      | some (.string _ s)     => pure (if s.trimAscii.toString.isEmpty then none else some s)
      | some (.boolean _ false) => pure none
      | some _                 => return .error s!"{fileName}: 'build_cmd' must be a string or false"
    let shareCaches ← match tblGet t "share_caches" with
      | none                => pure true
      | some (.boolean _ b) => pure b
      | some _              => return .error s!"{fileName}: 'share_caches' must be a boolean"
    let owned := (tblGet t "owned_prefixes").map asStrList |>.getD []
    let runtimeAliases ← match tblGet t "runtimes" with
      | none => pure ([] : List (String × String))
      | some rv =>
        match parseStringTable fileName "runtimes" rv (allowEmptyVal := false) with
        | .ok xs   => pure xs
        | .error e => return .error e
    let globalEnv ← match tblGet t "env" with
      | none => pure ([] : List (String × String))
      | some ev =>
        match parseStringTable fileName "env" ev (allowEmptyVal := true) (isEnv := true) with
        | .ok xs   => pure xs
        | .error e => return .error e
    let objTbl := tblGet t "objectives" >>= asTable?
    let ropeBps := (objTbl >>= (tblGet · "rope_percent") >>= asBps?).getD 100
    let regBps := (objTbl >>= (tblGet · "max_regression_percent") >>= asBps?).getD 200
    let floorBps := (objTbl >>= (tblGet · "layout_floor_percent") >>= asBps?).getD defaultFloorBps
    let maxMemBps := (objTbl >>= (tblGet · "max_memory_regression_pct") >>= asBps?).getD 2500
    let blocks := (objTbl >>= (tblGet · "blocks") >>= asNat?).getD 32
    let mut benches : Array BenchmarkSpec := #[]
    match tblGet t "benchmarks" with
    | none => pure ()
    | some (.array _ xs) =>
      for v in xs do
        let some bt := asTable? v
          | return .error s!"{fileName}: each [[benchmarks]] entry must be a table"
        let some rawId := tblGet bt "id" >>= asStr?
          | return .error s!"{fileName}: [[benchmarks]] entry missing string 'id'"
        let id := rawId.trimAscii.toString
        if id.isEmpty then
          return .error s!"{fileName}: [[benchmarks]] entry 'id' must be non-empty"
        if benches.any (·.id == id) then
          return .error s!"{fileName}: duplicate [[benchmarks]] id '{id}'"
        let some cmd := tblGet bt "command" >>= asStr?
          | return .error s!"{fileName}: [[benchmarks]] entry '{id}' missing string 'command'"
        if cmd.trimAscii.toString.isEmpty then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'command' must be non-empty"
        let scales := (tblGet bt "scales").map asScaleList |>.getD []
        let runtimes ← match tblGet bt "runtimes" with
          | none => pure ([] : List String)
          | some (.array _ rxs) =>
            let mut rts : Array String := Array.mkEmpty rxs.size
            for rv in rxs do
              let some rs := asStr? rv
                | return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' elements must be strings"
              let trimmed := rs.trimAscii.toString
              if trimmed.isEmpty then
                return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' cannot contain empty strings"
              if rts.any (· == trimmed) then
                return .error s!"{fileName}: [[benchmarks]] entry '{id}' has duplicate runtime '{trimmed}'"
              rts := rts.push trimmed
            pure rts.toList
          | some _ =>
            return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'runtimes' must be an array of strings"
        if !runtimes.isEmpty && !cmd.contains "{runtime}" then
          return .error s!"{fileName}: [[benchmarks]] entry '{id}' sets 'runtimes' but 'command' does not contain '\{runtime}'"
        let jit ← match tblGet bt "jit" with
          | none                => pure none
          | some (.boolean _ b) => pure (some b)
          | some _              => return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'jit' must be a boolean"
        let bEnv ← match tblGet bt "env" with
          | none => pure ([] : List (String × String))
          | some ev =>
            match parseStringTable fileName s!"benchmarks.{id}.env" ev (allowEmptyVal := true) (isEnv := true) with
            | .ok xs   => pure xs
            | .error e => return .error e
        benches := benches.push { id, command := cmd, scales, runtimes, jit, env := bEnv }
    | some _ => return .error s!"{fileName}: 'benchmarks' must be an array of tables"
    let mut verifies : Array VerifySpec := #[]
    match tblGet t "verify" with
    | none => pure ()
    | some (.array _ vxs) =>
      for vv in vxs do
        let some vt := asTable? vv
          | return .error s!"{fileName}: each [[verify]] entry must be a table"
        let some vcmd := tblGet vt "command" >>= asStr?
          | return .error s!"{fileName}: [[verify]] entry missing string 'command'"
        if vcmd.trimAscii.toString.isEmpty then
          return .error s!"{fileName}: [[verify]] entry 'command' must be non-empty"
        if vcmd.contains "{input}" then
          return .error s!"{fileName}: [[verify]] entry 'command' cannot contain '\{input}'"
        let vname ← match tblGet vt "name" with
          | none => pure none
          | some (.string _ s) => pure (if s.trimAscii.toString.isEmpty then none else some s.trimAscii.toString)
          | some _ => return .error s!"{fileName}: [[verify]] entry 'name' must be a string"
        let timeoutSeconds ← match tblGet vt "timeout_seconds" with
          | none => pure none
          | some (.integer _ n) =>
            if n > 0 then pure (some n.toNat)
            else return .error s!"{fileName}: [[verify]] entry 'timeout_seconds' must be a positive integer"
          | some _ => return .error s!"{fileName}: [[verify]] entry 'timeout_seconds' must be a positive integer"
        let vEnv ← match tblGet vt "env" with
          | none => pure ([] : List (String × String))
          | some ev =>
            match parseStringTable fileName s!"verify.{vname.getD vcmd}.env" ev (allowEmptyVal := true) (isEnv := true) with
            | .ok xs   => pure xs
            | .error e => return .error e
        verifies := verifies.push { name := vname, command := vcmd, timeoutSeconds, env := vEnv }
    | some _ => return .error s!"{fileName}: 'verify' must be an array of tables"
    return .ok {
      language := defaultLang
      buildCmd
      shareCaches
      ownedPrefixes := owned
      runtimeAliases
      env := globalEnv
      benchmarks := benches.toList
      verify := verifies.toList
      ropeBps, regBps, layoutFloorBps := floorBps, maxMemRegBps := maxMemBps, blocks
    }

def loadConfig (pathOpt : Option String := none) (dir : String := ".") : IO (Except String Config) := do
  let base := normDir dir
  let (lang, buildCmd, floorBps) ← detectLanguage base.toString
  let path : System.FilePath := match pathOpt with
    | some p => ⟨p⟩
    | none   => base / "melpomene.toml"
  if ← path.pathExists then
    let text ← try IO.FS.readFile path
      catch e => return .error s!"failed to read config '{path}': {e}"
    parseTomlString text path.toString floorBps lang buildCmd
  else if pathOpt.isSome then
    return .error s!"config file not found: {path}"
  else
    return .ok { language := lang, buildCmd, layoutFloorBps := floorBps }

end Melpomene.Config
