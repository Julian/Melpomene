import Lake.Toml

namespace Melpomene.Config

open Lean Lake.Toml

structure BenchmarkSpec where
  id             : String
  command        : String
  scales         : List String := []
  runtimes       : List String := []
  jit            : Option Bool := none
  suite          : Bool := false
  timeoutSeconds : Option Nat := none
  env            : List (String × String) := []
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
  | .float _ f   =>
    if !f.isNaN && !f.isInf && f >= 0.0 && f <= 1.0e14 then some (f * 100.0 + 0.5).toUInt64.toNat else none
  | .integer _ n => if n >= 0 then some (n.toNat * 100) else none
  | _            => none

private def checkAllowedKeys (fileName ctx : String) (tbl : Table) (allowed : List String) :
    Except String Unit := do
  for (rawKey, _) in tbl.items do
    let k := match rawKey with
      | .str .anonymous s => s
      | other             => toString other
    if !allowed.contains k then
      throw s!"{fileName}: unknown key '{k}' in {ctx} (allowed: {String.intercalate ", " allowed})"

private def parseStrListStrict (fileName fieldName : String) (v : Value) : Except String (List String) := do
  let .array _ xs := v
    | throw s!"{fileName}: '{fieldName}' must be an array of strings"
  let mut out : Array String := Array.mkEmpty xs.size
  for x in xs do
    let some s := asStr? x
      | throw s!"{fileName}: '{fieldName}' elements must be strings"
    let trimmed := s.trimAscii.toString
    if trimmed.isEmpty then
      throw s!"{fileName}: '{fieldName}' cannot contain empty strings"
    out := out.push trimmed
  return out.toList

private def parseScaleListStrict (fileName fieldName : String) (v : Value) : Except String (List String) := do
  let .array _ xs := v
    | throw s!"{fileName}: '{fieldName}' must be an array of strings or non-negative integers"
  let mut out : Array String := Array.mkEmpty xs.size
  for x in xs do
    match x with
    | .string _ s  =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then
        throw s!"{fileName}: '{fieldName}' cannot contain empty strings"
      out := out.push trimmed
    | .integer _ n =>
      if n >= 0 then out := out.push (toString n)
      else throw s!"{fileName}: '{fieldName}' integers must be non-negative"
    | _ => throw s!"{fileName}: '{fieldName}' elements must be strings or non-negative integers"
  return out.toList

private def parseBpsField (fileName fieldName : String) (tbl : Table) (key : String) (default : Nat) :
    Except String Nat := do
  match tblGet tbl key with
  | none   => return default
  | some v =>
    match asBps? v with
    | some bps => return bps
    | none     => throw s!"{fileName}: '{fieldName}.{key}' must be a non-negative number"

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
    if let .error e := checkAllowedKeys fileName "top-level config" t
        ["build_cmd", "share_caches", "owned_prefixes", "runtimes", "env", "objectives", "benchmarks", "verify"] then
      return .error e
    let buildCmd ← match tblGet t "build_cmd" with
      | none                   => pure defaultBuild
      | some (.string _ s)     => pure (if s.trimAscii.toString.isEmpty then none else some s)
      | some (.boolean _ false) => pure none
      | some _                 => return .error s!"{fileName}: 'build_cmd' must be a string or false"
    let shareCaches ← match tblGet t "share_caches" with
      | none                => pure true
      | some (.boolean _ b) => pure b
      | some _              => return .error s!"{fileName}: 'share_caches' must be a boolean"
    let owned ← match tblGet t "owned_prefixes" with
      | none   => pure ([] : List String)
      | some v =>
        match parseStrListStrict fileName "owned_prefixes" v with
        | .ok xs   => pure xs
        | .error e => return .error e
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
    let (ropeBps, regBps, floorBps, maxMemBps, blocks) ← match tblGet t "objectives" with
      | none => pure (100, 200, defaultFloorBps, 2500, 32)
      | some ov =>
        let some objTbl := asTable? ov
          | return .error s!"{fileName}: 'objectives' must be a table"
        if let .error e := checkAllowedKeys fileName "[objectives]" objTbl
            ["rope_percent", "max_regression_percent", "layout_floor_percent", "max_memory_regression_pct", "blocks"] then
          return .error e
        let rope ← match parseBpsField fileName "objectives" objTbl "rope_percent" 100 with
          | .ok x => pure x | .error e => return .error e
        let reg ← match parseBpsField fileName "objectives" objTbl "max_regression_percent" 200 with
          | .ok x => pure x | .error e => return .error e
        let flr ← match parseBpsField fileName "objectives" objTbl "layout_floor_percent" defaultFloorBps with
          | .ok x => pure x | .error e => return .error e
        let mem ← match parseBpsField fileName "objectives" objTbl "max_memory_regression_pct" 2500 with
          | .ok x => pure x | .error e => return .error e
        let blks ← match tblGet objTbl "blocks" with
          | none => pure 32
          | some bv =>
            match asNat? bv with
            | some n =>
              if n > 0 then pure n
              else return .error s!"{fileName}: 'objectives.blocks' must be a positive integer"
            | none => return .error s!"{fileName}: 'objectives.blocks' must be a positive integer"
        pure (rope, reg, flr, mem, blks)
    let mut benches : Array BenchmarkSpec := #[]
    match tblGet t "benchmarks" with
    | none => pure ()
    | some (.array _ xs) =>
      for v in xs do
        let some bt := asTable? v
          | return .error s!"{fileName}: each [[benchmarks]] entry must be a table"
        if let .error e := checkAllowedKeys fileName "[[benchmarks]]" bt
            ["id", "command", "scales", "runtimes", "jit", "suite", "timeout_seconds", "env"] then
          return .error e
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
        let scales ← match tblGet bt "scales" with
          | none => pure ([] : List String)
          | some sv =>
            match parseScaleListStrict fileName s!"benchmarks.{id}.scales" sv with
            | .ok xs   => pure xs
            | .error e => return .error e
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
        let suite ← match tblGet bt "suite" with
          | none                => pure false
          | some (.boolean _ b) => pure b
          | some _              => return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'suite' must be a boolean"
        let timeoutSeconds ← match tblGet bt "timeout_seconds" with
          | none => pure none
          | some tv =>
            match asNat? tv with
            | some n =>
              if n > 0 then pure (some n)
              else return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'timeout_seconds' must be a positive integer"
            | none => return .error s!"{fileName}: [[benchmarks]] entry '{id}' 'timeout_seconds' must be a positive integer"
        let bEnv ← match tblGet bt "env" with
          | none => pure ([] : List (String × String))
          | some ev =>
            match parseStringTable fileName s!"benchmarks.{id}.env" ev (allowEmptyVal := true) (isEnv := true) with
            | .ok xs   => pure xs
            | .error e => return .error e
        benches := benches.push { id, command := cmd, scales, runtimes, jit, suite, timeoutSeconds, env := bEnv }
    | some _ => return .error s!"{fileName}: 'benchmarks' must be an array of tables"
    let mut verifies : Array VerifySpec := #[]
    match tblGet t "verify" with
    | none => pure ()
    | some (.array _ vxs) =>
      for vv in vxs do
        let some vt := asTable? vv
          | return .error s!"{fileName}: each [[verify]] entry must be a table"
        if let .error e := checkAllowedKeys fileName "[[verify]]" vt
            ["name", "command", "timeout_seconds", "env"] then
          return .error e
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
