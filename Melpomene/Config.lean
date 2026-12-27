import Lake.Toml

namespace Melpomene.Config

open Lean Lake.Toml

structure BenchmarkSpec where
  id      : String
  command : String
  scales  : List String := []
  deriving Repr, BEq

structure Config where
  language       : String := "unknown"
  buildCmd       : Option String := none
  ownedPrefixes  : List String := []
  benchmarks     : List BenchmarkSpec := []
  ropeBps        : Nat := 100
  regBps         : Nat := 200
  layoutFloorBps : Nat := 0
  maxMemRegBps   : Nat := 2500
  blocks         : Nat := 32
  deriving Repr, BEq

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

private def asTable? : Value → Option Table
  | .table _ t => some t | _ => none

def detectLanguage (dir : String := ".") : IO (String × Option String × Nat) := do
  let ex (rel : String) : IO Bool := System.FilePath.pathExists ⟨s!"{dir}/{rel}"⟩
  if (← ex "lakefile.lean") || (← ex "lakefile.toml") then return ("lean4", some "lake build", 300)
  else if ← ex "Cargo.toml" then return ("rust", some "cargo build --release", 300)
  else if ← ex "go.mod" then return ("go", some "go build ./...", 300)
  else if (← ex "pyproject.toml") || (← ex "setup.py") then return ("python", none, 0)
  else if ← ex "Makefile" then return ("c", some "make", 300)
  else if ← ex "package.json" then return ("typescript", none, 0)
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
    let buildCmd := (tblGet t "build_cmd" >>= asStr?).orElse fun _ => defaultBuild
    let owned := (tblGet t "owned_prefixes").map asStrList |>.getD []
    let objTbl := tblGet t "objectives" >>= asTable?
    let ropeBps := (objTbl >>= (tblGet · "rope_percent") >>= asBps?).getD 100
    let regBps := (objTbl >>= (tblGet · "max_regression_percent") >>= asBps?).getD 200
    let floorBps := (objTbl >>= (tblGet · "layout_floor_percent") >>= asBps?).getD defaultFloorBps
    let maxMemBps := (objTbl >>= (tblGet · "max_memory_regression_pct") >>= asBps?).getD 2500
    let blocks := (objTbl >>= (tblGet · "blocks") >>= asNat?).getD 32
    let benches : List BenchmarkSpec := match tblGet t "benchmarks" with
      | some (.array _ xs) =>
        xs.toList.filterMap fun v => do
          let bt ← asTable? v
          let id ← tblGet bt "id" >>= asStr?
          let cmd ← tblGet bt "command" >>= asStr?
          let scales := (tblGet bt "scales").map asStrList |>.getD []
          pure { id, command := cmd, scales }
      | _ => []
    return .ok {
      language := defaultLang
      buildCmd
      ownedPrefixes := owned
      benchmarks := benches
      ropeBps, regBps, layoutFloorBps := floorBps, maxMemRegBps := maxMemBps, blocks
    }

def loadConfig (pathOpt : Option String := none) (dir : String := ".") : IO (Except String Config) := do
  let (lang, buildCmd, floorBps) ← detectLanguage dir
  let path := pathOpt.getD s!"{dir}/melpomene.toml"
  if ← System.FilePath.pathExists ⟨path⟩ then
    let text ← try IO.FS.readFile ⟨path⟩
      catch e => return .error s!"failed to read config '{path}': {e}"
    parseTomlString text path floorBps lang buildCmd
  else if pathOpt.isSome then
    return .error s!"config file not found: {path}"
  else
    return .ok { language := lang, buildCmd, layoutFloorBps := floorBps }

end Melpomene.Config
