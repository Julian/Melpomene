import Lean.Data.Json

/-!
Zero-dependency Melpomene Worker Protocol v1 adapter for Lean 4.

Compose cases and invoke `MelSuite.runMain` from your benchmark executable's `main`:
```lean
import MelSuite

def main : IO Unit :=
  MelSuite.runMain #[
    MelSuite.case "fib" (do pure { parity? := some "55" })
  ]
```

Hygiene note: Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs inside
benchmark cases to stderr (`IO.eprintln`) rather than stdout (`IO.println`).
-/
namespace MelSuite

open Lean

structure RunOut where
  parity?      : Option String := none
  extraInfo?   : Option Json := none
  diagnostics? : Option Json := none
  deriving Inhabited

structure CaseOpts where
  group?       : Option String := none
  cold         : Bool := false
  iters?       : Option Nat := none
  minIters?    : Option Nat := none
  maxIters?    : Option Nat := none
  warmupIters? : Option Nat := none
  maxWarmupMs? : Option Nat := none
  rounds?      : Option Nat := none
  targetMs?    : Option Nat := none
  extraInfo?   : Option Json := none
  diagnostics? : Option Json := none

structure CaseSpec where
  id       : String
  opts     : CaseOpts := {}
  skipped? : Option String := none
  run      : IO RunOut := pure {}

def case (id : String) (run : IO RunOut) (opts : CaseOpts := {}) : CaseSpec :=
  { id, opts, skipped? := none, run }

def skip (id : String) (reason : String := "skipped") (opts : CaseOpts := {}) : CaseSpec :=
  { id, opts, skipped? := some reason }

private def defaultGroup (id : String) : String :=
  let trySplit (sep : String) (cur : String) : String :=
    match cur.splitOn sep with
    | pfx :: _ :: _ => if pfx.isEmpty then cur else pfx
    | _             => cur
  trySplit "::" (trySplit "[" id)

private def caseMetaJson (c : CaseSpec) : Json :=
  let grp := c.opts.group?.getD (defaultGroup c.id)
  let fs : List (String × Json) :=
    [("id", Json.str c.id), ("group", Json.str grp)] ++
    (match c.skipped? with | some r => [("skipped", Json.str r)] | none => []) ++
    (if c.opts.cold then [("cold", Json.bool true)] else []) ++
    (match c.opts.iters? with | some n => [("iters", toJson n)] | none => []) ++
    (match c.opts.minIters? with | some n => [("min_iters", toJson n)] | none => []) ++
    (match c.opts.maxIters? with | some n => [("max_iters", toJson n)] | none => []) ++
    (match c.opts.warmupIters? with | some n => [("warmup_iters", toJson n)] | none => []) ++
    (match c.opts.maxWarmupMs? with | some n => [("max_warmup_ms", toJson n)] | none => []) ++
    (match c.opts.rounds? with | some n => [("rounds", toJson n)] | none => []) ++
    (match c.opts.targetMs? with | some n => [("target_ms", toJson n)] | none => []) ++
    (match c.opts.extraInfo? with | some v => [("extra_info", v)] | none => []) ++
    (match c.opts.diagnostics? with | some v => [("diagnostics", v)] | none => [])
  Json.mkObj fs

def runMain (cases : Array CaseSpec) : IO Unit := do
  let mut seen : Array String := Array.mkEmpty cases.size
  for c in cases do
    if seen.contains c.id then
      throw <| IO.userError s!"MelSuite: duplicate suite case id '{c.id}'"
    seen := seen.push c.id
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat do
    let raw ← stdin.getLine
    if raw.isEmpty then break
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let req ← match Json.parse line with
      | .ok j    => pure j
      | .error e => throw <| IO.userError s!"MelSuite: invalid JSON request: {e}"
    let cmd := (req.getObjValAs? String "cmd").toOption.getD ""
    match cmd with
    | "init" =>
      let reply := Json.mkObj [
        ("protocol", toJson (1 : Nat)),
        ("cases", Json.arr (cases.map caseMetaJson))
      ]
      stdout.putStrLn reply.compress
      stdout.flush
    | "run" =>
      let some idx := (req.getObjValAs? Nat "idx").toOption
        | throw <| IO.userError "MelSuite: missing 'idx'"
      let some iters := (req.getObjValAs? Nat "iters").toOption
        | throw <| IO.userError "MelSuite: missing 'iters'"
      if iters == 0 then
        throw <| IO.userError "MelSuite: 'iters' must be >= 1"
      let some c := cases[idx]?
        | throw <| IO.userError s!"MelSuite: case idx {idx} out of bounds"
      if c.skipped?.isSome then
        throw <| IO.userError s!"MelSuite: cannot run skipped case '{c.id}'"
      let t0 ← IO.monoNanosNow
      let mut last : RunOut := {}
      for _ in [0:iters] do
        last ← c.run
      let t1 ← IO.monoNanosNow
      let totalNs := t1 - t0
      let rep := Json.mkObj (
        [("iters", toJson iters), ("total_ns", toJson totalNs)] ++
        (match last.parity? with | some p => [("parity", Json.str p)] | none => []) ++
        (match last.extraInfo? with | some v => [("extra_info", v)] | none => []) ++
        (match last.diagnostics? with | some v => [("diagnostics", v)] | none => [])
      )
      stdout.putStrLn rep.compress
      stdout.flush
    | "quit" => break
    | other  => throw <| IO.userError s!"MelSuite: unknown command '{other}'"

end MelSuite
