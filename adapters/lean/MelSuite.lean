module

public import Lean.Data.Json

/-!
Zero-dependency Melpomene Worker Protocol v1 adapter for Lean 4.

Compose cases and invoke `MelSuite.runMain` from your benchmark executable's `main`:
```lean
import MelSuite

def main : IO Unit :=
  MelSuite.runMain #[
    MelSuite.case "fib" (do pure (MelSuite.RunOut.parity "55"))
  ]
```

For lazy fixture initialization (avoiding heavy setup on `--list` or filtered runs),
untimed per-iteration setup/teardown/finalization (`measureEachThen`, `measureScoped`,
`measureScopedThen`), or custom-stream in-process testing, use `MelSuite.runWith`,
`MelSuite.runWithIO`, `MelSuite.caseMeta`, and `MelSuite.caseTimed`:
```lean
import MelSuite

def main : IO Unit :=
  MelSuite.runWith fun init => do
    if init.isList then
      return { cases := #[MelSuite.caseMeta "db[cold]" { cold := true }] }
    return {
      cases := #[
        MelSuite.caseTimed "db[cold]" (fun ctx =>
          ctx.measureEachThen
            (setup := fun _ => resetCache)
            (work := fun cache => queryDb cache)
            (finish := fun rows => pure (MelSuite.RunOut.parity s!"rows={rows.size}")))
          { cold := true }
      ]
    }
```

Hygiene note: Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs inside
benchmark cases to stderr (`IO.eprintln`) rather than stdout (`IO.println`).
-/
namespace MelSuite

open Lean

public def protocolVersion : Nat := 1
public def maxDiagnosticsBytes : Nat := 16384
def minTimingFd : Nat := 3
def maxUint32 : Nat := 4294967295
def timingPerIterMaxIters : Nat := 64
def timingMinUntimedNs : Nat := 100000
def timingMinIterNs : Nat := 50000
def timingUntimedRatioMul : Nat := 10

public def shouldBracketPerIter (iters work0Ns untimed0Ns : Nat) : Bool :=
  iters <= timingPerIterMaxIters ||
  untimed0Ns >= timingMinUntimedNs ||
  (work0Ns + untimed0Ns >= timingMinIterNs && untimed0Ns * timingUntimedRatioMul >= work0Ns)

structure TimingFdState where
  fd?         : Option Nat := none
  handle?     : Option IO.FS.Handle := none
  activeDepth : Nat := 0

initialize activeTimingRef : IO.Ref (Option (IO.Ref TimingFdState)) ← IO.mkRef none

def parseTimingFdFromEnv : IO (Option Nat) := do
  let some raw ← IO.getEnv "MEL_TIMING_FD" | return none
  return raw.trimAscii.toNat?.filter (· >= minTimingFd)

def openTimingFdState (fd? : Option Nat) : IO TimingFdState := do
  let some fd := fd? | return {}
  try
    let opened ← IO.FS.Handle.mk ⟨s!"/dev/fd/{fd}"⟩ IO.FS.Mode.append
    pure { fd? := some fd, handle? := some opened, activeDepth := 0 }
  catch _ =>
    pure {}

def writeTimingSignal (stRef : IO.Ref TimingFdState) (payload : String) : IO Bool := do
  let st ← stRef.get
  let some fd := st.fd? | return false
  try
    let h ← match st.handle? with
      | some h => pure h
      | none =>
        let opened ← IO.FS.Handle.mk ⟨s!"/dev/fd/{fd}"⟩ IO.FS.Mode.append
        stRef.modify fun s => { s with handle? := some opened }
        pure opened
    h.putStr payload
    h.flush
    pure true
  catch _ =>
    stRef.modify fun s => { s with fd? := none, handle? := none, activeDepth := 0 }
    pure false

inductive TimingBeginAction where
  | none
  | nested
  | opened

def beginTimingWindow (stRef : IO.Ref TimingFdState) : IO Bool := do
  let action ← stRef.modifyGet fun s =>
    if s.fd?.isNone then (TimingBeginAction.none, s)
    else if s.activeDepth > 0 then (TimingBeginAction.nested, { s with activeDepth := s.activeDepth + 1 })
    else (TimingBeginAction.opened, { s with activeDepth := 1 })
  match action with
  | .none => return false
  | .nested => return true
  | .opened =>
    let ok ← writeTimingSignal stRef "READY\n"
    if ok then
      return true
    else
      stRef.modify fun s => if s.fd?.isNone then { s with activeDepth := 0 } else s
      return false

def endTimingWindow (stRef : IO.Ref TimingFdState) : IO Unit := do
  let emitDone ← stRef.modifyGet fun s =>
    if s.activeDepth == 0 then (false, s)
    else if s.activeDepth == 1 then (true, { s with activeDepth := 0 })
    else (false, { s with activeDepth := s.activeDepth - 1 })
  if emitDone then
    let _ ← writeTimingSignal stRef "DONE\n"

def closeTimingFd (stRef : IO.Ref TimingFdState) : IO Unit := do
  let needDone ← stRef.modifyGet fun s =>
    (s.activeDepth != 0, { s with activeDepth := 0 })
  if needDone then
    let _ ← writeTimingSignal stRef "DONE\n"
  stRef.modify fun s => { s with fd? := none, handle? := none, activeDepth := 0 }

/-- Execution phase requested by Melpomene in a `run` command. -/
public inductive Phase where
  | warm
  | calibrate
  | measure
  | smoke
  deriving Repr, BEq, Inhabited

public def Phase.fromWire : Option String → Phase
  | some "warm"      => .warm
  | some "calibrate" => .calibrate
  | some "smoke"     => .smoke
  | _                => .measure

def activeTimingForPhase (phase : Phase) : IO (Option (IO.Ref TimingFdState)) := do
  if phase != .measure then return none
  match ← activeTimingRef.get with
  | none => return none
  | some stRef =>
    let st ← stRef.get
    if st.fd?.isSome then return some stRef else return none

/-- Session mode requested by Melpomene in the `init` command. -/
public inductive InitMode where
  | bench
  | list
  | smoke
  deriving Repr, BEq, Inhabited

public def InitMode.fromWire : Option String → InitMode
  | some "list"  => .list
  | some "smoke" => .smoke
  | _            => .bench

def parseFilterClauses (pattern : String) : List (List String) × List String := Id.run do
  let mut pos : List (List String) := []
  let mut neg : List String := []
  for raw in pattern.splitOn "," do
    let t := raw.trimAscii
    if !t.isEmpty then
      if t.startsWith "!" then
        let rest := (t.drop 1).trimAscii
        if !rest.isEmpty then
          neg := rest.copy.toLower :: neg
      else
        let subs := (raw.splitOn "+").filterMap fun s =>
          let st := s.trimAscii
          if st.isEmpty then none else some st.copy.toLower
        if !subs.isEmpty then
          pos := subs :: pos
  return (pos, neg)

/-- Match `target` against Melpomene's case-insensitive filter syntax (`,` OR, `+` AND, `!` NOT). -/
public def matchesFilter (pattern target : String) : Bool :=
  let tLow := target.toLower
  let (pos, neg) := parseFilterClauses pattern
  (pos.isEmpty || pos.any (fun clause => clause.all (fun term => tLow.contains term))) &&
  neg.all (fun n => !tLow.contains n)

/-- Context parsed from Melpomene's `init` command before case registration. -/
public structure InitCtx where
  mode    : InitMode := .bench
  filter? : Option String := none
  jit     : Bool := false
  seed    : UInt32 := 1
  deriving Repr, BEq, Inhabited

public def InitCtx.isList (ctx : InitCtx) : Bool :=
  ctx.mode == .list

public def InitCtx.isSmoke (ctx : InitCtx) : Bool :=
  ctx.mode == .smoke

/-- Returns `true` when `id` matches the active Melpomene filter (or when no filter is set). -/
public def InitCtx.selected (ctx : InitCtx) (id : String) : Bool :=
  match ctx.filter? with
  | some pat => matchesFilter pat id
  | none     => true

/-- Optional runtime hints advertised by the worker in its `init` reply. -/
public structure RuntimeOpts where
  jit?          : Option Bool := none
  jitMinIters?  : Option Nat := none
  jitLoopIters? : Option Nat := none
  minWarmIters? : Option Nat := none
  minWarmMs?    : Option Nat := none
  deriving Repr, BEq, Inhabited

public def RuntimeOpts.isEmpty (rt : RuntimeOpts) : Bool :=
  rt.jit?.isNone &&
  rt.jitMinIters?.isNone &&
  rt.jitLoopIters?.isNone &&
  rt.minWarmIters?.isNone &&
  rt.minWarmMs?.isNone

/-- Per-iteration / per-run parity and telemetry payload returned by a case. -/
public structure RunOut where
  parity?      : Option String := none
  extraInfo?   : Option Json := none
  diagnostics? : Option Json := none
  deriving Inhabited

public def RunOut.parity (p : String) : RunOut :=
  { parity? := some p }

public def RunOut.withExtraInfo (out : RunOut) (info : Json) : RunOut :=
  { out with extraInfo? := some info }

public def RunOut.withDiagnostics (out : RunOut) (diag : Json) : RunOut :=
  { out with diagnostics? := some diag }

/-- Explicitly timed case result returned by `MelSuite.caseTimed`. -/
public structure TimedOut where
  totalNs : Nat := 0
  out     : RunOut := {}
  deriving Inhabited

/-- Per-command timing context passed to `MelSuite.caseTimed` callbacks. -/
public structure RunCtx where
  id     : String
  iters  : Nat
  phase  : Phase
  round? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Per-iteration timed-section controller passed to `RunCtx.measureScoped*` callbacks. -/
public structure ScopeTimer where
  private elapsedRef    : IO.Ref Nat
  private bracketRef    : IO.Ref Nat
  private callsRef      : IO.Ref Nat
  private inTimeRef     : IO.Ref Bool
  private expiredRef    : IO.Ref Bool
  private timingRef?    : Option (IO.Ref TimingFdState)
  private bracketTiming : Bool

/-- Time `work` within a `measureScoped` iteration and bracket `[READY, DONE]` during live profiling. -/
public def ScopeTimer.time (timer : ScopeTimer) (work : IO α) : IO α := do
  if ← timer.expiredRef.get then
    throw <| IO.userError "MelSuite: ScopeTimer cannot be used outside its measureScoped iteration"
  let entered ← timer.inTimeRef.modifyGet fun cur =>
    if cur then (false, true) else (true, true)
  if !entered then
    throw <| IO.userError "MelSuite: nested ScopeTimer.time() calls are not allowed"
  try
    let mut opened := false
    if timer.bracketTiming then
      if let some tRef := timer.timingRef? then
        let b0 ← IO.monoNanosNow
        opened ← beginTimingWindow tRef
        let b1 ← IO.monoNanosNow
        timer.bracketRef.modify (· + (b1 - b0))
    let t0 ← IO.monoNanosNow
    try
      work
    finally
      let t1 ← IO.monoNanosNow
      if opened then
        if let some tRef := timer.timingRef? then
          let e0 ← IO.monoNanosNow
          endTimingWindow tRef
          let e1 ← IO.monoNanosNow
          timer.bracketRef.modify (· + (e1 - e0))
      timer.elapsedRef.modify (· + (t1 - t0))
      timer.callsRef.modify (· + 1)
  finally
    timer.inTimeRef.set false

/-- Time `ctx.iters` contiguous calls to `work`, then invoke `finish` once with the final
    iteration's output strictly outside the timer. Returns default `TimedOut` when `iters == 0`. -/
public def RunCtx.measureThen (ctx : RunCtx)
    (work : Nat → IO α)
    (finish : α → IO RunOut) : IO TimedOut := do
  if ctx.iters == 0 then
    return {}
  let mut last? : Option α := none
  let tfd? ← activeTimingForPhase ctx.phase
  let opened ← match tfd? with
    | some tRef => beginTimingWindow tRef
    | none      => pure false
  let t0 ← IO.monoNanosNow
  let totalNs ←
    try
      for i in 0...<ctx.iters do
        let val ← work i
        last? := some val
      let t1 ← IO.monoNanosNow
      pure (t1 - t0)
    finally
      if opened then
        if let some tRef := tfd? then
          endTimingWindow tRef
  match last? with
  | some last =>
    let out ← finish last
    pure { totalNs, out }
  | none => pure { totalNs }

/-- Time `ctx.iters` contiguous calls to `work`. Returns default `TimedOut` when `iters == 0`. -/
public def RunCtx.measure (ctx : RunCtx) (work : Nat → IO RunOut) : IO TimedOut :=
  ctx.measureThen work pure

def runEachIter (i : Nat) (setup : Nat → IO σ) (work : σ → IO α)
    (teardown : σ → IO Unit) (bracketFd? : Option (IO.Ref TimingFdState))
    (measureUntimed : Bool := false) : IO (Nat × α × Nat) := do
  let u0 ← if measureUntimed then IO.monoNanosNow else pure 0
  let state ← setup i
  let mut untimedNs : Nat ←
    if measureUntimed then
      let u1 ← IO.monoNanosNow
      pure (u1 - u0)
    else
      pure 0
  let res ←
    try
      let opened ← match bracketFd? with
        | some tRef => beginTimingWindow tRef
        | none      => pure false
      let t0 ← IO.monoNanosNow
      let outcome ←
        try
          let val ← work state
          let t1 ← IO.monoNanosNow
          pure (Except.ok (t1 - t0, val))
        catch err =>
          pure (Except.error err)
      if opened then
        if let some tRef := bracketFd? then
          endTimingWindow tRef
      pure outcome
    catch err =>
      pure (Except.error err)
  match res with
  | .ok (workNs, val) =>
    let td0 ← if measureUntimed then IO.monoNanosNow else pure 0
    teardown state
    if measureUntimed then
      untimedNs := untimedNs + ((← IO.monoNanosNow) - td0)
    pure (workNs, val, untimedNs)
  | .error err =>
    try
      teardown state
    catch _ =>
      pure ()
    throw err

/-- Run untimed `setup i` before each iteration, time only `work state`, run untimed `teardown state`
    after each iteration (preserving any primary `work` error), and invoke `finish` once with the
    final iteration's output strictly outside the timer. -/
public def RunCtx.measureEachThen (ctx : RunCtx)
    (setup : Nat → IO σ)
    (work : σ → IO α)
    (finish : α → IO RunOut)
    (teardown : σ → IO Unit := fun _ => pure ()) : IO TimedOut := do
  if ctx.iters == 0 then
    return {}
  let tfd? ← activeTimingForPhase ctx.phase
  let mut totalNs : Nat := 0
  let mut last? : Option α := none
  match tfd? with
  | none =>
    for i in 0...<ctx.iters do
      let (dt, val, _) ← runEachIter i setup work teardown none
      totalNs := totalNs + dt
      last? := some val
  | some tRef =>
    let (work0Ns, firstVal, untimed0Ns) ← runEachIter 0 setup work teardown (some tRef) true
    totalNs := totalNs + work0Ns
    last? := some firstVal
    if ctx.iters > 1 then
      if shouldBracketPerIter ctx.iters work0Ns untimed0Ns then
        for i in 1...<ctx.iters do
          let (dt, val, _) ← runEachIter i setup work teardown (some tRef)
          totalNs := totalNs + dt
          last? := some val
      else
        let opened ← beginTimingWindow tRef
        try
          for i in 1...<ctx.iters do
            let (dt, val, _) ← runEachIter i setup work teardown none
            totalNs := totalNs + dt
            last? := some val
        finally
          if opened then
            endTimingWindow tRef
  match last? with
  | some last =>
    let out ← finish last
    pure { totalNs, out }
  | none => pure { totalNs }

/-- Run untimed `setup i` and `teardown state` around each timed `work state`. -/
public def RunCtx.measureEach (ctx : RunCtx)
    (setup : Nat → IO σ)
    (work : σ → IO RunOut)
    (teardown : σ → IO Unit := fun _ => pure ()) : IO TimedOut :=
  ctx.measureEachThen setup work pure teardown

def runScopedIter (i : Nat) (work : Nat → ScopeTimer → IO α)
    (tfd? : Option (IO.Ref TimingFdState)) (bracketTiming : Bool) : IO (Nat × α × Nat) := do
  let elapsedRef ← IO.mkRef (0 : Nat)
  let bracketRef ← IO.mkRef (0 : Nat)
  let callsRef ← IO.mkRef (0 : Nat)
  let inTimeRef ← IO.mkRef false
  let expiredRef ← IO.mkRef false
  let timer : ScopeTimer := {
    elapsedRef, bracketRef, callsRef, inTimeRef, expiredRef,
    timingRef? := tfd?, bracketTiming
  }
  let val ←
    try
      work i timer
    finally
      expiredRef.set true
  if (← callsRef.get) == 0 then
    throw <| IO.userError "MelSuite: measureScoped iteration completed without calling timer.time()"
  pure (← elapsedRef.get, val, ← bracketRef.get)

/-- Run `work i timer` per iteration (timing only sections bracketed by `timer.time`), then invoke
    `finish` once with the final iteration's output strictly outside the timer. -/
public def RunCtx.measureScopedThen (ctx : RunCtx)
    (work : Nat → ScopeTimer → IO α)
    (finish : α → IO RunOut) : IO TimedOut := do
  if ctx.iters == 0 then
    return {}
  let tfd? ← activeTimingForPhase ctx.phase
  let mut totalNs : Nat := 0
  let mut last? : Option α := none
  match tfd? with
  | none =>
    for i in 0...<ctx.iters do
      let (dt, val, _) ← runScopedIter i work none false
      totalNs := totalNs + dt
      last? := some val
  | some tRef =>
    let s0 ← IO.monoNanosNow
    let (work0Ns, firstVal, bracket0Ns) ← runScopedIter 0 work (some tRef) true
    let iter0Ns := (← IO.monoNanosNow) - s0
    totalNs := totalNs + work0Ns
    last? := some firstVal
    if ctx.iters > 1 then
      let untimed0Ns := iter0Ns - (work0Ns + bracket0Ns)
      if shouldBracketPerIter ctx.iters work0Ns untimed0Ns then
        for i in 1...<ctx.iters do
          let (dt, val, _) ← runScopedIter i work (some tRef) true
          totalNs := totalNs + dt
          last? := some val
      else
        let opened ← beginTimingWindow tRef
        try
          for i in 1...<ctx.iters do
            let (dt, val, _) ← runScopedIter i work none false
            totalNs := totalNs + dt
            last? := some val
        finally
          if opened then
            endTimingWindow tRef
  match last? with
  | some last =>
    let out ← finish last
    pure { totalNs, out }
  | none => pure { totalNs }

/-- Run `work i timer` per iteration, timing only sections bracketed by `timer.time`. -/
public def RunCtx.measureScoped (ctx : RunCtx)
    (work : Nat → ScopeTimer → IO RunOut) : IO TimedOut :=
  ctx.measureScopedThen work pure

/-- Optional per-case hints advertised in the `init` reply. -/
public structure CaseOpts where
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

public structure CaseSpec where
  id        : String
  opts      : CaseOpts := {}
  skipped?  : Option String := none
  runTimed? : Option (RunCtx → IO TimedOut) := none

/-- Composable suite returned from `MelSuite.runWith` / `MelSuite.runWithIO`. -/
public structure Suite where
  cases   : Array CaseSpec := #[]
  runtime : RuntimeOpts := {}

public def Suite.withRuntime (s : Suite) (rt : RuntimeOpts) : Suite :=
  { s with runtime := rt }

public def Suite.add (s : Suite) (c : CaseSpec) : Suite :=
  { s with cases := s.cases.push c }

/-- Register a synchronous benchmark case timed across `iters` iterations. -/
public def case (id : String) (run : IO RunOut) (opts : CaseOpts := {}) : CaseSpec :=
  { id, opts, skipped? := none, runTimed? := some (fun ctx => ctx.measure (fun _ => run)) }

/-- Register a benchmark case with explicit per-round / per-iteration timing control via `RunCtx`. -/
public def caseTimed (id : String) (run : RunCtx → IO TimedOut) (opts : CaseOpts := {}) : CaseSpec :=
  { id, opts, skipped? := none, runTimed? := some run }

/-- Register metadata for a case without a runnable body (for fast `init.isList` discovery). -/
public def caseMeta (id : String) (opts : CaseOpts := {}) : CaseSpec :=
  { id, opts, skipped? := none, runTimed? := none }

/-- Register a skipped case with an explanatory reason. -/
public def skip (id : String) (reason : String := "skipped") (opts : CaseOpts := {}) : CaseSpec :=
  let clean := reason.trimAscii
  { id, opts, skipped? := some (if clean.isEmpty then "skipped" else clean.copy), runTimed? := none }

def defaultGroup (id : String) : String :=
  let trySplit (sep : String) (cur : String) : String :=
    match cur.splitOn sep with
    | pfx :: _ :: _ =>
      let t := pfx.trimAscii
      if t.isEmpty then cur else t.copy
    | _             => cur
  trySplit "::" (trySplit "[" id)

def optField {α : Type} [ToJson α] (key : String) : Option α → List (String × Json)
  | some v => [(key, toJson v)]
  | none   => []

def validateDiagnostics (ctx : String) (diag : Json) : IO Json := do
  match diag with
  | Json.obj _ =>
    let bytes := diag.compress.utf8ByteSize
    if bytes > maxDiagnosticsBytes then
      throw <| IO.userError s!"MelSuite: {ctx} exceeds maximum size of {maxDiagnosticsBytes} bytes (got {bytes})"
    pure diag
  | _ =>
    throw <| IO.userError s!"MelSuite: {ctx} must be a JSON object"

def caseMetaJson (c : CaseSpec) : IO Json := do
  let grp := match c.opts.group? with
    | some g =>
      let t := g.trimAscii
      if t.isEmpty then defaultGroup c.id else t.copy
    | none => defaultGroup c.id
  let diag? ← c.opts.diagnostics?.mapM (validateDiagnostics s!"case '{c.id}' diagnostics")
  let fs : List (String × Json) :=
    [("id", Json.str c.id), ("group", Json.str grp)] ++
    optField "skipped" c.skipped? ++
    (if c.opts.cold then [("cold", Json.bool true)] else []) ++
    optField "iters" c.opts.iters? ++
    optField "min_iters" c.opts.minIters? ++
    optField "max_iters" c.opts.maxIters? ++
    optField "warmup_iters" c.opts.warmupIters? ++
    optField "max_warmup_ms" c.opts.maxWarmupMs? ++
    optField "rounds" c.opts.rounds? ++
    optField "target_ms" c.opts.targetMs? ++
    optField "extra_info" c.opts.extraInfo? ++
    optField "diagnostics" diag?
  pure (Json.mkObj fs)

def runtimeOptsJson (rt : RuntimeOpts) : Json :=
  Json.mkObj (
    optField "jit" rt.jit? ++
    optField "jit_min_iters" rt.jitMinIters? ++
    optField "jit_loop_iters" rt.jitLoopIters? ++
    optField "min_warm_iters" rt.minWarmIters? ++
    optField "min_warm_ms" rt.minWarmMs?
  )

def validateSuite (suite : Suite) : IO Unit := do
  let mut seen : Array String := Array.emptyWithCapacity suite.cases.size
  for c in suite.cases do
    if c.id.trimAscii.isEmpty then
      throw <| IO.userError "MelSuite: suite case id must be non-blank"
    if seen.contains c.id then
      throw <| IO.userError s!"MelSuite: duplicate suite case id '{c.id}'"
    seen := seen.push c.id

def parseInitCtx (req : Json) : InitCtx :=
  let mode := InitMode.fromWire (req.getObjValAs? String "mode").toOption
  let filter? :=
    (req.getObjValAs? String "filter").toOption.bind fun s =>
      let t := s.trimAscii
      if t.isEmpty then none else some t.copy
  let jit := (req.getObjValAs? Bool "jit").toOption.getD false
  let seed : UInt32 :=
    match (req.getObjValAs? Nat "seed").toOption with
    | some n => if n <= maxUint32 then UInt32.ofNat n else 1
    | none   => 1
  { mode, filter?, jit, seed }

def writeErrorReply (output : IO.FS.Stream) (err : IO.Error) : IO Unit := do
  let rawMsg := toString err
  let msg := if rawMsg.trimAscii.isEmpty then "worker error" else rawMsg
  let reply := Json.mkObj [("ok", Json.bool false), ("error", Json.str msg)]
  try
    output.putStrLn reply.compress
    output.flush
  catch _ =>
    pure ()

def dispatchWorkerLine (line : String) (output : IO.FS.Stream)
    (timingRef : IO.Ref TimingFdState) (suiteRef : IO.Ref (Option Suite))
    (onInit : InitCtx → IO Suite) : IO Bool := do
  let req ← match Json.parse line with
    | .ok j    => pure j
    | .error e => throw <| IO.userError s!"MelSuite: malformed JSON request: {e}"
  match req with
  | Json.obj _ => pure ()
  | _ => throw <| IO.userError "MelSuite: malformed JSON request: expected JSON object"
  let cmd := (req.getObjValAs? String "cmd").toOption.getD ""
  match cmd with
  | "init" =>
    if (← suiteRef.get).isSome then
      throw <| IO.userError "MelSuite: duplicate init command"
    let initCtx := parseInitCtx req
    let built ← onInit initCtx
    validateSuite built
    let casesJson ← built.cases.mapM caseMetaJson
    let hasDevFd ← System.FilePath.isDir ⟨"/dev/fd"⟩
    let capFields : List (String × Json) :=
      if hasDevFd then [("capabilities", Json.arr #[Json.str "timing_fd"])] else []
    let rtFields : List (String × Json) :=
      if built.runtime.isEmpty then [] else [("runtime", runtimeOptsJson built.runtime)]
    let reply := Json.mkObj (
      [("protocol", toJson protocolVersion), ("cases", Json.arr casesJson)] ++
      capFields ++ rtFields
    )
    output.putStrLn reply.compress
    output.flush
    suiteRef.set (some built)
    pure true
  | "run" =>
    let some suite ← suiteRef.get
      | throw <| IO.userError "MelSuite: received 'run' before 'init'"
    let some idx := (req.getObjValAs? Nat "idx").toOption
      | throw <| IO.userError "MelSuite: missing or invalid 'idx'"
    let some iters := (req.getObjValAs? Nat "iters").toOption
      | throw <| IO.userError "MelSuite: missing or invalid 'iters'"
    if iters == 0 then
      throw <| IO.userError "MelSuite: 'iters' must be >= 1"
    let some c := suite.cases[idx]?
      | throw <| IO.userError s!"MelSuite: case idx {idx} out of bounds"
    if c.skipped?.isSome then
      throw <| IO.userError s!"MelSuite: cannot run skipped case '{c.id}'"
    let some fn := c.runTimed?
      | throw <| IO.userError s!"MelSuite: cannot run metadata-only case '{c.id}'"
    let phase := Phase.fromWire (req.getObjValAs? String "phase").toOption
    let round? := (req.getObjValAs? Nat "round").toOption
    let ctx : RunCtx := { id := c.id, iters, phase, round? }
    let timed ←
      try
        fn ctx
      finally
        endTimingWindow timingRef
    let effExtra? := timed.out.extraInfo? <|> c.opts.extraInfo?
    let diag? ← timed.out.diagnostics?.mapM (validateDiagnostics s!"case '{c.id}' diagnostics")
    let rep := Json.mkObj (
      [("iters", toJson iters), ("total_ns", toJson timed.totalNs)] ++
      optField "parity" timed.out.parity? ++
      optField "extra_info" effExtra? ++
      optField "diagnostics" diag?
    )
    output.putStrLn rep.compress
    output.flush
    pure true
  | "quit" =>
    closeTimingFd timingRef
    pure false
  | other =>
    throw <| IO.userError s!"MelSuite: unknown command '{other}'"

def handleWorkerLine (line : String) (output : IO.FS.Stream)
    (timingRef : IO.Ref TimingFdState) (suiteRef : IO.Ref (Option Suite))
    (onInit : InitCtx → IO Suite) : IO Bool := do
  try
    dispatchWorkerLine line output timingRef suiteRef onInit
  catch err =>
    writeErrorReply output err
    throw err

def driveWorkerIO (input output : IO.FS.Stream) (timingFd? : Option Nat)
    (onInit : InitCtx → IO Suite) : IO Unit := do
  let initTiming ← openTimingFdState timingFd?
  let timingRef ← IO.mkRef initTiming
  let suiteRef ← IO.mkRef (none : Option Suite)
  let prevTiming? ← activeTimingRef.get
  if initTiming.fd?.isSome then
    activeTimingRef.set (some timingRef)
  else
    activeTimingRef.set none
  try
    let mut keepRunning := true
    while keepRunning do
      let raw ← input.getLine
      if raw.isEmpty then
        keepRunning := false
      else
        let line := raw.trimAscii
        if !line.isEmpty then
          keepRunning ← handleWorkerLine line.copy output timingRef suiteRef onInit
  finally
    activeTimingRef.set prevTiming?
    closeTimingFd timingRef

/-- Run a lazy Worker Protocol v1 session against custom streams (`MEL_TIMING_FD` disabled). -/
public def runWithIO (input output : IO.FS.Stream) (setup : InitCtx → IO Suite) : IO Unit :=
  driveWorkerIO input output none setup

/-- Run the Worker Protocol v1 loop against custom streams (`MEL_TIMING_FD` disabled).
    Useful for deterministic in-process testing. -/
public def runIO (input output : IO.FS.Stream) (cases : Array CaseSpec)
    (runtime : RuntimeOpts := {}) : IO Unit :=
  runWithIO input output (fun _ => pure { cases, runtime })

/-- Run a lazy Worker Protocol v1 session on stdio with `MEL_TIMING_FD` support, invoking `setup`
    after reading Melpomene's `init` request (`mode`, `filter?`, `jit`, `seed`). -/
public def runWith (setup : InitCtx → IO Suite) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let timingFd? ← parseTimingFdFromEnv
  driveWorkerIO stdin stdout timingFd? setup

/-- Run the Worker Protocol v1 loop on stdio with `MEL_TIMING_FD` support. -/
public def runMain (cases : Array CaseSpec) (runtime : RuntimeOpts := {}) : IO Unit :=
  runWith (fun _ => pure { cases, runtime })

end MelSuite
