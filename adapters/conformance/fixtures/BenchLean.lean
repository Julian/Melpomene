import MelSuite

/-! Canonical Worker Protocol v1 conformance fixture for the Lean 4 adapter. -/

open Lean

private def untimedSleepMs : UInt32 := 40

private def phaseWire : MelSuite.Phase → String
  | .warm      => "warm"
  | .calibrate => "calibrate"
  | .measure   => "measure"
  | .smoke     => "smoke"

private def fastOpts : MelSuite.CaseOpts := {
  group?       := some "core"
  cold         := true
  iters?       := some 2
  minIters?    := some 1
  maxIters?    := some 8
  warmupIters? := some 0
  maxWarmupMs? := some 50
  rounds?      := some 2
  targetMs?    := some 25
  extraInfo?   := some (Json.mkObj [("flavor", Json.str "fast")])
  diagnostics? := some (Json.mkObj [("static_key", toJson (1 : Nat))])
}

private def slowOpts : MelSuite.CaseOpts := {
  group?     := some "core"
  extraInfo? := some (Json.mkObj [("flavor", Json.str "slow")])
}

private def scopedOpts : MelSuite.CaseOpts := {
  group?       := some "core"
  iters?       := some 2
  warmupIters? := some 0
  extraInfo?   := some (Json.mkObj [("flavor", Json.str "scoped")])
}

private def sumOpts : MelSuite.CaseOpts := {
  iters?       := some 3
  warmupIters? := some 0
}

private def coalesceOpts : MelSuite.CaseOpts := {
  group?       := some "timing"
  warmupIters? := some 0
}

private def scopedMultiOpts : MelSuite.CaseOpts := {
  group?       := some "timing"
  iters?       := some 2
  warmupIters? := some 0
}

private def disabledCase : MelSuite.CaseSpec :=
  MelSuite.skip "disabled[one]" "not enabled" { group? := some "disabled" }

def main : IO Unit :=
  MelSuite.runWith fun init => do
    let rt : MelSuite.RuntimeOpts := {
      jit?          := some false
      minWarmIters? := some 4
      minWarmMs?    := some 12
    }
    if init.isList then
      return {
        cases := #[
          MelSuite.caseMeta "core[fast]" fastOpts,
          MelSuite.caseMeta "core[slow]" slowOpts,
          MelSuite.caseMeta "core[scoped]" scopedOpts,
          MelSuite.caseMeta "math::sum" sumOpts,
          MelSuite.caseMeta "meta[only]",
          disabledCase,
          MelSuite.caseMeta "bad[diag]",
          MelSuite.caseMeta "err[boom]",
          MelSuite.caseMeta "timing[coalesce]" coalesceOpts,
          MelSuite.caseMeta "timing[scoped_multi]" scopedMultiOpts,
          MelSuite.caseMeta "err[scoped_boom]"
        ],
        runtime := rt
      }

    if (← IO.getEnv "MEL_CONF_FAIL_ON_SETUP") == some "1" then
      throw <| IO.userError "setup-failed: heavy init disabled"

    let mut cases : Array MelSuite.CaseSpec := Array.emptyWithCapacity 11

    if init.selected "core[fast]" then
      cases := cases.push (
        MelSuite.caseTimed "core[fast]" (fun ctx =>
          ctx.measureEachThen
            (setup := fun i => do IO.sleep untimedSleepMs; pure (i + 1))
            (work := fun st => pure (st * 10))
            (finish := fun last => do
              IO.sleep untimedSleepMs
              let p := phaseWire ctx.phase
              let r := ctx.round?.getD 0
              pure (
                (MelSuite.RunOut.parity s!"fast:{p}:r{r}:s{init.seed}:v{last}")
                  |>.withDiagnostics (Json.mkObj [("iters", toJson ctx.iters), ("phase", Json.str p)])))
            (teardown := fun _ => IO.sleep untimedSleepMs))
          fastOpts
      )

    if init.selected "core[slow]" then
      cases := cases.push (
        MelSuite.caseTimed "core[slow]" (fun ctx =>
          ctx.measure fun _ =>
            pure (
              (MelSuite.RunOut.parity "slow_ok")
                |>.withExtraInfo (Json.mkObj [("override", Json.bool true)])))
          slowOpts
      )

    if init.selected "core[scoped]" then
      cases := cases.push (
        MelSuite.caseTimed "core[scoped]" (fun ctx =>
          ctx.measureScopedThen
            (work := fun i timer => do
              IO.sleep untimedSleepMs
              let val ← timer.time (pure ((i + 1) * 7))
              IO.sleep untimedSleepMs
              pure val)
            (finish := fun last => do
              IO.sleep untimedSleepMs
              let p := phaseWire ctx.phase
              let r := ctx.round?.getD 0
              pure (MelSuite.RunOut.parity s!"scoped:{p}:r{r}:s{init.seed}:v{last}")))
          scopedOpts
      )

    if init.selected "math::sum" then
      cases := cases.push (
        MelSuite.case "math::sum" (pure (MelSuite.RunOut.parity "sum=42")) sumOpts
      )

    if init.selected "meta[only]" then
      cases := cases.push (MelSuite.caseMeta "meta[only]")

    if init.selected "disabled[one]" then
      cases := cases.push disabledCase

    if init.selected "bad[diag]" then
      let huge := Json.mkObj [("blob", Json.str ("".pushn 'x' 16500))]
      cases := cases.push (
        MelSuite.caseTimed "bad[diag]" (fun _ =>
          pure { totalNs := 1, out := { diagnostics? := some huge } })
      )

    if init.selected "err[boom]" then
      let marker := (← IO.getEnv "MEL_CONF_TEARDOWN_MARKER").getD ""
      cases := cases.push (
        MelSuite.caseTimed "err[boom]" (fun ctx =>
          ctx.measureEach
            (setup := fun i => pure i)
            (work := fun _ => throw (IO.userError "primary-work-boom"))
            (teardown := fun _ => do
              if !marker.isEmpty then
                IO.FS.writeFile ⟨marker⟩ "teardown-ran\n"
              throw (IO.userError "secondary-teardown-boom")))
      )

    if init.selected "timing[coalesce]" then
      cases := cases.push (
        MelSuite.caseTimed "timing[coalesce]" (fun ctx =>
          ctx.measureEachThen
            (setup := fun i => pure i)
            (work := fun st => pure st)
            (finish := fun last => pure (MelSuite.RunOut.parity s!"coalesce:{last}")))
          coalesceOpts
      )

    if init.selected "timing[scoped_multi]" then
      cases := cases.push (
        MelSuite.caseTimed "timing[scoped_multi]" (fun ctx =>
          ctx.measureScopedThen
            (work := fun i timer => do
              let a ← timer.time do
                IO.sleep 1
                pure ((i + 1) * 10)
              IO.sleep untimedSleepMs
              let b ← timer.time (pure (i + 1))
              pure (a + b))
            (finish := fun last => pure (MelSuite.RunOut.parity s!"multi:{last}")))
          scopedMultiOpts
      )

    if init.selected "err[scoped_boom]" then
      cases := cases.push (
        MelSuite.caseTimed "err[scoped_boom]" (fun ctx =>
          ctx.measureScoped fun _ timer =>
            timer.time (throw (IO.userError "scoped-primary-boom")))
      )

    return { cases, runtime := rt }
