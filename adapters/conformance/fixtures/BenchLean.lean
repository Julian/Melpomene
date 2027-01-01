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
          MelSuite.caseMeta "core[slow]" {
            group? := some "core",
            extraInfo? := some (Json.mkObj [("flavor", Json.str "slow")])
          },
          MelSuite.caseMeta "math::sum" { iters? := some 3, warmupIters? := some 0 },
          MelSuite.caseMeta "meta[only]",
          MelSuite.skip "disabled[one]" "not enabled" { group? := some "disabled" },
          MelSuite.caseMeta "bad[diag]",
          MelSuite.caseMeta "err[boom]"
        ],
        runtime := rt
      }

    if (← IO.getEnv "MEL_CONF_FAIL_ON_SETUP") == some "1" then
      throw <| IO.userError "setup-failed: heavy init disabled"

    let mut cases : Array MelSuite.CaseSpec := #[]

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
          {
            group? := some "core",
            extraInfo? := some (Json.mkObj [("flavor", Json.str "slow")])
          }
      )

    if init.selected "math::sum" then
      cases := cases.push (
        MelSuite.case "math::sum" (pure (MelSuite.RunOut.parity "sum=42"))
          { iters? := some 3, warmupIters? := some 0 }
      )

    if init.selected "meta[only]" then
      cases := cases.push (MelSuite.caseMeta "meta[only]")

    if init.selected "disabled[one]" then
      cases := cases.push (MelSuite.skip "disabled[one]" "not enabled" { group? := some "disabled" })

    if init.selected "bad[diag]" then
      let huge := Json.mkObj [("blob", Json.str (String.ofList (List.replicate 16500 'x')))]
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

    return { cases, runtime := rt }
