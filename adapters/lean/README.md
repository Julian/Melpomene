# Melpomene Suite Adapter for Lean 4 (`MelSuite`)

Zero-dependency [Melpomene Worker Protocol v1](../README.md) adapter for Lean 4, exposed directly as the `MelSuite` Lake library in Melpomene's [`lakefile.toml`](../../lakefile.toml) (versioned in lockstep with Melpomene release tags).

- **Zero external dependencies**: uses only `Lean.Data.Json` from the Lean 4 standard library.
- **Single source of truth**: [`MelSuite.lean`](MelSuite.lean) works identically as a Lake library dependency (`import MelSuite`) or as a drop-in single file.
- **Full Worker Protocol v1 support**: `MEL_TIMING_FD` (repeatable `READY` / `DONE` windows on Unix), lazy `MelSuite.runWith` initialization (`InitCtx`, `caseMeta`), untimed setup/teardown/finalization (`caseTimed` + `RunCtx.measureThen` / `measureEach` / `measureEachThen` / `measureScoped` / `measureScopedThen` with `ScopeTimer.time`), `RuntimeOpts`, `matchesFilter`, validated `diagnostics`, structured `{"ok":false,"error":...}` replies, and custom-stream in-process testing (`MelSuite.runIO` / `MelSuite.runWithIO`).

## Installation

### As a Lake library dependency

In `lakefile.toml`:

```toml
[[require]]
name = "Melpomene"
git = "https://github.com/Julian/Melpomene"
rev = "<tag>"
```

> **Note:** Requiring `Melpomene` as a Lake dependency also fetches Melpomene's root Lake dependencies and tracks Melpomene's `lean-toolchain`. If you want zero Lake dependencies or target a different Lean 4 toolchain, use the single-file drop-in below instead.

Then import `MelSuite` in your benchmark executable:

```lean
import MelSuite

def main : IO Unit :=
  MelSuite.runMain #[
    MelSuite.case "fib[20]" (do
      pure (MelSuite.RunOut.parity "6765")),
    MelSuite.skip "slow" "disabled in quick runs",
  ]
```

### Lazy initialization, untimed setup/teardown, and in-process testing

Use `MelSuite.runWith` to avoid expensive setup during `--list` or filtered runs, `MelSuite.caseMeta` for metadata-only discovery, and `MelSuite.caseTimed` (`RunCtx.measureThen` / `measureEach` / `measureEachThen`) to keep setup, teardown, and finalization strictly outside the timer:

```lean
import MelSuite

def main : IO Unit :=
  MelSuite.runWith fun init => do
    if init.isList then
      return { cases := #[MelSuite.caseMeta "db[cold]" { cold := true }] }
    let mut cases := #[]
    if init.selected "db[cold]" then
      cases := cases.push (
        MelSuite.caseTimed "db[cold]" (fun ctx =>
          ctx.measureEachThen
            (setup := fun _ => resetCache)
            (work := fun cache => queryDb cache)
            (finish := fun rows => pure (MelSuite.RunOut.parity s!"rows={rows.size}"))
            (teardown := fun cache => closeCache cache))
          { cold := true }
      )
    return { cases }
```

Use `MelSuite.runIO` or `MelSuite.runWithIO` with `IO.FS.Stream.ofBuffer` to drive the protocol deterministically in-process for unit testing.

### Single-file drop-in

Copy [`MelSuite.lean`](MelSuite.lean) directly into your Lean 4 project and `import MelSuite`.

> **Hygiene note:** Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs inside benchmark cases to stderr (`IO.eprintln`) rather than stdout (`IO.println`).
