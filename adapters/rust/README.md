# `mel-suite`

Zero-dependency, `#![forbid(unsafe_code)]` Rust adapter for the [**Melpomene Worker Protocol v1**](https://github.com/Julian/Melpomene/blob/main/adapters/README.md) (`mel diagnose --suite` / `mel compare --suite`).

- **Zero dependencies** (`std` only, no dev-dependencies)
- **`#![forbid(unsafe_code)]`**
- **MSRV**: Rust **1.85** (Edition 2024)
- **Single source of truth**: `mel_suite.rs` works identically as a Cargo library crate (`mel-suite`) or as a drop-in single file (`mod mel_suite;`)

## Usage

### As a Cargo dependency

Add `mel-suite` from crates.io:

```sh
cargo add mel-suite
```

`mel-suite` is published in lockstep with Melpomene releases, with January–September `YYYY.0M.PATCH` versions normalized to SemVer 2.0.0 `YYYY.M.PATCH` (for example, Melpomene `2027.01.0` publishes as `mel-suite = "2027.1.0"`).

Or depend on a local Melpomene checkout in `Cargo.toml`:

```toml
[dependencies]
mel-suite = { path = "../../Melpomene/adapters/rust" }
```

```rust
use mel_suite::{CaseOpts, RunOut, Suite};

fn main() {
    let mut s = Suite::new();
    s.case("parse", CaseOpts::default(), || RunOut::parity("ok"));
    s.run_main();
}
```

### As a drop-in single file

Copy `mel_suite.rs` into your project and include it directly:

```rust
mod mel_suite;
use mel_suite::{CaseOpts, RunOut, Suite};

fn main() {
    let mut s = Suite::new();
    s.case("parse", CaseOpts::default(), || RunOut::parity("ok"));
    s.run_main();
}
```

## Key APIs

### Lazy initialization & filtering (`run_with`)

Use `run_with` to inspect Melpomene's `init` request (`InitCtx`: `mode`, `filter`, `jit`, `seed`) before constructing expensive fixtures. Register metadata-only cases with `Suite::case_meta` during `init.is_list()` and gate setup with `init.selected(id)`:

```rust
use mel_suite::{CaseOpts, RunOut, RuntimeOpts, run_with};

fn main() {
    if let Err(err) = run_with(|init, s| -> Result<(), String> {
        s.set_runtime(RuntimeOpts {
            min_warm_iters: Some(1),
            ..Default::default()
        });
        if init.is_list() {
            s.case_meta("db[cold]", CaseOpts { cold: true, ..Default::default() });
            return Ok(());
        }
        if init.selected("db[cold]") {
            s.case_timed(
                "db[cold]",
                CaseOpts { cold: true, ..Default::default() },
                |ctx| -> Result<_, String> {
                    ctx.measure_each_try_then(
                        |_| Ok(vec![3u64, 1, 2]),
                        |buf| {
                            buf.sort_unstable();
                            Ok(buf.len())
                        },
                        |len| RunOut::parity(format!("len={len}")),
                    )
                },
            );
        }
        Ok(())
    }) {
        eprintln!("mel_suite error: {err}");
        std::process::exit(1);
    }
}
```

### Explicit timing & untimed finalization (`case_timed` + `RunCtx`)

Register timed cases with `Suite::case_timed` and choose the `RunCtx` helper that matches your benchmark's lifecycle:

| Method | Timed region | Untimed regions |
|---|---|---|
| `measure` / `measure_try` | All `iters` calls to `work` returning `RunOut` | — |
| `measure_then` / `measure_try_then` | All `iters` calls to `work` returning `T` | Single `finish(last_t) -> RunOut` call after timer stops |
| `measure_each` / `measure_each_try` | Only `work(&mut state)` per iteration | `prep(iter_idx)`, `Drop` of `state` and prior `RunOut` |
| `measure_each_then` / `measure_each_try_then` | Only `work(&mut state) -> T` per iteration | `prep(iter_idx)`, `Drop` of `state` and prior `T`, and single `finish(last_t) -> RunOut` after the loop |
| `measure_scoped` / `measure_scoped_try` / `measure_scoped_then` / `measure_scoped_try_then` | Only `timer.time(...)` / `timer.time_try(...)` inside each iteration's `ScopeTimer` callback | Lexical setup/teardown surrounding `timer.time(...)` (RAII guards, thread scopes) and optional `finish(last_t) -> RunOut` |

When `ctx.iters == 0`, all measurement helpers return `TimedOut::default()` without invoking `prep`, `work`, or `finish`. During the `measure` phase on Unix, `RunCtx` measurement helpers automatically bracket timed work with repeatable `READY\n`/`DONE\n` signals on `MEL_TIMING_FD` (coalescing fast loops to avoid syscall overhead).

### Configuration & telemetry (`RuntimeOpts`, `CaseOpts`, `RunOut`)

- **`RuntimeOpts`**: Optional runtime hints reported in the `init` reply (`jit`, `jit_min_iters`, `jit_loop_iters`, `min_warm_iters`, `min_warm_ms`).
- **`CaseOpts`**: Per-case group, `cold`, iteration/warmup/round bounds, static `extra_info_json`, and static `diagnostics_json` (validated single-line JSON objects; `diagnostics_json` capped at 16 KiB).
- **`RunOut`**: Per-run `parity`, optional `extra_info_json` override, and optional non-gating `diagnostics_json`.
- **`TimingFd`**: On Unix, `Suite::run_main` / `Suite::run_main_result` / `run_with` automatically advertise the `"timing_fd"` capability and emit `READY\n` / `DONE\n` signals when Melpomene provides `MEL_TIMING_FD`.

### In-process protocol testing (`Suite::run_io` & `run_with_io`)

Drive the exact Worker Protocol v1 loop over any `BufRead` + `Write` streams (such as `std::io::Cursor` and `Vec<u8>`) with `TimingFd` disabled:

```rust
use std::io::Cursor;
use mel_suite::{CaseOpts, RunOut, Suite};

let mut suite = Suite::new();
suite.case("add", CaseOpts::default(), || RunOut::parity("42"));

let input = "{\"cmd\":\"init\",\"mode\":\"bench\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"measure\"}\n{\"cmd\":\"quit\"}\n";
let mut output = Vec::new();
suite.run_io(Cursor::new(input.as_bytes()), &mut output).unwrap();
```

`run_with_io(reader, writer, setup)` provides the same stream-driven entry point for lazy `run_with` suites.

## Stdout hygiene

Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logging inside benchmark cases to stderr (`eprintln!`) rather than stdout (`println!`).
