# Cross-Adapter Worker Protocol v1 Conformance Suite

[`run_conformance.py`](run_conformance.py) executes the **exact same wire-level Worker Protocol v1 test scenarios** against all five zero-dependency adapters (Python, JS/TS, Rust, Kotlin/JVM, and Lean 4) using minimal canonical fixtures under [`fixtures/`](fixtures/) (and [`ConformanceFixture.kt`](../kotlin/src/test/kotlin/com/grayvines/melpomene/ConformanceFixture.kt) in Kotlin's `test` source set so it never enters the published JAR).

## What It Verifies Across All 5 Adapters

1. **Lazy `--list` initialization & `RuntimeOpts`**: `MEL_CONF_FAIL_ON_SETUP=1` does not fail in `mode = "list"`, `case_meta`/`skip` hints (`cold`, `iters`, `min_iters`, `max_iters`, `warmup_iters`, `max_warmup_ms`, `rounds`, `target_ms`, `extra_info`, `diagnostics`, `skipped`) serialize identically, `::` and `[` default group derivation matches, `"timing_fd"` capability is advertised on POSIX, and `RuntimeOpts` overrides (`jit = false`, `min_warm_iters = 4`, `min_warm_ms = 12`) match.
2. **Filter syntax & env isolation**: case-insensitive `,` (OR), `+` (AND), `!` (NOT) clauses in `InitCtx.selected`, empty match sets, and `init.filter = null` ignoring ambient `MEL_SUITE_FILTER`.
3. **Run phases, untimed setup/teardown/finish, `extra_info`, `diagnostics`, and `gc`**: `warm`, `calibrate`, `measure`, `smoke`, `round`, `seed`, `gc` (including Node `--expose-gc`), `< 30 ms` measured `total_ns` despite `200 ms` of untimed `setup`/`teardown`/`finish` (`40 ms` per phase so any single leaked phase fails deterministically), static `extra_info` fallback, per-run `extra_info` override, and dynamic `diagnostics`.
4. **Smoke mode**: `init(mode = "smoke")` + `run(phase = "smoke")`.
5. **`MEL_TIMING_FD` lifecycle**: real OS pipe verifies no `READY` before `measure`, exact `READY\nDONE\n` across multiple `measure` rounds + `quit`, `DONE\n` on EOF without `quit`, and `MEL_TIMING_FD < 3` ignored without corrupting stdio.
6. **Fail-closed protocol & case errors**: malformed JSON, non-object JSON (`[]`), `run` before `init`, `gc` before `init` (when `gc` capability is advertised), duplicate `init`, `init` setup failure, unknown `cmd`, out-of-bounds `idx`, `iters = 0`, running `case_meta`, running `skip`, oversized `diagnostics` (> 16 KiB), and `work` error with guaranteed `teardown`/`Drop` execution + primary error preservation — every failure must exit non-zero and emit `{"ok":false,"error":"..."}`.

## Running Locally

Run all five adapters (requires `uv`, `node`, `rustc`, `gradle` + `java`, and `lake build MelSuite`):

```sh
./adapters/conformance/run_conformance.py -v
```

Or run a single adapter:

```sh
./adapters/conformance/run_conformance.py --adapter python -v
./adapters/conformance/run_conformance.py --adapter js -v
./adapters/conformance/run_conformance.py --adapter rust -v
./adapters/conformance/run_conformance.py --adapter kotlin -v
lake env ./adapters/conformance/run_conformance.py --adapter lean -v
```
