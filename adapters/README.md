# Melpomene Suite Adapters

Melpomene's multi-case suite runner (`suite = true` or `--suite`) speaks one language-agnostic newline-delimited JSON protocol (**Worker Protocol v1**):

1. `{"cmd":"init","protocol":1,"mode":"bench"|"list"|"smoke","filter":null|"...","jit":bool,"seed":uint32}` →
   `{"protocol":1,"cases":[{"id":"...","group":"...","skipped":null|"...","cold":false,"iters":null|N,"min_iters":N,"max_iters":N,"warmup_iters":N,"max_warmup_ms":N,"rounds":N,"target_ms":N,"extra_info":{...},"diagnostics":{...}}],"capabilities":["gc","timing_fd"],"runtime":{"jit":bool,"jit_min_iters":N,"jit_loop_iters":N,"min_warm_iters":N,"min_warm_ms":N},"pid":N,"jit_epoch":N,"stdout_sha256":"...","stdout_len":N}`
   (only `protocol` and `cases[i].id` are required; `"ok": false` or non-null `"error"` fails closed).
2. `{"cmd":"run","idx":0,"id":"...","iters":N,"phase":"warm"|"calibrate"|"measure"|"smoke","round":null|N}` →
   `{"iters":N,"total_ns":...,"parity":...,"extra_info":{...},"diagnostics":{...},"user_ns":...,"sys_ns":...,"peak_mem_bytes":...,"jit_epoch":...,"stdout_sha256":"...","stdout_len":N}`
   (only `iters` and `total_ns` are required).
3. `{"cmd":"quit"}` → exit cleanly (and optional `{"cmd":"gc"}` → `{"ok":true}` when `"gc"` is advertised in `capabilities`).

Melpomene sets `MEL_SUITE_WORKER=1`, `MEL_SUITE_PROTOCOL=1`, `MEL_SUITE_SEED=<uint32>`, and (when active) `MEL_SUITE_FILTER`, `MEL_SUITE_JIT=1`, `MEL_SUITE_LIST=1`, plus any configured `seed_env` keys. Parent-side calibration also honors `MEL_SUITE_TARGET_MS` and `MEL_SUITE_WARMUP_MS`. Optional `stdout_sha256` + `stdout_len` fields verify stdout parity across paired runs; empty captures (`stdout_len = 0`) are normalized to absent so workers that capture stdout compare cleanly with workers that omit these fields.

Any language or binary can speak this protocol directly in ~30 lines without any adapter. This directory provides optional, zero-dependency, thin composable adapters with consistent semantics across Melpomene's supported languages:

| Language | Adapter | `gc` | `timing_fd` | `runtime.jit` | Stdout isolation | Notes |
|---|---|---|---|---|---|---|
| Python | [`python/`](python/) (`mel-suite` on PyPI) / [`python/mel_suite.py`](python/mel_suite.py) | Yes | Yes | Auto (PyPy/GraalPy/CPython JIT; configurable via `RuntimeOpts`) | OS fd-1 capture / `/dev/null` | `mel-suite` CLI runner or `from mel_suite import Suite, run_with`; supports `run_with` lazy init, `run_with_io` / `Suite.run_io` custom streams, `case_timed` (`measure`, `measure_then`, `measure_each`, `measure_each_then`), `case_meta`, `matches_filter`, and `RuntimeOpts`; Melpomene auto-mirrors `MEL_SUITE_SEED` → `PYTHONHASHSEED` for Python suite workers (opt out via `seed_env = []`); honors `MEL_UV_NATIVE=1` to avoid inserting CWD into `sys.path` |
| JavaScript / TypeScript (Node) | [`js/`](js/) (`mel-suite` on npm) / [`js/mel_suite.mjs`](js/mel_suite.mjs) | When `--expose-gc` | Yes | Yes (configurable via `RuntimeOpts`, default `jit_min_iters: 2000`) | Redirects `process.stdout.write` to stderr | `mel-suite` CLI runner or `import { Suite, runWith } from 'mel-suite'` (with bundled `mel_suite.d.ts` TypeScript types); supports `runWith` lazy init, `runWithIo` / `Suite.runIo` custom streams, `caseTimed` (`measure`, `measureThen`, `measureEach`, `measureEachThen`), `caseMeta`, `blackhole`, `matchesFilter`, and `RuntimeOpts`; synchronous timed case callbacks only |
| Rust | [`rust/`](rust/) (`mel-suite` crate) / [`rust/mel_suite.rs`](rust/mel_suite.rs) | No | Yes (Unix) | No (configurable via `RuntimeOpts`) | Route logs to `eprintln!` | Zero-dep `std`-only `#![forbid(unsafe_code)]` Cargo crate (`mel-suite`) or single-file drop-in (`mod mel_suite;`); supports `run_with` lazy init, `run_with_io` custom streams, `case_try`, `case_timed` (`measure_then`, `measure_each_try`, `measure_each_try_then`), `case_meta`, and `RuntimeOpts` |
| Lean 4 | [`lean/`](lean/) (`MelSuite` Lake lib) / [`lean/MelSuite.lean`](lean/MelSuite.lean) | No | Yes (Unix) | No (configurable via `RuntimeOpts`) | Route logs to `IO.eprintln` | Zero-dep stdlib Lake library (`import MelSuite`; `MelSuite.runMain #[...]` / `MelSuite.runWith`) or single-file drop-in; supports `runWith` lazy init, `runIO` / `runWithIO` custom streams, `caseTimed` (`measure`, `measureThen`, `measureEach`, `measureEachThen`), `caseMeta`, `matchesFilter`, and `RuntimeOpts` |
| Kotlin / JVM | [`kotlin/`](kotlin/) (`com.grayvines.melpomene:mel-suite`) / [`MelSuite.kt`](kotlin/src/main/kotlin/com/grayvines/melpomene/MelSuite.kt) | Yes | Yes (Unix) | Yes (configurable, default `jit_min_iters: 2000`) | Redirects `System.out` to `System.err` | Zero-dep Gradle/JVM 17+ library (`com.grayvines.melpomene:mel-suite`) or single-file drop-in; native `suspend` (`runMainSuspendWith`), custom stream sessions (`runSuspendWith`), `caseTimed` (`measureThen`, `measureEach`, `measureEachThen`), `caseMeta`, `@Volatile` blackhole, and `RuntimeOpts` |

## CLI Runner Conventions (`mel_suite.py`, `mel_suite.mjs`)

- **Stdout hygiene**: Worker Protocol v1 frames JSONL on stdout. Adapters without OS-level fd-1 capture (Rust, Lean, and native C extensions under JS/JVM) should route diagnostic logging to stderr.
- **Passing extra arguments via `mel ... -- <args...>`**: Melpomene appends arguments after `--` directly to the suite command (`argv ++ suiteArgs`). Flag-prefixed arguments (e.g. `mel compare -- --scale 2`) are parsed as `suite.args` automatically by `mel_suite.py` and `mel_suite.mjs`. To pass positional extra arguments (not starting with `-`) to these CLI runners, separate them with a second `--`: `mel compare -- -- my_pos_arg`.

## Cross-Adapter Conformance Suite

All five adapters are verified against a single shared wire-level protocol conformance suite in [`conformance/`](conformance/) (`./adapters/conformance/run_conformance.py -v`).
