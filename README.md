# Melpomene

Melpomene (`mel`) is a performance advisor and benchmark comparison CLI for optimizing programs.
It measures a program against its benchmark suite, profiles owned-code hotspots, and gates candidate changes statistically across runtimes and verification checks.

## Build

Requires Lean (toolchain pinned in [`lean-toolchain`](lean-toolchain)) and a C compiler.

```sh
lake build                  # builds .lake/build/bin/mel
lake test                   # runs the test suite
lake build MelpomeneProofs  # verifies formal proofs
```

## Usage

```sh
# Check environment, available profilers (samply, perf, xctrace), and noise floor
mel doctor

# Measure wall/CPU/off-CPU breakdown, owned-code hotspots, and hot call paths
mel diagnose --cmd "./my-app input.txt"
mel diagnose --bench attrib
mel diagnose --bench suite -k "is_valid,!fhir"
mel diagnose --profile profile.json.gz --owned-prefix "my_crate::"

# Fast iteration probe: wall/RSS delta + owned-code McKenney profile diff (HEAD vs WORKTREE)
mel probe
mel probe --bench suite --runtime cpython -k is_valid --reps 3

# Paired A/B comparison (defaults to git HEAD vs WORKTREE using melpomene.toml)
mel compare
mel compare --all
mel compare --bench suite -k "is_valid,contains"
mel compare --bench macro --runtime pypy --no-verify
mel compare --base main --cand HEAD --bench attrib
mel compare --cmd-base "./old input" --cmd-cand "./new input" --blocks 32

# Diff owned-code costs between two offline profiles
mel diff-profiles before.folded after.folded

# Classify runtime scaling across >= 3 input sizes
mel scale --bench attrib
mel scale --cmd "./my-app {input}" --scales 1000,2000,4000,8000
```

Every subcommand accepts `--json` (`--format json`) for machine-readable output.

Live profiling supports `samply`, Linux `perf`, macOS `xctrace`, and Python (`--profiler python` or auto-detected for Python commands). Offline profiles support folded stacks, `perf script`, `samply`/Firefox Profiler JSON (`.json`/`.json.gz` with optional `.syms.json` sidecar), and `xctrace show --format json`.

`mel compare` checks stdout and timing-mode parity, peak-RSS regressions, and (when perf and parity pass) configured `[[verify]]` gates, exiting `0` (win, equivalent, or inconclusive), `1` (CLI/config/execution error), `3` (`REGRESSION`), `4` (`MEMORY_REGRESSION`), `5` (`PARITY_MISMATCH`), or `6` (`VERIFY_FAILED`). Detached git worktrees isolate `HEAD`/ref commits, safely share compatible `.lake/packages`/`.venv` caches and local virtualenvs (disable with `--no-share-caches`), and populate local git submodules hermetically.

## Configuration

`mel` works zero-config with `--cmd` / `--cmd-base` / `--cmd-cand`, or reads `melpomene.toml` (override with `--config <path>`):

```toml
build_cmd = "cargo build --release"   # auto-detected for Lean, Rust, Go, Make; set false to disable
share_caches = true                   # share matching .lake/packages / .venv into detached worktrees
owned_prefixes = ["my_crate::"]

[runtimes]
cpython = ".nox/tests-3-15/bin/python"
pypy    = ".nox/tests-pypy3-12/bin/python"

[env]
MY_DATA = "/path/to/fixtures"         # applied to build_cmd, benchmarks, and [[verify]]

[objectives]
rope_percent = 1.0
max_regression_percent = 2.0
layout_floor_percent = 3.0
max_memory_regression_pct = 25.0
blocks = 32

[[benchmarks]]
id = "parse"
command = "{runtime} bench.py --n {input}"
scales = ["1000", "2000", "4000", "8000"]
runtimes = ["cpython", "pypy"]        # JIT runtimes (e.g. PyPy) automatically enforce >= 32 blocks
# jit = true                          # optional explicit JIT override
# suite = true                        # multi-case suite reporting per-case timings via MEL_SUITE_OUT
# env = { EXTRA = "1" }               # optional per-benchmark env overrides

[[verify]]
name = "tests"
command = "{runtime} -m pytest -q"    # expands once per active runtime
timeout_seconds = 180
# env = { EXTRA = "1" }               # optional per-gate env overrides
```

### Steady-State Timing (`MEL_TIMING_FD`)

Benchmarks run under `diagnose`, `probe`, `compare`, and `scale` receive an optional control pipe in `MEL_TIMING_FD`. Write `READY\n` after loading fixtures and warming up (e.g. PyPy JIT warmup) and optionally `DONE\n` before teardown to measure only the steady-state window on Melpomene's monotonic clock:

```python
import os
fd = int(os.environ.get("MEL_TIMING_FD", "-1"))
# ... load fixtures & warm up ...
if fd >= 0: os.write(fd, b"READY\n")
# ... measured work ...
if fd >= 0: os.write(fd, b"DONE\n")
```

Benchmarks that ignore `MEL_TIMING_FD` are timed full-process as usual. Signals must be newline-terminated (`\n` or `\r\n`); lines over 64 bytes, unknown lines, `DONE` before `READY`, and duplicate signals are ignored. In `compare` and `probe`, baseline and candidate must consistently agree on emitting `READY` across all runs (otherwise `PARITY_MISMATCH`, exit `5`); `diagnose` and `scale` also require consistent `READY` usage across runs (exit `1` on mismatch). `MEL_TIMING_FD` is unset for `build_cmd` and `[[verify]]`; Python live profiling automatically scopes samples to `[READY, DONE]` when steady-state timing is active, while native live profilers (`samply`, `perf`, `xctrace`) capture whole-process execution.

### Multi-Case Suites (`suite = true`, `{py_suite}`, `-k` / `--filter`)

Set `suite = true` on a `[[benchmarks]]` entry (or pass `--suite`) when a single process measures multiple benchmark cases and writes `{"cases": [{"id": "...", "group": "...", "total_ns": 12345, "iters": 100, "parity": "...", "extra_info": {...}, "skipped": null}]}` to `MEL_SUITE_OUT`.

- **Locked calibration**: Block 0 calibrates per-case `iters` on baseline and passes `{id: iters}` via `MEL_SUITE_CALIBRATION` to candidate warmup and every randomized measured block, checking case-set, `iters`, `parity`, `extra_info`, and skip-status parity fail-closed (`PARITY_MISMATCH`, exit `5`).
- **Statistics & reporting**: Multi-case suites split `α` evenly between an equal-weighted linear aggregate test and exact-`Rat` Holm–Bonferroni step-down across all active cases, reporting equal-weighted aggregate + 95% CI, overall & per-group geometric means, certified regressions/speedups, and skipped cases.
- **Filtering (`-k` / `--filter`)**: Comma-separated case-insensitive include/`!exclude` substrings (e.g. `-k "is_valid,!fhir"`) forwarded via `MEL_SUITE_FILTER` (or filtering `[[benchmarks]]` IDs under `compare --all` on non-suite configs).
- **Zero-dependency Python runner (`{py_suite}`)**: Commands containing `{py_suite}` (e.g. `command = "{runtime} {py_suite} benchmarks"`) expand to Melpomene's bundled stdlib Python suite driver, which discovers `bench_*.py` files and `bench_*(b)` functions (`b.selected(name)`, `b.case(name, fn, *args, expect=..., iters=..., extra_info=...)`, `b.skip(name, reason)`), warms up CPython/PyPy JITs, auto-calibrates/locks iterations, and signals `MEL_TIMING_FD` for scoped Python live profiling. `MEL_SUITE_*` variables are scrubbed from `build_cmd` and `[[verify]]`.
