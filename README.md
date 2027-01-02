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
# Preflight host environment, installed profilers/demanglers, manifest FFI coverage, and CPU jitter noise floor
mel doctor
mel doctor --no-noise --json

# Measure wall/CPU/off-CPU breakdown, owned-code hotspots, hot call paths, and input scaling
mel diagnose --cmd "./my-app input.txt"
mel diagnose --bench attrib
mel diagnose --bench suite --build --smoke -k is_valid -- --max-docs 5
mel diagnose --bench suite -k "is_valid+openapi,!zuora" --owned-prefix "my_pkg/,!my_pkg/benchmarks/"
mel diagnose --bench check_st -k "cslib,navier-stokes-euler"  # diagnose selected cells of a non-suite matrix benchmark
mel diagnose --all -k "cslib" --profiler none               # multi-cell diagnose across default benchmarks
mel diagnose --bench suite --profile-cases 3  # profile top-3 slowest suite cases individually
mel diagnose --bench suite --profile-event alloc  # wall (macOS samply / JVM asprof), lock, or alloc (JVM asprof / JFR)
mel diagnose --bench suite --list -k is_valid
mel diagnose --bench suite --runtime cpython --extra format --save 0001_baseline
mel diagnose --profile profile.json.gz --owned-prefix "my_crate::"  # pure offline profile; add --bench <id> [-k ...] to time + attribute with that benchmark's owned_prefixes
# Classify runtime scaling across >= 3 input sizes (single command or multi-case suite: flat_or_noise, sublinear [O(log N)/O(√N)], linear, n_log_n, quadratic_mixed, superlinear, exponential)
mel diagnose --bench attrib --scale
mel diagnose --bench suite --scale -k "inbox" --profiler auto  # also capture N_min vs N_max emergent hotspots
mel diagnose --bench suite --scale --profiler auto --profile-cases 2  # profile top-2 alert/slowest cases at N_min vs N_max
mel diagnose --cmd "./my-app {input}" --scales 1000,2000,4000,8000

# Fast iteration probe: wall/RSS delta + live or offline owned-code McKenney profile diff
# (multi-cell --all / matrix probe skips live profiling by default; pass --profiler auto|... to opt in)
mel probe
mel probe --bench suite --profile-cases 3  # per-case McKenney diffs for top-3 largest-|Δ| cases
mel probe --bench suite --profile-event alloc  # live JVM allocation McKenney diff (bytes)
mel probe --all -k "parse,validate" --reps 1 --no-warmup --base-runtime ./old-bin --cand-runtime ./new-bin
mel probe --bench check_st -k "cslib" --metric instructions --cand-env MODE=fast --reps 3
mel probe --all --base main --cand WORKTREE --reps 3 --force-build
mel probe --bench suite --runtime cpython -k is_valid --reps 3 --harness-from cand
mel probe --bench suite --base-runtime cpython --cand-runtime pypy -k is_valid --reps 3
mel probe --bench suite --runtime cpython --cand-extra format -k is_valid --reps 3
mel probe --bench suite --cand-args "--analyze" --cand-env MODE=fast --reps 3
mel probe --profile-base before.folded --profile-cand after.folded

# Paired A/B comparison (git refs, local runtime/extras/flag/env A/B, or explicit --cmd-base/--cmd-cand)
mel compare
mel compare --all -v
mel compare --bench suite -k "is_valid+fast,contains" --harness-from cand -- --max-docs 10
mel compare --bench suite --smoke --runtime cpython
mel compare --bench suite --base-runtime cpython --cand-runtime pypy -k is_valid
mel compare --all --base-runtime ./old-bin --cand-runtime ./new-bin -k "parse,validate"
mel compare --bench suite --cand-args "--analyze" --cand-env MODE=fast
mel compare --bench suite --runtime cpython --cand-extra format --verify
mel compare --bench suite --base-runtime cpython --cand-runtime cpython-ft -k is_valid
mel compare --bench macro --runtime pypy --no-verify --save 0002_fast_types
mel compare --base main --cand HEAD --bench attrib --max-regression 1.5 --memory-floor-mb 16
mel compare --cmd-base "./old input" --cmd-cand "./new input" --blocks 32
mel compare --cmd-base "./old input" --cmd-cand "./new input" --metric instructions --min-stack-mb 64

# Manage saved baselines (.melpomene/baselines/), cached uv virtualenvs (.melpomene/venvs/), and warm worktrees (.melpomene/worktrees/)
mel store
mel store show 0001_baseline
mel store diff 0001_baseline 0002_fast_types -v
mel store delete 0001_baseline
mel store cache
mel store cache --clean
```

Every subcommand accepts `--json` (`--format json`) for machine-readable output. All relative deltas follow the `benchstat`/`criterion` sign convention: negative means faster / less memory (e.g. `-18.22%, 1.22x faster`, RSS `-13.24%`), positive means slower / more memory (`+25.00%, 1.25x slower`). Peak RSS is human-formatted (`KiB`/`MiB`/`GiB`) in text output and raw bytes in `--json`.

Live profiling supports `samply`, Linux `perf`, macOS `xctrace`, Python (`--profiler python` or auto-detected for Python commands; CPython 3.15 Tachyon `--native --all-threads` with `[READY, DONE]` attach when permitted, falling back to repeatable `[READY, DONE]` `ITIMER_PROF`), and JVM (`--profiler jvm|jfr|asprof`, auto-detected for `java` commands in `--profiler auto`, preferring `async-profiler` and falling back to built-in JDK Flight Recorder with automatic Linux JDK 25+ `jdk.CPUTimeSample` CPU-burn probing requiring `Count > 0`, `samplingPeriod` weighting, `ExecutionSample` + `NativeMethodSample` fallback, and explicit warnings whenever JFR fallback hides native JNI/FFI frames). Both `diagnose` and `probe` support `--profile-event cpu|wall|lock|alloc` (`wall` off-CPU sampling on macOS `samply` and JVM `async-profiler`; `lock` contention and `alloc` byte-allocation sampling on JVM `async-profiler` and built-in JDK JFR; offline JFR files support `cpu`/`wall`/`lock`/`alloc`, while offline Firefox/`samply` JSON supports `cpu`/`wall` and byte-weighted `alloc`). Multi-case `diagnose` supports `--profile-cases <N>` to profile the top-`N` slowest matched cases individually without cross-case blending, `probe --profile-cases <N>` captures per-case paired McKenney diffs for the top-`N` largest-`|Δ|` matched cases individually, and `diagnose --scale --profiler <backend>` compares `N_min` vs `N_max` profiles to surface emergent and growing owned/external hotspots. Run `mel doctor` to inspect host power/thermal state, installed profilers and demanglers, manifest native-FFI coverage, and CPU jitter noise floor. Native/JVM profiles batch-demangle Rust v0 and C++ symbols via `c++filt` / `llvm-cxxfilt` / `llvm-cxxfilt-*` with an optional secondary `rustfilt` pass (preserving `perf` DSO ownership hints), `owned_prefixes` (prefix and `*`-glob, plus default `std::`/`core::`/`alloc::` stdlib exclusions) automatically match Rust `<crate::Type>::method`, `<&[mut] / *const / *mut / [crate::Type]>::`, and depth-1 `<ExternalType as crate::Trait>::method` frames without matching nested generics, and `mel diagnose` surfaces `Top External Call Paths` whenever external CPU reaches ≥ 20% (or no owned hotspots exist). Offline profiles support folded stacks, `perf script`, `samply`/Firefox Profiler JSON (`.json`/`.json.gz` with optional `.syms.json` sidecar), `xctrace show --format json`, and JFR (`.jfr` binary recordings and `jfr print --json`).

`mel compare` checks stdout and timing-mode parity, persistent asymmetric Apple Silicon E-core skew (`INCONCLUSIVE`, reason `e_core_skew` in `--json`; automatically skipped when `--metric` is ISA/OS-invariant `instructions` or `minor-faults`), peak-RSS regressions, and (when perf and parity pass) configured `[[verify]]` gates, exiting `0` (win, equivalent, or inconclusive), `1` (CLI/config/execution error), `3` (`REGRESSION`), `4` (`MEMORY_REGRESSION`), `5` (`PARITY_MISMATCH`), or `6` (`VERIFY_FAILED`). Across non-suite `diagnose`, `probe`, `compare`, and `store`, Melpomene also records and displays `wait4` OS `rusage` counters (`minor_faults`, `major_faults`, `vol_ctx_switches`, `invol_ctx_switches`, flagging asymmetric involuntary-preemption skew) and hardware CPU counters (`instructions`, `cycles`, `ipc` via Apple Silicon `proc_pid_rusage` or Linux `perf_event_open(2)` when permitted). When `--metric instructions` or `cycles` appears far below total user CPU time (indicating forked child processes excluded from macOS task-scoped PMU counters), `compare` emits a `pmu_warning` recommending `--metric user`, `wall`, or `minor-faults`. In local runtime-pair `compare` and `probe`, Melpomene warns on stderr when non-`uv` baseline and candidate executables resolve to the same file or byte-identical binaries. Multi-cell `compare` and `probe` (`--all`, `-k`, or multi-point `[benchmarks.matrix]`) print aligned summary tables with homogeneous-metric per-group and overall geometric-mean rollups (and matching JSON fields); multi-cell `probe` defaults to `--profiler none` (with an explanatory note; pass `--profiler auto|...` to opt in). Detached git worktrees isolate `HEAD`/ref commits, safely share compatible `.lake/packages`/`.venv` caches (using APFS/reflink CoW clones with rewritten `.venv/bin/*` shebangs when available) and explicit `share_paths` (disable with `--no-share-caches`), and populate local git submodules hermetically. Set `warm_worktrees = true` (or pass `--warm-worktrees` / `--no-warm-worktrees`) to persist locked reusable worktree slots under `.melpomene/worktrees/` so gitignored incremental build artifacts (`target/`, `build/`, `.lake/build/`) survive across `probe`/`compare` runs; clean warm slots automatically skip redundant `build_cmd` invocations via content-addressed build stamps (keyed on commit SHA, shared-path fingerprints, submodules, ambient toolchain env, and verified build outputs; pass `--force-build` to bypass, and inspect or prune with `mel store cache [--clean]`).

## Configuration

`mel` works zero-config with `--cmd` / `--cmd-base` / `--cmd-cand`, or reads `melpomene.toml` (override with `--config <path>`):

```toml
build_cmd = "cargo build --release"   # auto-detected for Lean, Rust, Go, Make; set false to disable (also overridable per [[benchmarks]])
# build_timeout_seconds = 900         # optional build_cmd timeout in seconds (default: 300; also overridable per [[benchmarks]])
share_caches = true                   # share matching .lake/packages / .venv into detached worktrees
# warm_worktrees = true               # reuse locked .melpomene/worktrees/{base,cand} slots across runs to preserve incremental build artifacts
share_paths = [".cache/benchmarks"]   # extra relative paths to CoW-clone/share into worktrees (merged with per-benchmark share_paths)
owned_prefixes = ["my_pkg/", "!my_pkg/benchmarks/"]  # prefixes (incl. Rust <crate::Type>::method) or * globs with optional ! exclusions (e.g. "pypy_g_*", "!pypy_g_ll_*")
# min_stack_mb = 64                   # optional raise-only RLIMIT_STACK floor in MiB for benchmarks, build_cmd, [[verify]], and live profilers (overridable via --min-stack-mb)

# Shared defaults for all uv-managed runtimes (structured, inline, and CLI uv:... specs)
[uv]
groups = ["test"]                     # optional: python_preference, extras, all_extras, packages, no_dev, no_default_groups, no_project, no_install_project, offline

[runtimes]
cpython    = "uv:3.15"                # use "uv:3.15+gil" to force GIL; "uv:3.15t" for free-threaded
cpython-ft = "uv:3.15t"
pypy       = "uv:pypy3.12"            # JIT auto-detected from python spec (enforces >= 32 blocks)

# Optional structured override for a single uv runtime (inherits omitted keys from [uv])
# [runtimes.cpython_fmt]
# python = "3.15+gil"
# extras = ["format"]

# Optional structured non-uv command runtime (exe + default args/env/jit; splices args for standalone {runtime})
# [runtimes.my_tool_fast]
# exe = "./target/release/my-tool"
# args = ["--fast"]
# env = { TOOL_MODE = "fast" }
# jit = false

[vars]
fixtures = "${DATA_DIR:-{repo_root}/.cache/fixtures}"  # manifest-local {fixtures} placeholder (not leaked to child env)

[env]
MY_DATA = "{fixtures}"  # applied to build_cmd, benchmarks, and [[verify]] (supports ${VAR:-default}, {repo_root}, and [vars])

[objectives]
rope_percent = 1.0
max_regression_percent = 2.0
layout_floor_percent = 3.0
max_memory_regression_pct = 25.0
memory_floor_mb = 0.0                 # ignore peak RSS increases <= N MiB (AND with max_memory_regression_pct; overridable per [[benchmarks]] and via --memory-floor-mb)
blocks = 32
# metric = "wall"                     # default primary metric for non-suite benchmarks: wall, instructions, cycles, user, or minor-faults (suite benchmarks default to wall)

[[benchmarks]]
id = "parse"
command = "{runtime} bench.py --n {input}"
scales = ["1000", "2000", "4000", "8000"]
# default = false                     # optional: exclude from `--all` and bare default selection (run via `--bench parse`)
# runtimes = ["cpython", "pypy"]      # simple runtime list, OR use [benchmarks.matrix] / top-level [matrix]
# jit = true                          # optional explicit JIT override
# suite = true                        # multi-case suite speaking language-agnostic JSONL Worker Protocol v1
# seed_env = ["MY_HASH_SEED"]         # optional env vars mirrored with MEL_SUITE_SEED (Python workers auto-mirror PYTHONHASHSEED unless overridden; [] disables)
# timeout_seconds = 600               # optional per-benchmark timeout (default: 300s suite, 120s single)
# min_stack_mb = 64                   # optional per-benchmark RLIMIT_STACK floor in MiB
# blocks = 8                          # optional per-benchmark block budget (explicit override of [objectives].blocks and JIT 32-block floor; CLI --blocks / --min-win-blocks also honor explicit overrides with a note when < 32 on JIT)
# metric = "instructions"             # optional per-benchmark primary metric (non-suite)
# build_cmd = "cargo build --release" # optional per-benchmark build command (or false to disable)
# build_timeout_seconds = 600         # optional per-benchmark build timeout in seconds
# share_paths = ["web/dist"]          # optional per-benchmark worktree share_paths (merged with top-level)
# owned_prefixes = ["my_crate::"]     # optional per-benchmark ownership patterns (overrides top-level; [] clears)
# rope_percent = 1.0                  # optional per-benchmark objective overrides (precedence: CLI > [[benchmarks]] > [objectives])
# max_regression_percent = 2.0
# layout_floor_percent = 0.0          # e.g. 0.0 for JIT stacks, 3.0 for AOT
# max_memory_regression_pct = 20.0
# memory_floor_mb = 16.0
# env = { EXTRA = "1" }               # optional per-benchmark env overrides (also passed to per-benchmark build_cmd)

# Cartesian-product matrix (runtime x extras x args x env x custom {var} axes, with optional exclude)
[benchmarks.matrix]
runtime = ["cpython", "cpython-ft", "pypy"]
extras  = [[], ["format"]]            # expands to parse[extras=none]@cpython, parse[extras=format]@cpython, ...
# exclude = [{ runtime = "pypy", extras = ["format"] }]

[[verify]]
name = "tests"
# benchmarks = ["parse"]              # optional: only run this gate when one of these benchmark IDs is active
command = "{runtime} -m pytest -q"    # expands once per active runtime
timeout_seconds = 180
# min_stack_mb = 64                   # optional per-gate RLIMIT_STACK floor in MiB
# env = { EXTRA = "1", BIN = "{runtime_exe}" } # optional per-gate env overrides ({runtime} splices exe+args+env; {runtime_exe} expands to the executable path only, safe for runtimes with args)
```

### Steady-State Timing (`MEL_TIMING_FD`)

Benchmarks run under `diagnose` (including `--scale`), `probe`, and `compare` receive an optional control pipe in `MEL_TIMING_FD`. Write `READY\n` after loading fixtures and warming up (e.g. PyPy JIT warmup) and optionally `DONE\n` before teardown to measure only the steady-state window on Melpomene's monotonic clock:

```python
import os
fd = int(os.environ.get("MEL_TIMING_FD", "-1"))
# ... load fixtures & warm up ...
if fd >= 0: os.write(fd, b"READY\n")
# ... measured work ...
if fd >= 0: os.write(fd, b"DONE\n")
```

Benchmarks that ignore `MEL_TIMING_FD` are timed full-process as usual. Signals must be newline-terminated (`\n` or `\r\n`); lines over 64 bytes, embedded NUL bytes, unknown lines, `DONE` before `READY`, and duplicate signals are ignored. In `compare` and `probe`, baseline and candidate must consistently agree on emitting `READY` across all runs (otherwise `PARITY_MISMATCH`, exit `5`); `diagnose` (including `--scale`) also requires consistent `READY` usage across runs (exit `1` on mismatch). `MEL_TIMING_FD` is unset for `build_cmd` and `[[verify]]`; all live profilers automatically scope captured samples to repeatable `[READY, DONE]` windows when steady-state timing is active — `samply` (outer FIFO wrap on both macOS and Linux with zero macOS SIP `/bin/sh` conflict), `xctrace`, `perf`, and JVM (`async-profiler` and JFR) via direct in-process raw-byte Lean POSIX FIFO monitoring (zero shell reader subprocess, NTP drift guard), and Python via Tachyon attach or `ITIMER_PROF` pipes.

### Multi-Case Suites (`suite = true`, `diagnostics`, `-k`, `--list`, `--smoke`, `--harness-from`, `--`)

Set `suite = true` on a `[[benchmarks]]` entry (or pass `--suite` with ad-hoc `--cmd` / `--cmd-base` / `--cmd-cand`) to run any language or binary as a persistent multi-case suite over Melpomene's **JSONL Worker Protocol v1** (`MEL_SUITE_WORKER=1`).

- **Language-agnostic Worker Protocol v1 (~30–50 LOC in any language)**: Melpomene owns warmup, JIT stabilization, iteration calibration, `-k` case filtering, randomized interleaving, `--list`, `--smoke`, parity checks, and deterministic replay profiling. Workers implement just 3 newline-delimited JSON commands on stdin/stdout (with `MEL_SUITE_WORKER=1`, `MEL_SUITE_PROTOCOL=1`, `MEL_SUITE_SEED=<uint32>`, and optional `MEL_SUITE_FILTER`, `MEL_SUITE_JIT=1`, `MEL_SUITE_LIST=1`, `MEL_SUITE_TARGET_MS`, `MEL_SUITE_WARMUP_MS`):
  1. `{"cmd":"init","protocol":1,"mode":"bench"|"list"|"smoke","filter":null|"...","jit":bool,"seed":uint32}` → `{"protocol":1,"cases":[{"id":"...","group":"...","skipped":null|"...","cold":false,"iters":null|N,"min_iters":N,"max_iters":N,"warmup_iters":N,"max_warmup_ms":N,"rounds":N,"target_ms":N,"extra_info":{...},"diagnostics":{...}}],"capabilities":["gc","timing_fd"],"runtime":{"jit":bool,"jit_min_iters":N,"jit_loop_iters":N,"min_warm_iters":N,"min_warm_ms":N},"pid":N,"jit_epoch":N,"stdout_sha256":"...","stdout_len":N}` (only `protocol` and `cases[i].id` are required; `"ok": false` or non-null `"error"` fails closed).
  2. `{"cmd":"run","idx":0,"id":"...","iters":N,"phase":"warm"|"calibrate"|"measure"|"smoke","round":null|N}` → `{"iters":N,"total_ns":...,"parity":...,"extra_info":{...},"diagnostics":{...},"user_ns":...,"sys_ns":...,"peak_mem_bytes":...,"jit_epoch":...,"stdout_sha256":"...","stdout_len":N}` (only `iters` and `total_ns` are required; empty `stdout_len = 0` normalizes to omitted so cross-language comparisons work seamlessly).
  3. `{"cmd":"quit"}` → exit cleanly (and optional `{"cmd":"gc"}` → `{"ok":true}` when `"gc"` is advertised in `capabilities`).
- **Symmetric thin adapters (`adapters/`)**: Melpomene core has zero language-specific suite code. Optional, zero-dependency, composable Worker Protocol v1 adapters live symmetrically under [`adapters/`](adapters/README.md) for Python (`adapters/python/` `mel-suite` on PyPI / `adapters/python/mel_suite.py`), JavaScript/TypeScript (`adapters/js/` `mel-suite` on npm / `adapters/js/mel_suite.mjs`), Rust (`adapters/rust/` `mel-suite` crate / `adapters/rust/mel_suite.rs`), Lean 4 (`adapters/lean/` `MelSuite` Lake library / `adapters/lean/MelSuite.lean`), and Kotlin/JVM (`adapters/kotlin/` `com.grayvines.melpomene:mel-suite` library / `adapters/kotlin/src/main/kotlin/com/grayvines/melpomene/MelSuite.kt`). Any other language can speak the 3-command JSONL protocol directly without an adapter.
- **Non-gating `diagnostics`**: Cases may attach structured per-case telemetry (e.g. `{"cache_hits": 42, "alloc_bytes": 12345}`) via `diagnostics` on `init` and/or `run` replies (shallow-merged per case, capped at 16 KiB). Unlike `parity` and `extra_info`, `diagnostics` **never** triggers `PARITY_MISMATCH` or `store diff` warnings; instead Melpomene surfaces compact inline values in `diagnose` / `store show` and `diagnostics_diff` tables across `probe`, `compare`, and `store diff`.
- **Independent waves, locked calibration, & paired seeds**: A separate calibration wave locks per-case `iters`, `rounds`, and independent aggregate weights while verifying initial parity; each measured block spawns a fresh paired `(baseline, candidate)` worker pair with a shared 32-bit `MEL_SUITE_SEED` (automatically mirrored into `PYTHONHASHSEED` for Python suite workers unless overridden via `seed_env` or opted out via `seed_env = []`, or into any explicitly configured `seed_env` vars), concurrent warmup, and randomized interleaved hot rounds per case (enforcing parent-side timeouts, graceful `quit` cleanup, and process-group teardown). `MEL_SUITE_*` variables are scrubbed from `build_cmd` and `[[verify]]`.
- **Statistics & reporting**: Multi-case suites split `α` evenly between an equal-weighted linear aggregate test and exact-`Rat` Holm–Bonferroni step-down across all active cases, using scale-invariant residuals for drift checks, Tier-2 suspected-regression guards, and `-v` / `--verbose` full aligned per-case tables alongside summary highlights.
- **Filtering (`-k` / `--filter`), discovery (`--list`), & smoke checks (`--smoke`)**: Works uniformly for every `suite = true` / `--suite` binary or script, multi-cell matrix benchmarks (`--bench <id> -k ...` on `diagnose`, `probe`, and `compare`), and `--all -k` manifests (plain benchmarks + suites; opt-in `default = false` benchmarks are excluded from `--all` and bare defaults unless explicitly selected with `--bench <id>`). Supports comma-separated OR, `+` AND, and `!` NOT clauses (e.g. `-k "is_valid+openapi,!zuora"`). `--list` inspects matched active/skipped cases without executing benchmark bodies; `--smoke` runs each matched case once (`iters = 1`, `phase = "smoke"`) and verifies `parity`/`extra_info` without timing loops.
- **Custom arguments (`-- <args...>`)**: Arguments after `--` on `diagnose`, `compare`, or `probe` are appended directly to suite commands (e.g. `./my-bench -- --max-docs 50` invokes `./my-bench --max-docs 50`).
- **Language-agnostic harness pinning (`{harness_root}` & `--harness-from <base|cand>`)**: Use `{harness_root}` in a benchmark command or `env` (e.g. `command = "node {harness_root}/bench/suite.mjs"` or `HARNESS = "{harness_root}"`) so `--harness-from base|cand` runs the exact same benchmark harness from one git ref against both base and candidate code without triggering case-count `PARITY_MISMATCH`.
- **Local runtime/extras/flag/env A/B comparisons (`--base-runtime`/`--cand-runtime`, `--base-args`/`--cand-args`, `--base-env`/`--cand-env`, `--extra`/`--all-extras`/`--no-extras`, `--base-extra`/`--cand-extra`), `[uv]` defaults, & matrix products**: Compare or probe any two configured `[runtimes]` entries (including structured non-`uv` `[runtimes.<name>]` tables with `exe`, `args`, `env`, and `jit`), arbitrary local binary paths (`--all --base-runtime ./old-bin --cand-runtime ./new-bin`), repeatable per-side flags/env (`--cand-args "--analyze" --cand-env MODE=fast`, also usable alongside explicit `--base`/`--cand` git refs), inline `uv:<python>` specs, or orthogonal project extras (`--runtime cpython --cand-extra format`, repeatable `--extra`, `--all-extras`, `--no-extras`, `--base-no-extras`) across a single benchmark, a `[benchmarks.matrix]` benchmark, or `--all` / `--all -k` directly in the working tree with `{repo_root}`, `[vars]`, `[env]`, and default JIT `minWin ≥ 32` (explicitly overridable via per-benchmark `blocks` or CLI `--blocks`/`--min-win-blocks`)—no git worktrees required. Shared `[uv]` defaults (`groups`, `extras`, `python_preference`, `offline`, etc.) apply automatically to structured `[runtimes.<name>]`, inline `uv:...`, and CLI runtime specs; `[benchmarks.matrix]` (or top-level `[matrix]`) expands Cartesian products over orthogonal `runtime`, `extras`, `args`, `env`, and custom `{var}` axes with `exclude` rules. `uv`-managed runtimes provision content-addressed, `flock`-serialized, non-editable virtualenvs under `.melpomene/venvs/` (keyed by commit SHA for git refs, source fingerprint for `WORKTREE`, or manifests alone for deps-only/`no_project` runtimes, with `PYTHONSAFEPATH=1` and cleared ambient `PYTHONPATH` isolating installed `site-packages/` across pure-Python and native-extension projects—opt out via `[env] PYTHONSAFEPATH = ""` if a standalone script must import sibling CWD helpers, and note that `PYTHONSAFEPATH` requires CPython 3.11+ natively while `mel_suite.py` and the Python profiler honor it on 3.10/PyPy too; manage with `mel store cache [--clean]`). Because code is unchanged in local runtime/extras A/B mode, `[[verify]]` is skipped by default (opt in with `--verify`) and explicit per-runtime skipped cases are intersected without triggering `PARITY_MISMATCH`.
- **Saved baselines (`--save` & `mel store`)**: Persist snapshots atomically (`flock`-locked, no-clobber unless `--overwrite`, written before emitting JSON stdout) to `.melpomene/baselines/<name>.json` from `diagnose --save <name>` or `compare --save <name>`, recording workload identity (`runtime_spec`, `filter`, `suite_args`, per-case `parity`/`extra_info`), non-gating `diagnostics`, and measurement quality (`p_core_share_bps`, medians/IQRs, `iters`). `diagnose --save` and `compare --save` refuse saving E-core-contaminated (`< 90%` P-core) or drifted/low-`df_eff` baselines, and `mel store diff` flags any workload-identity, subset, or quality mismatch.
