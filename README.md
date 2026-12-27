# Melpomene

Melpemone (or `mel`) is a performance advisor and benchmark comparison CLI (`mel`) for optimizing programs.
It measures a program against its benchmark suite and suggests how to optimize it.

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

# Measure wall/CPU/off-CPU breakdown and owned-code hotspots (live or offline profile)
mel diagnose --cmd "./my-app input.txt"
mel diagnose --bench attrib
mel diagnose --profile profile.json.gz --owned-prefix "my_crate::"

# Paired A/B comparison (defaults to git HEAD vs WORKTREE using melpomene.toml)
mel compare
mel compare --base main --cand HEAD --bench attrib
mel compare --cmd-base "./old input" --cmd-cand "./new input" --blocks 32

# Diff owned-code costs between two profiles
mel diff-profiles before.folded after.folded

# Classify runtime scaling across >= 3 input sizes
mel scale --cmd "./my-app {input}" --scales 1000,2000,4000,8000
```

Every subcommand accepts `--json` (`--format json`) for machine-readable output.

Offline profiles support folded stacks, `perf script`, `samply`/Firefox Profiler JSON (`.json`/`.json.gz` with optional `.syms.json` sidecar), and `xctrace show --format json`.

`mel compare` checks stdout parity and peak-RSS regressions on every run, exiting `0` (win, equivalent, or inconclusive), `3` (`REGRESSION`), `4` (`MEMORY_REGRESSION`), or `5` (`PARITY_MISMATCH`).

## Configuration

`mel` works zero-config with `--cmd` / `--cmd-base` / `--cmd-cand`, or reads `melpomene.toml` (override with `--config <path>`):

```toml
build_cmd = "cargo build --release"   # auto-detected for Lean, Rust, Go, Make; set false to disable
owned_prefixes = ["my_crate::"]

[objectives]
rope_percent = 1.0
max_regression_percent = 2.0
layout_floor_percent = 3.0
max_memory_regression_pct = 25.0
blocks = 32

[[benchmarks]]
id = "parse"
command = "./target/release/my-app {input}"
scales = ["1000", "2000", "4000", "8000"]
```
