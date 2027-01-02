# Example `melpomene.toml` Manifests

Every manifest in this directory is validated against `Melpomene.Config.loadConfig` in `lake test`.
Melpomene also works zero-config (`mel diagnose --cmd ...`, `mel probe`, `mel compare`) and auto-detects build commands for Lean, Rust, Go, Python, and Make repositories.

## Samples

- [jsonschema.toml](jsonschema.toml) — multi-runtime Python `mel-suite` benchmark using `[uv]` shared defaults, concise inline `"uv:..."` aliases (CPython 3.15, free-threaded 3.15t, PyPy 3.12), top-level `[matrix]` runtime inheritance with `[benchmarks.matrix]` `extras`, and `virtue` verification.
- [referencing.toml](referencing.toml) — pure Python library with `mel-suite`, `[uv]` defaults, `uv`-provisioned CPython/PyPy runtimes, and `pytest` verification.
- [rpylean.toml](rpylean.toml) — RPython-to-C binary with `warm_worktrees = true`, structured `[runtimes.rpylean]` / `[runtimes.rpylean_nojit]` (`args = ["--jit", "off"]`, `jit = true|false`), `share_paths = [".env"]`, `*` glob patterns in `owned_prefixes`, `build_timeout_seconds = 900`, `min_stack_mb = 64`, per-benchmark `metric`, `blocks`, `rope_percent`, `max_regression_percent`, and `memory_floor_mb`, opt-in (`default = false`) heavy benchmarks, `[vars]` corpus paths, `[benchmarks.matrix] input` corpora (supporting git-ref `--all`, `--base-runtime rpylean_nojit --cand-runtime rpylean`, matrix `-k`, and binary-vs-binary A/B for `diagnose`, `probe`, and `compare`), and post-compare `RPYLEAN_BIN = "{runtime_exe}"` test verification.
- [rust-criterion.toml](rust-criterion.toml) — Rust release binary with `{input}` scaling sizes (`mel diagnose --scale` / `mel compare`) and `cargo test --release`.
- [melpomene-self.toml](melpomene-self.toml) — self-hosted Lean 4 binary verifying both `lake build MelpomeneProofs` and `lake test`.

## Schema Reference

| Section / Key | Description |
|---|---|
| `build_cmd`, `build_timeout_seconds` | Build command (`false` disables auto-detected builds; language is auto-detected from repo markers) and optional build timeout in seconds (default `300`). |
| `min_stack_mb` | Optional raise-only child `RLIMIT_STACK` floor in MiB (overridable per `[[benchmarks]]`/`[[verify]]` or via `--min-stack-mb`). |
| `share_caches`, `share_paths`, `warm_worktrees` | Share/CoW-clone matching `.lake/packages`, `.venv`, and extra relative paths into detached git worktrees; `warm_worktrees = true` persists locked reusable worktree slots under `.melpomene/worktrees/` so incremental build artifacts (`target/`, `build/`, `.lake/build/`) survive across runs, skipping redundant `build_cmd` invocations via content-addressed build stamps (bypass with `--force-build`). |
| `owned_prefixes` | Symbol/file prefixes or `*` glob patterns attributed to owned code in profiles (supports `!` exclusions, e.g. `"pypy_g_*"`, `"!pypy_g_ll_*"`). |
| `[vars]` | Manifest-local template variables expanded sequentially (`${VAR:-default}`, `{repo_root}`, and earlier `[vars]`) and substituted as `{var}` across `[uv]`, `[runtimes]`, `[matrix]`, `[env]`, `build_cmd`, `[[benchmarks]].command`, `[[benchmarks]].build_cmd`, `[[benchmarks]].env`, and `[[verify]].command` without leaking into child `envp`. |
| `[uv]` | Shared defaults for all `uv`-managed runtimes (`python_preference`, `extras`, `all_extras`, `groups`, `packages`, `no_dev`, `no_default_groups`, `no_project`, `no_install_project`, `offline`). |
| `[runtimes]` / `[runtimes.<name>]` | String executable/alias paths, inline `"uv:<python>"` (e.g. `"uv:3.15"`, `"uv:3.15t"`, `"uv:pypy3.12"`), structured `uv` tables (same fields as `[uv]` plus `python`, `jit`), or structured non-`uv` command tables (`exe`, optional `args` array/string, `env`, `jit`). Extras are configured orthogonally via `[uv]`, `[runtimes.<name>]`, `[benchmarks.matrix] extras`, or CLI `--extra` / `--all-extras` / `--no-extras` (and `--base-extra` / `--cand-extra`); per-side CLI flags/env use repeatable `--base-args`/`--cand-args` and `--base-env`/`--cand-env`. |
| `[matrix]` / `[benchmarks.matrix]` | Cartesian-product axes (`runtime`, `extras`, `args`, `env.<VAR>`, custom `{var}` placeholders) plus `exclude` rules (capped at 256 cells). Per-benchmark `[benchmarks.matrix]` automatically inherits `runtime` from top-level `[matrix]` when it omits `runtime` and `runtimes`. |
| `[env]` | Environment variables applied to `build_cmd`, `[[benchmarks]]`, and `[[verify]]` (supports `${VAR:-default}`, `{repo_root}`, and `[vars]`). |
| `[objectives]` | `rope_percent`, `max_regression_percent`, `layout_floor_percent`, `max_memory_regression_pct`, `memory_floor_mb`, `blocks`, `metric`. |
| `[[benchmarks]]` | `id`, `command` (supports `{runtime}`, `{harness_root}`, `{input}`, `{repo_root}`, `[vars]` `{var}`, and matrix `{var}`s), `scales`, `runtimes`, `matrix`, `jit`, `suite`, `seed_env` (Python suite workers auto-mirror `MEL_SUITE_SEED` → `PYTHONHASHSEED` unless overridden or opted out with `seed_env = []`), `timeout_seconds`, `min_stack_mb`, `blocks` (explicit override of `[objectives].blocks` and JIT default floor), `metric`, `build_cmd` (string or `false`), `build_timeout_seconds`, `share_paths`, `owned_prefixes`, `rope_percent`, `max_regression_percent`, `layout_floor_percent`, `max_memory_regression_pct`, `memory_floor_mb`, `env`. |
| `[[verify]]` | `name`, `benchmarks` (optional list of benchmark IDs scoping when the gate runs), `command` (expands `{runtime}`, `{repo_root}`, and `[vars]` `{var}`; `{runtime}` expands once per active runtime of matching benchmarks), `timeout_seconds`, `min_stack_mb`, `env` (also expands `{runtime}` per active runtime). |
