# Example `melpomene.toml` Manifests

Every manifest in this directory is validated against `Melpomene.Config.loadConfig` in `lake test`.
Melpomene also works zero-config (`mel doctor`, `mel diagnose --cmd ...`, `mel probe`, `mel compare`) and auto-detects build commands for Lean, Rust, Go, Python, and Make repositories.

## Samples

- [jsonschema.toml](jsonschema.toml) — multi-runtime Python `{py_suite}` benchmark using `[uv]` shared defaults, concise inline `"uv:..."` aliases (CPython 3.15, free-threaded 3.15t, PyPy 3.12), `[benchmarks.matrix]` Cartesian product over `runtime × extras`, and `virtue` verification.
- [referencing.toml](referencing.toml) — pure Python library with `{py_suite}`, `[uv]` defaults, `uv`-provisioned CPython/PyPy runtimes, and `pytest` verification.
- [rpylean.toml](rpylean.toml) — RPython-to-C binary with embedded JIT (`jit = true`), `{repo_root}` / `{input}` scaling corpus paths, and post-compare test verification.
- [rust-criterion.toml](rust-criterion.toml) — Rust release binary with `{input}` scaling sizes (`mel scale` / `mel compare`) and `cargo test --release`.
- [melpomene-self.toml](melpomene-self.toml) — self-hosted Lean 4 binary + `c_shim/` verifying both `lake build MelpomeneProofs` and `lake test`.

## Schema Reference

| Section / Key | Description |
|---|---|
| `build_cmd` | Build command (`false` disables auto-detected builds; language is auto-detected from repo markers). |
| `share_caches`, `share_paths` | Share/CoW-clone matching `.lake/packages`, `.venv`, and extra relative paths into detached git worktrees. |
| `owned_prefixes` | Symbol/file prefixes attributed to owned code in profiles (supports `!` exclusions). |
| `[uv]` | Shared defaults for all `uv`-managed runtimes (`python_preference`, `extras`, `all_extras`, `groups`, `packages`, `no_dev`, `no_default_groups`, `no_project`, `no_install_project`, `offline`). |
| `[runtimes]` / `[runtimes.<name>]` | String executable/alias paths, inline `"uv:<python>"` (e.g. `"uv:3.15"`, `"uv:3.15t"`, `"uv:pypy3.12"`), or structured `[runtimes.<name>]` tables (same fields as `[uv]` plus `python`, `jit`). Extras are configured orthogonally via `[uv]`, `[runtimes.<name>]`, `[benchmarks.matrix] extras`, or CLI `--extra` / `--all-extras` / `--no-extras` (and `--base-extra` / `--cand-extra`). |
| `[matrix]` / `[benchmarks.matrix]` | Cartesian-product axes (`runtime`, `extras`, `args`, `env.<VAR>`, custom `{var}` placeholders) plus `exclude` rules (capped at 256 cells). |
| `[env]` | Environment variables applied to `build_cmd`, `[[benchmarks]]`, and `[[verify]]` (supports `${VAR:-default}` and `{repo_root}`). |
| `[objectives]` | `rope_percent`, `max_regression_percent`, `layout_floor_percent`, `max_memory_regression_pct`, `blocks`. |
| `[[benchmarks]]` | `id`, `command` (supports `{runtime}`, `{py_suite}`, `{input}`, `{repo_root}`, and matrix `{var}`s), `scales`, `runtimes`, `matrix`, `jit`, `suite`, `timeout_seconds`, `env`. |
| `[[verify]]` | `name`, `command` (expands `{runtime}` once per active runtime), `timeout_seconds`, `env`. |
