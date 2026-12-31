# `mel-suite` (Python)

Zero-dependency Python adapter for the [**Melpomene Worker Protocol v1**](https://github.com/Julian/Melpomene/blob/main/adapters/README.md) (`mel diagnose --suite` / `mel compare --suite`).

- **Zero runtime dependencies**: pure Python standard library (`>= 3.9`, POSIX).
- **Single source of truth**: `mel_suite.py` works identically as a PyPI package (`mel-suite`), via the `mel-suite` CLI runner, or as a drop-in single file.
- **Full Worker Protocol v1 support**: OS fd-1 stdout capture (`stdout_sha256` / `stdout_len`), `gc`, `MEL_TIMING_FD` (`READY` / `DONE`), PyPy/GraalPy/CPython JIT detection, closure snapshotting in loops, `expect` checks, and per-case `diagnostics`.

## Usage

### As a Python package (PyPI)

```sh
uv add --dev mel-suite
# or: pip install mel-suite
```

Run a directory or file defining `bench_*(b)` or `register(b)` functions with the `mel-suite` CLI (or `python -m mel_suite`):

```sh
mel diagnose --suite --cmd "uv run mel-suite benches/"
```

Or drive `Suite` directly as a library:

```python
from mel_suite import Suite


def main() -> None:
    s = Suite()
    s.case("parse", parse_doc, doc, expect=True)
    s.case("cold_init", cold_init, cold=True)
    s.skip("disabled", "pending fixture")
    s.run_main()


if __name__ == "__main__":
    main()
```

### As a single-file drop-in

Copy [`mel_suite.py`](https://github.com/Julian/Melpomene/blob/main/adapters/python/mel_suite.py) directly into your repository and run `python3 path/to/mel_suite.py benches/` or `from mel_suite import Suite`.

### Passing extra arguments

Melpomene appends arguments after `--` to the suite command (`mel compare -- --scale 2`). Flag-prefixed arguments are parsed into `suite.args` automatically; pass positional extra arguments after a second `--` (`mel compare -- -- my_pos_arg`).

Melpomene automatically mirrors each paired wave's `MEL_SUITE_SEED` into `PYTHONHASHSEED` for Python suite workers (unless `PYTHONHASHSEED` is already pinned or opted out with `seed_env = []` in `melpomene.toml`).

## Versioning

`mel-suite` is versioned in lockstep with [Melpomene](https://github.com/Julian/Melpomene) (`vYYYY.MM.PATCH`), using canonical PEP 440 normalization for January–September releases (`v2027.01.0` → `2027.1.0`).

## License

MIT — see [`LICENSE`](https://github.com/Julian/Melpomene/blob/main/adapters/python/LICENSE).
