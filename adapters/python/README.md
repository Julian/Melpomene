# `mel-suite` (Python)

Zero-dependency Python adapter for the [**Melpomene Worker Protocol v1**](https://github.com/Julian/Melpomene/blob/main/adapters/README.md) (`mel diagnose --suite` / `mel compare --suite`).

- **Zero runtime dependencies**: pure Python standard library (`>= 3.11`, POSIX).
- **Single source of truth**: `mel_suite.py` works identically as a PyPI package (`mel-suite`), via the `mel-suite` CLI runner, or as a drop-in single file.
- **Full Worker Protocol v1 support**: OS fd-1 stdout capture (`stdout_sha256` / `stdout_len`), `gc`, `MEL_TIMING_FD` (`READY` / `DONE`), PyPy/GraalPy/CPython JIT detection (with `RuntimeOpts` overrides), closure snapshotting in loops, `expect` checks, per-case `diagnostics`, lazy `run_with` initialization (`InitCtx`, `case_meta`), untimed setup/teardown/finalization (`case_timed` + `RunCtx`), and custom-stream in-process testing (`Suite.run_io` / `run_with_io`).

## Usage

### As a Python package (PyPI)

```sh
uv add --dev mel-suite
# or: pip install mel-suite
```

Run a directory or file defining `bench_*(b)` / `bench_*(b, init)` or `register(b)` / `register(b, init)` functions with the `mel-suite` CLI (or `python -m mel_suite`):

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

### Lazy initialization, untimed setup/teardown, and in-process testing

Use `run_with` to skip heavy fixture setup on `--list` or filtered runs, `case_meta` for metadata-only discovery, and `case_timed` (`RunCtx.measure_then` / `measure_each` / `measure_each_then`, or `measure_scoped` / `measure_scoped_then` with `ScopeTimer.time` for `with`-scoped resources) to keep setup, teardown, and result finalization strictly outside both the timer and `MEL_TIMING_FD` profiling windows:

```python
from mel_suite import RunOut, run_with


def setup(init, s):
    if init.is_list:
        s.case_meta("db[cold]", cold=True)
        return
    if init.selected("db[cold]"):
        s.case_timed(
            "db[cold]",
            lambda ctx: ctx.measure_each_then(
                lambda _: reset_cache(),
                lambda cache: query_db(cache),
                lambda rows: RunOut(parity=len(rows)),
                teardown=lambda cache: cache.close(),
            ),
            cold=True,
        )


if __name__ == "__main__":
    run_with(setup)
```

Use `Suite.run_io(in_stream, out_stream)` or `run_with_io(in_stream, out_stream, setup)` to test suites deterministically in-process over `io.StringIO` without OS fd-1 redirection or `MEL_TIMING_FD`.

### As a single-file drop-in

Copy [`mel_suite.py`](https://github.com/Julian/Melpomene/blob/main/adapters/python/mel_suite.py) directly into your repository and run `python3 path/to/mel_suite.py benches/` or `from mel_suite import Suite`.

### Passing extra arguments

Melpomene appends arguments after `--` to the suite command (`mel compare -- --scale 2`). Flag-prefixed arguments are parsed into `suite.args` automatically; pass positional extra arguments after a second `--` (`mel compare -- -- my_pos_arg`).

Melpomene automatically mirrors each paired wave's `MEL_SUITE_SEED` into `PYTHONHASHSEED` for Python suite workers (unless `PYTHONHASHSEED` is already pinned or opted out with `seed_env = []` in `melpomene.toml`).

## Versioning

`mel-suite` is versioned in lockstep with [Melpomene](https://github.com/Julian/Melpomene) (`vYYYY.MM.PATCH`), using canonical PEP 440 normalization for January–September releases (`v2027.01.0` → `2027.1.0`).

## License

MIT — see [`LICENSE`](https://github.com/Julian/Melpomene/blob/main/adapters/python/LICENSE).
