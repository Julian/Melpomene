#!/usr/bin/env python3
"""Zero-dependency Melpomene Worker Protocol v1 adapter for Python.

Use either as a composable library:
    from mel_suite import Suite
    s = Suite()
    s.case("parse", parse_doc, doc, expect=True)
    s.run_main()

For lazy fixture initialization (avoiding heavy setup on `--list` or filtered runs),
untimed per-iteration setup/teardown/finalization (`measure_each_then`,
`measure_scoped`, `measure_scoped_then`), or custom-stream testing, use `run_with`,
`run_with_io`, `Suite.case_meta`, and `Suite.case_timed`:
    from mel_suite import RunOut, run_with

    def setup(init, s):
        if init.is_list:
            s.case_meta("db[cold]", cold=True)
            return
        s.case_timed(
            "db[cold]",
            lambda ctx: ctx.measure_each_then(
                lambda _: reset_cache(),
                lambda cache: query_db(cache),
                lambda rows: RunOut(parity=len(rows)),
            ),
            cold=True,
        )

    run_with(setup)

Or as a thin CLI runner discovering `bench_*(b)` / `register(b)` functions:
    python3 mel_suite.py path/to/benchmarks [-- <extra_args>...]
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager, nullcontext, suppress
from dataclasses import dataclass, field
from enum import StrEnum
import functools
import gc
import hashlib
import importlib.abc
import importlib.machinery
import importlib.util
import inspect
import json
import os
from pathlib import Path
import resource
import sys
import tempfile
import time
import types
from typing import IO, Any, Literal, NamedTuple, Self, TextIO, TypeGuard, TypeVar

PROTOCOL_VERSION = 1
MAX_DIAGNOSTICS_BYTES = 16_384
_MAX_UINT32 = 0xFFFF_FFFF
_MIN_TIMING_FD = 3
_TIMING_PER_ITER_MAX_ITERS = 64
_TIMING_MIN_UNTIMED_NS = 100_000
_TIMING_MIN_ITER_NS = 50_000
_TIMING_UNTIMED_RATIO_MUL = 10

_UNSET = object()
_T = TypeVar("_T")
_JIT_EPOCH = 0
_JIT_HOOK_INSTALLED = False

_ParsedFilter = tuple[list[list[str]], list[str]]
_POSITIONAL_KINDS = (
    inspect.Parameter.POSITIONAL_ONLY,
    inspect.Parameter.POSITIONAL_OR_KEYWORD,
)
_ACCEPT_POS_KINDS = (*_POSITIONAL_KINDS, inspect.Parameter.VAR_POSITIONAL)


class Phase(StrEnum):
    """Execution phase requested by Melpomene in a `run` command."""

    WARM = "warm"
    CALIBRATE = "calibrate"
    MEASURE = "measure"
    SMOKE = "smoke"

    @classmethod
    def from_wire(cls, raw: str | None) -> Self:
        match raw:
            case "warm":
                return cls.WARM
            case "calibrate":
                return cls.CALIBRATE
            case "smoke":
                return cls.SMOKE
            case _:
                return cls.MEASURE


class InitMode(StrEnum):
    """Session mode requested by Melpomene in the `init` command."""

    BENCH = "bench"
    LIST = "list"
    SMOKE = "smoke"

    @classmethod
    def from_wire(cls, raw: str | None) -> Self:
        match raw:
            case "list":
                return cls.LIST
            case "smoke":
                return cls.SMOKE
            case _:
                return cls.BENCH


@dataclass(frozen=True, slots=True)
class InitCtx:
    """Context parsed from Melpomene's `init` command before case registration."""

    mode: InitMode = InitMode.BENCH
    filter: str | None = None
    jit: bool = False
    seed: int = 1

    @property
    def is_list(self) -> bool:
        return self.mode is InitMode.LIST

    @property
    def is_smoke(self) -> bool:
        return self.mode is InitMode.SMOKE

    def selected(self, case_id: str) -> bool:
        """Return True when `case_id` matches the active filter (or no filter is set)."""
        if self.filter is None:
            return True
        return matches_filter(self.filter, case_id)


@dataclass(frozen=True, slots=True)
class RuntimeOpts:
    """Optional runtime hints advertised by the worker in its `init` reply."""

    jit: bool | None = None
    jit_min_iters: int | None = None
    jit_loop_iters: int | None = None
    min_warm_iters: int | None = None
    min_warm_ms: int | None = None


@dataclass(slots=True)
class RunOut:
    """Per-run parity and telemetry payload returned from `case_timed` callbacks."""

    parity: Any = None
    extra_info: Any = None
    diagnostics: dict[str, Any] | None = None


@dataclass(slots=True)
class TimedOut:
    """Explicitly timed result returned from `Suite.case_timed` callbacks."""

    total_ns: int
    out: RunOut = field(default_factory=RunOut)


class _CaseSpec(NamedTuple):
    expect: Any = _UNSET
    parity: Any = None
    extra_info: Any = None
    diagnostics: Any = None
    is_timed: bool = False


class _CaseEntry(NamedTuple):
    meta: dict[str, Any]
    run_fn: Callable[..., Any] | None
    spec: _CaseSpec | None
    active: bool


def _is_nonneg_int(val: Any) -> TypeGuard[int]:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def _identity_run_out(out: RunOut) -> RunOut:
    return out


def _should_bracket_per_iter(iters: int, work0_ns: int, untimed0_ns: int) -> bool:
    return (
        iters <= _TIMING_PER_ITER_MAX_ITERS
        or untimed0_ns >= _TIMING_MIN_UNTIMED_NS
        or (
            work0_ns + untimed0_ns >= _TIMING_MIN_ITER_NS
            and untimed0_ns * _TIMING_UNTIMED_RATIO_MUL >= work0_ns
        )
    )


class _TimingFd:
    """Repeatable `[READY, DONE]` profiler timing-pipe writer."""

    __slots__ = ("_fd", "_active_depth")

    def __init__(self, fd: int = -1) -> None:
        self._fd = fd if fd >= _MIN_TIMING_FD else -1
        self._active_depth = 0

    @property
    def enabled(self) -> bool:
        return self._fd >= _MIN_TIMING_FD

    def begin(self) -> bool:
        if self._fd < _MIN_TIMING_FD:
            return False
        if self._active_depth > 0:
            self._active_depth += 1
            return True
        try:
            os.write(self._fd, b"READY\n")
            self._active_depth = 1
            return True
        except OSError:
            self._fd = -1
            return False

    def end(self) -> None:
        if self._active_depth == 0:
            return
        self._active_depth -= 1
        if self._active_depth == 0 and self._fd >= _MIN_TIMING_FD:
            try:
                os.write(self._fd, b"DONE\n")
            except OSError:
                self._fd = -1

    def close(self) -> None:
        if self._active_depth > 0:
            self._active_depth = 1
            self.end()
        self._fd = -1


class ScopeTimer:
    """Per-iteration timed-section controller passed to `RunCtx.measure_scoped*` callbacks."""

    __slots__ = (
        "_timing_fd",
        "_bracket_timing",
        "_elapsed_ns",
        "_bracket_ns",
        "_calls",
        "_in_time",
        "_expired",
        "_t0",
        "_opened_window",
    )

    def __init__(
        self,
        *,
        _timing_fd: _TimingFd | None = None,
        _bracket_timing: bool = False,
    ) -> None:
        self._timing_fd = _timing_fd
        self._bracket_timing = _bracket_timing
        self._elapsed_ns = 0
        self._bracket_ns = 0
        self._calls = 0
        self._in_time = False
        self._expired = False
        self._t0 = 0
        self._opened_window = False

    def _expire(self) -> None:
        self._expired = True

    def __enter__(self) -> Self:
        if self._expired:
            raise RuntimeError("ScopeTimer cannot be used outside its measure_scoped iteration")
        if self._in_time:
            raise RuntimeError("nested ScopeTimer.time() calls are not allowed")
        self._in_time = True
        self._opened_window = False
        try:
            if self._bracket_timing and self._timing_fd is not None and self._timing_fd.enabled:
                b0 = time.perf_counter_ns()
                self._opened_window = self._timing_fd.begin()
                self._bracket_ns += max(0, time.perf_counter_ns() - b0)
            self._t0 = time.perf_counter_ns()
        except BaseException:
            try:
                if self._opened_window and self._timing_fd is not None:
                    self._opened_window = False
                    self._timing_fd.end()
            finally:
                self._in_time = False
            raise
        return self

    def __exit__(self, *_exc: object) -> Literal[False]:
        try:
            dt = max(0, time.perf_counter_ns() - self._t0)
            if self._opened_window and self._timing_fd is not None:
                e0 = time.perf_counter_ns()
                self._opened_window = False
                self._timing_fd.end()
                self._bracket_ns += max(0, time.perf_counter_ns() - e0)
            self._elapsed_ns += dt
            self._calls += 1
        finally:
            try:
                if self._opened_window and self._timing_fd is not None:
                    self._opened_window = False
                    self._timing_fd.end()
            finally:
                self._in_time = False
        return False

    def time(self, work: Callable[[], _T]) -> _T:
        """Time `work()` and bracket `[READY, DONE]` on `MEL_TIMING_FD` during live profiling."""
        with self:
            return work()


class RunCtx:
    """Per-command timing context passed to `Suite.case_timed` callbacks."""

    __slots__ = ("id", "iters", "phase", "round", "_timing_fd")

    def __init__(
        self,
        id: str,
        iters: int,
        phase: Phase,
        round: int | None = None,
        *,
        _timing_fd: _TimingFd | None = None,
    ) -> None:
        if not _is_nonneg_int(iters):
            raise ValueError(f"iters must be a non-negative integer, got {iters!r}")
        self.id = id
        self.iters = iters
        self.phase = phase
        self.round = round
        self._timing_fd = _timing_fd

    def _active_timing_fd(self) -> _TimingFd | None:
        tfd = self._timing_fd
        if self.phase is Phase.MEASURE and tfd is not None and tfd.enabled:
            return tfd
        return None

    def measure(self, work: Callable[[int], RunOut]) -> TimedOut:
        """Time `self.iters` contiguous calls to `work(iter_idx)` returning `RunOut`."""
        return self.measure_then(work, _identity_run_out)

    def measure_then(
        self,
        work: Callable[[int], Any],
        finish: Callable[[Any], RunOut],
    ) -> TimedOut:
        """Time `self.iters` calls to `work(iter_idx)`, then call `finish(last)` outside the timer."""
        if self.iters == 0:
            return TimedOut(0, RunOut())
        last: Any = None
        tfd = self._active_timing_fd()
        opened = tfd.begin() if tfd is not None else False
        try:
            t0 = time.perf_counter_ns()
            for i in range(self.iters):
                last = work(i)
            total_ns = max(0, time.perf_counter_ns() - t0)
        finally:
            if opened and tfd is not None:
                tfd.end()
        out = finish(last)
        if not isinstance(out, RunOut):
            raise TypeError(f"finish callback must return RunOut, got {type(out).__name__}")
        return TimedOut(total_ns, out)

    def measure_each(
        self,
        setup: Callable[[int], Any],
        work: Callable[[Any], RunOut],
        *,
        teardown: Callable[[Any], None] | None = None,
    ) -> TimedOut:
        """Run untimed `setup(iter_idx)` and optional `teardown(state)` around each timed `work(state)`."""
        return self.measure_each_then(setup, work, _identity_run_out, teardown=teardown)

    @staticmethod
    def _run_each_iter(
        i: int,
        setup: Callable[[int], Any],
        work: Callable[[Any], Any],
        teardown: Callable[[Any], None] | None,
        bracket_fd: _TimingFd | None,
        measure_untimed: bool = False,
    ) -> tuple[int, Any, int]:
        u0 = time.perf_counter_ns() if measure_untimed else 0
        state = setup(i)
        untimed_ns = max(0, time.perf_counter_ns() - u0) if measure_untimed else 0
        body_err: BaseException | None = None
        try:
            opened = bracket_fd.begin() if bracket_fd is not None else False
            try:
                t0 = time.perf_counter_ns()
                val = work(state)
                dt = max(0, time.perf_counter_ns() - t0)
            finally:
                if opened and bracket_fd is not None:
                    bracket_fd.end()
        except BaseException as exc:
            body_err = exc
            raise
        finally:
            if teardown is not None:
                if body_err is None:
                    td0 = time.perf_counter_ns() if measure_untimed else 0
                    teardown(state)
                    if measure_untimed:
                        untimed_ns += max(0, time.perf_counter_ns() - td0)
                else:
                    try:
                        teardown(state)
                    except BaseException as td_err:
                        body_err.add_note(f"suppressed teardown error: {td_err!r}")
            del state
        return dt, val, untimed_ns

    def measure_each_then(
        self,
        setup: Callable[[int], Any],
        work: Callable[[Any], Any],
        finish: Callable[[Any], RunOut],
        *,
        teardown: Callable[[Any], None] | None = None,
    ) -> TimedOut:
        """Run untimed `setup(iter_idx)` / `teardown(state)` per iteration and `finish(last)` after."""
        if self.iters == 0:
            return TimedOut(0, RunOut())
        tfd = self._active_timing_fd()
        total_ns = 0
        last: Any = None
        if tfd is None:
            for i in range(self.iters):
                dt, last, _ = self._run_each_iter(i, setup, work, teardown, None)
                total_ns += dt
        else:
            work0_ns, last, untimed0_ns = self._run_each_iter(
                0, setup, work, teardown, tfd, measure_untimed=True
            )
            total_ns += work0_ns
            if self.iters > 1:
                if _should_bracket_per_iter(self.iters, work0_ns, untimed0_ns):
                    for i in range(1, self.iters):
                        dt, last, _ = self._run_each_iter(i, setup, work, teardown, tfd)
                        total_ns += dt
                else:
                    opened = tfd.begin()
                    try:
                        for i in range(1, self.iters):
                            dt, last, _ = self._run_each_iter(i, setup, work, teardown, None)
                            total_ns += dt
                    finally:
                        if opened:
                            tfd.end()
        out = finish(last)
        if not isinstance(out, RunOut):
            raise TypeError(f"finish callback must return RunOut, got {type(out).__name__}")
        return TimedOut(total_ns, out)

    @staticmethod
    def _run_scoped_iter(
        i: int,
        work: Callable[[int, ScopeTimer], Any],
        tfd: _TimingFd | None,
        bracket_timing: bool,
    ) -> tuple[int, Any, int]:
        timer = ScopeTimer(_timing_fd=tfd, _bracket_timing=bracket_timing)
        try:
            val = work(i, timer)
        finally:
            timer._expire()
        if timer._calls == 0:
            raise RuntimeError("measure_scoped iteration completed without calling timer.time()")
        return timer._elapsed_ns, val, timer._bracket_ns

    def measure_scoped(self, work: Callable[[int, ScopeTimer], RunOut]) -> TimedOut:
        """Run `work(iter_idx, timer)` per iteration, timing only sections bracketed by `timer`."""
        return self.measure_scoped_then(work, _identity_run_out)

    def measure_scoped_then(
        self,
        work: Callable[[int, ScopeTimer], Any],
        finish: Callable[[Any], RunOut],
    ) -> TimedOut:
        """Run `work(iter_idx, timer)` per iteration and call `finish(last)` outside the timer."""
        if self.iters == 0:
            return TimedOut(0, RunOut())
        tfd = self._active_timing_fd()
        total_ns = 0
        last: Any = None
        if tfd is None:
            for i in range(self.iters):
                dt, last, _ = self._run_scoped_iter(i, work, None, False)
                total_ns += dt
        else:
            s0 = time.perf_counter_ns()
            work0_ns, last, bracket0_ns = self._run_scoped_iter(0, work, tfd, True)
            iter0_ns = max(0, time.perf_counter_ns() - s0)
            total_ns += work0_ns
            if self.iters > 1:
                untimed0_ns = max(0, iter0_ns - work0_ns - bracket0_ns)
                if _should_bracket_per_iter(self.iters, work0_ns, untimed0_ns):
                    for i in range(1, self.iters):
                        dt, last, _ = self._run_scoped_iter(i, work, tfd, True)
                        total_ns += dt
                else:
                    opened = tfd.begin()
                    try:
                        for i in range(1, self.iters):
                            dt, last, _ = self._run_scoped_iter(i, work, None, False)
                            total_ns += dt
                    finally:
                        if opened:
                            tfd.end()
        out = finish(last)
        if not isinstance(out, RunOut):
            raise TypeError(f"finish callback must return RunOut, got {type(out).__name__}")
        return TimedOut(total_ns, out)


def _install_pypy_compile_hook() -> None:
    global _JIT_HOOK_INSTALLED
    if _JIT_HOOK_INSTALLED:
        return
    with suppress(Exception):
        import pypyjit  # type: ignore[import-not-found]

        def _on_compile(_info: Any) -> None:
            global _JIT_EPOCH
            _JIT_EPOCH += 1

        try:
            pypyjit.set_compile_hook(_on_compile, operations=False)
        except TypeError:
            pypyjit.set_compile_hook(_on_compile)
        _JIT_HOOK_INSTALLED = True


def _is_py_jit() -> bool:
    if _JIT_HOOK_INSTALLED:
        return True
    name = (getattr(sys.implementation, "name", "") or "").lower()
    if name in ("pypy", "graalpy"):
        return True
    sys_jit = getattr(sys, "_jit", None)
    if sys_jit is not None:
        with suppress(Exception):
            if bool(sys_jit.is_enabled()):
                return True
    with suppress(Exception):
        import _jit  # type: ignore[import-not-found]

        return bool(_jit.is_enabled())
    return False


def _pypy_jit_thresholds() -> tuple[int, int] | tuple[None, None]:
    with suppress(Exception):
        import pypyjit  # type: ignore[import-not-found]

        defs = getattr(pypyjit, "defaults", None) or {}
        fn_t = int(defs.get("function_threshold", 1619))
        lp_t = int(defs.get("threshold", 1039))
        return max(1, fn_t + 31), max(1, lp_t + 16)
    return None, None


def _max_rss_bytes() -> int:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(rss if sys.platform == "darwin" else rss * 1024)


def _cpu_times_ns() -> tuple[int, int]:
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return int(ru.ru_utime * 1_000_000_000), int(ru.ru_stime * 1_000_000_000)


def _default_group(fid: str) -> str:
    best = len(fid)
    for sep in ("[", "::"):
        idx = fid.find(sep)
        if 0 < idx < best:
            best = idx
    return fid[:best]


def _parse_timing_fd() -> int:
    raw = os.environ.get("MEL_TIMING_FD", "").strip()
    if raw.isascii() and raw.isdigit():
        fd = int(raw)
        if fd >= _MIN_TIMING_FD:
            return fd
    return -1


def _parse_filter(pattern: str | None) -> _ParsedFilter:
    inc: list[list[str]] = []
    exc: list[str] = []
    for raw in (pattern or "").split(","):
        term = raw.strip().lower()
        if not term:
            continue
        if term.startswith("!"):
            if sub := term[1:].strip():
                exc.append(sub)
        elif parts := [p.strip() for p in term.split("+") if p.strip()]:
            inc.append(parts)
    return inc, exc


def _matches_filter(parsed: _ParsedFilter, target: str) -> bool:
    inc, exc = parsed
    lo = target.lower()
    if any(t in lo for t in exc):
        return False
    return (not inc) or any(all(p in lo for p in clause) for clause in inc)


def matches_filter(pattern: str | None, target: str) -> bool:
    """Match `target` against Melpomene's case-insensitive filter syntax (`,` OR, `+` AND, `!` NOT)."""
    if not pattern:
        return True
    return _matches_filter(_parse_filter(pattern), target)


def _to_json_parity(val: Any) -> bool | int | float | str | None:
    if val is None or isinstance(val, (bool, int, float, str)):
        return val
    return repr(val)


def _validate_diagnostics(diag: Any, ctx: str = "diagnostics") -> dict[str, Any]:
    if not isinstance(diag, dict):
        raise ValueError(f"{ctx} must be a JSON object (dict), got {type(diag).__name__}")
    encoded = json.dumps(diag, separators=(",", ":"), allow_nan=False).encode("utf-8")
    if len(encoded) > MAX_DIAGNOSTICS_BYTES:
        raise ValueError(
            f"{ctx} JSON exceeds maximum size of {MAX_DIAGNOSTICS_BYTES} bytes (got {len(encoded)})"
        )
    return diag


def _validate_opt_nonneg_int(name: str, val: Any) -> int | None:
    if val is None:
        return None
    if not _is_nonneg_int(val):
        raise ValueError(f"{name} must be a non-negative integer, got {val!r}")
    return int(val)


def _snapshot_callable(
    fn: Callable[..., Any],
    _memo: dict[int, Any] | None = None,
) -> Callable[..., Any]:
    """Snapshot closure cells at registration time so loop-defined lambdas/defs keep their values."""
    if _memo is None:
        _memo = {}
    fid = id(fn)
    if fid in _memo:
        return _memo[fid]
    if isinstance(fn, functools.partial):
        nf = _snapshot_callable(fn.func, _memo)
        na = tuple(
            _snapshot_callable(a, _memo) if isinstance(a, (types.FunctionType, functools.partial)) else a
            for a in fn.args
        )
        nkw = {
            k: (_snapshot_callable(v, _memo) if isinstance(v, (types.FunctionType, functools.partial)) else v)
            for k, v in (fn.keywords or {}).items()
        }
        res = functools.partial(nf, *na, **nkw)
        _memo[fid] = res
        return res
    if not isinstance(fn, types.FunctionType) or not fn.__closure__:
        return fn
    # Two-phase snapshot preserves mutual recursion between loop-local closures.
    cells: list[types.CellType] = []
    for c in fn.__closure__:
        try:
            cells.append(types.CellType(c.cell_contents))
        except ValueError:
            cells.append(c)
    cloned = types.FunctionType(
        fn.__code__, fn.__globals__, fn.__name__, fn.__defaults__, tuple(cells)
    )
    cloned.__kwdefaults__ = fn.__kwdefaults__
    cloned.__annotations__ = fn.__annotations__
    _memo[fid] = cloned
    for c in cells:
        try:
            v = c.cell_contents
        except ValueError:
            continue
        if isinstance(v, (types.FunctionType, functools.partial)):
            c.cell_contents = _snapshot_callable(v, _memo)
    return cloned


class _FdRedirect:
    """Redirect OS fd-1 stdout (to a temp capture file or os.devnull) while preserving protocol I/O."""

    __slots__ = ("_capture", "_saved_fd", "_target")

    def __init__(self, capture: bool = True) -> None:
        self._capture = capture
        self._saved_fd: int | None = None
        self._target: IO[bytes] | None = None

    def __enter__(self) -> Self:
        sys.stdout.flush()
        saved_fd = os.dup(1)
        try:
            target = tempfile.TemporaryFile() if self._capture else open(os.devnull, "wb")
            try:
                os.dup2(target.fileno(), 1)
            except BaseException:
                target.close()
                raise
        except BaseException:
            os.close(saved_fd)
            raise
        self._saved_fd = saved_fd
        self._target = target
        return self

    def __exit__(self, exc_type: type[BaseException] | None, *_exc: object) -> Literal[False]:
        if self._saved_fd is None:
            return False
        saved_fd = self._saved_fd
        with suppress(Exception):
            sys.stdout.flush()
        try:
            os.dup2(saved_fd, 1)
        finally:
            self._saved_fd = None
            with suppress(OSError):
                os.close(saved_fd)
            if (not self._capture or exc_type is not None) and self._target is not None:
                target = self._target
                self._target = None
                with suppress(Exception):
                    target.close()
        return False

    def digest(self) -> tuple[str | None, int]:
        if not self._capture or self._target is None:
            return None, 0
        target = self._target
        self._target = None
        try:
            target.seek(0)
            data = target.read()
        finally:
            with suppress(Exception):
                target.close()
        if not data:
            return None, 0
        return hashlib.sha256(data).hexdigest(), len(data)


@contextmanager
def _open_protocol_out(protocol_out: TextIO | None) -> Iterator[TextIO]:
    """Yield a dedicated line-buffered stream on the original fd-1 unless a custom stream is provided."""
    if protocol_out is not None:
        yield protocol_out
        return
    proto_fd = os.dup(1)
    try:
        stream = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)
    except BaseException:
        with suppress(OSError):
            os.close(proto_fd)
        raise
    try:
        yield stream
    finally:
        with suppress(Exception):
            stream.close()


def _eval_diagnostics(diag: Any, last_res: Any) -> Any:
    if not callable(diag):
        return diag
    try:
        sig = inspect.signature(diag)
        accepts_arg = any(p.kind in _ACCEPT_POS_KINDS for p in sig.parameters.values())
    except (TypeError, ValueError):
        accepts_arg = False
    return diag(last_res) if accepts_arg else diag()


def _parse_init_ctx(req: dict[str, Any]) -> InitCtx:
    raw_mode = req.get("mode")
    mode = InitMode.from_wire(raw_mode if isinstance(raw_mode, str) else None)
    raw_filter = req.get("filter")
    filt = raw_filter.strip() if isinstance(raw_filter, str) and raw_filter.strip() else None
    raw_jit = req.get("jit")
    jit = raw_jit if isinstance(raw_jit, bool) else False
    raw_seed = req.get("seed")
    seed = raw_seed if _is_nonneg_int(raw_seed) and raw_seed <= _MAX_UINT32 else 1
    return InitCtx(mode=mode, filter=filt, jit=jit, seed=seed)


def _build_runtime_dict(runtime: RuntimeOpts | None, req_jit: bool, auto_jit: bool) -> dict[str, Any]:
    opts = runtime if runtime is not None else RuntimeOpts()
    rt: dict[str, Any] = {}

    eff_jit_field = opts.jit if opts.jit is not None else (True if auto_jit else None)
    if eff_jit_field is not None:
        rt["jit"] = bool(eff_jit_field)
    eff_jit = bool(eff_jit_field) if eff_jit_field is not None else bool(req_jit)

    fn_iters, lp_iters = _pypy_jit_thresholds() if eff_jit else (None, None)
    if (jit_min := _validate_opt_nonneg_int("jit_min_iters", opts.jit_min_iters)) is not None:
        rt["jit_min_iters"] = jit_min
    elif fn_iters is not None:
        rt["jit_min_iters"] = fn_iters

    if (jit_loop := _validate_opt_nonneg_int("jit_loop_iters", opts.jit_loop_iters)) is not None:
        rt["jit_loop_iters"] = jit_loop
    elif lp_iters is not None:
        rt["jit_loop_iters"] = lp_iters

    if (min_warm := _validate_opt_nonneg_int("min_warm_iters", opts.min_warm_iters)) is not None:
        rt["min_warm_iters"] = min_warm
    elif not eff_jit:
        rt["min_warm_iters"] = 8

    if (min_warm_ms := _validate_opt_nonneg_int("min_warm_ms", opts.min_warm_ms)) is not None:
        rt["min_warm_ms"] = min_warm_ms
    return rt


def _write_json_line(out_stream: TextIO, payload: dict[str, Any]) -> None:
    out_stream.write(json.dumps(payload, separators=(",", ":"), allow_nan=False) + "\n")
    out_stream.flush()


def _write_error_reply(out_stream: TextIO, exc: BaseException) -> None:
    msg = str(exc).strip() or type(exc).__name__
    with suppress(OSError, ValueError):
        _write_json_line(out_stream, {"ok": False, "error": msg})


class Suite:
    """Thin composable Melpomene Worker Protocol v1 builder for Python."""

    def __init__(
        self,
        group: str = "",
        args: list[str] | None = None,
        init_stdout_digest: tuple[str | None, int] | None = None,
        *,
        runtime: RuntimeOpts | None = None,
        init: InitCtx | None = None,
    ) -> None:
        self._group = group
        self.args = list(args) if args is not None else list(sys.argv[1:])
        self.init = init
        filt = (init.filter or "") if init is not None else os.environ.get("MEL_SUITE_FILTER", "")
        self._filter = _parse_filter(filt)
        self._runtime = runtime
        self._cases: list[_CaseEntry] = []
        self._seen: set[str] = set()
        self._init_stdout_digest = init_stdout_digest

    def set_runtime(self, runtime: RuntimeOpts) -> Self:
        """Configure optional runtime hints reported in the `init` reply."""
        self._runtime = runtime
        return self

    def _bind_init(self, init_ctx: InitCtx) -> Self:
        self.init = init_ctx
        self._filter = _parse_filter(init_ctx.filter or "")
        return self

    def _compute_full_id(self, name: Any) -> str:
        g = self._group.strip()
        n = "" if name is None else str(name).strip()
        if not g:
            return n
        if not n or n == g:
            return g
        if n.startswith(f"{g}["):
            return n
        return f"{g}[{n}]"

    def _full_id(self, name: Any) -> str:
        fid = self._compute_full_id(name)
        if not fid:
            raise ValueError("suite case id must be non-blank")
        return fid

    def selected(self, name: Any) -> bool:
        """Optional pre-filter hint so benchmarks can skip expensive fixture setup."""
        fid = self._compute_full_id(name)
        if not fid:
            return False
        return _matches_filter(self._filter, fid)

    def _build_case_meta(
        self,
        name: Any,
        *,
        group: str | None = None,
        skipped: str | None = None,
        iters: int | None = None,
        min_iters: int | None = None,
        max_iters: int | None = None,
        warmup: int | None = None,
        warmup_iters: int | None = None,
        max_warmup_ms: int | None = None,
        rounds: int | None = None,
        target_ms: int | None = None,
        cold: bool = False,
        extra_info: Any = None,
        diagnostics: Any = None,
    ) -> dict[str, Any]:
        if warmup is not None and warmup_iters is not None:
            raise ValueError("cannot specify both 'warmup' and 'warmup_iters'")
        eff_warmup = warmup_iters if warmup_iters is not None else warmup
        g = (group if group is not None else self._group).strip()
        fid = self._full_id(name)
        if fid in self._seen:
            raise ValueError(f"duplicate suite case id: {fid!r}")
        meta: dict[str, Any] = {"id": fid, "group": g or _default_group(fid)}
        if skipped is not None:
            meta["skipped"] = skipped
        if cold:
            meta["cold"] = True
        for key, val in (
            ("iters", iters),
            ("min_iters", min_iters),
            ("max_iters", max_iters),
            ("warmup_iters", eff_warmup),
            ("max_warmup_ms", max_warmup_ms),
            ("rounds", rounds),
            ("target_ms", target_ms),
        ):
            if val is not None:
                meta[key] = int(val)
        if extra_info is not None:
            meta["extra_info"] = extra_info
        if diagnostics is not None and not callable(diagnostics):
            meta["diagnostics"] = _validate_diagnostics(diagnostics, f"case {fid!r} diagnostics")
        self._seen.add(fid)
        return meta

    def skip(
        self,
        name: Any,
        reason: str = "skipped",
        group: str | None = None,
        extra_info: Any = None,
        diagnostics: Any = None,
    ) -> None:
        clean_reason = str(reason).strip() if reason is not None else ""
        meta = self._build_case_meta(
            name,
            group=group,
            skipped=clean_reason or "skipped",
            extra_info=extra_info,
            diagnostics=diagnostics,
        )
        self._cases.append(_CaseEntry(meta, None, None, False))

    def case_meta(
        self,
        name: Any,
        *,
        group: str | None = None,
        iters: int | None = None,
        min_iters: int | None = None,
        max_iters: int | None = None,
        warmup: int | None = None,
        warmup_iters: int | None = None,
        max_warmup_ms: int | None = None,
        rounds: int | None = None,
        target_ms: int | None = None,
        cold: bool = False,
        extra_info: Any = None,
        diagnostics: Any = None,
    ) -> None:
        """Register metadata for a case without a runnable body (for fast `init.is_list` discovery)."""
        meta = self._build_case_meta(
            name,
            group=group,
            iters=iters,
            min_iters=min_iters,
            max_iters=max_iters,
            warmup=warmup,
            warmup_iters=warmup_iters,
            max_warmup_ms=max_warmup_ms,
            rounds=rounds,
            target_ms=target_ms,
            cold=cold,
            extra_info=extra_info,
            diagnostics=diagnostics,
        )
        self._cases.append(_CaseEntry(meta, None, None, False))

    def case(
        self,
        name: Any,
        fn: Callable[..., Any],
        /,
        *args: Any,
        group: str | None = None,
        expect: Any = _UNSET,
        iters: int | None = None,
        min_iters: int | None = None,
        max_iters: int | None = None,
        warmup: int | None = None,
        warmup_iters: int | None = None,
        max_warmup_ms: int | None = None,
        rounds: int | None = None,
        target_ms: int | None = None,
        cold: bool = False,
        parity: Any = None,
        extra_info: Any = None,
        diagnostics: Any = None,
        **kwargs: Any,
    ) -> None:
        meta = self._build_case_meta(
            name,
            group=group,
            iters=iters,
            min_iters=min_iters,
            max_iters=max_iters,
            warmup=warmup,
            warmup_iters=warmup_iters,
            max_warmup_ms=max_warmup_ms,
            rounds=rounds,
            target_ms=target_ms,
            cold=cold,
            extra_info=extra_info,
            diagnostics=diagnostics,
        )
        snap_fn = _snapshot_callable(fn)
        run_fn = functools.partial(snap_fn, *args, **kwargs) if (args or kwargs) else snap_fn
        spec = _CaseSpec(
            expect=expect,
            parity=parity,
            extra_info=extra_info,
            diagnostics=diagnostics,
        )
        self._cases.append(_CaseEntry(meta, run_fn, spec, True))

    def case_timed(
        self,
        name: Any,
        fn: Callable[[RunCtx], TimedOut],
        *,
        group: str | None = None,
        iters: int | None = None,
        min_iters: int | None = None,
        max_iters: int | None = None,
        warmup: int | None = None,
        warmup_iters: int | None = None,
        max_warmup_ms: int | None = None,
        rounds: int | None = None,
        target_ms: int | None = None,
        cold: bool = False,
        extra_info: Any = None,
        diagnostics: Any = None,
    ) -> None:
        """Register a case with explicit per-round / per-iteration timing control via `RunCtx`."""
        meta = self._build_case_meta(
            name,
            group=group,
            iters=iters,
            min_iters=min_iters,
            max_iters=max_iters,
            warmup=warmup,
            warmup_iters=warmup_iters,
            max_warmup_ms=max_warmup_ms,
            rounds=rounds,
            target_ms=target_ms,
            cold=cold,
            extra_info=extra_info,
            diagnostics=diagnostics,
        )
        snap_fn = _snapshot_callable(fn)
        spec = _CaseSpec(extra_info=extra_info, diagnostics=diagnostics, is_timed=True)
        self._cases.append(_CaseEntry(meta, snap_fn, spec, True))

    def run_io(self, in_stream: TextIO, out_stream: TextIO) -> None:
        """Run the Worker Protocol v1 loop against custom text streams (no fd-1 redirect or timing fd)."""
        _drive_worker_io(
            in_stream,
            out_stream,
            on_init=self._bind_init,
            use_fd_redirect=False,
            timing_fd=-1,
        )

    def run_main(self, protocol_out: TextIO | None = None) -> None:
        """Run the Worker Protocol v1 loop on stdio with OS fd-1 isolation and `MEL_TIMING_FD`."""
        with _open_protocol_out(protocol_out) as proto_out:
            _drive_worker_io(
                sys.stdin,
                proto_out,
                on_init=self._bind_init,
                use_fd_redirect=True,
                timing_fd=_parse_timing_fd(),
            )


def run_with(
    setup: Callable[[InitCtx, Suite], None],
    *,
    args: list[str] | None = None,
    runtime: RuntimeOpts | None = None,
    protocol_out: TextIO | None = None,
) -> None:
    """Run a Worker Protocol v1 session with lazy registration after reading Melpomene's `init`."""

    def _on_init(init_ctx: InitCtx) -> Suite:
        suite = Suite(args=args, runtime=runtime, init=init_ctx)
        cap = _FdRedirect(capture=True)
        with cap:
            setup(init_ctx, suite)
        suite._init_stdout_digest = cap.digest()
        return suite

    with _open_protocol_out(protocol_out) as proto_out:
        _drive_worker_io(
            sys.stdin,
            proto_out,
            on_init=_on_init,
            use_fd_redirect=True,
            timing_fd=_parse_timing_fd(),
        )


def run_with_io(
    in_stream: TextIO,
    out_stream: TextIO,
    setup: Callable[[InitCtx, Suite], None],
    *,
    args: list[str] | None = None,
    runtime: RuntimeOpts | None = None,
) -> None:
    """Run a lazy Worker Protocol v1 session against custom text streams for deterministic testing."""

    def _on_init(init_ctx: InitCtx) -> Suite:
        suite = Suite(args=args, runtime=runtime, init=init_ctx)
        setup(init_ctx, suite)
        return suite

    _drive_worker_io(
        in_stream,
        out_stream,
        on_init=_on_init,
        use_fd_redirect=False,
        timing_fd=-1,
    )


def _build_init_reply(suite: Suite, init_ctx: InitCtx, is_jit: bool) -> dict[str, Any]:
    for entry in suite._cases:
        if "diagnostics" in entry.meta:
            _validate_diagnostics(entry.meta["diagnostics"], f"case {entry.meta['id']!r} diagnostics")
    reply: dict[str, Any] = {
        "protocol": PROTOCOL_VERSION,
        "cases": [entry.meta for entry in suite._cases],
        "capabilities": ["gc", "timing_fd"],
        "runtime": _build_runtime_dict(suite._runtime, init_ctx.jit, is_jit),
    }
    if _JIT_HOOK_INSTALLED:
        reply["jit_epoch"] = _JIT_EPOCH
    if suite._init_stdout_digest is not None:
        sha, slen = suite._init_stdout_digest
        if sha is not None and slen > 0:
            reply["stdout_sha256"] = sha
            reply["stdout_len"] = slen
    return reply


def _run_case(
    case_id: str,
    run_fn: Callable[..., Any],
    spec: _CaseSpec,
    *,
    iters: int,
    phase: Phase,
    round_val: int | None,
    use_fd_redirect: bool,
    timing_fd: _TimingFd,
) -> dict[str, Any]:
    capture_out = phase in (Phase.MEASURE, Phase.SMOKE)
    redir = _FdRedirect(capture=capture_out) if use_fd_redirect else None
    cm = redir if redir is not None else nullcontext()
    u0, s0 = _cpu_times_ns()
    active_tfd = timing_fd if (phase is Phase.MEASURE and timing_fd.enabled) else None

    if spec.is_timed:
        ctx = RunCtx(id=case_id, iters=iters, phase=phase, round=round_val, _timing_fd=active_tfd)
        with cm:
            try:
                timed = run_fn(ctx)
            finally:
                if active_tfd is not None:
                    active_tfd.end()
        sha, slen = redir.digest() if redir is not None else (None, 0)
        u1, s1 = _cpu_times_ns()
        if not isinstance(timed, TimedOut):
            raise TypeError(
                f"case {case_id!r} timed callback must return TimedOut, got {type(timed).__name__}"
            )
        if not _is_nonneg_int(timed.total_ns):
            raise ValueError(f"case {case_id!r} returned invalid total_ns: {timed.total_ns!r}")
        if not isinstance(timed.out, RunOut):
            raise TypeError(
                f"case {case_id!r} TimedOut.out must be RunOut, got {type(timed.out).__name__}"
            )
        total_ns = timed.total_ns
        par_val = _to_json_parity(timed.out.parity)
        eff_extra_info = timed.out.extra_info if timed.out.extra_info is not None else spec.extra_info
        if timed.out.diagnostics is not None:
            eff_diag = _validate_diagnostics(timed.out.diagnostics, f"case {case_id!r} diagnostics")
        elif spec.diagnostics is not None:
            eff_diag = _validate_diagnostics(
                _eval_diagnostics(spec.diagnostics, timed.out),
                f"case {case_id!r} diagnostics",
            )
        else:
            eff_diag = None
    else:
        last_res: Any = None
        with cm:
            opened = active_tfd.begin() if active_tfd is not None else False
            try:
                t0 = time.perf_counter_ns()
                for _ in range(iters):
                    last_res = run_fn()
                total_ns = max(0, time.perf_counter_ns() - t0)
            finally:
                if opened and active_tfd is not None:
                    active_tfd.end()
        sha, slen = redir.digest() if redir is not None else (None, 0)
        u1, s1 = _cpu_times_ns()
        if spec.expect is not _UNSET:
            ok = spec.expect(last_res) if callable(spec.expect) else (last_res == spec.expect)
            if not ok:
                raise AssertionError(f"case {case_id!r} failed expect check: got {last_res!r}")
        par_val = (
            spec.parity(last_res)
            if callable(spec.parity)
            else (spec.parity if spec.parity is not None else _to_json_parity(last_res))
        )
        eff_extra_info = spec.extra_info
        if spec.diagnostics is not None:
            eff_diag = _validate_diagnostics(
                _eval_diagnostics(spec.diagnostics, last_res),
                f"case {case_id!r} diagnostics",
            )
        else:
            eff_diag = None

    rep: dict[str, Any] = {
        "iters": iters,
        "total_ns": int(total_ns),
        "user_ns": max(0, u1 - u0),
        "sys_ns": max(0, s1 - s0),
        "peak_mem_bytes": _max_rss_bytes(),
    }
    if sha is not None and slen > 0:
        rep["stdout_sha256"] = sha
        rep["stdout_len"] = slen
    if _JIT_HOOK_INSTALLED:
        rep["jit_epoch"] = _JIT_EPOCH
    if par_val is not None:
        rep["parity"] = par_val
    if eff_extra_info is not None:
        rep["extra_info"] = eff_extra_info
    if eff_diag is not None:
        rep["diagnostics"] = eff_diag
    return rep


def _drive_worker_io(
    in_stream: TextIO,
    out_stream: TextIO,
    *,
    on_init: Callable[[InitCtx], Suite],
    use_fd_redirect: bool,
    timing_fd: int,
) -> None:
    _install_pypy_compile_hook()
    is_jit = _is_py_jit()
    tfd = _TimingFd(timing_fd)
    suite: Suite | None = None

    try:
        for raw in in_stream:
            line = raw.strip()
            if not line:
                continue
            try:
                try:
                    req = json.loads(line)
                except json.JSONDecodeError as exc:
                    raise RuntimeError(f"malformed JSON request: {exc}") from exc
                if not isinstance(req, dict):
                    raise RuntimeError("malformed JSON request: expected JSON object")

                match req.get("cmd"):
                    case "init":
                        if suite is not None:
                            raise RuntimeError("duplicate init command")
                        init_ctx = _parse_init_ctx(req)
                        suite = on_init(init_ctx)
                        _write_json_line(out_stream, _build_init_reply(suite, init_ctx, is_jit))
                    case "gc":
                        if suite is None:
                            raise RuntimeError("received 'gc' before 'init'")
                        gc.collect()
                        out_stream.write('{"ok":true}\n')
                        out_stream.flush()
                    case "run":
                        if suite is None:
                            raise RuntimeError("received 'run' before 'init'")
                        idx = req.get("idx")
                        iters = req.get("iters")
                        if not _is_nonneg_int(idx) or idx >= len(suite._cases):
                            raise RuntimeError(f"case idx out of range: {idx!r}")
                        if not _is_nonneg_int(iters) or iters < 1:
                            raise RuntimeError(f"invalid iters: {iters!r}")
                        raw_phase = req.get("phase")
                        phase = Phase.from_wire(raw_phase if isinstance(raw_phase, str) else None)
                        raw_round = req.get("round")
                        round_val = raw_round if _is_nonneg_int(raw_round) else None
                        entry = suite._cases[idx]
                        if not entry.active or entry.run_fn is None or entry.spec is None:
                            raise RuntimeError(
                                f"cannot run skipped or metadata-only case {entry.meta['id']!r}"
                            )
                        rep = _run_case(
                            entry.meta["id"],
                            entry.run_fn,
                            entry.spec,
                            iters=iters,
                            phase=phase,
                            round_val=round_val,
                            use_fd_redirect=use_fd_redirect,
                            timing_fd=tfd,
                        )
                        _write_json_line(out_stream, rep)
                    case "quit":
                        return
                    case cmd:
                        raise RuntimeError(f"unknown worker command: {cmd!r}")
            except Exception as exc:
                _write_error_reply(out_stream, exc)
                raise
    finally:
        tfd.close()


class _HarnessFallbackFinder(importlib.abc.MetaPathFinder):
    """Allow harness-only helper modules under external `{harness_root}` targets without shadowing CWD packages."""

    def __init__(self, target_dir: Path | str) -> None:
        self._target_dir = Path(target_dir).resolve()
        cur = self._target_dir
        parts: list[str] = []
        while (cur / "__init__.py").is_file():
            if cur == cur.parent:
                break
            parts.append(cur.name)
            cur = cur.parent
        if parts:
            self._candidates: tuple[tuple[Path, str], ...] = (
                (cur, ".".join(reversed(parts))),
            )
        else:
            parent = self._target_dir.parent
            self._candidates = (
                (parent.parent, parent.name),
                (parent, self._target_dir.name),
            )

    @staticmethod
    def _spec_at(root: Path, fullname: str) -> importlib.machinery.ModuleSpec | None:
        pkg_dir = root.joinpath(*fullname.split("."))
        pkg_init = pkg_dir / "__init__.py"
        if pkg_init.is_file():
            return importlib.util.spec_from_file_location(
                fullname, pkg_init, submodule_search_locations=[str(pkg_dir)]
            )
        mod_py = pkg_dir.parent / f"{pkg_dir.name}.py"
        if mod_py.is_file():
            return importlib.util.spec_from_file_location(fullname, mod_py)
        if pkg_dir.is_dir():
            spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)
            spec.submodule_search_locations = [str(pkg_dir)]
            return spec
        return None

    def find_spec(
        self,
        fullname: str,
        path: Sequence[str] | None,
        target: types.ModuleType | None = None,
    ) -> importlib.machinery.ModuleSpec | None:
        for root, prefix in self._candidates:
            if prefix and (fullname == prefix or fullname.startswith(f"{prefix}.")):
                if (spec := self._spec_at(root, fullname)) is not None:
                    return spec
        # Fallback for flat sibling helper modules inside target_dir (after CWD/PathFinder).
        if "." not in fullname:
            sib_py = self._target_dir / f"{fullname}.py"
            if sib_py.is_file():
                return importlib.util.spec_from_file_location(fullname, sib_py)
        return None


def _discover_files(targets: Sequence[str]) -> list[Path]:
    files: list[Path] = []
    for raw in targets:
        target = Path(raw)
        if target.is_dir():
            for root, dirs, names in os.walk(target):
                dirs[:] = sorted(d for d in dirs if not d.startswith("_"))
                root_path = Path(root)
                files.extend(
                    root_path / name
                    for name in sorted(names)
                    if name.endswith(".py") and not name.startswith("_")
                )
        elif target.is_file():
            files.append(target)
        else:
            raise SystemExit(f"mel_suite.py: target not found: {raw}")
    return files


def _split_cli_args(argv: Sequence[str]) -> tuple[list[str], list[str]]:
    targets: list[str] = []
    extra: list[str] = []
    for i, tok in enumerate(argv):
        if tok == "--":
            extra = list(argv[i + 1 :])
            break
        if tok.startswith("-"):
            extra = list(argv[i:])
            break
        targets.append(tok)
    return targets, extra


def _wants_init_arg(fn: Callable[..., Any]) -> bool:
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return False
    positional = [p for p in sig.parameters.values() if p.kind in _POSITIONAL_KINDS]
    if len(positional) < 2:
        return False
    second = positional[1]
    return second.default is inspect.Parameter.empty or second.name in ("init", "init_ctx")


def _call_register_hook(fn: Callable[..., Any], suite: Suite, init_ctx: InitCtx) -> None:
    if _wants_init_arg(fn):
        fn(suite, init_ctx)
    else:
        fn(suite)


def _main() -> None:
    targets, extra = _split_cli_args(sys.argv[1:])
    if not targets:
        raise SystemExit("usage: mel_suite.py <bench_file_or_dir>... [-- <script_args>...]")
    sys.argv = [sys.argv[0], *extra]
    if getattr(sys.flags, "safe_path", False) or os.environ.get("PYTHONSAFEPATH"):
        if not getattr(sys.flags, "safe_path", False):
            cwd = str(Path.cwd())
            sys.path[:] = [p for p in sys.path if p not in ("", cwd)]
    else:
        cwd = str(Path.cwd())
        if cwd not in sys.path:
            sys.path.insert(0, cwd)
    files = _discover_files(targets)
    # Register fallback finders AFTER default PathFinder so CWD / worktree packages always win.
    seen_dirs: set[Path] = set()
    for fpath in files:
        parent_dir = fpath.parent.resolve()
        if parent_dir not in seen_dirs:
            seen_dirs.add(parent_dir)
            sys.meta_path.append(_HarnessFallbackFinder(parent_dir))

    def _discover_and_register(init_ctx: InitCtx, suite: Suite) -> None:
        for idx, fpath in enumerate(files):
            mod_name = f"_mel_bench_{idx}"
            spec = importlib.util.spec_from_file_location(mod_name, fpath)
            if spec is None or spec.loader is None:
                raise RuntimeError(f"cannot load benchmark module from {fpath}")
            mod = importlib.util.module_from_spec(spec)
            sys.modules[mod_name] = mod
            spec.loader.exec_module(mod)
            reg_fn = getattr(mod, "register", None)
            if callable(reg_fn):
                _call_register_hook(reg_fn, suite, init_ctx)
            for attr in sorted(dir(mod)):
                if attr.startswith("bench_"):
                    fn = getattr(mod, attr)
                    if callable(fn):
                        prev = suite._group
                        suite._group = attr
                        try:
                            _call_register_hook(fn, suite, init_ctx)
                        finally:
                            suite._group = prev

    run_with(_discover_and_register, args=extra)


if __name__ == "__main__":
    _main()
