#!/usr/bin/env python3
"""Zero-dependency Melpomene Worker Protocol v1 adapter for Python.

Use either as a composable library:
    from mel_suite import Suite
    s = Suite()
    s.case("parse", parse_doc, doc, expect=True)
    s.run_main()

For lazy fixture initialization (avoiding heavy setup on `--list` or filtered runs),
untimed per-iteration setup/teardown/finalization, or custom-stream testing, use
`run_with`, `run_with_io`, `Suite.case_meta`, and `Suite.case_timed`:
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

from dataclasses import dataclass, field
from enum import Enum
import functools
import gc
import hashlib
import importlib
import importlib.abc
import importlib.machinery
import importlib.util
import inspect
import json
import os
import resource
import sys
import tempfile
import time
import types
from typing import Any, Callable, Optional, TextIO

PROTOCOL_VERSION = 1
MAX_DIAGNOSTICS_BYTES = 16_384
_MAX_UINT32 = 0xFFFF_FFFF
_MIN_TIMING_FD = 3

_UNSET = object()
_JIT_EPOCH = 0
_JIT_HOOK_INSTALLED = False


class Phase(str, Enum):
    """Execution phase requested by Melpomene in a `run` command."""

    WARM = "warm"
    CALIBRATE = "calibrate"
    MEASURE = "measure"
    SMOKE = "smoke"

    @classmethod
    def from_wire(cls, raw: Optional[str]) -> Phase:
        if raw == "warm":
            return cls.WARM
        if raw == "calibrate":
            return cls.CALIBRATE
        if raw == "smoke":
            return cls.SMOKE
        return cls.MEASURE


class InitMode(str, Enum):
    """Session mode requested by Melpomene in the `init` command."""

    BENCH = "bench"
    LIST = "list"
    SMOKE = "smoke"

    @classmethod
    def from_wire(cls, raw: Optional[str]) -> InitMode:
        if raw == "list":
            return cls.LIST
        if raw == "smoke":
            return cls.SMOKE
        return cls.BENCH


@dataclass(frozen=True)
class InitCtx:
    """Context parsed from Melpomene's `init` command before case registration."""

    mode: InitMode = InitMode.BENCH
    filter: Optional[str] = None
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


@dataclass(frozen=True)
class RuntimeOpts:
    """Optional runtime hints advertised by the worker in its `init` reply."""

    jit: Optional[bool] = None
    jit_min_iters: Optional[int] = None
    jit_loop_iters: Optional[int] = None
    min_warm_iters: Optional[int] = None
    min_warm_ms: Optional[int] = None


@dataclass
class RunOut:
    """Per-run parity and telemetry payload returned from `case_timed` callbacks."""

    parity: Any = None
    extra_info: Any = None
    diagnostics: Optional[dict[str, Any]] = None


@dataclass
class TimedOut:
    """Explicitly timed result returned from `Suite.case_timed` callbacks."""

    total_ns: int
    out: RunOut = field(default_factory=RunOut)


class RunCtx:
    """Per-command timing context passed to `Suite.case_timed` callbacks."""

    __slots__ = ("id", "iters", "phase", "round")

    def __init__(
        self,
        id: str,
        iters: int,
        phase: Phase,
        round: Optional[int] = None,
    ) -> None:
        if not isinstance(iters, int) or isinstance(iters, bool) or iters < 0:
            raise ValueError(f"iters must be a non-negative integer, got {iters!r}")
        self.id = id
        self.iters = iters
        self.phase = phase
        self.round = round

    def measure(self, work: Callable[[int], RunOut]) -> TimedOut:
        """Time `self.iters` contiguous calls to `work(iter_idx)` returning `RunOut`."""
        return self.measure_then(work, lambda r: r)

    def measure_then(
        self,
        work: Callable[[int], Any],
        finish: Callable[[Any], RunOut],
    ) -> TimedOut:
        """Time `self.iters` calls to `work(iter_idx)`, then call `finish(last)` outside the timer."""
        if self.iters == 0:
            return TimedOut(0, RunOut())
        last: Any = None
        t0 = time.perf_counter_ns()
        for i in range(self.iters):
            last = work(i)
        total_ns = time.perf_counter_ns() - t0
        out = finish(last)
        if not isinstance(out, RunOut):
            raise TypeError(f"finish callback must return RunOut, got {type(out).__name__}")
        return TimedOut(int(total_ns), out)

    def measure_each(
        self,
        setup: Callable[[int], Any],
        work: Callable[[Any], RunOut],
        *,
        teardown: Optional[Callable[[Any], None]] = None,
    ) -> TimedOut:
        """Run untimed `setup(iter_idx)` and optional `teardown(state)` around each timed `work(state)`."""
        return self.measure_each_then(setup, work, lambda r: r, teardown=teardown)

    def measure_each_then(
        self,
        setup: Callable[[int], Any],
        work: Callable[[Any], Any],
        finish: Callable[[Any], RunOut],
        *,
        teardown: Optional[Callable[[Any], None]] = None,
    ) -> TimedOut:
        """Run untimed `setup(iter_idx)` / `teardown(state)` per iteration and `finish(last)` after."""
        if self.iters == 0:
            return TimedOut(0, RunOut())
        total_ns = 0
        last: Any = None
        for i in range(self.iters):
            state = setup(i)
            body_err: Optional[BaseException] = None
            try:
                t0 = time.perf_counter_ns()
                val = work(state)
                total_ns += time.perf_counter_ns() - t0
                last = val
            except BaseException as exc:
                body_err = exc
                raise
            finally:
                if teardown is not None:
                    if body_err is None:
                        teardown(state)
                    else:
                        try:
                            teardown(state)
                        except BaseException as td_err:
                            if hasattr(body_err, "add_note"):
                                body_err.add_note(f"suppressed teardown error: {td_err!r}")
                del state
        out = finish(last)
        if not isinstance(out, RunOut):
            raise TypeError(f"finish callback must return RunOut, got {type(out).__name__}")
        return TimedOut(int(total_ns), out)


def _install_pypy_compile_hook():
    global _JIT_HOOK_INSTALLED
    if _JIT_HOOK_INSTALLED:
        return
    try:
        import pypyjit

        def _on_compile(_info):
            global _JIT_EPOCH
            _JIT_EPOCH += 1

        try:
            pypyjit.set_compile_hook(_on_compile, operations=False)
        except TypeError:
            pypyjit.set_compile_hook(_on_compile)
        _JIT_HOOK_INSTALLED = True
    except Exception:
        pass


def _is_py_jit():
    if _JIT_HOOK_INSTALLED:
        return True
    impl = getattr(sys, "implementation", None)
    name = (getattr(impl, "name", "") or "").lower()
    if name in ("pypy", "graalpy"):
        return True
    sys_jit = getattr(sys, "_jit", None)
    if sys_jit is not None:
        try:
            if bool(sys_jit.is_enabled()):
                return True
        except Exception:
            pass
    try:
        import _jit

        return bool(_jit.is_enabled())
    except Exception:
        return False


def _pypy_jit_thresholds():
    try:
        import pypyjit

        defs = getattr(pypyjit, "defaults", None) or {}
        fn_t = int(defs.get("function_threshold", 1619))
        lp_t = int(defs.get("threshold", 1039))
        return max(1, fn_t + 31), max(1, lp_t + 16)
    except Exception:
        return None, None


def _max_rss_bytes():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(rss if sys.platform == "darwin" else rss * 1024)


def _cpu_times_ns():
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return int(ru.ru_utime * 1_000_000_000), int(ru.ru_stime * 1_000_000_000)


def _default_group(fid):
    best = len(fid)
    for sep in ("[", "::"):
        idx = fid.find(sep)
        if 0 < idx < best:
            best = idx
    return fid[:best] if best < len(fid) else fid


def _parse_timing_fd():
    raw = os.environ.get("MEL_TIMING_FD", "").strip()
    if raw.isascii() and raw.isdigit():
        fd = int(raw)
        if fd >= _MIN_TIMING_FD:
            return fd
    return -1


def _parse_filter(pattern):
    inc, exc = [], []
    for raw in (pattern or "").split(","):
        term = raw.strip().lower()
        if not term:
            continue
        if term.startswith("!"):
            sub = term[1:].strip()
            if sub:
                exc.append(sub)
        else:
            parts = [p.strip() for p in term.split("+") if p.strip()]
            if parts:
                inc.append(parts)
    return inc, exc


def _matches_filter(parsed, target):
    inc, exc = parsed
    lo = target.lower()
    if any(t in lo for t in exc):
        return False
    return (not inc) or any(all(p in lo for p in clause) for clause in inc)


def matches_filter(pattern: Optional[str], target: str) -> bool:
    """Match `target` against Melpomene's case-insensitive filter syntax (`,` OR, `+` AND, `!` NOT)."""
    if not pattern:
        return True
    return _matches_filter(_parse_filter(pattern), target)


def _to_json_parity(val):
    if val is None:
        return None
    if isinstance(val, (bool, int, float, str)):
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


def _validate_opt_nonneg_int(name: str, val: Any) -> Optional[int]:
    if val is None:
        return None
    if not isinstance(val, int) or isinstance(val, bool) or val < 0:
        raise ValueError(f"{name} must be a non-negative integer, got {val!r}")
    return int(val)


def _emit_timing_signal(fd, msg):
    if fd >= _MIN_TIMING_FD:
        try:
            os.write(fd, msg)
        except OSError:
            pass


def _make_cell(val):
    return (lambda x=val: (lambda: x).__closure__[0])()


def _snapshot_callable(fn, _memo=None):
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
    cells = []
    for c in fn.__closure__:
        try:
            cells.append(_make_cell(c.cell_contents))
        except ValueError:
            cells.append(c)
    cloned = types.FunctionType(fn.__code__, fn.__globals__, fn.__name__, fn.__defaults__, tuple(cells))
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

    def __init__(self, capture=True):
        self._capture = capture
        self._saved_fd = None
        self._target = None

    def __enter__(self):
        sys.stdout.flush()
        self._saved_fd = os.dup(1)
        if self._capture:
            self._target = tempfile.TemporaryFile()
        else:
            self._target = open(os.devnull, "wb")
        os.dup2(self._target.fileno(), 1)
        return self

    def __exit__(self, exc_type, *_exc):
        if self._saved_fd is None:
            return False
        sys.stdout.flush()
        os.dup2(self._saved_fd, 1)
        os.close(self._saved_fd)
        self._saved_fd = None
        if (not self._capture or exc_type is not None) and self._target is not None:
            try:
                self._target.close()
            except Exception:
                pass
            self._target = None
        return False

    def digest(self):
        if not self._capture or self._target is None:
            return None, 0
        self._target.seek(0)
        data = self._target.read()
        self._target.close()
        self._target = None
        if not data:
            return None, 0
        return hashlib.sha256(data).hexdigest(), len(data)


def _eval_diagnostics(diag, last_res):
    if not callable(diag):
        return diag
    try:
        sig = inspect.signature(diag)
        accepts_arg = any(
            p.kind
            in (
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
                inspect.Parameter.VAR_POSITIONAL,
            )
            for p in sig.parameters.values()
        )
    except (TypeError, ValueError):
        accepts_arg = False
    return diag(last_res) if accepts_arg else diag()


def _parse_init_ctx(req: dict[str, Any]) -> InitCtx:
    raw_mode = req.get("mode")
    mode = InitMode.from_wire(raw_mode if isinstance(raw_mode, str) else None)
    raw_filter = req.get("filter")
    filt = raw_filter.strip() if isinstance(raw_filter, str) and raw_filter.strip() else None
    jit = bool(req.get("jit")) if isinstance(req.get("jit"), bool) else False
    raw_seed = req.get("seed")
    if isinstance(raw_seed, int) and not isinstance(raw_seed, bool) and 0 <= raw_seed <= _MAX_UINT32:
        seed = raw_seed
    else:
        seed = 1
    return InitCtx(mode=mode, filter=filt, jit=jit, seed=seed)


def _build_runtime_dict(runtime: Optional[RuntimeOpts], req_jit: bool, auto_jit: bool) -> dict[str, Any]:
    rt: dict[str, Any] = {}
    if runtime is None:
        eff_jit = auto_jit or req_jit
        if auto_jit:
            rt["jit"] = True
        if eff_jit:
            fn_iters, lp_iters = _pypy_jit_thresholds()
            if fn_iters is not None:
                rt["jit_min_iters"] = fn_iters
                rt["jit_loop_iters"] = lp_iters
        else:
            rt["min_warm_iters"] = 8
        return rt

    eff_jit_field = runtime.jit if runtime.jit is not None else (True if auto_jit else None)
    if eff_jit_field is not None:
        rt["jit"] = bool(eff_jit_field)
    eff_jit = bool(eff_jit_field) if eff_jit_field is not None else bool(req_jit)

    fn_iters, lp_iters = _pypy_jit_thresholds() if eff_jit else (None, None)
    jit_min = _validate_opt_nonneg_int("jit_min_iters", runtime.jit_min_iters)
    if jit_min is not None:
        rt["jit_min_iters"] = jit_min
    elif fn_iters is not None:
        rt["jit_min_iters"] = fn_iters

    jit_loop = _validate_opt_nonneg_int("jit_loop_iters", runtime.jit_loop_iters)
    if jit_loop is not None:
        rt["jit_loop_iters"] = jit_loop
    elif lp_iters is not None:
        rt["jit_loop_iters"] = lp_iters

    min_warm = _validate_opt_nonneg_int("min_warm_iters", runtime.min_warm_iters)
    if min_warm is not None:
        rt["min_warm_iters"] = min_warm
    elif not eff_jit:
        rt["min_warm_iters"] = 8

    min_warm_ms = _validate_opt_nonneg_int("min_warm_ms", runtime.min_warm_ms)
    if min_warm_ms is not None:
        rt["min_warm_ms"] = min_warm_ms
    return rt


def _write_json_line(out_stream: TextIO, payload: dict[str, Any]) -> None:
    out_stream.write(json.dumps(payload, separators=(",", ":"), allow_nan=False) + "\n")
    out_stream.flush()


def _write_error_reply(out_stream: TextIO, exc: BaseException) -> None:
    msg = str(exc).strip() or type(exc).__name__
    try:
        _write_json_line(out_stream, {"ok": False, "error": msg})
    except (OSError, ValueError):
        pass


class Suite:
    """Thin composable Melpomene Worker Protocol v1 builder for Python."""

    def __init__(
        self,
        group: str = "",
        args: Optional[list[str]] = None,
        init_stdout_digest: Optional[tuple[Optional[str], int]] = None,
        *,
        runtime: Optional[RuntimeOpts] = None,
        init: Optional[InitCtx] = None,
    ) -> None:
        self._group = group
        self.args = list(args) if args is not None else list(sys.argv[1:])
        self.init = init
        filt = (init.filter or "") if init is not None else os.environ.get("MEL_SUITE_FILTER", "")
        self._filter = _parse_filter(filt)
        self._runtime = runtime
        self._cases: list[tuple[dict[str, Any], Optional[Callable[..., Any]], Optional[tuple[Any, ...]], bool]] = []
        self._seen: set[str] = set()
        self._init_stdout_digest = init_stdout_digest

    def set_runtime(self, runtime: RuntimeOpts) -> Suite:
        """Configure optional runtime hints reported in the `init` reply."""
        self._runtime = runtime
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
        group: Optional[str] = None,
        skipped: Optional[str] = None,
        iters: Optional[int] = None,
        min_iters: Optional[int] = None,
        max_iters: Optional[int] = None,
        warmup: Optional[int] = None,
        warmup_iters: Optional[int] = None,
        max_warmup_ms: Optional[int] = None,
        rounds: Optional[int] = None,
        target_ms: Optional[int] = None,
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
        if iters is not None:
            meta["iters"] = int(iters)
        if min_iters is not None:
            meta["min_iters"] = int(min_iters)
        if max_iters is not None:
            meta["max_iters"] = int(max_iters)
        if eff_warmup is not None:
            meta["warmup_iters"] = int(eff_warmup)
        if max_warmup_ms is not None:
            meta["max_warmup_ms"] = int(max_warmup_ms)
        if rounds is not None:
            meta["rounds"] = int(rounds)
        if target_ms is not None:
            meta["target_ms"] = int(target_ms)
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
        group: Optional[str] = None,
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
        self._cases.append((meta, None, None, False))

    def case_meta(
        self,
        name: Any,
        *,
        group: Optional[str] = None,
        iters: Optional[int] = None,
        min_iters: Optional[int] = None,
        max_iters: Optional[int] = None,
        warmup: Optional[int] = None,
        warmup_iters: Optional[int] = None,
        max_warmup_ms: Optional[int] = None,
        rounds: Optional[int] = None,
        target_ms: Optional[int] = None,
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
        self._cases.append((meta, None, None, False))

    def case(
        self,
        name: Any,
        fn: Callable[..., Any],
        /,
        *args: Any,
        group: Optional[str] = None,
        expect: Any = _UNSET,
        iters: Optional[int] = None,
        min_iters: Optional[int] = None,
        max_iters: Optional[int] = None,
        warmup: Optional[int] = None,
        warmup_iters: Optional[int] = None,
        max_warmup_ms: Optional[int] = None,
        rounds: Optional[int] = None,
        target_ms: Optional[int] = None,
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
        has_expect = expect is not _UNSET
        if args or kwargs:
            run_fn = lambda _fn=snap_fn, _a=args, _kw=kwargs: _fn(*_a, **_kw)
        else:
            run_fn = snap_fn
        self._cases.append(
            (meta, run_fn, (expect, has_expect, parity, extra_info, diagnostics, False), True)
        )

    def case_timed(
        self,
        name: Any,
        fn: Callable[[RunCtx], TimedOut],
        /,
        *,
        group: Optional[str] = None,
        iters: Optional[int] = None,
        min_iters: Optional[int] = None,
        max_iters: Optional[int] = None,
        warmup: Optional[int] = None,
        warmup_iters: Optional[int] = None,
        max_warmup_ms: Optional[int] = None,
        rounds: Optional[int] = None,
        target_ms: Optional[int] = None,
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
        self._cases.append((meta, snap_fn, (_UNSET, False, None, extra_info, diagnostics, True), True))

    def run_io(self, in_stream: TextIO, out_stream: TextIO) -> None:
        """Run the Worker Protocol v1 loop against custom text streams (no fd-1 redirect or timing fd)."""

        def _on_init(init_ctx: InitCtx) -> Suite:
            self.init = init_ctx
            self._filter = _parse_filter(init_ctx.filter or "")
            return self

        _drive_worker_io(
            in_stream,
            out_stream,
            on_init=_on_init,
            use_fd_redirect=False,
            timing_fd=-1,
        )

    def run_main(self, protocol_out: Optional[TextIO] = None) -> None:
        """Run the Worker Protocol v1 loop on stdio with OS fd-1 isolation and `MEL_TIMING_FD`."""
        owns_proto = protocol_out is None
        if protocol_out is None:
            proto_fd = os.dup(1)
            protocol_out = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)
        try:
            def _on_init(init_ctx: InitCtx) -> Suite:
                self.init = init_ctx
                self._filter = _parse_filter(init_ctx.filter or "")
                return self

            _drive_worker_io(
                sys.stdin,
                protocol_out,
                on_init=_on_init,
                use_fd_redirect=True,
                timing_fd=_parse_timing_fd(),
            )
        finally:
            if owns_proto:
                try:
                    protocol_out.close()
                except Exception:
                    pass


def run_with(
    setup: Callable[[InitCtx, Suite], None],
    *,
    args: Optional[list[str]] = None,
    runtime: Optional[RuntimeOpts] = None,
    protocol_out: Optional[TextIO] = None,
) -> None:
    """Run a Worker Protocol v1 session with lazy registration after reading Melpomene's `init`."""
    owns_proto = protocol_out is None
    if protocol_out is None:
        proto_fd = os.dup(1)
        protocol_out = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)
    try:
        def _on_init(init_ctx: InitCtx) -> Suite:
            suite = Suite(args=args, runtime=runtime, init=init_ctx)
            cap = _FdRedirect(capture=True)
            with cap:
                setup(init_ctx, suite)
            suite._init_stdout_digest = cap.digest()
            return suite

        _drive_worker_io(
            sys.stdin,
            protocol_out,
            on_init=_on_init,
            use_fd_redirect=True,
            timing_fd=_parse_timing_fd(),
        )
    finally:
        if owns_proto:
            try:
                protocol_out.close()
            except Exception:
                pass


def run_with_io(
    in_stream: TextIO,
    out_stream: TextIO,
    setup: Callable[[InitCtx, Suite], None],
    *,
    args: Optional[list[str]] = None,
    runtime: Optional[RuntimeOpts] = None,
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
    timing_ready = False
    suite: Optional[Suite] = None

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

                cmd = req.get("cmd")
                if cmd == "init":
                    if suite is not None:
                        raise RuntimeError("duplicate init command")
                    init_ctx = _parse_init_ctx(req)
                    suite = on_init(init_ctx)
                    for meta, _, _, _ in suite._cases:
                        if "diagnostics" in meta:
                            _validate_diagnostics(meta["diagnostics"], f"case {meta['id']!r} diagnostics")
                    rt = _build_runtime_dict(suite._runtime, init_ctx.jit, is_jit)
                    reply: dict[str, Any] = {
                        "protocol": PROTOCOL_VERSION,
                        "cases": [m for (m, _, _, _) in suite._cases],
                        "capabilities": ["gc", "timing_fd"],
                        "runtime": rt,
                    }
                    if _JIT_HOOK_INSTALLED:
                        reply["jit_epoch"] = _JIT_EPOCH
                    if suite._init_stdout_digest is not None:
                        sha, slen = suite._init_stdout_digest
                        if sha is not None and slen > 0:
                            reply["stdout_sha256"] = sha
                            reply["stdout_len"] = slen
                    _write_json_line(out_stream, reply)
                elif cmd == "gc":
                    if suite is None:
                        raise RuntimeError("received 'gc' before 'init'")
                    gc.collect()
                    out_stream.write('{"ok":true}\n')
                    out_stream.flush()
                elif cmd == "run":
                    if suite is None:
                        raise RuntimeError("received 'run' before 'init'")
                    idx = req.get("idx")
                    iters = req.get("iters")
                    if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= len(suite._cases):
                        raise RuntimeError(f"case idx out of range: {idx!r}")
                    if not isinstance(iters, int) or isinstance(iters, bool) or iters < 1:
                        raise RuntimeError(f"invalid iters: {iters!r}")
                    raw_phase = req.get("phase")
                    phase = Phase.from_wire(raw_phase if isinstance(raw_phase, str) else None)
                    raw_round = req.get("round")
                    round_val = (
                        raw_round
                        if isinstance(raw_round, int) and not isinstance(raw_round, bool) and raw_round >= 0
                        else None
                    )
                    meta, run_fn, spec, active = suite._cases[idx]
                    if not active or run_fn is None or spec is None:
                        raise RuntimeError(f"cannot run skipped or metadata-only case {meta['id']!r}")
                    if phase is Phase.MEASURE and not timing_ready:
                        _emit_timing_signal(timing_fd, b"READY\n")
                        timing_ready = True

                    expect, has_expect, explicit_parity, static_extra_info, static_diag, is_timed = spec
                    capture_out = phase in (Phase.MEASURE, Phase.SMOKE)
                    redir = _FdRedirect(capture=capture_out) if use_fd_redirect else None
                    u0, s0 = _cpu_times_ns()

                    if is_timed:
                        ctx = RunCtx(id=meta["id"], iters=iters, phase=phase, round=round_val)
                        if redir is not None:
                            with redir:
                                timed = run_fn(ctx)
                        else:
                            timed = run_fn(ctx)
                        sha, slen = redir.digest() if redir is not None else (None, 0)
                        u1, s1 = _cpu_times_ns()
                        if not isinstance(timed, TimedOut):
                            raise TypeError(
                                f"case {meta['id']!r} timed callback must return TimedOut, got {type(timed).__name__}"
                            )
                        if (
                            not isinstance(timed.total_ns, int)
                            or isinstance(timed.total_ns, bool)
                            or timed.total_ns < 0
                        ):
                            raise ValueError(
                                f"case {meta['id']!r} returned invalid total_ns: {timed.total_ns!r}"
                            )
                        if not isinstance(timed.out, RunOut):
                            raise TypeError(
                                f"case {meta['id']!r} TimedOut.out must be RunOut, got {type(timed.out).__name__}"
                            )
                        total_ns = timed.total_ns
                        par_val = _to_json_parity(timed.out.parity)
                        eff_extra_info = (
                            timed.out.extra_info if timed.out.extra_info is not None else static_extra_info
                        )
                        if timed.out.diagnostics is not None:
                            eff_diag = _validate_diagnostics(
                                timed.out.diagnostics, f"case {meta['id']!r} diagnostics"
                            )
                        elif static_diag is not None:
                            eff_diag = _validate_diagnostics(
                                _eval_diagnostics(static_diag, timed.out),
                                f"case {meta['id']!r} diagnostics",
                            )
                        else:
                            eff_diag = None
                    else:
                        last_res = None
                        if redir is not None:
                            with redir:
                                t0 = time.perf_counter_ns()
                                for _ in range(iters):
                                    last_res = run_fn()
                                total_ns = time.perf_counter_ns() - t0
                        else:
                            t0 = time.perf_counter_ns()
                            for _ in range(iters):
                                last_res = run_fn()
                            total_ns = time.perf_counter_ns() - t0
                        sha, slen = redir.digest() if redir is not None else (None, 0)
                        u1, s1 = _cpu_times_ns()
                        if has_expect:
                            ok = expect(last_res) if callable(expect) else (last_res == expect)
                            if not ok:
                                raise AssertionError(
                                    f"case {meta['id']!r} failed expect check: got {last_res!r}"
                                )
                        par_val = (
                            explicit_parity(last_res)
                            if callable(explicit_parity)
                            else (explicit_parity if explicit_parity is not None else _to_json_parity(last_res))
                        )
                        eff_extra_info = static_extra_info
                        if static_diag is not None:
                            eff_diag = _validate_diagnostics(
                                _eval_diagnostics(static_diag, last_res),
                                f"case {meta['id']!r} diagnostics",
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
                    _write_json_line(out_stream, rep)
                elif cmd == "quit":
                    if timing_ready:
                        _emit_timing_signal(timing_fd, b"DONE\n")
                        timing_ready = False
                    return
                else:
                    raise RuntimeError(f"unknown worker command: {cmd!r}")
            except Exception as exc:
                _write_error_reply(out_stream, exc)
                raise
    finally:
        if timing_ready:
            _emit_timing_signal(timing_fd, b"DONE\n")
            timing_ready = False


class _HarnessFallbackFinder(importlib.abc.MetaPathFinder):
    """Allow harness-only helper modules under external `{harness_root}` targets without shadowing CWD packages."""

    def __init__(self, target_dir):
        self._target_dir = os.path.realpath(target_dir)
        cur = self._target_dir
        parts = []
        while os.path.isfile(os.path.join(cur, "__init__.py")):
            parts.append(os.path.basename(cur))
            cur = os.path.dirname(cur)
        if parts:
            self._root = cur
            self._pkg_prefix = ".".join(reversed(parts))
        else:
            parent = os.path.dirname(self._target_dir)
            self._root = os.path.dirname(parent)
            self._pkg_prefix = os.path.basename(parent)
            self._alt_root = parent
            self._alt_prefix = os.path.basename(self._target_dir)

    def _spec_at(self, root, fullname):
        rel = os.path.join(*fullname.split("."))
        pkg_init = os.path.join(root, rel, "__init__.py")
        mod_py = os.path.join(root, rel + ".py")
        pkg_dir = os.path.join(root, rel)
        if os.path.isfile(pkg_init):
            return importlib.util.spec_from_file_location(
                fullname, pkg_init, submodule_search_locations=[pkg_dir]
            )
        if os.path.isfile(mod_py):
            return importlib.util.spec_from_file_location(fullname, mod_py)
        if os.path.isdir(pkg_dir):
            spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)
            spec.submodule_search_locations = [pkg_dir]
            return spec
        return None

    def find_spec(self, fullname, path, target=None):
        candidates = [(self._root, self._pkg_prefix)]
        if hasattr(self, "_alt_root"):
            candidates.append((self._alt_root, self._alt_prefix))
        for root, prefix in candidates:
            if prefix and (fullname == prefix or fullname.startswith(prefix + ".")):
                spec = self._spec_at(root, fullname)
                if spec is not None:
                    return spec
        # Fallback for flat sibling helper modules inside target_dir (after CWD/PathFinder).
        if "." not in fullname:
            sib_py = os.path.join(self._target_dir, fullname + ".py")
            if os.path.isfile(sib_py):
                return importlib.util.spec_from_file_location(fullname, sib_py)
        return None


def _discover_files(targets):
    files = []
    for t in targets:
        if os.path.isdir(t):
            for root, dirs, names in os.walk(t):
                dirs[:] = sorted(d for d in dirs if not d.startswith("_"))
                for n in sorted(names):
                    if n.endswith(".py") and not n.startswith("_"):
                        files.append(os.path.join(root, n))
        elif os.path.isfile(t):
            files.append(t)
        else:
            raise SystemExit(f"mel_suite.py: target not found: {t}")
    return files


def _split_cli_args(argv):
    targets, extra = [], []
    for i, tok in enumerate(argv):
        if tok == "--":
            extra = argv[i + 1 :]
            break
        if tok.startswith("-"):
            extra = argv[i:]
            break
        targets.append(tok)
    return targets, extra


def _wants_init_arg(fn) -> bool:
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return False
    positional = [
        p
        for p in sig.parameters.values()
        if p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
    ]
    if len(positional) < 2:
        return False
    second = positional[1]
    return second.default is inspect.Parameter.empty or second.name in ("init", "init_ctx")


def _main():
    targets, extra = _split_cli_args(sys.argv[1:])
    if not targets:
        raise SystemExit("usage: mel_suite.py <bench_file_or_dir>... [-- <script_args>...]")
    sys.argv = [sys.argv[0]] + extra
    if os.environ.get("MEL_UV_NATIVE") != "1":
        cwd = os.getcwd()
        if cwd not in sys.path:
            sys.path.insert(0, cwd)
    files = _discover_files(targets)
    # Register fallback finders AFTER default PathFinder so CWD / worktree packages always win.
    seen_dirs = set()
    for fpath in files:
        d = os.path.dirname(os.path.abspath(fpath))
        if d not in seen_dirs:
            seen_dirs.add(d)
            sys.meta_path.append(_HarnessFallbackFinder(d))
    # Dup real fd-1 for JSONL protocol before capturing any stdout printed during discovery/init.
    proto_fd = os.dup(1)
    proto_out = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)

    def _discover_and_register(init_ctx: InitCtx, suite: Suite) -> None:
        for idx, fpath in enumerate(files):
            mod_name = f"_mel_bench_{idx}"
            spec = importlib.util.spec_from_file_location(mod_name, fpath)
            mod = importlib.util.module_from_spec(spec)
            sys.modules[mod_name] = mod
            spec.loader.exec_module(mod)
            reg_fn = getattr(mod, "register", None)
            if callable(reg_fn):
                if _wants_init_arg(reg_fn):
                    reg_fn(suite, init_ctx)
                else:
                    reg_fn(suite)
            for attr in sorted(dir(mod)):
                if attr.startswith("bench_"):
                    fn = getattr(mod, attr)
                    if callable(fn):
                        prev = suite._group
                        suite._group = attr
                        try:
                            if _wants_init_arg(fn):
                                fn(suite, init_ctx)
                            else:
                                fn(suite)
                        finally:
                            suite._group = prev

    try:
        run_with(_discover_and_register, args=extra, protocol_out=proto_out)
    finally:
        try:
            proto_out.close()
        except Exception:
            pass


if __name__ == "__main__":
    _main()
