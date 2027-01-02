"""Pure-stdlib Python ITIMER_PROF CPU sampler for Melpomene.

Single-threaded, lock-free design with zero background threads:
- When `MEL_PY_PROF_TIMING_SCOPE=1`, creates a non-blocking in-process pipe
  relocated to high fds (`>= 64` via `fcntl.F_DUPFD_CLOEXEC` / `F_DUPFD` when
  available so low-fd opens and `os.closerange(3, 64)` loops never touch it),
  exposes `MEL_TIMING_FD`, and parses `READY`/`DONE` lines using the exact
  canonical framing of `Melpomene.ProfileTiming.TimingLineState` (64-byte raw
  cap, embedded NUL rejection, single trailing `\\r` strip, ignore unterminated
  EOF, ignore duplicate `READY` while active and stray `DONE` while inactive).
- Intercepts main-thread `os.write(w_fd, ...)` in userspace (zero syscalls on
  the clean fast path) so rapid `[READY, DONE]` loops (2500+ pairs) neither
  fill the 16 KiB pipe buffer nor suffer kernel syscall-return `SIGPROF` skew,
  while giving exact 0 ns synchronous boundary precision with zero untimed-phase
  sample bleed.
- Uses PEP 578 `sys.addaudithook` plus worker-thread write tracking to detect
  any `open(w_fd)` / `FileIO` / `/dev/fd` / subprocess / worker-thread / C
  activity; whenever `_pipe_sync_needed` is set (or on any non-standard write
  payload), validates `_fd_id(_w_fd)` before intercepting and drains `_r_fd` in
  strict FIFO order ahead of `data`, so C-level closes raise `EBADF`, reused
  fds are never corrupted, and mixed thread/FileIO/main-thread writes stay in
  exact order.
- Guards both `_r_fd` and `_w_fd` in `os.close`/`os.dup2`/`os.closerange` and
  validates `_fd_id(_r_fd)` before reading in `_drain_ctl()`.
- Calibrates `meta.interval` against `time.process_time() / _total_ticks` and
  embeds `meta.melSteadyScoped` directly in the emitted Firefox Profiler JSON
  (zero sentinel files).
"""

import atexit
import json
import os
import runpy
import signal
import sys
import _thread
import time
import types

try:
    import fcntl as _fcntl
except ImportError:
    _fcntl = None

_out = os.environ.pop("MEL_PY_PROF_OUT")
_timing_scope = os.environ.pop("MEL_PY_PROF_TIMING_SCOPE", "") == "1"
_self = os.path.abspath(__file__)
_main_tid = _thread.get_ident()

_all_counts = {}
_scoped_counts = {}
_total_ticks = 0
_flushed = False
_in_handler = False

_t0_cpu = time.process_time()

_r_fd = -1
_w_fd = -1
_r_orig = -1
_w_orig = -1
_r_id = None
_w_id = None
_ctl_eof = False
_intercept_write = False
_pipe_sync_needed = False
_saw_ready = False
_active = False

_orig_write = None
_orig_close = None
_orig_dup2 = None
_orig_closerange = None


def _is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _fd_id(fd):
    try:
        st = os.fstat(fd)
        return (st.st_dev, st.st_ino)
    except OSError:
        return None


class _TimingLineParser:
    """Canonical READY/DONE framing matching `Melpomene.ProfileTiming.TimingLineState`."""

    __slots__ = ("_buf", "_over", "_has_nul")

    def __init__(self):
        self._buf = bytearray()
        self._over = False
        self._has_nul = False

    def feed_bytes(self, chunk):
        if not self._buf and not self._over and not self._has_nul:
            if chunk == b"READY\n" or chunk == b"READY\r\n":
                return (b"READY",)
            if chunk == b"DONE\n" or chunk == b"DONE\r\n":
                return (b"DONE",)
        tokens = []
        for b in chunk:
            if b == 10:  # '\n'
                if not self._over and not self._has_nul:
                    body = bytes(self._buf)
                    if body.endswith(b"\r"):
                        body = body[:-1]
                    if body == b"READY" or body == b"DONE":
                        tokens.append(body)
                self._buf.clear()
                self._over = False
                self._has_nul = False
            elif b == 0:
                self._has_nul = True
                self._buf.clear()
            elif self._over or self._has_nul:
                pass
            elif len(self._buf) >= 64:
                self._buf.clear()
                self._over = True
            else:
                self._buf.append(b)
        return tokens


_parser = _TimingLineParser()


def _apply_tokens(tokens):
    global _active, _saw_ready
    for tok in tokens:
        if tok == b"READY" and not _active:
            _active = True
            _saw_ready = True
        elif tok == b"DONE" and _active:
            _active = False


def _drain_ctl(max_bytes=262144):
    global _ctl_eof, _intercept_write, _r_fd
    if _ctl_eof or _r_fd < 0:
        return
    if _r_id is not None and _fd_id(_r_fd) != _r_id:
        _ctl_eof = True
        _r_fd = -1
        return
    rem = max_bytes
    while rem > 0:
        try:
            chunk = os.read(_r_fd, min(4096, rem))
        except BlockingIOError:
            break
        except OSError:
            _ctl_eof = True
            _r_fd = -1
            break
        if not chunk:
            _ctl_eof = True
            _intercept_write = False
            break
        rem -= len(chunk)
        _apply_tokens(_parser.feed_bytes(chunk))


def _feed_direct(data, drain_first=False):
    global _in_handler
    if _in_handler or _flushed:
        return
    _in_handler = True
    try:
        if drain_first:
            _drain_ctl()
        _apply_tokens(_parser.feed_bytes(data))
    finally:
        _in_handler = False


def _audit_hook(event, args):
    global _pipe_sync_needed
    if _flushed or not _timing_scope or _pipe_sync_needed:
        return
    if event == "open":
        path = args[0] if args else None
        if isinstance(path, os.PathLike):
            try:
                path = os.fspath(path)
            except Exception:
                _pipe_sync_needed = True
                return
        if _is_exact_int(path):
            if path == _w_fd or path == _r_fd:
                _pipe_sync_needed = True
        elif isinstance(path, str):
            if "/fd/" in path:
                _pipe_sync_needed = True
        elif isinstance(path, bytes):
            if b"/fd/" in path:
                _pipe_sync_needed = True
    elif event in ("subprocess.Popen", "os.posix_spawn", "os.system", "ctypes.dlopen"):
        _pipe_sync_needed = True


def _restore_os_hooks():
    global _intercept_write
    _intercept_write = False
    if _orig_write is not None and os.write is _wrapped_write:
        os.write = _orig_write
    if _orig_close is not None and os.close is _wrapped_close:
        os.close = _orig_close
    if _orig_dup2 is not None and os.dup2 is _wrapped_dup2:
        os.dup2 = _orig_dup2
    if _orig_closerange is not None and os.closerange is _wrapped_closerange:
        os.closerange = _orig_closerange


def _wrapped_write(fd, data):
    global _intercept_write, _pipe_sync_needed
    if _is_exact_int(fd) and fd == _w_fd and _intercept_write and not _flushed:
        if _thread.get_ident() != _main_tid or _in_handler:
            _pipe_sync_needed = True
            return _orig_write(fd, data)
        is_fast_tok = isinstance(data, (bytes, bytearray)) and (
            data == b"READY\n"
            or data == b"DONE\n"
            or data == b"READY\r\n"
            or data == b"DONE\r\n"
        )
        need_sync = _pipe_sync_needed or not is_fast_tok
        if need_sync and _w_id is not None and _fd_id(_w_fd) != _w_id:
            _intercept_write = False
            return _orig_write(fd, data)
        if isinstance(data, (bytes, bytearray)):
            _feed_direct(data, drain_first=need_sync)
            return len(data)
        with memoryview(data) as mv:
            n = mv.nbytes
            _feed_direct(mv.tobytes(), drain_first=need_sync)
            return n
    return _orig_write(fd, data)


def _wrapped_close(fd):
    global _intercept_write, _ctl_eof, _r_fd
    if _is_exact_int(fd):
        if fd == _w_fd:
            _intercept_write = False
        if fd == _r_fd:
            _ctl_eof = True
            _r_fd = -1
    return _orig_close(fd)


def _wrapped_dup2(fd, fd2, inheritable=True):
    global _intercept_write, _ctl_eof, _r_fd, _pipe_sync_needed
    if _is_exact_int(fd) and fd == _w_fd:
        _pipe_sync_needed = True
    if _is_exact_int(fd2):
        if fd2 == _w_fd:
            _intercept_write = False
        if fd2 == _r_fd:
            _ctl_eof = True
            _r_fd = -1
    return _orig_dup2(fd, fd2, inheritable)


def _wrapped_closerange(fd_low, fd_high):
    global _intercept_write, _ctl_eof, _r_fd
    if _is_exact_int(fd_low) and _is_exact_int(fd_high):
        if _w_fd >= 0 and fd_low <= _w_fd < fd_high:
            _intercept_write = False
        if _r_fd >= 0 and fd_low <= _r_fd < fd_high:
            _ctl_eof = True
            _r_fd = -1
    return _orig_closerange(fd_low, fd_high)


def _atfork_child():
    global _flushed, _ctl_eof, _r_fd, _w_fd
    try:
        signal.setitimer(signal.ITIMER_PROF, 0)
        signal.signal(signal.SIGPROF, signal.SIG_IGN)
    except Exception:
        pass
    _restore_os_hooks()
    _flushed = True
    _ctl_eof = True
    if _r_orig >= 0 and _r_id is not None and _fd_id(_r_orig) == _r_id:
        try:
            os.close(_r_orig)
        except OSError:
            pass
    if _w_orig >= 0 and _w_id is not None and _fd_id(_w_orig) == _w_id:
        try:
            os.close(_w_orig)
        except OSError:
            pass
    _r_fd = _w_fd = -1


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_atfork_child)

if _timing_scope:
    _raw_r, _raw_w = os.pipe()
    # Relocate both _r_fd and _w_fd to >= 64 when available so low-fd user opens and
    # `os.closerange(3, 64)` cleanup loops never collide with or close our timing pipe.
    if _fcntl is not None:
        _dup_cloexec = getattr(_fcntl, "F_DUPFD_CLOEXEC", None)
        if _dup_cloexec is not None:
            try:
                _r_fd = _fcntl.fcntl(_raw_r, _dup_cloexec, 64)
                os.close(_raw_r)
            except OSError:
                _r_fd = _raw_r
                os.set_inheritable(_r_fd, False)
        elif hasattr(_fcntl, "F_DUPFD"):
            try:
                _r_fd = _fcntl.fcntl(_raw_r, _fcntl.F_DUPFD, 64)
                os.close(_raw_r)
            except OSError:
                _r_fd = _raw_r
            os.set_inheritable(_r_fd, False)
        else:
            _r_fd = _raw_r
            os.set_inheritable(_r_fd, False)
        if hasattr(_fcntl, "F_DUPFD"):
            try:
                _w_fd = _fcntl.fcntl(_raw_w, _fcntl.F_DUPFD, 64)
                os.close(_raw_w)
            except OSError:
                _w_fd = _raw_w
        else:
            _w_fd = _raw_w
    else:
        _r_fd, _w_fd = _raw_r, _raw_w
        os.set_inheritable(_r_fd, False)
    os.set_blocking(_r_fd, False)
    os.set_inheritable(_w_fd, True)
    _r_orig, _w_orig = _r_fd, _w_fd
    _r_id, _w_id = _fd_id(_r_orig), _fd_id(_w_orig)
    os.environ["MEL_TIMING_FD"] = str(_w_fd)
    if hasattr(sys, "addaudithook"):
        sys.addaudithook(_audit_hook)
    else:
        _pipe_sync_needed = True
    _intercept_write = True
    _orig_write = os.write
    _orig_close = os.close
    _orig_dup2 = os.dup2
    _orig_closerange = os.closerange
    os.write = _wrapped_write
    os.close = _wrapped_close
    os.dup2 = _wrapped_dup2
    os.closerange = _wrapped_closerange


def _handler(_sig, frame):
    global _total_ticks, _in_handler
    if _flushed or _in_handler:
        return
    _in_handler = True
    try:
        if _timing_scope:
            _drain_ctl(65536)
        _total_ticks += 1
        if _timing_scope and _saw_ready and not _active:
            return
        stk = []
        f = frame
        while f is not None:
            c = f.f_code
            fn = c.co_filename
            if fn != _self:
                nm = getattr(c, "co_qualname", None) or c.co_name
                stk.append((nm, fn, f.f_lineno))
            f = f.f_back
        while stk and (
            stk[-1][1] == "<frozen runpy>"
            or stk[-1][1].endswith("/runpy.py")
            or stk[-1][1].endswith("\\runpy.py")
        ):
            stk.pop()
        if stk:
            k = tuple(reversed(stk))
            if _timing_scope and _active:
                _scoped_counts[k] = _scoped_counts.get(k, 0) + 1
            elif not (_timing_scope and _saw_ready):
                _all_counts[k] = _all_counts.get(k, 0) + 1
    finally:
        _in_handler = False


def _flush():
    global _flushed, _r_fd, _w_fd
    if _flushed:
        return
    _flushed = True
    signal.setitimer(signal.ITIMER_PROF, 0)
    signal.signal(signal.SIGPROF, signal.SIG_IGN)
    _restore_os_hooks()

    if _timing_scope:
        _drain_ctl()
        if _w_orig >= 0 and _w_id is not None and _fd_id(_w_orig) == _w_id:
            try:
                os.close(_w_orig)
            except OSError:
                pass
        if _r_orig >= 0 and _r_id is not None and _fd_id(_r_orig) == _r_id:
            try:
                os.close(_r_orig)
            except OSError:
                pass
        _r_fd = _w_fd = -1

    total_cpu_ms = max(0.001, (time.process_time() - _t0_cpu) * 1000.0)
    interval_ms = (total_cpu_ms / _total_ticks) if _total_ticks > 0 else 1.0
    use_steady = _timing_scope and _saw_ready
    use_counts = _scoped_counts if use_steady else _all_counts

    strs, str_idx = [], {}

    def istr(s):
        i = str_idx.get(s)
        if i is None:
            i = len(strs)
            strs.append(s)
            str_idx[s] = i
        return i

    func_idx, fn_name, fn_file, fn_line = {}, [], [], []
    frame_idx, fr_func, fr_line = {}, [], []
    stack_idx, st_frame, st_pref = {}, [], []
    s_stack, s_weight = [], []

    for stk, w in use_counts.items():
        pref = None
        for nm, fn, ln in stk:
            fk = (nm, fn)
            fi = func_idx.get(fk)
            if fi is None:
                fi = len(fn_name)
                func_idx[fk] = fi
                fn_name.append(istr(nm))
                fn_file.append(istr(fn))
                fn_line.append(ln)
            frk = (fi, ln)
            fri = frame_idx.get(frk)
            if fri is None:
                fri = len(fr_func)
                frame_idx[frk] = fri
                fr_func.append(fi)
                fr_line.append(ln)
            sk = (pref, fri)
            si = stack_idx.get(sk)
            if si is None:
                si = len(st_frame)
                stack_idx[sk] = si
                st_frame.append(fri)
                st_pref.append(pref)
            pref = si
        if pref is not None:
            s_stack.append(pref)
            s_weight.append(w)

    meta = {"interval": interval_ms}
    if _timing_scope:
        meta["melSteadyScoped"] = bool(use_steady)

    payload = {
        "meta": meta,
        "threads": [
            {
                "stringArray": strs,
                "funcTable": {"name": fn_name, "fileName": fn_file, "lineNumber": fn_line},
                "frameTable": {"func": fr_func, "line": fr_line},
                "stackTable": {"frame": st_frame, "prefix": st_pref},
                "samples": {"stack": s_stack, "weight": s_weight},
            }
        ],
    }
    with open(_out, "w", encoding="utf-8") as fh:
        json.dump(payload, fh)


_mode, _target, _args = sys.argv[1], sys.argv[2], sys.argv[3:]
if sys.path and os.path.realpath(sys.path[0]) == os.path.realpath(os.path.dirname(_self)):
    sys.path.pop(0)
if hasattr(sys.flags, "safe_path"):
    _allow_path0 = (not sys.flags.safe_path) and (not sys.flags.isolated)
else:
    # Python < 3.11 (including PyPy 3.10): honor PYTHONSAFEPATH unless -E ignores env vars.
    _allow_path0 = (not sys.flags.isolated) and not (
        (not sys.flags.ignore_environment) and bool(os.environ.get("PYTHONSAFEPATH"))
    )

atexit.register(_flush)
signal.signal(signal.SIGPROF, _handler)
signal.siginterrupt(signal.SIGPROF, False)
signal.setitimer(signal.ITIMER_PROF, 0.001, 0.001)

try:
    if _mode == "script":
        if _allow_path0:
            sys.path.insert(0, os.path.dirname(os.path.realpath(_target)))
        sys.argv = [_target, *_args]
        runpy.run_path(_target, run_name="__main__")
    elif _mode == "module":
        if _allow_path0:
            sys.path.insert(0, os.getcwd())
        sys.argv = [_target, *_args]
        runpy.run_module(_target, run_name="__main__", alter_sys=True)
    elif _mode == "code":
        if _allow_path0:
            sys.path.insert(0, "")
        sys.argv = ["-c", *_args]
        _mod = types.ModuleType("__main__")
        _mod.__dict__["__builtins__"] = __builtins__
        sys.modules["__main__"] = _mod
        exec(compile(_target, "<string>", "exec"), _mod.__dict__, _mod.__dict__)
finally:
    _flush()
