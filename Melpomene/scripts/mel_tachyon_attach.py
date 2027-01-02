"""CPython 3.15 Tachyon steady-state [READY, DONE] attach wrapper for Melpomene.

Spawns the target Python command with an inheritable `MEL_TIMING_FD` pipe,
verifies CPython 3.15's `profiling.sampling` capabilities upfront, attaches
`SampleProfiler` immediately on startup (before `READY` to eliminate post-READY
attach blind-spots), gates `GeckoCollector` dynamically on active `[READY, DONE]`
windows, and exports Firefox/Gecko JSON.

Line framing on `MEL_TIMING_FD` matches `Melpomene.ProfileTiming.TimingLineState`
identically: 64-byte raw cap before `\\n`, embedded NUL rejection, strip at most
one trailing `\\r`, ignore unterminated EOF fragments, ignore duplicate `READY`
while active and stray `DONE` while inactive.
"""

import errno
import os
import subprocess
import sys
import threading
import time

out_path = os.environ.pop("MEL_TACHYON_OUT")
status_path = os.environ.pop("MEL_TACHYON_STATUS_OUT", "")


def _write_status(msg):
    if status_path:
        try:
            with open(status_path, "w", encoding="utf-8") as sf:
                sf.write(msg)
        except OSError:
            pass


# Fail loudly on missing/changed CPython 3.15 `profiling.sampling` internals BEFORE
# spawning the target benchmark so Melpomene falls back cleanly to ITIMER_PROF.
try:
    from profiling.sampling.sample import GeckoCollector, SampleProfiler
except Exception:
    _write_status("attach_failed")
    raise

if (
    not callable(GeckoCollector)
    or not callable(SampleProfiler)
    or not callable(getattr(SampleProfiler, "sample", None))
):
    _write_status("attach_failed")
    raise RuntimeError(
        "profiling.sampling.sample missing required GeckoCollector/SampleProfiler API"
    )

try:
    collector = GeckoCollector(200)
except Exception:
    _write_status("attach_failed")
    raise

for _method in ("collect", "collect_failed_sample", "export"):
    if not callable(getattr(collector, _method, None)):
        _write_status("attach_failed")
        raise AttributeError(f"GeckoCollector missing required method {_method!r}")
for _attr in ("sample_count", "last_sample_time"):
    if not hasattr(collector, _attr):
        _write_status("attach_failed")
        raise AttributeError(f"GeckoCollector missing required attribute {_attr!r}")


_FATAL_ATTACH_EXC = (
    PermissionError,
    TypeError,
    AttributeError,
    ImportError,
    NotImplementedError,
    ValueError,
    NameError,
    SyntaxError,
)
_FATAL_ERRNOS = frozenset(
    getattr(errno, name)
    for name in ("EPERM", "EACCES", "ENOSYS", "ENOTSUP", "EOPNOTSUPP", "EINVAL")
    if hasattr(errno, name)
)
_FATAL_RUNTIME_TOKENS = (
    "permission",
    "not permitted",
    "denied",
    "not supported",
    "unsupported",
    "operation not permitted",
    "task port",
    "kern_return",
    "ptrace",
    "incompatible",
)


def _is_transient_attach_error(exc):
    """True only for genuine startup-readiness attach errors while child is exec'ing."""
    if isinstance(exc, _FATAL_ATTACH_EXC):
        return False
    if isinstance(exc, ProcessLookupError):
        return True
    if isinstance(exc, OSError):
        if exc.errno in _FATAL_ERRNOS:
            return False
        msg = str(exc).lower()
        return not any(tok in msg for tok in _FATAL_RUNTIME_TOKENS)
    if isinstance(exc, RuntimeError):
        msg = str(exc).lower()
        return not any(tok in msg for tok in _FATAL_RUNTIME_TOKENS)
    return False


class _TimingLineParser:
    """Canonical READY/DONE framing matching `Melpomene.ProfileTiming.TimingLineState`."""

    __slots__ = ("_buf", "_over", "_has_nul")

    def __init__(self):
        self._buf = bytearray()
        self._over = False
        self._has_nul = False

    def feed_bytes(self, chunk):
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


cmd = sys.argv[1:]
r_fd, w_fd = os.pipe()
os.set_inheritable(w_fd, True)
child_env = dict(os.environ)
child_env["MEL_TIMING_FD"] = str(w_fd)
proc = subprocess.Popen(cmd, env=child_env, pass_fds=(w_fd,))
os.close(w_fd)

cond = threading.Condition()
state = {
    "active": False,
    "eof": False,
    "saw_ready": False,
    "active_ms": 0.0,
    "seg_start": 0.0,
}


class _GatedCollector:
    def __init__(self, inner):
        self._inner = inner
        self.aggregating = False

    @property
    def running(self):
        return state["active"] and not state["eof"]

    @running.setter
    def running(self, _val):
        pass

    def __getattr__(self, name):
        return getattr(self._inner, name)

    def collect(self, stack_frames, timestamps_us=None):
        if state["active"]:
            if timestamps_us is not None:
                try:
                    self._inner.collect(stack_frames, timestamps_us)
                except TypeError:
                    self._inner.collect(stack_frames)
            else:
                self._inner.collect(stack_frames)

    def collect_failed_sample(self):
        if state["active"]:
            self._inner.collect_failed_sample()


gated = _GatedCollector(collector)


def _watch():
    parser = _TimingLineParser()
    try:
        while True:
            chunk = os.read(r_fd, 4096)
            if not chunk:
                break
            now_ms = time.monotonic() * 1000.0
            tokens = parser.feed_bytes(chunk)
            if tokens:
                with cond:
                    for body in tokens:
                        if body == b"READY":
                            if not state["active"]:
                                state["active"] = True
                                state["saw_ready"] = True
                                state["seg_start"] = now_ms
                                cond.notify_all()
                        elif body == b"DONE":
                            if state["active"]:
                                state["active_ms"] += max(0.0, now_ms - state["seg_start"])
                                state["active"] = False
                                cond.notify_all()
    except BaseException:
        pass
    finally:
        now_ms = time.monotonic() * 1000.0
        with cond:
            if state["active"]:
                state["active_ms"] += max(0.0, now_ms - state["seg_start"])
                state["active"] = False
            state["eof"] = True
            cond.notify_all()
        try:
            os.close(r_fd)
        except OSError:
            pass


t = threading.Thread(target=_watch, daemon=True)
t.start()
profiler = None
rc = 0


def _child_exiting():
    if proc.poll() is not None or state["eof"]:
        return True
    try:
        proc.wait(timeout=0.15)
        return True
    except subprocess.TimeoutExpired:
        return False


try:
    # Attach immediately after spawn (before READY) so _PyRuntime discovery finishes during
    # child startup/warmup and zero samples are lost at the start of [READY, DONE].
    # Only retry genuine transient startup-readiness errors; fatal errors (PermissionError,
    # TypeError, AttributeError, ImportError, etc.) propagate immediately so Melpomene falls
    # back to ITIMER_PROF instead of silently exiting 0 with a 0-sample Gecko JSON.
    attach_deadline = time.monotonic() + 2.0
    while profiler is None:
        if proc.poll() is not None or state["eof"]:
            break
        try:
            profiler = SampleProfiler(proc.pid, 200, all_threads=True, native=True)
            break
        except Exception as exc:
            if not _is_transient_attach_error(exc):
                _write_status("attach_failed")
                raise
            if time.monotonic() >= attach_deadline:
                if _child_exiting():
                    break
                _write_status("attach_failed")
                raise
            time.sleep(0.005)

    while profiler is not None:
        with cond:
            while not state["active"] and not state["eof"]:
                cond.wait(timeout=0.05)
                if proc.poll() is not None and not state["active"]:
                    break
            if not state["active"]:
                if state["eof"] or proc.poll() is not None:
                    break
                continue
        try:
            profiler.sample(gated, duration_sec=None)
        except SystemExit:
            if _child_exiting():
                break
            _write_status("attach_failed")
            raise
        except Exception as exc:
            if not _is_transient_attach_error(exc):
                _write_status("attach_failed")
                raise
            if _child_exiting():
                break
            _write_status("attach_failed")
            raise
except BaseException:
    if proc.poll() is None:
        try:
            proc.terminate()
        except OSError:
            pass
        try:
            proc.wait(timeout=2.0)
        except BaseException:
            try:
                proc.kill()
            except OSError:
                pass
            try:
                proc.wait()
            except BaseException:
                pass
    raise
finally:
    rc = proc.wait()
    t.join(timeout=1.0)

if rc != 0:
    _write_status(f"child_failed:{rc}")
    raise SystemExit(rc)
if profiler is None:
    _write_status("attach_failed")
    raise SystemExit(3)
if not state["saw_ready"]:
    _write_status("no_ready")
    raise SystemExit(2)

if collector.sample_count > 0 and state["active_ms"] > 0.0:
    collector.last_sample_time = state["active_ms"]
try:
    collector.export(out_path)
except Exception:
    _write_status("attach_failed")
    raise
