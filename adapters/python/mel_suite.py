#!/usr/bin/env python3
"""Zero-dependency Melpomene Worker Protocol v1 adapter for Python.

Use either as a composable library:
    from mel_suite import Suite
    s = Suite()
    s.case("parse", parse_doc, doc, expect=True)
    s.run_main()

Or as a thin CLI runner discovering `bench_*(b)` functions:
    python3 mel_suite.py path/to/benchmarks [-- <extra_args>...]
"""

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

_UNSET = object()
_JIT_EPOCH = 0
_JIT_HOOK_INSTALLED = False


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
    if raw.isdigit():
        return int(raw)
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


def _to_json_parity(val):
    if val is None or isinstance(val, (bool, int, float, str)):
        return val
    return repr(val)


def _emit_timing_signal(fd, msg):
    if fd >= 0:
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
        na = tuple(_snapshot_callable(a, _memo) if isinstance(a, (types.FunctionType, functools.partial)) else a for a in fn.args)
        nkw = {k: (_snapshot_callable(v, _memo) if isinstance(v, (types.FunctionType, functools.partial)) else v) for k, v in (fn.keywords or {}).items()}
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
            p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD, inspect.Parameter.VAR_POSITIONAL)
            for p in sig.parameters.values()
        )
    except (TypeError, ValueError):
        accepts_arg = False
    return diag(last_res) if accepts_arg else diag()


class Suite:
    """Thin composable Melpomene Worker Protocol v1 builder for Python."""

    def __init__(self, group="", args=None, init_stdout_digest=None):
        self._group = group
        self.args = list(args) if args is not None else list(sys.argv[1:])
        self._filter = _parse_filter(os.environ.get("MEL_SUITE_FILTER", ""))
        self._cases = []
        self._seen = set()
        self._init_stdout_digest = init_stdout_digest

    def _full_id(self, name):
        g = self._group.strip()
        n = str(name).strip()
        return f"{g}[{n}]" if g else n

    def selected(self, name):
        """Optional pre-filter hint so benchmarks can skip expensive fixture setup."""
        return _matches_filter(self._filter, self._full_id(name))

    def skip(self, name, reason="skipped", group=None, extra_info=None, diagnostics=None):
        g = (group if group is not None else self._group).strip()
        fid = self._full_id(name)
        if fid in self._seen:
            raise ValueError(f"duplicate suite case id: {fid!r}")
        self._seen.add(fid)
        meta = {
            "id": fid,
            "group": g or _default_group(fid),
            "skipped": str(reason or "skipped"),
        }
        if extra_info is not None:
            meta["extra_info"] = extra_info
        if diagnostics is not None:
            meta["diagnostics"] = diagnostics
        self._cases.append((meta, None, None, False))

    def case(
        self,
        name,
        fn,
        /,
        *args,
        group=None,
        expect=_UNSET,
        iters=None,
        min_iters=None,
        max_iters=None,
        warmup=None,
        max_warmup_ms=None,
        rounds=None,
        target_ms=None,
        cold=False,
        parity=None,
        extra_info=None,
        diagnostics=None,
        **kwargs,
    ):
        g = (group if group is not None else self._group).strip()
        fid = self._full_id(name)
        if fid in self._seen:
            raise ValueError(f"duplicate suite case id: {fid!r}")
        self._seen.add(fid)
        meta = {"id": fid, "group": g or _default_group(fid)}
        if cold:
            meta["cold"] = True
        if iters is not None:
            meta["iters"] = int(iters)
        if min_iters is not None:
            meta["min_iters"] = int(min_iters)
        if max_iters is not None:
            meta["max_iters"] = int(max_iters)
        if warmup is not None:
            meta["warmup_iters"] = int(warmup)
        if max_warmup_ms is not None:
            meta["max_warmup_ms"] = int(max_warmup_ms)
        if rounds is not None:
            meta["rounds"] = int(rounds)
        if target_ms is not None:
            meta["target_ms"] = int(target_ms)
        if extra_info is not None:
            meta["extra_info"] = extra_info
        if diagnostics is not None and not callable(diagnostics):
            meta["diagnostics"] = diagnostics

        snap_fn = _snapshot_callable(fn)
        has_expect = expect is not _UNSET
        if args or kwargs:
            run_fn = lambda _fn=snap_fn, _a=args, _kw=kwargs: _fn(*_a, **_kw)
        else:
            run_fn = snap_fn
        self._cases.append((meta, run_fn, (expect, has_expect, parity, extra_info, diagnostics), True))

    def run_main(self, protocol_out=None):
        _install_pypy_compile_hook()
        is_jit = _is_py_jit()
        timing_fd = _parse_timing_fd()
        timing_ready = False
        owns_proto = protocol_out is None
        if protocol_out is None:
            proto_fd = os.dup(1)
            protocol_out = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)
        in_stream = sys.stdin

        try:
            for raw in in_stream:
                line = raw.strip()
                if not line:
                    continue
                req = json.loads(line)
                cmd = req.get("cmd")
                if cmd == "init":
                    eff_jit = is_jit or bool(req.get("jit"))
                    rt = {}
                    if is_jit:
                        rt["jit"] = True
                    if eff_jit:
                        fn_iters, lp_iters = _pypy_jit_thresholds()
                        if fn_iters is not None:
                            rt["jit_min_iters"] = fn_iters
                            rt["jit_loop_iters"] = lp_iters
                    else:
                        rt["min_warm_iters"] = 8
                    reply = {
                        "protocol": 1,
                        "cases": [m for (m, _, _, _) in self._cases],
                        "capabilities": ["gc", "timing_fd"],
                        "runtime": rt,
                    }
                    if _JIT_HOOK_INSTALLED:
                        reply["jit_epoch"] = _JIT_EPOCH
                    if self._init_stdout_digest is not None:
                        sha, slen = self._init_stdout_digest
                        if sha is not None and slen > 0:
                            reply["stdout_sha256"] = sha
                            reply["stdout_len"] = slen
                    protocol_out.write(json.dumps(reply, separators=(",", ":"), allow_nan=False) + "\n")
                    protocol_out.flush()
                elif cmd == "gc":
                    gc.collect()
                    protocol_out.write('{"ok":true}\n')
                    protocol_out.flush()
                elif cmd == "run":
                    idx = req.get("idx")
                    iters = req.get("iters")
                    if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= len(self._cases):
                        raise RuntimeError(f"case idx out of range: {idx!r}")
                    if not isinstance(iters, int) or isinstance(iters, bool) or iters < 1:
                        raise RuntimeError(f"invalid iters: {iters!r}")
                    phase = req.get("phase", "measure")
                    if phase == "measure" and not timing_ready:
                        _emit_timing_signal(timing_fd, b"READY\n")
                        timing_ready = True
                    meta, run_fn, spec, active = self._cases[idx]
                    if not active or run_fn is None:
                        raise RuntimeError(f"cannot run skipped case {meta['id']!r}")
                    expect, has_expect, explicit_parity, extra_info, diag = spec
                    capture_out = phase in ("measure", "smoke")
                    redir = _FdRedirect(capture=capture_out)
                    u0, s0 = _cpu_times_ns()
                    last_res = None
                    with redir:
                        t0 = time.perf_counter_ns()
                        for _ in range(iters):
                            last_res = run_fn()
                        total_ns = time.perf_counter_ns() - t0
                    sha, slen = redir.digest()
                    u1, s1 = _cpu_times_ns()
                    if has_expect:
                        ok = expect(last_res) if callable(expect) else (last_res == expect)
                        if not ok:
                            raise AssertionError(
                                f"case {meta['id']!r} failed expect check: got {last_res!r}"
                            )
                    rep = {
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
                    par_val = explicit_parity(last_res) if callable(explicit_parity) else (
                        explicit_parity if explicit_parity is not None else _to_json_parity(last_res)
                    )
                    if par_val is not None:
                        rep["parity"] = par_val
                    if extra_info is not None:
                        rep["extra_info"] = extra_info
                    if diag is not None:
                        rep["diagnostics"] = _eval_diagnostics(diag, last_res)
                    protocol_out.write(json.dumps(rep, separators=(",", ":"), allow_nan=False) + "\n")
                    protocol_out.flush()
                elif cmd == "quit":
                    if timing_ready:
                        _emit_timing_signal(timing_fd, b"DONE\n")
                        timing_ready = False
                    return
                else:
                    raise RuntimeError(f"unknown worker command: {cmd!r}")
        finally:
            if timing_ready:
                _emit_timing_signal(timing_fd, b"DONE\n")
                timing_ready = False
            if owns_proto:
                try:
                    protocol_out.close()
                except Exception:
                    pass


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


def _main():
    targets, extra = _split_cli_args(sys.argv[1:])
    if not targets:
        raise SystemExit("usage: mel_suite.py <bench_file_or_dir>... [-- <script_args>...]")
    # Dup real fd-1 for JSONL protocol before capturing any stdout printed during discovery/init.
    proto_fd = os.dup(1)
    proto_out = os.fdopen(proto_fd, "w", encoding="utf-8", buffering=1)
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
    cap = _FdRedirect(capture=True)
    suite = Suite(args=extra)
    with cap:
        for idx, fpath in enumerate(files):
            mod_name = f"_mel_bench_{idx}"
            spec = importlib.util.spec_from_file_location(mod_name, fpath)
            mod = importlib.util.module_from_spec(spec)
            sys.modules[mod_name] = mod
            spec.loader.exec_module(mod)
            reg_fn = getattr(mod, "register", None)
            if callable(reg_fn):
                reg_fn(suite)
            for attr in sorted(dir(mod)):
                if attr.startswith("bench_"):
                    fn = getattr(mod, attr)
                    if callable(fn):
                        prev = suite._group
                        suite._group = attr
                        try:
                            fn(suite)
                        finally:
                            suite._group = prev
    suite._init_stdout_digest = cap.digest()
    try:
        suite.run_main(protocol_out=proto_out)
    finally:
        try:
            proto_out.close()
        except Exception:
            pass


if __name__ == "__main__":
    _main()
