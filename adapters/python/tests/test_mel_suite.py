"""Tests for the zero-dependency Python Melpomene Worker Protocol v1 adapter."""

import functools
import hashlib
import importlib
import inspect
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ADAPTER_DIR = Path(__file__).resolve().parent.parent
ADAPTER_FILE = ADAPTER_DIR / "mel_suite.py"

if str(ADAPTER_DIR) not in sys.path:
    sys.path.insert(0, str(ADAPTER_DIR))

import mel_suite  # noqa: E402


def _run_worker(argv, requests, *, env=None, pass_fds=()):
    payload = "".join(json.dumps(r) + "\n" for r in requests)
    proc = subprocess.run(
        argv,
        input=payload,
        text=True,
        capture_output=True,
        env=env,
        pass_fds=pass_fds,
    )
    replies = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    return proc, replies


def _run_io_lines(requests, runner):
    raw_in = "".join(r if isinstance(r, str) else json.dumps(r) + "\n" for r in requests)
    in_buf = io.StringIO(raw_in)
    out_buf = io.StringIO()
    err = None
    try:
        runner(in_buf, out_buf)
    except Exception as exc:
        err = exc
    replies = [json.loads(line) for line in out_buf.getvalue().splitlines() if line.strip()]
    return replies, err


class PythonAdapterUnitTests(unittest.TestCase):
    def test_duplicate_and_blank_case_ids_fail_closed(self):
        s = mel_suite.Suite()
        s.case("dup", lambda: 1)
        with self.assertRaises(ValueError):
            s.case("dup", lambda: 2)
        with self.assertRaises(ValueError):
            s.case_timed("dup", lambda ctx: mel_suite.TimedOut(0))
        with self.assertRaises(ValueError):
            s.case_meta("dup")
        with self.assertRaises(ValueError):
            s.skip("dup", "already registered")
        with self.assertRaises(ValueError):
            s.case("   ", lambda: 1)
        with self.assertRaises(ValueError):
            s.case_meta("")
        with self.assertRaises(ValueError):
            s.skip("", "blank")
        with self.assertRaises(ValueError):
            s.case(None, lambda: 1)

    def test_parse_timing_fd_rejects_stdio_and_non_ascii_digits(self):
        for bad in ("", "0", "1", "2", "-1", "³", "abc"):
            with patch.dict(os.environ, {"MEL_TIMING_FD": bad}):
                self.assertEqual(mel_suite._parse_timing_fd(), -1, f"expected -1 for {bad!r}")
        with patch.dict(os.environ, {"MEL_TIMING_FD": "3"}):
            self.assertEqual(mel_suite._parse_timing_fd(), 3)

    def test_full_id_handles_empty_matching_and_prefixed_names(self):
        s = mel_suite.Suite(group="bench_iter_errors")
        self.assertEqual(s._full_id(""), "bench_iter_errors")
        self.assertEqual(s._full_id("   "), "bench_iter_errors")
        self.assertEqual(s._full_id("bench_iter_errors"), "bench_iter_errors")
        self.assertEqual(s._full_id("bench_iter_errors[fast]"), "bench_iter_errors[fast]")
        self.assertEqual(s._full_id("fast"), "bench_iter_errors[fast]")
        # Ensure registering b.case("", ...) inside bench_* emits "bench_iter_errors", not "bench_iter_errors[]".
        s.case("", lambda: 1)
        self.assertEqual(s._cases[0][0]["id"], "bench_iter_errors")
        self.assertEqual(s._cases[0][0]["group"], "bench_iter_errors")

    def test_loop_closure_snapshotting_and_partial_args(self):
        s = mel_suite.Suite()
        for i in range(4):
            s.case(f"loop[{i}]", lambda: i)

        # Mutually recursive loop-local closures exercise two-phase CellType snapshotting.
        for n in range(3):
            def ping(k):
                return (n, "ping") if k == 0 else pong(k - 1)

            def pong(k):
                return (n, "pong") if k == 0 else ping(k - 1)

            s.case(f"mutrec[{n}]", lambda: ping(3))

        # functools.partial wrapping a loop closure snapshots the inner closure too.
        for n in range(2):
            s.case(f"partial_closure[{n}]", functools.partial(lambda mult: (n + 1) * mult, 10))

        def combine(a, b, *, scale=1, func="tag"):
            return (func, (a + b) * scale)

        s.case("partial_args", combine, 2, 3, scale=4, func="custom")
        values = [run_fn() for (_, run_fn, _, _) in s._cases]
        self.assertEqual(
            values,
            [
                0,
                1,
                2,
                3,
                (0, "pong"),
                (1, "pong"),
                (2, "pong"),
                10,
                20,
                ("custom", 20),
            ],
        )

        # case_timed accepts keyword arguments for name and fn.
        s.case_timed(name="kw_timed", fn=lambda _ctx: mel_suite.TimedOut(1))
        self.assertEqual(s._cases[-1][0]["id"], "kw_timed")

    def test_snapshot_callable_preserves_metadata_and_partial_attrs(self):
        def make_closure(offset: int):
            def inner(a: int, *, scale: int = 2) -> int:
                """Original docstring."""
                return (a + offset) * scale

            inner.__doc__ = "Overridden docstring."
            inner.__qualname__ = "custom.qual.inner"
            inner.__module__ = "custom.module.name"
            inner.custom_tag = "meta-ok"
            return inner

        fn = make_closure(5)
        snapped = mel_suite._snapshot_callable(fn)
        self.assertIsNot(snapped, fn)
        self.assertEqual(snapped(3), 16)
        self.assertEqual(snapped(3, scale=4), 32)
        self.assertEqual(snapped.__doc__, "Overridden docstring.")
        self.assertEqual(snapped.__qualname__, "custom.qual.inner")
        self.assertEqual(snapped.__module__, "custom.module.name")
        self.assertEqual(snapped.__kwdefaults__, {"scale": 2})
        self.assertEqual(snapped.__annotations__, {"a": int, "scale": int, "return": int})
        self.assertEqual(snapped.custom_tag, "meta-ok")
        self.assertFalse(hasattr(snapped, "__wrapped__"))
        self.assertEqual(inspect.signature(snapped), inspect.signature(fn))

        # Mutating original __kwdefaults__ or __dict__ must not mutate the snapshot.
        fn.__kwdefaults__["scale"] = 99
        fn.custom_tag = "mutated"
        self.assertEqual(snapped.__kwdefaults__, {"scale": 2})
        self.assertEqual(snapped.custom_tag, "meta-ok")

        # Explicit __annotations__ assignment is preserved (even when __annotate__ is None on 3.14+).
        def make_manual_ann(x: int):
            def inner(v):
                return v + x

            inner.__annotations__ = {"v": str, "return": str}
            return inner

        manual_fn = make_manual_ann(1)
        manual_snap = mel_suite._snapshot_callable(manual_fn)
        self.assertEqual(manual_snap.__annotations__, {"v": str, "return": str})

        # Deferred/unresolved annotations (PEP 649 on Python 3.14+) must stay lazy and snapshot loop type vars.
        if sys.version_info >= (3, 14):
            ns_fwd: dict[str, object] = {}
            exec(
                "def make_forward_ann(x: int):\n"
                "    def inner(v: UnresolvedType) -> UnresolvedRet:\n"
                "        return v + x\n"
                "    return inner\n",
                ns_fwd,
            )
            fwd_fn = ns_fwd["make_forward_ann"](3)
            fwd_snap = mel_suite._snapshot_callable(fwd_fn)
            self.assertEqual(fwd_snap(4), 7)
            with self.assertRaises(NameError):
                _ = fwd_snap.__annotations__

            ns_loop: dict[str, object] = {}
            exec(
                "def make_loop_ann(snapshot):\n"
                "    out = []\n"
                "    for T in (int, str):\n"
                "        tag = T.__name__\n"
                "        def inner(a: T) -> T:\n"
                "            return tag\n"
                "        out.append(snapshot(inner))\n"
                "    return out\n",
                ns_loop,
            )
            loop_snaps = ns_loop["make_loop_ann"](mel_suite._snapshot_callable)
            self.assertEqual([f(0) for f in loop_snaps], ["int", "str"])
            self.assertEqual(
                [f.__annotations__ for f in loop_snaps],
                [{"a": int, "return": int}, {"a": str, "return": str}],
            )

        # Decorated closures preserve __wrapped__ and signature, and snapshot loop-bound __wrapped__.
        def orig_target(a: int, b: int = 1) -> int:
            """Wrapped target doc."""
            return a + b

        def make_wrapped(factor: int):
            @functools.wraps(orig_target)
            def wrapper(*args, **kwargs):
                return orig_target(*args, **kwargs) * factor

            return wrapper

        wrapped_fn = make_wrapped(3)
        wrapped_snap = mel_suite._snapshot_callable(wrapped_fn)
        self.assertIs(wrapped_snap.__wrapped__, orig_target)
        self.assertEqual(wrapped_snap.__doc__, "Wrapped target doc.")
        self.assertEqual(inspect.signature(wrapped_snap), inspect.signature(orig_target))
        self.assertEqual(wrapped_snap(2, 4), 18)

        wrapped_loop = []
        for i in range(3):
            def orig_loop():
                return i

            @functools.wraps(orig_loop)
            def wrap_loop():
                return orig_loop() + 10

            wrapped_loop.append(mel_suite._snapshot_callable(wrap_loop))
        self.assertEqual([w() for w in wrapped_loop], [10, 11, 12])
        self.assertEqual([inspect.unwrap(w)() for w in wrapped_loop], [0, 1, 2])

        # functools.partial wrapping a closure preserves custom attributes and snapshots inner closure.
        partials = []
        for k in range(2):
            p = functools.partial(lambda mult: (k + 1) * mult, 5)
            p.note = f"p-{k}"
            partials.append(mel_suite._snapshot_callable(p))
        self.assertEqual([p() for p in partials], [5, 10])
        self.assertEqual([p.note for p in partials], ["p-0", "p-1"])

        # functools.partial subclasses wrapping a closure must not be downgraded to plain functools.partial.
        class CustomPartial(functools.partial):
            custom_marker = True

        offset = 1
        cp = CustomPartial(lambda x: x + offset, 9)
        self.assertIsNotNone(cp.func.__closure__)
        cp_snap = mel_suite._snapshot_callable(cp)
        self.assertIs(cp_snap, cp)
        self.assertIsInstance(cp_snap, CustomPartial)
        self.assertTrue(cp_snap.custom_marker)
        self.assertEqual(cp_snap(), 10)

        # Self-referential functools.partial (via closure) does not allocate a duplicate partial.
        def make_self_partial():
            def step(k):
                return 0 if k <= 0 else p(k - 1) + 1

            p = functools.partial(step)
            return p

        sp = make_self_partial()
        sp_snap = mel_suite._snapshot_callable(sp)
        self.assertIsNot(sp_snap, sp)
        self.assertEqual(sp_snap(4), 4)
        self.assertIs(sp_snap.func.__closure__[0].cell_contents, sp_snap)

        # Direct and lambda-wrapped self-recursive closures in Suite.case snapshot cleanly.
        s_self = mel_suite.Suite()
        for mult in (1, 2):
            def fact(k):
                return mult if k <= 1 else k * fact(k - 1)

            s_self.case(f"fact[{mult}]", lambda: fact(4))
            s_self.case(f"fact_direct[{mult}]", fact, 4)
        self.assertEqual([run_fn() for (_, run_fn, _, _) in s_self._cases], [24, 24, 48, 48])

        # Bound methods closing over loop variables are snapshotted; plain bound methods stay untouched.
        s_meth = mel_suite.Suite()
        for i in range(3):
            class _LoopBox:
                def run(self):
                    return i

            s_meth.case(f"meth[{i}]", _LoopBox().run)
        self.assertEqual([run_fn() for (_, run_fn, _, _) in s_meth._cases], [0, 1, 2])

        class _PlainBox:
            def run(self):
                return 99

        plain_m = _PlainBox().run
        self.assertIs(mel_suite._snapshot_callable(plain_m), plain_m)

        # Closures stored in __defaults__ and __kwdefaults__ are snapshotted; non-closure defaults stay untouched.
        def_snaps = []
        kwdef_snaps = []
        for i in range(3):
            def f_def(cb=lambda: i):
                """default closure doc"""
                return cb()

            def f_kwdef(*, cb=lambda: i):
                return cb()

            def_snaps.append(mel_suite._snapshot_callable(f_def))
            kwdef_snaps.append(mel_suite._snapshot_callable(f_kwdef))
        self.assertEqual([f() for f in def_snaps], [0, 1, 2])
        self.assertEqual([f() for f in kwdef_snaps], [0, 1, 2])
        self.assertEqual(def_snaps[0].__doc__, "default closure doc")

        def plain_with_global_default(cb=orig_target):
            return cb(1, 2)

        self.assertIs(
            mel_suite._snapshot_callable(plain_with_global_default),
            plain_with_global_default,
        )

    def test_snapshot_callable_unbound_late_init_and_shared_nonlocals(self):
        # 1. Never-bound closure cell does not crash at snapshot time and raises NameError when called.
        def make_never_bound():
            def bench():
                return missing_var

            if False:
                missing_var = 0
            return bench

        never_snap = mel_suite._snapshot_callable(make_never_bound())
        self.assertIsNotNone(never_snap.__closure__)
        self.assertEqual(len(never_snap.__closure__), 1)
        with self.assertRaises(NameError):
            never_snap()

        # 2. Late-initialized nonlocal variable and helper defined AFTER registration still resolve.
        s_late = mel_suite.Suite()

        def register_late(b: mel_suite.Suite) -> None:
            def bench_val():
                return late_value

            b.case("late_val", bench_val)
            b.case("late_helper", lambda: late_helper())
            late_value = 99

            def late_helper():
                return late_value + 1

        register_late(s_late)
        self.assertEqual([run_fn() for (_, run_fn, _, _) in s_late._cases], [99, 100])

        # 3. Unbound nonlocal initialized externally by a companion init() after registration.
        def make_unbound_init_pair():
            def init():
                nonlocal x
                x = 7

            def bench():
                return x

            if False:
                x = 0
            return init, bench

        init_unbound, bench_unbound = make_unbound_init_pair()
        snapped_unbound = mel_suite._snapshot_callable(bench_unbound)
        init_unbound()
        self.assertEqual(snapped_unbound(), 7)

        # 4. Bound nonlocal shared across companion closures inside the same registration graph
        #    (e.g. setup/work in case_timed, or combined closure) shares one cloned cell per case.
        s_shared = mel_suite.Suite()
        for tag in ("a", "b"):
            state = None

            def setup_iter(_i):
                nonlocal state
                state = f"ready:{tag}"

            def work_iter(_):
                return mel_suite.RunOut(parity=state)

            s_shared.case_timed(
                f"shared[{tag}]",
                lambda ctx: ctx.measure_each(setup_iter, work_iter),
            )

        replies, err = _run_io_lines(
            [
                {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 1},
                {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure"},
                {"cmd": "run", "idx": 1, "iters": 2, "phase": "measure"},
                {"cmd": "quit"},
            ],
            s_shared.run_io,
        )
        self.assertIsNone(err)
        self.assertEqual(replies[1]["parity"], "ready:a")
        self.assertEqual(replies[2]["parity"], "ready:b")

        # 5. Loop-var snapshotting and shared nonlocal cells work across work + expect/parity/diagnostics.
        s_cb = mel_suite.Suite()
        for i in range(3):
            calls = 0

            def run_step():
                nonlocal calls
                calls += 1
                return i * 10 + calls

            s_cb.case(
                f"cb[{i}]",
                run_step,
                expect=lambda r: r == i * 10 + 2,
                parity=lambda r: f"i={i}:r={r}",
                diagnostics=lambda: {"i": i, "calls": calls},
            )
            s_cb.case(f"arg_cb[{i}]", lambda f: f(), lambda: i)

        cb_replies, cb_err = _run_io_lines(
            [
                {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 1},
                {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure"},
                {"cmd": "run", "idx": 2, "iters": 2, "phase": "measure"},
                {"cmd": "run", "idx": 4, "iters": 2, "phase": "measure"},
                {"cmd": "run", "idx": 1, "iters": 1, "phase": "measure"},
                {"cmd": "run", "idx": 3, "iters": 1, "phase": "measure"},
                {"cmd": "run", "idx": 5, "iters": 1, "phase": "measure"},
                {"cmd": "quit"},
            ],
            s_cb.run_io,
        )
        self.assertIsNone(cb_err)
        self.assertEqual(cb_replies[1]["parity"], "i=0:r=2")
        self.assertEqual(cb_replies[1]["diagnostics"], {"i": 0, "calls": 2})
        self.assertEqual(cb_replies[2]["parity"], "i=1:r=12")
        self.assertEqual(cb_replies[2]["diagnostics"], {"i": 1, "calls": 2})
        self.assertEqual(cb_replies[3]["parity"], "i=2:r=22")
        self.assertEqual(cb_replies[3]["diagnostics"], {"i": 2, "calls": 2})
        self.assertEqual([cb_replies[4]["parity"], cb_replies[5]["parity"], cb_replies[6]["parity"]], [0, 1, 2])

        # 6. Already-bound nonlocal rebound externally observes registration-time value,
        #    while mutating a shared container referenced by the cell is observed.
        def make_bound_init_pair():
            x = None
            box = [None]

            def init():
                nonlocal x
                x = 1
                box[0] = 2

            def bench():
                return (x, box[0])

            return init, bench

        init_bound, bench_bound = make_bound_init_pair()
        snapped_bound = mel_suite._snapshot_callable(bench_bound)
        init_bound()
        self.assertEqual(snapped_bound(), (None, 2))

    def test_str_enums_and_slotted_dataclasses(self):
        self.assertEqual(f"{mel_suite.Phase.MEASURE}", "measure")
        self.assertEqual(mel_suite.Phase.from_wire("warm"), mel_suite.Phase.WARM)
        self.assertEqual(mel_suite.Phase.from_wire("calibrate"), mel_suite.Phase.CALIBRATE)
        self.assertEqual(mel_suite.Phase.from_wire("smoke"), mel_suite.Phase.SMOKE)
        self.assertEqual(mel_suite.Phase.from_wire("unknown"), mel_suite.Phase.MEASURE)
        self.assertEqual(mel_suite.Phase.from_wire(None), mel_suite.Phase.MEASURE)

        self.assertEqual(f"{mel_suite.InitMode.LIST}", "list")
        self.assertEqual(mel_suite.InitMode.from_wire("list"), mel_suite.InitMode.LIST)
        self.assertEqual(mel_suite.InitMode.from_wire("smoke"), mel_suite.InitMode.SMOKE)
        self.assertEqual(mel_suite.InitMode.from_wire("other"), mel_suite.InitMode.BENCH)
        self.assertEqual(mel_suite.InitMode.from_wire(None), mel_suite.InitMode.BENCH)

        for obj in (
            mel_suite.InitCtx(),
            mel_suite.RuntimeOpts(),
            mel_suite.RunOut(),
            mel_suite.TimedOut(0),
            mel_suite.ScopeTimer(),
        ):
            self.assertFalse(hasattr(obj, "__dict__"), f"expected slots on {type(obj).__name__}")

    def test_harness_fallback_finder_package_and_sibling(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "mypkg" / "benches"
            pkg.mkdir(parents=True)
            (root / "mypkg" / "__init__.py").write_text("", encoding="utf-8")
            (pkg / "__init__.py").write_text("", encoding="utf-8")
            (pkg / "util.py").write_text("X = 1\n", encoding="utf-8")

            finder = mel_suite._HarnessFallbackFinder(pkg)
            pkg_spec = finder.find_spec("mypkg.benches.util", None)
            self.assertIsNotNone(pkg_spec)
            self.assertEqual(Path(pkg_spec.origin).resolve(), (pkg / "util.py").resolve())
            sib_spec = finder.find_spec("util", None)
            self.assertIsNotNone(sib_spec)
            self.assertEqual(Path(sib_spec.origin).resolve(), (pkg / "util.py").resolve())
            self.assertIsNone(finder.find_spec("nonexistent_mod", None))

            # Non-package directory (no __init__.py) exercises parent/alt candidates and namespace packages.
            ns_dir = root / "outer" / "benches_dir"
            (ns_dir / "ns_sub").mkdir(parents=True)
            (ns_dir / "helper.py").write_text("Y = 2\n", encoding="utf-8")
            (ns_dir / "ns_sub" / "leaf.py").write_text("Z = 3\n", encoding="utf-8")

            ns_finder = mel_suite._HarnessFallbackFinder(ns_dir)
            outer_spec = ns_finder.find_spec("outer.benches_dir.helper", None)
            self.assertIsNotNone(outer_spec)
            self.assertEqual(Path(outer_spec.origin).resolve(), (ns_dir / "helper.py").resolve())
            alt_spec = ns_finder.find_spec("benches_dir.helper", None)
            self.assertIsNotNone(alt_spec)
            self.assertEqual(Path(alt_spec.origin).resolve(), (ns_dir / "helper.py").resolve())
            ns_pkg_spec = ns_finder.find_spec("benches_dir.ns_sub", None)
            self.assertIsNotNone(ns_pkg_spec)
            self.assertIsNone(ns_pkg_spec.origin)
            self.assertEqual(
                [Path(p).resolve() for p in (ns_pkg_spec.submodule_search_locations or [])],
                [(ns_dir / "ns_sub").resolve()],
            )
            flat_spec = ns_finder.find_spec("helper", None)
            self.assertIsNotNone(flat_spec)
            self.assertEqual(Path(flat_spec.origin).resolve(), (ns_dir / "helper.py").resolve())

            # Negative checks: empty dirs, non-Python data dirs, __pycache__, sibling dirs outside target_dir,
            # skipped build/venv dirs, and invalid names must NEVER synthesize bogus namespace packages.
            (ns_dir / "empty_dir").mkdir()
            (ns_dir / "fixtures" / "nested").mkdir(parents=True)
            (ns_dir / "fixtures" / "sample.json").write_text("{}", encoding="utf-8")
            (ns_dir / "fixtures" / "nested" / "notes.txt").write_text("hi", encoding="utf-8")
            (ns_dir / "__pycache__").mkdir()
            (ns_dir / "__pycache__" / "helper.cpython-315.pyc").write_bytes(b"pyc")
            (ns_dir / "node_modules" / "pkg").mkdir(parents=True)
            (ns_dir / "node_modules" / "pkg" / "tool.py").write_text("X = 1\n", encoding="utf-8")
            (ns_dir / "venv_dir" / "lib").mkdir(parents=True)
            (ns_dir / "venv_dir" / "pyvenv.cfg").write_text("home = /usr/bin\n", encoding="utf-8")
            (ns_dir / "venv_dir" / "lib" / "site.py").write_text("X = 1\n", encoding="utf-8")
            (root / "outer" / "docs").mkdir()
            (root / "outer" / "docs" / "readme.md").write_text("# doc\n", encoding="utf-8")
            (root / "outer" / "sibling_secret").mkdir()
            (root / "outer" / "sibling_secret" / "mod.py").write_text("SECRET = 1\n", encoding="utf-8")

            for bad_name in (
                "",
                "nonexistent_mod",
                "nonexistent.sub",
                "empty_dir",
                "fixtures",
                "benches_dir.empty_dir",
                "benches_dir.fixtures",
                "benches_dir.fixtures.nested",
                "benches_dir.__pycache__",
                "benches_dir.node_modules",
                "benches_dir.venv_dir",
                "outer",
                "outer.docs",
                "outer.sibling_secret",
                "outer.sibling_secret.mod",
                "benches_dir..helper",
                "benches_dir/helper",
                ".hidden",
            ):
                self.assertIsNone(
                    ns_finder.find_spec(bad_name, None),
                    f"expected None for {bad_name!r}",
                )

            # Cyclic symlinks (ELOOP) alongside a real .py file must not abort scanning,
            # while directory symlinks pointing outside target_dir must never be followed.
            with_loop = ns_dir / "with_loop"
            with_loop.mkdir()
            os.symlink(with_loop / "loop_file.py", with_loop / "loop_file.py")
            os.symlink(with_loop / "loop_dir", with_loop / "loop_dir")
            (with_loop / "real.py").write_text("OK = 1\n", encoding="utf-8")
            self.assertIsNotNone(ns_finder.find_spec("benches_dir.with_loop", None))

            outside_dir = root / "outside_escape"
            outside_dir.mkdir()
            (outside_dir / "__init__.py").write_text("", encoding="utf-8")
            (outside_dir / "escaped.py").write_text("BAD = 1\n", encoding="utf-8")
            os.symlink(outside_dir, ns_dir / "sym_escape")
            self.assertIsNone(ns_finder.find_spec("sym_escape", None))
            self.assertIsNone(ns_finder.find_spec("benches_dir.sym_escape", None))
            self.assertIsNone(ns_finder.find_spec("benches_dir.sym_escape.escaped", None))
            nested_sym = ns_dir / "nested_sym_holder"
            nested_sym.mkdir()
            os.symlink(outside_dir, nested_sym / "link")
            self.assertIsNone(ns_finder.find_spec("benches_dir.nested_sym_holder", None))

            # Depth bound (> 8) and entry count bound (> 2048) fail closed and cache results.
            deep = ns_dir / "too_deep"
            cur_deep = deep
            for lvl in range(9):
                cur_deep = cur_deep / f"d{lvl}"
            cur_deep.mkdir(parents=True)
            (cur_deep / "leaf.py").write_text("X = 1\n", encoding="utf-8")
            self.assertIsNone(ns_finder.find_spec("benches_dir.too_deep", None))
            self.assertIn(deep.resolve(), ns_finder._has_py_cache)
            self.assertIs(ns_finder._has_py_cache[deep.resolve()], False)

            many = ns_dir / "too_many"
            many.mkdir()
            for idx in range(12):
                (many / f"f{idx}.txt").write_text("", encoding="utf-8")
            (many / "late.py").write_text("X = 1\n", encoding="utf-8")
            bounded_finder = mel_suite._HarnessFallbackFinder(ns_dir)
            with patch.object(bounded_finder, "_MAX_SCAN_ENTRIES", 5):
                self.assertFalse(bounded_finder._has_python_modules(many))
            self.assertIn(many, bounded_finder._has_py_cache)

            # Empty target dir itself must not synthesize a namespace package.
            bare_empty = root / "bare_empty"
            bare_empty.mkdir()
            empty_finder = mel_suite._HarnessFallbackFinder(bare_empty)
            self.assertIsNone(empty_finder.find_spec("bare_empty", None))

            # Project root parent (.git / pyproject.toml) must never be exposed as a namespace package.
            proj = root / "my_project"
            (proj / "benches").mkdir(parents=True)
            (proj / "pyproject.toml").write_text("[project]\nname = 'demo'\n", encoding="utf-8")
            (proj / "other_pkg").mkdir()
            (proj / "other_pkg" / "__init__.py").write_text("", encoding="utf-8")
            (proj / "other_pkg" / "secret.py").write_text("S = 1\n", encoding="utf-8")
            (proj / "benches" / "bench_helper.py").write_text("H = 9\n", encoding="utf-8")
            (proj / "benches" / "subpkg").mkdir()
            (proj / "benches" / "subpkg" / "__init__.py").write_text("V = 4\n", encoding="utf-8")

            proj_finder = mel_suite._HarnessFallbackFinder(proj / "benches")
            self.assertIsNone(proj_finder.find_spec("my_project", None))
            self.assertIsNone(proj_finder.find_spec("my_project.other_pkg.secret", None))
            self.assertIsNone(proj_finder.find_spec("other_pkg", None))
            self.assertIsNotNone(proj_finder.find_spec("benches.bench_helper", None))
            self.assertIsNotNone(proj_finder.find_spec("bench_helper", None))
            self.assertIsNotNone(proj_finder.find_spec("subpkg", None))

            # Top-level PEP 420 harness namespace package directly inside a project root with a direct .py helper
            # (e.g. `<repo>/ns_benches/sub` importing `ns_benches.common`) resolves cleanly,
            # while `src/` layouts without direct `.py` files do not expose `src` or sibling packages.
            ns_proj = root / "ns_repo"
            (ns_proj / ".git").mkdir(parents=True)
            (ns_proj / "ns_benches" / "sub").mkdir(parents=True)
            (ns_proj / "ns_benches" / "common.py").write_text("V = 37\n", encoding="utf-8")
            (ns_proj / "ns_benches" / "sub" / "bench_ns.py").write_text("", encoding="utf-8")
            ns_proj_finder = mel_suite._HarnessFallbackFinder(ns_proj / "ns_benches" / "sub")
            self.assertIsNotNone(ns_proj_finder.find_spec("ns_benches", None))
            self.assertIsNotNone(ns_proj_finder.find_spec("ns_benches.common", None))

            (ns_proj / "src" / "benches").mkdir(parents=True)
            (ns_proj / "src" / "app").mkdir(parents=True)
            (ns_proj / "src" / "app" / "mod.py").write_text("A = 1\n", encoding="utf-8")
            (ns_proj / "src" / "benches" / "b.py").write_text("", encoding="utf-8")
            src_finder = mel_suite._HarnessFallbackFinder(ns_proj / "src" / "benches")
            self.assertIsNone(src_finder.find_spec("src", None))
            self.assertIsNone(src_finder.find_spec("src.app.mod", None))
            self.assertIsNotNone(src_finder.find_spec("src.benches.b", None))

            # Target dir without __init__.py inside a regular parent package must not expose parent siblings.
            reg_parent = root / "regpkg"
            (reg_parent / "benches_no_init").mkdir(parents=True)
            (reg_parent / "__init__.py").write_text("", encoding="utf-8")
            (reg_parent / "core.py").write_text("C = 1\n", encoding="utf-8")
            (reg_parent / "benches_no_init" / "tool.py").write_text("T = 2\n", encoding="utf-8")
            reg_finder = mel_suite._HarnessFallbackFinder(reg_parent / "benches_no_init")
            self.assertIsNone(reg_finder.find_spec("regpkg.core", None))
            self.assertIsNone(reg_finder.find_spec("regpkg", None))
            self.assertIsNotNone(reg_finder.find_spec("regpkg.benches_no_init.tool", None))
            self.assertIsNotNone(reg_finder.find_spec("tool", None))

    def test_harness_fallback_finder_live_import_no_shadow_and_teardown(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cwd_dir = root / "cwd_pkg_root"
            harness_dir = root / "ext_harness" / "benches"
            cwd_pkg_benches = cwd_dir / "mel_test_pkg" / "benches"
            cand_pkg_benches = root / "cand_wt" / "mel_test_pkg" / "benches"
            for d in (cwd_dir, harness_dir, cwd_pkg_benches, cand_pkg_benches):
                d.mkdir(parents=True)
            (root / "ext_harness" / "pyproject.toml").write_text("", encoding="utf-8")
            (harness_dir / "mel_test_only_helper.py").write_text("VAL = 42\n", encoding="utf-8")
            (harness_dir / "mel_test_shadowed.py").write_text("SRC = 'harness'\n", encoding="utf-8")
            (harness_dir / "ns_sub").mkdir()
            (harness_dir / "ns_sub" / "leaf.py").write_text("LEAF = 88\n", encoding="utf-8")
            (harness_dir / "data_only").mkdir()
            (harness_dir / "data_only" / "blob.json").write_text("{}", encoding="utf-8")
            (cwd_dir / "mel_test_shadowed.py").write_text("SRC = 'cwd'\n", encoding="utf-8")
            bench_file = harness_dir / "bench_one.py"
            bench_file.write_text("", encoding="utf-8")

            # Also verify live namespace subpackage import (`benches_dir.ns_sub.leaf`).
            ns_live_dir = root / "ns_outer" / "benches_dir"
            (ns_live_dir / "ns_sub").mkdir(parents=True)
            (ns_live_dir / "ns_sub" / "leaf.py").write_text("Z = 123\n", encoding="utf-8")
            ns_bench_file = ns_live_dir / "bench_ns.py"
            ns_bench_file.write_text("", encoding="utf-8")

            # Simulate --harness-from cand on a regular package where CWD owns mel_test_pkg.benches,
            # while cand adds a real helper module AND a non-Python data_only directory.
            (cwd_dir / "mel_test_pkg" / "__init__.py").write_text("", encoding="utf-8")
            (cwd_pkg_benches / "__init__.py").write_text("", encoding="utf-8")
            (root / "cand_wt" / "mel_test_pkg" / "__init__.py").write_text("", encoding="utf-8")
            (cand_pkg_benches / "__init__.py").write_text("", encoding="utf-8")
            (cand_pkg_benches / "cand_helper.py").write_text("ANS = 77\n", encoding="utf-8")
            (cand_pkg_benches / "data_only").mkdir()
            (cand_pkg_benches / "data_only" / "blob.json").write_text("{}", encoding="utf-8")
            pkg_bench_file = cand_pkg_benches / "bench_two.py"
            pkg_bench_file.write_text("", encoding="utf-8")

            mod_names = (
                "mel_test_only_helper",
                "mel_test_shadowed",
                "mel_test_pkg",
                "mel_test_pkg.benches",
                "mel_test_pkg.benches.cand_helper",
                "mel_test_pkg.benches.data_only",
                "benches_dir",
                "benches_dir.ns_sub",
                "benches_dir.ns_sub.leaf",
                "ext_harness",
                "data_only",
                "mel_test_missing_xyz",
            )
            orig_meta_len = len(sys.meta_path)
            sys.path.insert(0, str(cwd_dir))
            try:
                with mel_suite._installed_harness_finders(
                    [bench_file, bench_file, pkg_bench_file, ns_bench_file]
                ) as finders:
                    self.assertEqual(len(finders), 3)
                    for finder in finders:
                        self.assertIn(finder, sys.meta_path)
                    # Installed AFTER PathFinder so CWD/project modules always win.
                    self.assertEqual(sys.meta_path[-3:], finders)

                    helper_mod = importlib.import_module("mel_test_only_helper")
                    self.assertEqual(helper_mod.VAL, 42)

                    shadowed_mod = importlib.import_module("mel_test_shadowed")
                    self.assertEqual(shadowed_mod.SRC, "cwd")

                    cand_helper = importlib.import_module("mel_test_pkg.benches.cand_helper")
                    self.assertEqual(cand_helper.ANS, 77)

                    ns_leaf = importlib.import_module("benches_dir.ns_sub.leaf")
                    self.assertEqual(ns_leaf.Z, 123)

                    # Unrelated modules, project roots, and non-Python dirs fail cleanly with ModuleNotFoundError.
                    with self.assertRaises(ModuleNotFoundError):
                        importlib.import_module("mel_test_missing_xyz")
                    with self.assertRaises(ModuleNotFoundError):
                        importlib.import_module("data_only")
                    with self.assertRaises(ModuleNotFoundError):
                        importlib.import_module("ext_harness")
                    with self.assertRaises(ModuleNotFoundError):
                        importlib.import_module("mel_test_pkg.benches.data_only")

                # Finders are torn down cleanly on normal exit.
                self.assertEqual(len(sys.meta_path), orig_meta_len)
                for finder in finders:
                    self.assertNotIn(finder, sys.meta_path)

                # Finder is also torn down cleanly when an exception escapes.
                finder_exc = mel_suite._HarnessFallbackFinder(harness_dir)
                with self.assertRaisesRegex(RuntimeError, "boom"):
                    with finder_exc:
                        self.assertIn(finder_exc, sys.meta_path)
                        raise RuntimeError("boom")
                self.assertNotIn(finder_exc, sys.meta_path)
                self.assertEqual(len(sys.meta_path), orig_meta_len)
            finally:
                sys.path.remove(str(cwd_dir))
                for name in mod_names:
                    sys.modules.pop(name, None)

    def test_fd_redirect_restores_fd1_and_preserves_error_when_flush_raises(self):
        orig_fd1 = os.dup(1)
        try:
            redir = mel_suite._FdRedirect(capture=True)
            with patch.object(sys.stdout, "flush", side_effect=[None, BrokenPipeError("flush-boom")]):
                with self.assertRaisesRegex(RuntimeError, "body-boom"):
                    with redir:
                        self.assertFalse(os.path.sameopenfile(1, orig_fd1))
                        raise RuntimeError("body-boom")
            self.assertTrue(os.path.sameopenfile(1, orig_fd1))
            self.assertIsNone(redir._saved_fd)
            self.assertIsNone(redir._target)
        finally:
            os.close(orig_fd1)

    def test_matches_filter_and_selected(self):
        self.assertTrue(mel_suite.matches_filter(None, "anything"))
        self.assertTrue(mel_suite.matches_filter("", "anything"))
        self.assertTrue(mel_suite.matches_filter("parse+json, !slow", "Parse[JSON_fast]"))
        self.assertFalse(mel_suite.matches_filter("parse+json, !slow", "parse[json_slow]"))
        self.assertTrue(mel_suite.matches_filter("xml, parse+json", "xml[fast]"))

        with patch.dict(os.environ, {"MEL_SUITE_FILTER": "parse+json, !slow"}):
            s = mel_suite.Suite(group="parse")
            self.assertTrue(s.selected("json_fast"))
            self.assertFalse(s.selected("json_slow"))
            self.assertFalse(s.selected("xml_fast"))

    def test_split_cli_args(self):
        self.assertEqual(
            mel_suite._split_cli_args(["a.py", "b", "--", "pos", "--flag"]),
            (["a.py", "b"], ["pos", "--flag"]),
        )
        self.assertEqual(
            mel_suite._split_cli_args(["a.py", "--scale", "2"]),
            (["a.py"], ["--scale", "2"]),
        )

    def test_warmup_and_warmup_iters_conflict(self):
        s = mel_suite.Suite()
        with self.assertRaises(ValueError):
            s.case("both", lambda: 1, warmup=1, warmup_iters=2)
        s.case("alias", lambda: 1, warmup_iters=5)
        self.assertEqual(s._cases[0][0]["warmup_iters"], 5)

    def test_diagnostics_validation_size_and_type(self):
        s = mel_suite.Suite()
        with self.assertRaises(ValueError):
            s.case("bad_type", lambda: 1, diagnostics=["not", "a", "dict"])
        huge = {"blob": "x" * (mel_suite.MAX_DIAGNOSTICS_BYTES + 1)}
        with self.assertRaises(ValueError):
            s.case("too_big", lambda: 1, diagnostics=huge)
        with self.assertRaises(ValueError):
            s.case_meta("too_big_meta", diagnostics=huge)
        with self.assertRaises(ValueError):
            s.case("nan_diag", lambda: 1, diagnostics={"x": float("nan")})

    def test_run_ctx_measure_and_measure_each_helpers(self):
        # Zero iterations must not invoke callbacks.
        called = []
        ctx0 = mel_suite.RunCtx("z", 0, mel_suite.Phase.MEASURE, None)
        res0 = ctx0.measure_each_then(
            lambda i: called.append(("setup", i)),
            lambda st: called.append(("work", st)),
            lambda last: mel_suite.RunOut(parity="never"),
            teardown=lambda st: called.append(("teardown", st)),
        )
        self.assertEqual(res0, mel_suite.TimedOut(0, mel_suite.RunOut()))
        self.assertEqual(called, [])

        # measure_then times work and invokes finish strictly outside timer with final value.
        events = []
        ctx = mel_suite.RunCtx("mt", 3, mel_suite.Phase.MEASURE, 2)
        timed = ctx.measure_then(
            lambda i: (events.append(("w", i)), i * 10)[1],
            lambda last: (time.sleep(0.02), events.append(("f", last)), mel_suite.RunOut(parity=last))[2],
        )
        self.assertEqual(events, [("w", 0), ("w", 1), ("w", 2), ("f", 20)])
        self.assertEqual(timed.out.parity, 20)
        # 20ms sleep inside finish must not be included in total_ns.
        self.assertLess(timed.total_ns, 15_000_000)

        # measure_each_then excludes setup, teardown, and finish from timer and preserves primary error.
        seq = []
        timed_each = ctx.measure_each_then(
            lambda i: (time.sleep(0.01), seq.append(("s", i)), i + 1)[2],
            lambda st: (seq.append(("w", st)), st * 3)[1],
            lambda last: (seq.append(("f", last)), mel_suite.RunOut(parity=last))[1],
            teardown=lambda st: (time.sleep(0.01), seq.append(("t", st))),
        )
        self.assertEqual(
            seq,
            [("s", 0), ("w", 1), ("t", 1), ("s", 1), ("w", 2), ("t", 2), ("s", 2), ("w", 3), ("t", 3), ("f", 9)],
        )
        self.assertEqual(timed_each.out.parity, 9)
        self.assertLess(timed_each.total_ns, 20_000_000)

        # Teardown runs on body error; primary body error wins and records suppressed teardown note.
        td_called = []
        with self.assertRaisesRegex(RuntimeError, "primary-boom") as err_cm:
            ctx.measure_each(
                lambda i: f"state-{i}",
                lambda st: (_ for _ in ()).throw(RuntimeError("primary-boom")),
                teardown=lambda st: (td_called.append(st), (_ for _ in ()).throw(ValueError("td-boom"))),
            )
        self.assertEqual(td_called, ["state-0"])
        self.assertTrue(any("td-boom" in note for note in err_cm.exception.__notes__))

        # Setup error must not invoke teardown.
        td_skip = []
        with self.assertRaisesRegex(RuntimeError, "setup-boom"):
            ctx.measure_each(
                lambda i: (_ for _ in ()).throw(RuntimeError("setup-boom")),
                lambda st: mel_suite.RunOut(),
                teardown=lambda st: td_skip.append(st),
            )
        self.assertEqual(td_skip, [])

        # measure_scoped_then excludes pre/post/finish untimed work and supports both timer.time() and `with timer:`.
        sc_events = []

        def _scoped_body(i, timer):
            time.sleep(0.015)
            sc_events.append(("pre", i))
            a = timer.time(lambda: (sc_events.append(("t1", i)), i + 1)[1])
            time.sleep(0.015)
            with timer:
                sc_events.append(("t2", i))
                b = a * 10
            time.sleep(0.015)
            sc_events.append(("post", i))
            return b

        sc_res = ctx.measure_scoped_then(
            _scoped_body,
            lambda last: (time.sleep(0.015), sc_events.append(("f", last)), mel_suite.RunOut(parity=last))[2],
        )
        self.assertEqual(sc_res.out.parity, 30)
        self.assertLess(sc_res.total_ns, 20_000_000)
        self.assertEqual(sc_events[0], ("pre", 0))
        self.assertEqual(sc_events[-1], ("f", 30))

        # Missing timer.time() call fails closed; nested & expired ScopeTimer fail closed.
        with self.assertRaisesRegex(RuntimeError, "without calling timer.time"):
            ctx.measure_scoped(lambda _i, _t: mel_suite.RunOut(parity="forgot"))
        with self.assertRaisesRegex(RuntimeError, "nested"):
            ctx.measure_scoped(lambda _i, t: t.time(lambda: t.time(lambda: mel_suite.RunOut())))
        leaked = []
        ctx.measure_scoped(lambda _i, t: (leaked.append(t), t.time(lambda: mel_suite.RunOut()))[1])
        with self.assertRaisesRegex(RuntimeError, "outside its measure_scoped"):
            leaked[0].time(lambda: 1)

    def test_scope_timer_init_and_base_exception_safety(self):
        # ScopeTimer.__init__ enforces keyword-only private parameters.
        with self.assertRaises(TypeError):
            mel_suite.ScopeTimer(None, False)

        class _FakeTimingFd:
            enabled = True

            def __init__(self) -> None:
                self.events: list[str] = []

            def begin(self) -> bool:
                self.events.append("begin")
                return True

            def end(self) -> None:
                self.events.append("end")

        # 1. BaseException in __enter__ after begin() closes the timing window and resets _in_time.
        tfd_enter = _FakeTimingFd()
        timer_enter = mel_suite.ScopeTimer(_timing_fd=tfd_enter, _bracket_timing=True)
        with patch.object(
            mel_suite.time,
            "perf_counter_ns",
            side_effect=[100, KeyboardInterrupt("enter-boom")],
        ):
            with self.assertRaisesRegex(KeyboardInterrupt, "enter-boom"):
                with timer_enter:
                    pass
        self.assertEqual(tfd_enter.events, ["begin", "end"])
        self.assertFalse(timer_enter._in_time)
        self.assertFalse(timer_enter._opened_window)

        # 2. BaseException in __exit__ on dt or e0 still closes the timing window and resets _in_time.
        for label, side_effect in (
            ("dt-boom", [100, 110, 120, KeyboardInterrupt("exit-dt-boom")]),
            ("e0-boom", [100, 110, 120, 130, KeyboardInterrupt("exit-e0-boom")]),
        ):
            tfd_exit = _FakeTimingFd()
            timer_exit = mel_suite.ScopeTimer(_timing_fd=tfd_exit, _bracket_timing=True)
            with patch.object(mel_suite.time, "perf_counter_ns", side_effect=side_effect):
                with self.assertRaisesRegex(KeyboardInterrupt, f"exit-{label}"):
                    with timer_exit:
                        pass
            self.assertEqual(tfd_exit.events, ["begin", "end"], label)
            self.assertFalse(timer_exit._in_time, label)
            self.assertFalse(timer_exit._opened_window, label)


class PythonAdapterInProcessStreamTests(unittest.TestCase):
    def test_run_with_io_lazy_list_filter_case_meta_case_timed_and_runtime_opts(self):
        heavy_setup_runs = []

        def setup(init: mel_suite.InitCtx, s: mel_suite.Suite) -> None:
            self.assertEqual(init.seed, 99)
            s.set_runtime(mel_suite.RuntimeOpts(jit=False, min_warm_iters=3, min_warm_ms=10))
            if init.is_list:
                s.case_meta("db[fast]", cold=True, iters=1)
                s.case_meta("db[slow]")
                return
            heavy_setup_runs.append(init.mode)
            if init.selected("db[fast]"):
                s.case_timed(
                    "db[fast]",
                    lambda ctx: ctx.measure_each_then(
                        lambda i: i + 1,
                        lambda st: st * 2,
                        lambda last: mel_suite.RunOut(
                            parity=f"{ctx.id}:{ctx.phase.value}:r{ctx.round}:{last}",
                            diagnostics={"iters": ctx.iters},
                        ),
                    ),
                    cold=True,
                    extra_info={"static": 1},
                )
            if init.selected("db[slow]"):
                s.case("db[slow]", lambda: "slow")

        # 1. List mode skips heavy setup and registers metadata-only cases.
        list_replies, list_err = _run_io_lines(
            [
                {"cmd": "init", "protocol": 1, "mode": "list", "filter": None, "jit": False, "seed": 99},
                {"cmd": "quit"},
            ],
            lambda inp, out: mel_suite.run_with_io(inp, out, setup),
        )
        self.assertIsNone(list_err)
        self.assertEqual(heavy_setup_runs, [])
        self.assertEqual(len(list_replies), 1)
        self.assertEqual([c["id"] for c in list_replies[0]["cases"]], ["db[fast]", "db[slow]"])
        self.assertEqual(list_replies[0]["runtime"], {"jit": False, "min_warm_iters": 3, "min_warm_ms": 10})

        # 2. Filtered bench mode builds only the selected case and executes case_timed.
        bench_replies, bench_err = _run_io_lines(
            [
                {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "fast", "jit": False, "seed": 99},
                {"cmd": "gc"},
                {"cmd": "run", "idx": 0, "iters": 4, "phase": "measure", "round": 7},
                {"cmd": "quit"},
            ],
            lambda inp, out: mel_suite.run_with_io(inp, out, setup),
        )
        self.assertIsNone(bench_err)
        self.assertEqual(heavy_setup_runs, [mel_suite.InitMode.BENCH])
        self.assertEqual(len(bench_replies), 3)
        self.assertEqual([c["id"] for c in bench_replies[0]["cases"]], ["db[fast]"])
        self.assertEqual(bench_replies[1], {"ok": True})
        self.assertEqual(bench_replies[2]["iters"], 4)
        self.assertEqual(bench_replies[2]["parity"], "db[fast]:measure:r7:8")
        self.assertEqual(bench_replies[2]["extra_info"], {"static": 1})
        self.assertEqual(bench_replies[2]["diagnostics"], {"iters": 4})

    def test_run_with_io_ignores_ambient_mel_suite_filter_when_init_filter_is_null(self):
        with patch.dict(os.environ, {"MEL_SUITE_FILTER": "only_this_would_match"}):
            seen = []

            def setup(init: mel_suite.InitCtx, s: mel_suite.Suite) -> None:
                seen.append((init.selected("other_case"), s.selected("other_case")))
                s.case("other_case", lambda: 1)

            replies, err = _run_io_lines(
                [
                    {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 1},
                    {"cmd": "quit"},
                ],
                lambda inp, out: mel_suite.run_with_io(inp, out, setup),
            )
            self.assertIsNone(err)
            self.assertEqual(seen, [(True, True)])
            self.assertEqual([c["id"] for c in replies[0]["cases"]], ["other_case"])

    def test_suite_run_io_and_structured_error_replies(self):
        # Running case_meta, duplicate init, run/gc before init, malformed JSON, and bad diagnostics emit {"ok":false,"error":...}.
        def make_suite():
            s = mel_suite.Suite()
            s.case_meta("meta_only")
            s.case("ok", lambda: 1)
            s.case_timed("bad_ret", lambda ctx: "not-timed")
            s.case_timed("bad_diag", lambda ctx: mel_suite.TimedOut(1, mel_suite.RunOut(diagnostics="oops")))
            return s

        error_scenarios = [
            (["not-json\n"], "malformed JSON"),
            (["[]\n"], "expected JSON object"),
            ([{"cmd": "run", "idx": 0, "iters": 1}], "before 'init'"),
            ([{"cmd": "gc"}], "before 'init'"),
            ([{"cmd": "init"}, {"cmd": "init"}], "duplicate init"),
            ([{"cmd": "init"}, {"cmd": "run", "idx": 0, "iters": 1}], "metadata-only"),
            ([{"cmd": "init"}, {"cmd": "run", "idx": 2, "iters": 1}], "TimedOut"),
            ([{"cmd": "init"}, {"cmd": "run", "idx": 3, "iters": 1}], "JSON object"),
            ([{"cmd": "init"}, {"cmd": "bogus"}], "unknown worker command"),
        ]
        for reqs, expected_substr in error_scenarios:
            s = make_suite()
            replies, err = _run_io_lines(reqs, s.run_io)
            self.assertIsNotNone(err, f"expected error for {reqs}")
            self.assertGreaterEqual(len(replies), 1, f"expected error reply for {reqs}")
            self.assertIs(replies[-1]["ok"], False)
            self.assertIn(expected_substr, replies[-1]["error"])


class PythonAdapterProtocolTests(unittest.TestCase):
    def test_cli_discovery_protocol_stdout_capture_empty_name_init_arg_and_timing_fd(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            (tmp_path / "_ignored.py").write_text(
                "def bench_ignored(b): b.case('bad', lambda: 0)\n", encoding="utf-8"
            )
            (tmp_path / "helper_mod.py").write_text(
                "def compute(scale):\n    return scale * 7\n", encoding="utf-8"
            )
            (tmp_path / "bench_sample.py").write_text(
                "import helper_mod\n"
                "def register(b, init):\n"
                "    scale = int(b.args[1]) if len(b.args) >= 2 and b.args[0] == '--scale' else 1\n"
                "    b.case(\n"
                "        'reg_case',\n"
                "        lambda: (print('hello-out'), helper_mod.compute(scale))[1],\n"
                "        group='custom',\n"
                "        expect=scale * 7,\n"
                "        cold=True,\n"
                "        iters=2,\n"
                "        min_iters=1,\n"
                "        max_iters=10,\n"
                "        warmup=0,\n"
                "        max_warmup_ms=50,\n"
                "        rounds=2,\n"
                "        target_ms=25,\n"
                "        extra_info={'scale': scale, 'seed': init.seed},\n"
                "        diagnostics=lambda res: {'res': res},\n"
                "    )\n"
                "    b.case('none_expect', lambda: None, expect=None)\n"
                "    b.skip('skipped_case', 'not ready', group='custom')\n"
                "def bench_grp(b):\n"
                "    b.case('sub', lambda: 'ok', parity=lambda r: f'p:{r}', diagnostics=lambda: {'zero_arg': True})\n"
                "def bench_single(b):\n"
                "    b.case('', lambda: 123, expect=123)\n",
                encoding="utf-8",
            )

            r_fd, w_fd = os.pipe()
            try:
                env = os.environ.copy()
                env["MEL_TIMING_FD"] = str(w_fd)
                proc, replies = _run_worker(
                    [sys.executable, str(ADAPTER_FILE), str(tmp_path), "--scale", "3"],
                    [
                        {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 42},
                        {"cmd": "gc"},
                        {"cmd": "run", "idx": 0, "iters": 2, "phase": "warm"},
                        {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure"},
                        {"cmd": "run", "idx": 1, "iters": 1, "phase": "smoke"},
                        {"cmd": "run", "idx": 3, "iters": 3, "phase": "measure"},
                        {"cmd": "run", "idx": 4, "iters": 1, "phase": "measure"},
                        {"cmd": "quit"},
                    ],
                    env=env,
                    pass_fds=(w_fd,),
                )
            finally:
                os.close(w_fd)
                timing_data = os.read(r_fd, 4096)
                os.close(r_fd)

            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(timing_data, b"READY\nDONE\nREADY\nDONE\nREADY\nDONE\n")
            self.assertEqual(len(replies), 7)

            init_rep, gc_rep, warm_rep, meas_rep, none_rep, grp_rep, single_rep = replies
            self.assertEqual(init_rep["protocol"], 1)
            self.assertIn("gc", init_rep["capabilities"])
            self.assertIn("timing_fd", init_rep["capabilities"])
            self.assertNotIn("stdout_sha256", init_rep)

            ids = [c["id"] for c in init_rep["cases"]]
            self.assertEqual(
                ids,
                ["reg_case", "none_expect", "skipped_case", "bench_grp[sub]", "bench_single"],
            )
            c0 = init_rep["cases"][0]
            self.assertEqual(c0["group"], "custom")
            self.assertTrue(c0["cold"])
            self.assertEqual(c0["iters"], 2)
            self.assertEqual(c0["warmup_iters"], 0)
            self.assertEqual(init_rep["cases"][2]["skipped"], "not ready")

            self.assertEqual(gc_rep, {"ok": True})
            # Warm phase discards stdout instead of reporting stdout_sha256.
            self.assertNotIn("stdout_sha256", warm_rep)
            # Measure phase captures OS fd-1 stdout from both iterations.
            expected_stdout = b"hello-out\nhello-out\n"
            self.assertEqual(meas_rep["stdout_sha256"], hashlib.sha256(expected_stdout).hexdigest())
            self.assertEqual(meas_rep["stdout_len"], len(expected_stdout))
            self.assertEqual(meas_rep["parity"], 21)
            self.assertEqual(meas_rep["extra_info"], {"scale": 3, "seed": 42})
            self.assertEqual(meas_rep["diagnostics"], {"res": 21})

            self.assertNotIn("stdout_sha256", none_rep)
            self.assertNotIn("parity", none_rep)

            self.assertEqual(grp_rep["parity"], "p:ok")
            self.assertEqual(grp_rep["diagnostics"], {"zero_arg": True})
            self.assertEqual(single_rep["parity"], 123)

    def test_fail_closed_on_bad_requests_and_expect_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            bench = Path(tmp) / "bench_err.py"
            bench.write_text(
                "def register(b):\n"
                "    b.case('bad_expect', lambda: 1, expect=2)\n"
                "    b.skip('sk', 'reason')\n",
                encoding="utf-8",
            )
            init_cmd = {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 1}
            cases = [
                [{"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"}],
                [init_cmd, {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"}],
                [init_cmd, {"cmd": "run", "idx": 1, "iters": 1, "phase": "measure"}],
                [init_cmd, {"cmd": "run", "idx": True, "iters": 1, "phase": "measure"}],
                [init_cmd, {"cmd": "run", "idx": 0, "iters": 0, "phase": "measure"}],
                [init_cmd, {"cmd": "bogus"}],
            ]
            for reqs in cases:
                proc, replies = _run_worker([sys.executable, str(ADAPTER_FILE), str(bench)], reqs)
                self.assertNotEqual(proc.returncode, 0, f"expected failure for {reqs}")
                self.assertGreaterEqual(len(replies), 1)
                self.assertIs(replies[-1]["ok"], False)


if __name__ == "__main__":
    unittest.main()
