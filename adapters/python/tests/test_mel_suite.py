"""Tests for the zero-dependency Python Melpomene Worker Protocol v1 adapter."""

import functools
import hashlib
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
