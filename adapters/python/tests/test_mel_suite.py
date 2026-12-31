"""Tests for the zero-dependency Python Melpomene Worker Protocol v1 adapter."""

import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ADAPTER_DIR = pathlib.Path(__file__).resolve().parent.parent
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


class PythonAdapterUnitTests(unittest.TestCase):
    def test_duplicate_case_and_skip_ids_fail_closed(self):
        s = mel_suite.Suite()
        s.case("dup", lambda: 1)
        with self.assertRaises(ValueError):
            s.case("dup", lambda: 2)
        with self.assertRaises(ValueError):
            s.skip("dup", "already registered")

    def test_loop_closure_snapshotting(self):
        s = mel_suite.Suite()
        for i in range(4):
            s.case(f"loop[{i}]", lambda: i)
        values = [run_fn() for (_, run_fn, _, _) in s._cases]
        self.assertEqual(values, [0, 1, 2, 3])

    def test_filter_selected(self):
        prev = os.environ.get("MEL_SUITE_FILTER")
        os.environ["MEL_SUITE_FILTER"] = "parse+json, !slow"
        try:
            s = mel_suite.Suite(group="parse")
            self.assertTrue(s.selected("json_fast"))
            self.assertFalse(s.selected("json_slow"))
            self.assertFalse(s.selected("xml_fast"))
        finally:
            if prev is None:
                os.environ.pop("MEL_SUITE_FILTER", None)
            else:
                os.environ["MEL_SUITE_FILTER"] = prev

    def test_split_cli_args(self):
        self.assertEqual(
            mel_suite._split_cli_args(["a.py", "b", "--", "pos", "--flag"]),
            (["a.py", "b"], ["pos", "--flag"]),
        )
        self.assertEqual(
            mel_suite._split_cli_args(["a.py", "--scale", "2"]),
            (["a.py"], ["--scale", "2"]),
        )


class PythonAdapterProtocolTests(unittest.TestCase):
    def test_cli_discovery_protocol_stdout_capture_and_timing_fd(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            (tmp_path / "_ignored.py").write_text(
                "def bench_ignored(b): b.case('bad', lambda: 0)\n", encoding="utf-8"
            )
            (tmp_path / "helper_mod.py").write_text(
                "def compute(scale):\n    return scale * 7\n", encoding="utf-8"
            )
            (tmp_path / "bench_sample.py").write_text(
                "import helper_mod\n"
                "def register(b):\n"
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
                "        extra_info={'scale': scale},\n"
                "        diagnostics=lambda res: {'res': res},\n"
                "    )\n"
                "    b.case('none_expect', lambda: None, expect=None)\n"
                "    b.skip('skipped_case', 'not ready', group='custom')\n"
                "def bench_grp(b):\n"
                "    b.case('sub', lambda: 'ok', parity=lambda r: f'p:{r}', diagnostics=lambda: {'zero_arg': True})\n",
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
            self.assertEqual(timing_data, b"READY\nDONE\n")
            self.assertEqual(len(replies), 6)

            init_rep, gc_rep, warm_rep, meas_rep, none_rep, grp_rep = replies
            self.assertEqual(init_rep["protocol"], 1)
            self.assertIn("gc", init_rep["capabilities"])
            self.assertIn("timing_fd", init_rep["capabilities"])
            self.assertNotIn("stdout_sha256", init_rep)

            ids = [c["id"] for c in init_rep["cases"]]
            self.assertEqual(ids, ["reg_case", "none_expect", "skipped_case", "bench_grp[sub]"])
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
            self.assertEqual(meas_rep["extra_info"], {"scale": 3})
            self.assertEqual(meas_rep["diagnostics"], {"res": 21})

            self.assertNotIn("stdout_sha256", none_rep)
            self.assertNotIn("parity", none_rep)

            self.assertEqual(grp_rep["parity"], "p:ok")
            self.assertEqual(grp_rep["diagnostics"], {"zero_arg": True})

    def test_fail_closed_on_bad_requests_and_expect_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            bench = pathlib.Path(tmp) / "bench_err.py"
            bench.write_text(
                "def register(b):\n"
                "    b.case('bad_expect', lambda: 1, expect=2)\n"
                "    b.skip('sk', 'reason')\n",
                encoding="utf-8",
            )
            cases = [
                [{"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"}],
                [{"cmd": "run", "idx": 1, "iters": 1, "phase": "measure"}],
                [{"cmd": "run", "idx": True, "iters": 1, "phase": "measure"}],
                [{"cmd": "run", "idx": 0, "iters": 0, "phase": "measure"}],
                [{"cmd": "bogus"}],
            ]
            for reqs in cases:
                proc, _ = _run_worker([sys.executable, str(ADAPTER_FILE), str(bench)], reqs)
                self.assertNotEqual(proc.returncode, 0, f"expected failure for {reqs}")


if __name__ == "__main__":
    unittest.main()
