#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# dependencies = []
# ///
"""Cross-adapter Worker Protocol v1 conformance test suite.

Runs the exact same wire-level JSONL + MEL_TIMING_FD conformance scenarios
against all five Melpomene suite adapters (Python, JS/TS, Rust, Kotlin/JVM,
and Lean 4) so behavioral drift across languages is caught immediately.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

CONFORMANCE_DIR = pathlib.Path(__file__).resolve().parent
FIXTURES_DIR = CONFORMANCE_DIR / "fixtures"
REPO_ROOT = CONFORMANCE_DIR.parents[1]

ALL_ADAPTERS = ("python", "js", "rust", "kotlin", "lean")

EXPECTED_LIST_CASES = [
    {
        "id": "core[fast]",
        "group": "core",
        "cold": True,
        "iters": 2,
        "min_iters": 1,
        "max_iters": 8,
        "warmup_iters": 0,
        "max_warmup_ms": 50,
        "rounds": 2,
        "target_ms": 25,
        "extra_info": {"flavor": "fast"},
        "diagnostics": {"static_key": 1},
    },
    {
        "id": "core[slow]",
        "group": "core",
        "extra_info": {"flavor": "slow"},
    },
    {
        "id": "core[scoped]",
        "group": "core",
        "iters": 2,
        "warmup_iters": 0,
        "extra_info": {"flavor": "scoped"},
    },
    {
        "id": "math::sum",
        "group": "math",
        "iters": 3,
        "warmup_iters": 0,
    },
    {
        "id": "meta[only]",
        "group": "meta",
    },
    {
        "id": "disabled[one]",
        "group": "disabled",
        "skipped": "not enabled",
    },
    {
        "id": "bad[diag]",
        "group": "bad",
    },
    {
        "id": "err[boom]",
        "group": "err",
    },
    {
        "id": "timing[coalesce]",
        "group": "timing",
        "warmup_iters": 0,
    },
    {
        "id": "timing[scoped_multi]",
        "group": "timing",
        "iters": 2,
        "warmup_iters": 0,
    },
    {
        "id": "err[scoped_boom]",
        "group": "err",
    },
]

EXPECTED_RUNTIME = {"jit": False, "min_warm_iters": 4, "min_warm_ms": 12}


@dataclass(frozen=True)
class WorkerSpec:
    name: str
    argv: list[str]
    env: dict[str, str]


class ConformanceFailure(AssertionError):
    pass


def _fail(adapter: str, check: str, detail: str) -> None:
    raise ConformanceFailure(f"[{adapter}] {check}: {detail}")


def _assert(adapter: str, check: str, cond: bool, detail: str) -> None:
    if not cond:
        _fail(adapter, check, detail)


def _find_java(override: str | None) -> str:
    candidates: list[str] = []
    if override:
        candidates.append(override)
    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        candidates.append(str(pathlib.Path(java_home) / "bin" / "java"))
    if sys.platform == "darwin" and pathlib.Path("/usr/libexec/java_home").is_file():
        probe_home = subprocess.run(
            ["/usr/libexec/java_home"], capture_output=True, text=True
        )
        if probe_home.returncode == 0 and probe_home.stdout.strip():
            candidates.append(str(pathlib.Path(probe_home.stdout.strip()) / "bin" / "java"))
    on_path = shutil.which("java")
    if on_path:
        candidates.append(on_path)
    candidates.extend(
        [
            "/Applications/Android Studio.app/Contents/jbr/Contents/Home/bin/java",
            "/opt/homebrew/opt/openjdk/bin/java",
        ]
    )
    for cand in candidates:
        if not cand or not pathlib.Path(cand).is_file():
            continue
        probe = subprocess.run([cand, "-version"], capture_output=True, text=True)
        if probe.returncode == 0:
            return cand
    raise RuntimeError(
        "Unable to locate a working `java` runtime (set JAVA_HOME or pass --java)."
    )


def _derive_java_home(java_exe: str) -> str | None:
    resolved = pathlib.Path(java_exe).resolve()
    if len(resolved.parents) < 2:
        return None
    cand_home = resolved.parents[1]
    if cand_home == pathlib.Path("/usr"):
        return None
    if (cand_home / "release").is_file() or (cand_home / "bin" / "javac").is_file():
        return str(cand_home)
    return None


def _find_gradle(override: str | None) -> str:
    if override:
        return override
    on_path = shutil.which("gradle")
    if on_path:
        return on_path
    dists = pathlib.Path.home() / ".gradle" / "wrapper" / "dists"
    if dists.is_dir():
        found = sorted(dists.glob("gradle-*/*/gradle-*/bin/gradle"), reverse=True)
        if found:
            return str(found[0])
    raise RuntimeError(
        "Unable to locate `gradle` (install Gradle, pass --gradle, or pass --kotlin-cp)."
    )


def _prepare_worker(
    adapter: str,
    tmp_dir: pathlib.Path,
    *,
    kotlin_cp: pathlib.Path | None,
    gradle_bin: str | None,
    java_bin: str | None,
) -> WorkerSpec:
    base_env = os.environ.copy()
    # Keep adapter runs isolated from caller env unless a test explicitly sets these.
    for key in (
        "MEL_SUITE_FILTER",
        "MEL_TIMING_FD",
        "MEL_CONF_FAIL_ON_SETUP",
        "MEL_CONF_TEARDOWN_MARKER",
    ):
        base_env.pop(key, None)

    if adapter == "python":
        return WorkerSpec(
            name="python",
            argv=[sys.executable, str(FIXTURES_DIR / "bench_py.py")],
            env=base_env,
        )

    if adapter == "js":
        node = shutil.which("node")
        if not node:
            raise RuntimeError("`node` not found in PATH")
        return WorkerSpec(
            name="js",
            argv=[node, "--expose-gc", str(FIXTURES_DIR / "bench_js.mjs")],
            env=base_env,
        )

    if adapter == "rust":
        rustc = shutil.which("rustc")
        if not rustc:
            raise RuntimeError("`rustc` not found in PATH")
        rs_dir = tmp_dir / "rust"
        rs_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_ROOT / "adapters" / "rust" / "mel_suite.rs", rs_dir / "mel_suite.rs")
        shutil.copy2(FIXTURES_DIR / "bench_rust.rs", rs_dir / "bench_rust.rs")
        exe = rs_dir / "bench_rust"
        build = subprocess.run(
            [rustc, "-O", "-D", "warnings", str(rs_dir / "bench_rust.rs"), "-o", str(exe)],
            capture_output=True,
            text=True,
        )
        if build.returncode != 0:
            raise RuntimeError(
                f"rustc failed building Rust conformance fixture:\n{build.stdout}\n{build.stderr}"
            )
        return WorkerSpec(name="rust", argv=[str(exe)], env=base_env)

    if adapter == "kotlin":
        java = _find_java(java_bin)
        cp_file = kotlin_cp
        default_cp = REPO_ROOT / "adapters" / "kotlin" / "build" / "conformance-classpath.txt"
        if cp_file is None:
            try:
                gradle = _find_gradle(gradle_bin)
            except RuntimeError:
                if default_cp.is_file():
                    cp_file = default_cp
                else:
                    raise
            else:
                gradle_env = base_env.copy()
                if "JAVA_HOME" not in gradle_env:
                    derived_home = _derive_java_home(java)
                    if derived_home is not None:
                        gradle_env["JAVA_HOME"] = derived_home
                build = subprocess.run(
                    [gradle, "-p", str(REPO_ROOT / "adapters" / "kotlin"), "writeConformanceClasspath"],
                    capture_output=True,
                    text=True,
                    env=gradle_env,
                )
                if build.returncode != 0:
                    raise RuntimeError(
                        f"gradle writeConformanceClasspath failed:\n{build.stdout}\n{build.stderr}"
                    )
                cp_file = default_cp
        classpath = cp_file.read_text(encoding="utf-8").strip()
        if not classpath:
            raise RuntimeError(f"empty Kotlin conformance classpath file: {cp_file}")
        return WorkerSpec(
            name="kotlin",
            argv=[java, "-cp", classpath, "com.grayvines.melpomene.ConformanceFixtureKt"],
            env=base_env,
        )

    if adapter == "lean":
        lean = shutil.which("lean")
        if not lean:
            raise RuntimeError("`lean` not found in PATH")
        lean_lib = REPO_ROOT / ".lake" / "build" / "lib" / "lean"
        if not (lean_lib / "MelSuite.olean").is_file():
            raise RuntimeError(
                f"Missing {lean_lib / 'MelSuite.olean'}; run `lake build MelSuite` first."
            )
        lean_env = base_env.copy()
        cur_path = lean_env.get("LEAN_PATH", "")
        lean_env["LEAN_PATH"] = (
            f"{lean_lib}{os.pathsep}{cur_path}" if cur_path else str(lean_lib)
        )
        return WorkerSpec(
            name="lean",
            argv=[lean, "--run", str(FIXTURES_DIR / "BenchLean.lean")],
            env=lean_env,
        )

    raise ValueError(f"unknown adapter: {adapter}")


def _run_session(
    worker: WorkerSpec,
    requests: list[dict[str, Any] | str],
    *,
    extra_env: dict[str, str] | None = None,
    pass_fds: tuple[int, ...] = (),
    timeout_s: float = 30.0,
) -> tuple[subprocess.CompletedProcess[str], list[dict[str, Any]]]:
    payload = "".join(
        req if isinstance(req, str) else json.dumps(req, separators=(",", ":")) + "\n"
        for req in requests
    )
    env = worker.env.copy()
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(
        worker.argv,
        input=payload,
        text=True,
        capture_output=True,
        env=env,
        pass_fds=pass_fds,
        timeout=timeout_s,
    )
    replies: list[dict[str, Any]] = []
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            _fail(
                worker.name,
                "jsonl_framing",
                f"invalid JSON line on stdout: {line!r} ({exc}); stderr={proc.stderr!r}",
            )
        if not isinstance(obj, dict):
            _fail(worker.name, "jsonl_framing", f"expected JSON object reply, got {obj!r}")
        replies.append(obj)
    return proc, replies


def _check_list_mode_lazy_init(worker: WorkerSpec) -> None:
    proc, replies = _run_session(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "list", "filter": None, "jit": False, "seed": 77},
            {"cmd": "quit"},
        ],
        extra_env={"MEL_CONF_FAIL_ON_SETUP": "1"},
    )
    _assert(worker.name, "list_mode", proc.returncode == 0, f"rc={proc.returncode} stderr={proc.stderr!r}")
    _assert(worker.name, "list_mode", len(replies) == 1, f"expected 1 reply, got {replies!r}")
    rep = replies[0]
    _assert(worker.name, "list_mode", rep.get("protocol") == 1, f"protocol={rep.get('protocol')!r}")
    if pathlib.Path("/dev/fd").is_dir():
        caps = rep.get("capabilities", [])
        _assert(worker.name, "list_mode", "timing_fd" in caps, f"missing timing_fd in capabilities={caps!r}")
    _assert(
        worker.name,
        "list_mode",
        rep.get("runtime") == EXPECTED_RUNTIME,
        f"runtime mismatch: expected {EXPECTED_RUNTIME!r}, got {rep.get('runtime')!r}",
    )
    _assert(
        worker.name,
        "list_mode",
        rep.get("cases") == EXPECTED_LIST_CASES,
        f"cases mismatch:\n  expected={EXPECTED_LIST_CASES!r}\n  got     ={rep.get('cases')!r}",
    )


def _check_filter_and_env_isolation(worker: WorkerSpec) -> None:
    matrix: list[tuple[str | None, dict[str, str], list[str]]] = [
        ("core+fast, math, !slow", {}, ["core[fast]", "math::sum"]),
        ("CORE, !fast", {}, ["core[slow]", "core[scoped]"]),
        ("nonexistent", {}, []),
        (
            None,
            {"MEL_SUITE_FILTER": "only_nothing_matches"},
            [c["id"] for c in EXPECTED_LIST_CASES],
        ),
    ]
    for pattern, extra_env, expected_ids in matrix:
        proc, replies = _run_session(
            worker,
            [
                {"cmd": "init", "protocol": 1, "mode": "bench", "filter": pattern, "jit": False, "seed": 1},
                {"cmd": "quit"},
            ],
            extra_env=extra_env,
        )
        _assert(
            worker.name,
            f"filter({pattern!r})",
            proc.returncode == 0 and len(replies) == 1,
            f"rc={proc.returncode} replies={replies!r} stderr={proc.stderr!r}",
        )
        actual_ids = [c["id"] for c in replies[0].get("cases", [])]
        _assert(
            worker.name,
            f"filter({pattern!r})",
            actual_ids == expected_ids,
            f"expected {expected_ids!r}, got {actual_ids!r}",
        )


def _check_run_phases_timing_and_metadata(worker: WorkerSpec) -> None:
    # First inspect capabilities so we also test `gc` on adapters advertising it.
    probe_proc, probe_reps = _run_session(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "core,math", "jit": False, "seed": 4242},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "run_phases_probe",
        probe_proc.returncode == 0 and len(probe_reps) == 1,
        f"rc={probe_proc.returncode} stderr={probe_proc.stderr!r}",
    )
    has_gc = "gc" in probe_reps[0].get("capabilities", [])

    reqs: list[dict[str, Any] | str] = [
        {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "core,math", "jit": False, "seed": 4242},
    ]
    if has_gc:
        reqs.append({"cmd": "gc"})
    reqs.extend(
        [
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "warm", "round": 0},
            {"cmd": "run", "idx": 0, "iters": 2, "phase": "calibrate", "round": 1},
            {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure", "round": 7},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "smoke"},
            {"cmd": "run", "idx": 1, "iters": 2, "phase": "measure", "round": 0},
            {"cmd": "run", "idx": 2, "iters": 2, "phase": "measure", "round": 5},
            {"cmd": "run", "idx": 3, "iters": 3, "phase": "measure", "round": 0},
            {"cmd": "quit"},
        ]
    )
    proc, replies = _run_session(worker, reqs)
    expected_len = 9 if has_gc else 8
    _assert(
        worker.name,
        "run_phases",
        proc.returncode == 0 and len(replies) == expected_len,
        f"rc={proc.returncode} len={len(replies)} expected={expected_len} stderr={proc.stderr!r}",
    )
    idx = 0
    init_rep = replies[idx]
    idx += 1
    _assert(
        worker.name,
        "run_phases",
        [c["id"] for c in init_rep["cases"]] == ["core[fast]", "core[slow]", "core[scoped]", "math::sum"],
        f"cases={init_rep['cases']!r}",
    )
    if has_gc:
        _assert(worker.name, "gc_cmd", replies[idx] == {"ok": True}, f"gc reply={replies[idx]!r}")
        idx += 1

    warm_rep, cal_rep, meas_rep, smoke_rep, slow_rep, scoped_rep, sum_rep = replies[idx : idx + 7]

    _assert(worker.name, "phase_warm", warm_rep.get("parity") == "fast:warm:r0:s4242:v10", f"rep={warm_rep!r}")
    _assert(worker.name, "phase_cal", cal_rep.get("parity") == "fast:calibrate:r1:s4242:v20", f"rep={cal_rep!r}")
    _assert(worker.name, "phase_meas", meas_rep.get("parity") == "fast:measure:r7:s4242:v20", f"rep={meas_rep!r}")
    _assert(worker.name, "phase_smoke", smoke_rep.get("parity") == "fast:smoke:r0:s4242:v10", f"rep={smoke_rep!r}")

    # `core[fast]` with iters=2 executes 2*(40ms setup + 40ms teardown) + 40ms finish = 200ms untimed.
    # Tightening the ceiling to 30ms guarantees that leaking even a single phase (finish >= 40ms,
    # setup >= 80ms, or teardown >= 80ms) deterministically fails while trivial `st * 10` keeps >1000x headroom.
    meas_ns = meas_rep.get("total_ns")
    _assert(
        worker.name,
        "untimed_setup_teardown_finish",
        isinstance(meas_ns, int) and not isinstance(meas_ns, bool) and 0 <= meas_ns < 30_000_000,
        f"expected 0 <= total_ns < 30ms (200ms untimed; >=40ms per leaked phase), got {meas_ns!r}",
    )
    _assert(
        worker.name,
        "static_extra_info_fallback",
        meas_rep.get("extra_info") == {"flavor": "fast"},
        f"expected static extra_info fallback, got {meas_rep.get('extra_info')!r}",
    )
    _assert(
        worker.name,
        "dynamic_diagnostics",
        meas_rep.get("diagnostics") == {"iters": 2, "phase": "measure"},
        f"expected dynamic diagnostics, got {meas_rep.get('diagnostics')!r}",
    )

    _assert(worker.name, "slow_parity", slow_rep.get("parity") == "slow_ok", f"rep={slow_rep!r}")
    _assert(
        worker.name,
        "dynamic_extra_info_override",
        slow_rep.get("extra_info") == {"override": True},
        f"expected per-run extra_info override, got {slow_rep.get('extra_info')!r}",
    )

    _assert(
        worker.name,
        "scoped_parity",
        scoped_rep.get("parity") == "scoped:measure:r5:s4242:v14",
        f"rep={scoped_rep!r}",
    )
    scoped_ns = scoped_rep.get("total_ns")
    _assert(
        worker.name,
        "scoped_untimed_exclusion",
        isinstance(scoped_ns, int) and not isinstance(scoped_ns, bool) and 0 <= scoped_ns < 30_000_000,
        f"expected 0 <= scoped total_ns < 30ms (200ms untimed), got {scoped_ns!r}",
    )
    _assert(
        worker.name,
        "scoped_extra_info",
        scoped_rep.get("extra_info") == {"flavor": "scoped"},
        f"expected scoped static extra_info, got {scoped_rep.get('extra_info')!r}",
    )

    _assert(
        worker.name,
        "simple_case_sum",
        sum_rep.get("iters") == 3 and sum_rep.get("parity") == "sum=42",
        f"rep={sum_rep!r}",
    )


def _check_smoke_mode_init(worker: WorkerSpec) -> None:
    proc, replies = _run_session(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "smoke", "filter": "math", "jit": False, "seed": 9},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "smoke"},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "smoke_mode",
        proc.returncode == 0 and len(replies) == 2 and replies[1].get("parity") == "sum=42",
        f"rc={proc.returncode} replies={replies!r} stderr={proc.stderr!r}",
    )


def _run_with_timing_pipe(
    worker: WorkerSpec,
    requests: list[dict[str, Any] | str],
) -> tuple[subprocess.CompletedProcess[str], list[dict[str, Any]], bytes, list[tuple[int, str]]]:
    r_fd, w_fd = os.pipe()
    raw_chunks: list[bytes] = []
    events: list[tuple[int, str]] = []

    def _reader() -> None:
        buf = bytearray()
        try:
            while chunk := os.read(r_fd, 64):
                now_ns = time.monotonic_ns()
                raw_chunks.append(chunk)
                for b in chunk:
                    if b == ord("\n"):
                        events.append((now_ns, buf.decode("utf-8", errors="replace").rstrip("\r")))
                        buf.clear()
                    else:
                        buf.append(b)
        finally:
            os.close(r_fd)

    reader_t = threading.Thread(target=_reader, daemon=True)
    reader_t.start()
    try:
        proc, replies = _run_session(
            worker,
            requests,
            extra_env={"MEL_TIMING_FD": str(w_fd)},
            pass_fds=(w_fd,),
        )
    finally:
        os.close(w_fd)
        reader_t.join(timeout=5.0)
    return proc, replies, b"".join(raw_chunks), events


def _check_timing_fd(worker: WorkerSpec) -> None:
    if not pathlib.Path("/dev/fd").is_dir():
        return

    # 1. Warm + calibrate + smoke on simple, measureEach, and measureScoped must NOT emit READY or DONE.
    proc_w, _, data_w, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "math,core+fast,core+scoped", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "warm"},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "calibrate"},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "smoke"},
            {"cmd": "run", "idx": 1, "iters": 1, "phase": "warm"},
            {"cmd": "run", "idx": 1, "iters": 1, "phase": "smoke"},
            {"cmd": "run", "idx": 2, "iters": 1, "phase": "warm"},
            {"cmd": "run", "idx": 2, "iters": 1, "phase": "smoke"},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_no_ready_before_measure",
        proc_w.returncode == 0 and data_w == b"",
        f"rc={proc_w.returncode} data={data_w!r} stderr={proc_w.stderr!r}",
    )

    # 2. Multiple measure rounds emit repeatable [READY, DONE] pairs (one per measure run).
    proc_m, _, data_m, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "math", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "warm"},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_repeatable_ready_done",
        proc_m.returncode == 0 and data_m == b"READY\nDONE\nREADY\nDONE\n",
        f"rc={proc_m.returncode} data={data_m!r} stderr={proc_m.stderr!r}",
    )

    # 3. EOF without explicit quit after measure still emits READY\nDONE\n cleanly.
    proc_eof, _, data_eof, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "math", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_eof_done",
        proc_eof.returncode == 0 and data_eof == b"READY\nDONE\n",
        f"rc={proc_eof.returncode} data={data_eof!r} stderr={proc_eof.stderr!r}",
    )

    # 4. measureEach (`core[fast]`, iters=2) brackets each iteration strictly around `work`,
    # excluding 40ms setup + 40ms teardown + 40ms finish from every [READY, DONE] window.
    proc_each, _, data_each, ev_each = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "core+fast", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure", "round": 1},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_measure_each_windows",
        proc_each.returncode == 0 and data_each == b"READY\nDONE\nREADY\nDONE\n" and len(ev_each) == 4,
        f"rc={proc_each.returncode} data={data_each!r} ev={ev_each!r} stderr={proc_each.stderr!r}",
    )
    w0_ns = ev_each[1][0] - ev_each[0][0]
    gap_ns = ev_each[2][0] - ev_each[1][0]
    w1_ns = ev_each[3][0] - ev_each[2][0]
    _assert(
        worker.name,
        "timing_fd_measure_each_excludes_untimed",
        w0_ns < 45_000_000 and w1_ns < 45_000_000 and gap_ns >= 50_000_000,
        f"expected windows <45ms and gap >=50ms (40ms teardown + 40ms setup), got w0={w0_ns/1e6:.1f}ms gap={gap_ns/1e6:.1f}ms w1={w1_ns/1e6:.1f}ms",
    )

    # 5. measureScoped (`core[scoped]`, iters=2) brackets strictly around `timer.time(...)`,
    # excluding 40ms pre-work + 40ms post-work + 40ms finish from every [READY, DONE] window.
    proc_sc, _, data_sc, ev_sc = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "core+scoped", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure", "round": 1},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_measure_scoped_windows",
        proc_sc.returncode == 0 and data_sc == b"READY\nDONE\nREADY\nDONE\n" and len(ev_sc) == 4,
        f"rc={proc_sc.returncode} data={data_sc!r} ev={ev_sc!r} stderr={proc_sc.stderr!r}",
    )
    sw0_ns = ev_sc[1][0] - ev_sc[0][0]
    sgap_ns = ev_sc[2][0] - ev_sc[1][0]
    sw1_ns = ev_sc[3][0] - ev_sc[2][0]
    _assert(
        worker.name,
        "timing_fd_measure_scoped_excludes_untimed",
        sw0_ns < 45_000_000 and sw1_ns < 45_000_000 and sgap_ns >= 50_000_000,
        f"expected scoped windows <45ms and gap >=50ms, got w0={sw0_ns/1e6:.1f}ms gap={sgap_ns/1e6:.1f}ms w1={sw1_ns/1e6:.1f}ms",
    )

    # 5b. High-iter fast measureEach (`timing[coalesce]`, iters=100) coalesces iters 1..99 into
    # one span after iter 0 (2 [READY, DONE] pairs total, not 100), avoiding syscall storms.
    proc_co, reps_co, data_co, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "timing+coalesce", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 100, "phase": "measure", "round": 0},
            {"cmd": "quit"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_coalesce_high_iters",
        proc_co.returncode == 0
        and len(reps_co) == 2
        and reps_co[1].get("parity") == "coalesce:99"
        and data_co == b"READY\nDONE\nREADY\nDONE\n",
        f"rc={proc_co.returncode} reps={reps_co!r} data={data_co!r} stderr={proc_co.stderr!r}",
    )

    # 5c. Multi-call measureScoped (`timing[scoped_multi]`, 2 timer.time() calls/iter, iters=2)
    # emits 4 [READY, DONE] pairs, accumulates positive total_ns > 0, and excludes the 40ms untimed gap.
    proc_sm, reps_sm, data_sm, ev_sm = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "timing+scoped_multi", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 2, "phase": "measure", "round": 0},
            {"cmd": "quit"},
        ],
    )
    sm_ns = reps_sm[1].get("total_ns") if len(reps_sm) >= 2 else None
    _assert(
        worker.name,
        "timing_fd_scoped_multi_windows",
        proc_sm.returncode == 0
        and len(reps_sm) == 2
        and reps_sm[1].get("parity") == "multi:22"
        and isinstance(sm_ns, int)
        and not isinstance(sm_ns, bool)
        and 0 < sm_ns < 45_000_000
        and data_sm == b"READY\nDONE\n" * 4
        and len(ev_sm) == 8,
        f"rc={proc_sm.returncode} reps={reps_sm!r} data={data_sm!r} stderr={proc_sm.stderr!r}",
    )

    # 6. Error inside timed work (both measureEach and measureScoped) still emits matching DONE\n
    # and preserves the primary error message without masking it behind `calls == 0`.
    proc_err, _, data_err, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "err+boom,!scoped", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
        ],
    )
    _assert(
        worker.name,
        "timing_fd_error_closes_window",
        proc_err.returncode != 0 and data_err == b"READY\nDONE\n",
        f"rc={proc_err.returncode} data={data_err!r} stderr={proc_err.stderr!r}",
    )

    proc_serr, reps_serr, data_serr, _ = _run_with_timing_pipe(
        worker,
        [
            {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "err+scoped_boom", "jit": False, "seed": 1},
            {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
        ],
    )
    err_val = reps_serr[-1].get("error") if reps_serr else None
    serr_text = (err_val if isinstance(err_val, str) else "") + proc_serr.stderr
    _assert(
        worker.name,
        "timing_fd_scoped_error_closes_window",
        proc_serr.returncode != 0
        and data_serr == b"READY\nDONE\n"
        and "scoped-primary-boom" in serr_text
        and "without calling timer" not in serr_text,
        f"rc={proc_serr.returncode} reps={reps_serr!r} data={data_serr!r} stderr={proc_serr.stderr!r}",
    )

    # 7. MEL_TIMING_FD < 3 (stdin/stdout/stderr) must be ignored without corrupting stdout/stderr.
    for bad_fd in ("0", "1", "2"):
        proc_bad, reps_bad = _run_session(
            worker,
            [
                {"cmd": "init", "protocol": 1, "mode": "bench", "filter": "math", "jit": False, "seed": 1},
                {"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"},
                {"cmd": "quit"},
            ],
            extra_env={"MEL_TIMING_FD": bad_fd},
        )
        _assert(
            worker.name,
            f"timing_fd_ignore_{bad_fd}",
            proc_bad.returncode == 0
            and len(reps_bad) == 2
            and reps_bad[1].get("parity") == "sum=42"
            and "READY" not in proc_bad.stderr
            and "DONE" not in proc_bad.stderr,
            f"rc={proc_bad.returncode} reps={reps_bad!r} stderr={proc_bad.stderr!r}",
        )


def _check_fail_closed_errors(worker: WorkerSpec, tmp_dir: pathlib.Path) -> None:
    init_all = {"cmd": "init", "protocol": 1, "mode": "bench", "filter": None, "jit": False, "seed": 1}
    probe_proc, probe_reps = _run_session(worker, [init_all, {"cmd": "quit"}])
    _assert(
        worker.name,
        "err_probe",
        probe_proc.returncode == 0 and len(probe_reps) == 1,
        f"rc={probe_proc.returncode} stderr={probe_proc.stderr!r}",
    )
    has_gc = "gc" in probe_reps[0].get("capabilities", [])

    marker = tmp_dir / f"{worker.name}_teardown_marker.txt"
    if marker.exists():
        marker.unlink()

    # Indices in full bench mode:
    # 0: core[fast], 1: core[slow], 2: core[scoped], 3: math::sum, 4: meta[only], 5: disabled[one], 6: bad[diag], 7: err[boom]
    scenarios: list[tuple[str, list[dict[str, Any] | str], dict[str, str], str | None]] = [
        ("malformed_json", ["not-json\n"], {}, None),
        ("non_object_json", ["[]\n"], {}, None),
        ("run_before_init", [{"cmd": "run", "idx": 0, "iters": 1, "phase": "measure"}], {}, None),
        ("duplicate_init", [init_all, init_all], {}, None),
        ("init_setup_error", [init_all], {"MEL_CONF_FAIL_ON_SETUP": "1"}, "setup-failed"),
        ("unknown_cmd", [init_all, {"cmd": "bogus"}], {}, None),
        ("idx_out_of_bounds", [init_all, {"cmd": "run", "idx": 99, "iters": 1, "phase": "measure"}], {}, None),
        ("iters_zero", [init_all, {"cmd": "run", "idx": 3, "iters": 0, "phase": "measure"}], {}, None),
        ("run_case_meta", [init_all, {"cmd": "run", "idx": 4, "iters": 1, "phase": "measure"}], {}, None),
        ("run_skipped_case", [init_all, {"cmd": "run", "idx": 5, "iters": 1, "phase": "measure"}], {}, None),
        ("oversized_diagnostics", [init_all, {"cmd": "run", "idx": 6, "iters": 1, "phase": "measure"}], {}, None),
        (
            "work_error_with_teardown",
            [init_all, {"cmd": "run", "idx": 7, "iters": 1, "phase": "measure"}],
            {"MEL_CONF_TEARDOWN_MARKER": str(marker)},
            "primary-work-boom",
        ),
    ]
    if has_gc:
        scenarios.insert(3, ("gc_before_init", [{"cmd": "gc"}], {}, None))

    for label, reqs, extra_env, required_substr in scenarios:
        proc, replies = _run_session(worker, reqs, extra_env=extra_env)
        _assert(
            worker.name,
            f"err:{label}",
            proc.returncode != 0,
            f"expected non-zero exit code, got 0; replies={replies!r}",
        )
        _assert(
            worker.name,
            f"err:{label}",
            len(replies) >= 1
            and replies[-1].get("ok") is False
            and isinstance(replies[-1].get("error"), str)
            and bool(replies[-1]["error"].strip()),
            f"expected trailing {{\"ok\":false,\"error\":\"...\"}} reply, got {replies!r}; stderr={proc.stderr!r}",
        )
        if required_substr is not None:
            _assert(
                worker.name,
                f"err:{label}",
                required_substr in replies[-1]["error"],
                f"expected {required_substr!r} in error {replies[-1]['error']!r}",
            )

    _assert(
        worker.name,
        "err:work_error_with_teardown_marker",
        marker.is_file() and marker.read_text(encoding="utf-8").strip() == "teardown-ran",
        f"teardown did not run when work failed (marker={marker})",
    )


def run_adapter_conformance(worker: WorkerSpec, tmp_dir: pathlib.Path, *, verbose: bool = False) -> None:
    checks = [
        ("list_mode_lazy_init", lambda: _check_list_mode_lazy_init(worker)),
        ("filter_and_env_isolation", lambda: _check_filter_and_env_isolation(worker)),
        ("run_phases_timing_and_metadata", lambda: _check_run_phases_timing_and_metadata(worker)),
        ("smoke_mode_init", lambda: _check_smoke_mode_init(worker)),
        ("timing_fd_lifecycle_and_stdio_guard", lambda: _check_timing_fd(worker)),
        ("fail_closed_protocol_and_case_errors", lambda: _check_fail_closed_errors(worker, tmp_dir)),
    ]
    for check_name, fn in checks:
        fn()
        if verbose:
            print(f"  [PASS] {worker.name}: {check_name}")
    print(f"[PASS] {worker.name} adapter conformance ({len(checks)} suites)")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--adapter",
        action="append",
        choices=("all", *ALL_ADAPTERS),
        help="Adapter(s) to test (repeatable; defaults to all).",
    )
    parser.add_argument(
        "--kotlin-cp",
        type=pathlib.Path,
        default=None,
        help="Pre-generated classpath file from `gradle -p adapters/kotlin writeConformanceClasspath`.",
    )
    parser.add_argument("--gradle", default=None, help="Path to gradle executable for Kotlin fixture.")
    parser.add_argument("--java", default=None, help="Path to java executable for Kotlin fixture.")
    parser.add_argument("-v", "--verbose", action="store_true", help="Print every passing check.")
    args = parser.parse_args(argv)

    selected_raw = args.adapter or ["all"]
    if "all" in selected_raw:
        adapters = list(ALL_ADAPTERS)
    else:
        adapters = list(dict.fromkeys(selected_raw))

    with tempfile.TemporaryDirectory(prefix="mel-conformance-") as tmp:
        tmp_dir = pathlib.Path(tmp)
        for adapter in adapters:
            worker = _prepare_worker(
                adapter,
                tmp_dir,
                kotlin_cp=args.kotlin_cp,
                gradle_bin=args.gradle,
                java_bin=args.java,
            )
            run_adapter_conformance(worker, tmp_dir, verbose=args.verbose)

    print(f"ALL CONFORMANCE CHECKS PASSED ({', '.join(adapters)})!")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ConformanceFailure, RuntimeError, ValueError) as exc:
        print(f"CONFORMANCE FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
