"""Canonical Worker Protocol v1 conformance fixture for the Python adapter."""

import os
import pathlib
import sys
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "adapters" / "python"))

from mel_suite import (  # noqa: E402
    InitCtx,
    RunCtx,
    RunOut,
    RuntimeOpts,
    ScopeTimer,
    Suite,
    TimedOut,
    run_with,
)

UNTIMED_SLEEP_S = 0.04
HUGE_DIAG_BLOB = "x" * 16_500


def _setup(init: InitCtx, s: Suite) -> None:
    s.set_runtime(RuntimeOpts(jit=False, min_warm_iters=4, min_warm_ms=12))
    fast_meta = dict(
        group="core",
        cold=True,
        iters=2,
        min_iters=1,
        max_iters=8,
        warmup_iters=0,
        max_warmup_ms=50,
        rounds=2,
        target_ms=25,
        extra_info={"flavor": "fast"},
        diagnostics={"static_key": 1},
    )

    if init.is_list:
        s.case_meta("core[fast]", **fast_meta)
        s.case_meta("core[slow]", group="core", extra_info={"flavor": "slow"})
        s.case_meta("core[scoped]", group="core", iters=2, warmup_iters=0, extra_info={"flavor": "scoped"})
        s.case_meta("math::sum", iters=3, warmup_iters=0)
        s.case_meta("meta[only]")
        s.skip("disabled[one]", "not enabled", group="disabled")
        s.case_meta("bad[diag]")
        s.case_meta("err[boom]")
        s.case_meta("timing[coalesce]", group="timing", warmup_iters=0)
        s.case_meta("timing[scoped_multi]", group="timing", iters=2, warmup_iters=0)
        s.case_meta("err[scoped_boom]")
        return

    if os.environ.get("MEL_CONF_FAIL_ON_SETUP") == "1":
        raise RuntimeError("setup-failed: heavy init disabled")

    if init.selected("core[fast]"):
        def _run_fast(ctx: RunCtx) -> TimedOut:
            def _prep(i: int) -> int:
                time.sleep(UNTIMED_SLEEP_S)
                return i + 1

            def _teardown(_st: int) -> None:
                time.sleep(UNTIMED_SLEEP_S)

            def _finish(last: int) -> RunOut:
                time.sleep(UNTIMED_SLEEP_S)
                r = ctx.round if ctx.round is not None else 0
                return RunOut(
                    parity=f"fast:{ctx.phase.value}:r{r}:s{init.seed}:v{last}",
                    diagnostics={"iters": ctx.iters, "phase": ctx.phase.value},
                )

            return ctx.measure_each_then(
                _prep,
                lambda st: st * 10,
                _finish,
                teardown=_teardown,
            )

        s.case_timed("core[fast]", _run_fast, **fast_meta)

    if init.selected("core[slow]"):
        s.case_timed(
            "core[slow]",
            lambda ctx: ctx.measure(
                lambda _i: RunOut(parity="slow_ok", extra_info={"override": True})
            ),
            group="core",
            extra_info={"flavor": "slow"},
        )

    if init.selected("core[scoped]"):
        def _run_scoped(ctx: RunCtx) -> TimedOut:
            def _body(i: int, timer: ScopeTimer) -> int:
                time.sleep(UNTIMED_SLEEP_S)
                val = timer.time(lambda: (i + 1) * 7)
                time.sleep(UNTIMED_SLEEP_S)
                return val

            def _finish(last: int) -> RunOut:
                time.sleep(UNTIMED_SLEEP_S)
                r = ctx.round if ctx.round is not None else 0
                return RunOut(parity=f"scoped:{ctx.phase.value}:r{r}:s{init.seed}:v{last}")

            return ctx.measure_scoped_then(_body, _finish)

        s.case_timed(
            "core[scoped]",
            _run_scoped,
            group="core",
            iters=2,
            warmup_iters=0,
            extra_info={"flavor": "scoped"},
        )

    if init.selected("math::sum"):
        s.case("math::sum", lambda: "sum=42", iters=3, warmup_iters=0)

    if init.selected("meta[only]"):
        s.case_meta("meta[only]")

    if init.selected("disabled[one]"):
        s.skip("disabled[one]", "not enabled", group="disabled")

    if init.selected("bad[diag]"):
        s.case_timed(
            "bad[diag]",
            lambda _ctx: TimedOut(1, RunOut(diagnostics={"blob": HUGE_DIAG_BLOB})),
        )

    if init.selected("err[boom]"):
        marker = os.environ.get("MEL_CONF_TEARDOWN_MARKER", "")

        def _run_err(ctx: RunCtx) -> TimedOut:
            def _work(_st: int) -> RunOut:
                raise RuntimeError("primary-work-boom")

            def _td(_st: int) -> None:
                if marker:
                    pathlib.Path(marker).write_text("teardown-ran\n", encoding="utf-8")
                raise ValueError("secondary-teardown-boom")

            return ctx.measure_each(lambda i: i, _work, teardown=_td)

        s.case_timed("err[boom]", _run_err)

    if init.selected("timing[coalesce]"):
        s.case_timed(
            "timing[coalesce]",
            lambda ctx: ctx.measure_each_then(
                lambda i: i,
                lambda st: st,
                lambda last: RunOut(parity=f"coalesce:{last}"),
            ),
            group="timing",
            warmup_iters=0,
        )

    if init.selected("timing[scoped_multi]"):
        def _run_scoped_multi(ctx: RunCtx) -> TimedOut:
            def _body(i: int, timer: ScopeTimer) -> int:
                def _first() -> int:
                    time.sleep(0.001)
                    return (i + 1) * 10
                a = timer.time(_first)
                time.sleep(UNTIMED_SLEEP_S)
                b = timer.time(lambda: i + 1)
                return a + b

            return ctx.measure_scoped_then(_body, lambda last: RunOut(parity=f"multi:{last}"))

        s.case_timed("timing[scoped_multi]", _run_scoped_multi, group="timing", iters=2, warmup_iters=0)

    if init.selected("err[scoped_boom]"):
        def _run_scoped_err(ctx: RunCtx) -> TimedOut:
            def _boom() -> RunOut:
                raise RuntimeError("scoped-primary-boom")

            return ctx.measure_scoped(lambda _i, timer: timer.time(_boom))

        s.case_timed("err[scoped_boom]", _run_scoped_err)


if __name__ == "__main__":
    run_with(_setup)
