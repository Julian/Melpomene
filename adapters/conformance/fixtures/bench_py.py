"""Canonical Worker Protocol v1 conformance fixture for the Python adapter."""

import os
import pathlib
import sys
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "adapters" / "python"))

from mel_suite import InitCtx, RunCtx, RunOut, RuntimeOpts, Suite, TimedOut, run_with  # noqa: E402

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
        s.case_meta("math::sum", iters=3, warmup_iters=0)
        s.case_meta("meta[only]")
        s.skip("disabled[one]", "not enabled", group="disabled")
        s.case_meta("bad[diag]")
        s.case_meta("err[boom]")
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


if __name__ == "__main__":
    run_with(_setup)
