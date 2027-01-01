//! Canonical Worker Protocol v1 conformance fixture for the Rust adapter.

mod mel_suite;

use std::env;
use std::fs;
use std::thread;
use std::time::Duration;

use mel_suite::{CaseOpts, Phase, RunOut, RuntimeOpts, TimedOut, run_with};

const UNTIMED_SLEEP: Duration = Duration::from_millis(40);

struct SleepOnDrop(u64);

impl Drop for SleepOnDrop {
    fn drop(&mut self) {
        thread::sleep(UNTIMED_SLEEP);
    }
}

struct MarkerOnDrop(String);

impl Drop for MarkerOnDrop {
    fn drop(&mut self) {
        if !self.0.is_empty() {
            let _ = fs::write(&self.0, "teardown-ran\n");
        }
    }
}

fn phase_wire(phase: Phase) -> &'static str {
    match phase {
        Phase::Warm => "warm",
        Phase::Calibrate => "calibrate",
        Phase::Measure => "measure",
        Phase::Smoke => "smoke",
    }
}

fn fast_opts() -> CaseOpts {
    CaseOpts {
        group: Some("core".to_owned()),
        cold: true,
        iters: Some(2),
        min_iters: Some(1),
        max_iters: Some(8),
        warmup_iters: Some(0),
        max_warmup_ms: Some(50),
        rounds: Some(2),
        target_ms: Some(25),
        extra_info_json: Some("{\"flavor\":\"fast\"}".to_owned()),
        diagnostics_json: Some("{\"static_key\":1}".to_owned()),
    }
}

fn main() {
    let res = run_with(|init, s| -> Result<(), String> {
        s.set_runtime(RuntimeOpts {
            jit: Some(false),
            min_warm_iters: Some(4),
            min_warm_ms: Some(12),
            ..RuntimeOpts::default()
        });

        if init.is_list() {
            s.case_meta("core[fast]", fast_opts());
            s.case_meta(
                "core[slow]",
                CaseOpts {
                    group: Some("core".to_owned()),
                    extra_info_json: Some("{\"flavor\":\"slow\"}".to_owned()),
                    ..CaseOpts::default()
                },
            );
            s.case_meta(
                "core[scoped]",
                CaseOpts {
                    group: Some("core".to_owned()),
                    iters: Some(2),
                    warmup_iters: Some(0),
                    extra_info_json: Some("{\"flavor\":\"scoped\"}".to_owned()),
                    ..CaseOpts::default()
                },
            );
            s.case_meta(
                "math::sum",
                CaseOpts {
                    iters: Some(3),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
            );
            s.case_meta("meta[only]", CaseOpts::default());
            s.skip(
                "disabled[one]",
                "not enabled",
                CaseOpts {
                    group: Some("disabled".to_owned()),
                    ..CaseOpts::default()
                },
            );
            s.case_meta("bad[diag]", CaseOpts::default());
            s.case_meta("err[boom]", CaseOpts::default());
            s.case_meta(
                "timing[coalesce]",
                CaseOpts {
                    group: Some("timing".to_owned()),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
            );
            s.case_meta(
                "timing[scoped_multi]",
                CaseOpts {
                    group: Some("timing".to_owned()),
                    iters: Some(2),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
            );
            s.case_meta("err[scoped_boom]", CaseOpts::default());
            return Ok(());
        }

        if env::var("MEL_CONF_FAIL_ON_SETUP").ok().as_deref() == Some("1") {
            return Err("setup-failed: heavy init disabled".to_owned());
        }

        let seed = init.seed;

        if init.selected("core[fast]") {
            s.case_timed("core[fast]", fast_opts(), move |ctx| -> Result<TimedOut, String> {
                let phase_str = phase_wire(ctx.phase);
                let round_val = ctx.round.unwrap_or(0);
                let iters = ctx.iters;
                Ok(ctx.measure_each_then(
                    |i| {
                        thread::sleep(UNTIMED_SLEEP);
                        SleepOnDrop(i + 1)
                    },
                    |st| st.0 * 10,
                    |last| {
                        thread::sleep(UNTIMED_SLEEP);
                        RunOut::parity(format!("fast:{phase_str}:r{round_val}:s{seed}:v{last}"))
                            .with_diagnostics_json(format!(
                                "{{\"iters\":{iters},\"phase\":\"{phase_str}\"}}"
                            ))
                    },
                ))
            });
        }

        if init.selected("core[slow]") {
            s.case_timed(
                "core[slow]",
                CaseOpts {
                    group: Some("core".to_owned()),
                    extra_info_json: Some("{\"flavor\":\"slow\"}".to_owned()),
                    ..CaseOpts::default()
                },
                |ctx| -> Result<TimedOut, String> {
                    Ok(ctx.measure(|_| {
                        RunOut::parity("slow_ok").with_extra_info_json("{\"override\":true}")
                    }))
                },
            );
        }

        if init.selected("core[scoped]") {
            s.case_timed(
                "core[scoped]",
                CaseOpts {
                    group: Some("core".to_owned()),
                    iters: Some(2),
                    warmup_iters: Some(0),
                    extra_info_json: Some("{\"flavor\":\"scoped\"}".to_owned()),
                    ..CaseOpts::default()
                },
                move |ctx| -> Result<TimedOut, String> {
                    let phase_str = phase_wire(ctx.phase);
                    let round_val = ctx.round.unwrap_or(0);
                    Ok(ctx.measure_scoped_then(
                        |i, timer| {
                            thread::sleep(UNTIMED_SLEEP);
                            let val = timer.time(|| (i + 1) * 7);
                            thread::sleep(UNTIMED_SLEEP);
                            val
                        },
                        |last| {
                            thread::sleep(UNTIMED_SLEEP);
                            RunOut::parity(format!(
                                "scoped:{phase_str}:r{round_val}:s{seed}:v{last}"
                            ))
                        },
                    ))
                },
            );
        }

        if init.selected("math::sum") {
            s.case(
                "math::sum",
                CaseOpts {
                    iters: Some(3),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
                || RunOut::parity("sum=42"),
            );
        }

        if init.selected("meta[only]") {
            s.case_meta("meta[only]", CaseOpts::default());
        }

        if init.selected("disabled[one]") {
            s.skip(
                "disabled[one]",
                "not enabled",
                CaseOpts {
                    group: Some("disabled".to_owned()),
                    ..CaseOpts::default()
                },
            );
        }

        if init.selected("bad[diag]") {
            let huge = format!("{{\"blob\":\"{}\"}}", "x".repeat(16_500));
            s.case_timed("bad[diag]", CaseOpts::default(), move |_ctx| -> Result<TimedOut, String> {
                Ok(TimedOut::new(1, RunOut::default().with_diagnostics_json(huge.clone())))
            });
        }

        if init.selected("err[boom]") {
            let marker = env::var("MEL_CONF_TEARDOWN_MARKER").unwrap_or_default();
            s.case_timed("err[boom]", CaseOpts::default(), move |ctx| {
                ctx.measure_each_try(
                    |_| Ok::<MarkerOnDrop, String>(MarkerOnDrop(marker.clone())),
                    |_guard| Err("primary-work-boom".to_owned()),
                )
            });
        }

        if init.selected("timing[coalesce]") {
            s.case_timed(
                "timing[coalesce]",
                CaseOpts {
                    group: Some("timing".to_owned()),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
                |ctx| -> Result<TimedOut, String> {
                    Ok(ctx.measure_each_then(
                        |i| i,
                        |st| *st,
                        |last| RunOut::parity(format!("coalesce:{last}")),
                    ))
                },
            );
        }

        if init.selected("timing[scoped_multi]") {
            s.case_timed(
                "timing[scoped_multi]",
                CaseOpts {
                    group: Some("timing".to_owned()),
                    iters: Some(2),
                    warmup_iters: Some(0),
                    ..CaseOpts::default()
                },
                |ctx| -> Result<TimedOut, String> {
                    Ok(ctx.measure_scoped_then(
                        |i, timer| {
                            let a = timer.time(|| {
                                thread::sleep(Duration::from_millis(1));
                                (i + 1) * 10
                            });
                            thread::sleep(UNTIMED_SLEEP);
                            let b = timer.time(|| i + 1);
                            a + b
                        },
                        |last| RunOut::parity(format!("multi:{last}")),
                    ))
                },
            );
        }

        if init.selected("err[scoped_boom]") {
            s.case_timed("err[scoped_boom]", CaseOpts::default(), |ctx| {
                ctx.measure_scoped_try(|_i, timer| {
                    timer.time_try(|| Err::<RunOut, String>("scoped-primary-boom".to_owned()))
                })
            });
        }

        Ok(())
    });

    if let Err(err) = res {
        eprintln!("conformance rust worker error: {err}");
        std::process::exit(1);
    }
}
