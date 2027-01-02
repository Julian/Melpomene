// SPDX-License-Identifier: MIT
//! Zero-dependency, `#![forbid(unsafe_code)]` Melpomene Worker Protocol v1 adapter for Rust.
//!
//! Works identically as a Cargo library crate (`mel-suite`) or as a drop-in single file
//! (`mod mel_suite;`) with MSRV 1.85 (Edition 2024) and zero dependencies.
//!
//! # Cargo usage (`mel-suite`)
//! ```no_run
//! use mel_suite::{CaseOpts, RunOut, Suite};
//!
//! fn main() {
//!     let mut s = Suite::new();
//!     s.case("parse", CaseOpts::default(), || RunOut::parity("ok"));
//!     s.run_main();
//! }
//! ```
//!
//! # Drop-in single-file usage (`mod mel_suite;`)
//! ```ignore
//! mod mel_suite;
//! use mel_suite::{CaseOpts, RunOut, Suite};
//!
//! fn main() {
//!     let mut s = Suite::new();
//!     s.case("parse", CaseOpts::default(), || RunOut::parity("ok"));
//!     s.run_main();
//! }
//! ```
//!
//! # Lazy initialization, untimed setup/finalization, and in-process testing
//!
//! For lazy fixture initialization (avoiding heavy setup on `--list` or filtered runs), fallible
//! cases, or untimed per-iteration setup and finalization, use [`run_with`] and
//! [`Suite::case_timed`] with [`RunCtx::measure_then`], [`RunCtx::measure_try_then`],
//! [`RunCtx::measure_each_then`], [`RunCtx::measure_each_try_then`], [`RunCtx::measure_scoped`],
//! or [`RunCtx::measure_scoped_try_then`]:
//! ```ignore
//! mel_suite::run_with(|init, s| {
//!     if init.is_list() {
//!         s.case_meta("db[cold]", CaseOpts::default());
//!         return Ok(());
//!     }
//!     s.case_timed("db[cold]", CaseOpts::default(), |ctx| {
//!         ctx.measure_each_try_then(
//!             |_| reset_cache(),
//!             |cache| query_db(cache),
//!             |rows| RunOut::parity(format!("rows={rows}")),
//!         )
//!     });
//!     Ok::<(), String>(())
//! })
//! ```
//!
//! Use [`Suite::run_io`] and [`run_with_io`] to drive the Worker Protocol v1 loop over arbitrary
//! [`BufRead`] / [`Write`] streams for deterministic in-process testing.
//!
//! Hygiene note: Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs inside
//! benchmark cases to stderr (`eprintln!`) rather than stdout (`println!`).
#![forbid(unsafe_code)]

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::convert::Infallible;
use std::fmt::{self, Display, Write as _};
use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::time::{Duration, Instant};

#[allow(dead_code)]
const TIMING_PER_ITER_MAX_ITERS: u64 = 64;
#[allow(dead_code)]
const TIMING_MIN_UNTIMED_NS: u64 = 100_000;
#[allow(dead_code)]
const TIMING_MIN_ITER_NS: u64 = 50_000;
#[allow(dead_code)]
const TIMING_UNTIMED_RATIO_MUL: u64 = 10;

#[allow(dead_code)]
const fn should_bracket_per_iter(iters: u64, work0_ns: u64, untimed0_ns: u64) -> bool {
    iters <= TIMING_PER_ITER_MAX_ITERS
        || untimed0_ns >= TIMING_MIN_UNTIMED_NS
        || (work0_ns.saturating_add(untimed0_ns) >= TIMING_MIN_ITER_NS
            && untimed0_ns.saturating_mul(TIMING_UNTIMED_RATIO_MUL) >= work0_ns)
}

const PROTOCOL_VERSION: u64 = 1;
const MAX_DIAGNOSTICS_BYTES: usize = 16_384;
const MAX_JSON_DEPTH: usize = 64;

/// Execution phase requested by Melpomene in a `run` command.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Warm,
    Calibrate,
    Measure,
    Smoke,
}

impl Phase {
    fn from_wire(raw: Option<&str>) -> Self {
        match raw {
            Some("warm") => Self::Warm,
            Some("calibrate") => Self::Calibrate,
            Some("smoke") => Self::Smoke,
            _ => Self::Measure,
        }
    }
}

/// Session mode requested by Melpomene in the `init` command.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InitMode {
    Bench,
    List,
    Smoke,
}

impl InitMode {
    fn from_wire(raw: Option<&str>) -> Self {
        match raw {
            Some("list") => Self::List,
            Some("smoke") => Self::Smoke,
            _ => Self::Bench,
        }
    }
}

/// Context parsed from Melpomene's `init` command before case registration.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitCtx {
    pub mode: InitMode,
    pub filter: Option<String>,
    pub jit: bool,
    pub seed: u32,
}

#[allow(dead_code)]
impl InitCtx {
    #[must_use]
    pub const fn is_list(&self) -> bool {
        matches!(self.mode, InitMode::List)
    }

    #[must_use]
    pub const fn is_smoke(&self) -> bool {
        matches!(self.mode, InitMode::Smoke)
    }

    /// Returns `true` when `id` matches the active Melpomene filter (or when no filter is set).
    #[must_use]
    pub fn selected(&self, id: &str) -> bool {
        self.filter
            .as_deref()
            .is_none_or(|pat| matches_filter(pat, id))
    }
}

/// Optional runtime hints advertised by the worker in its `init` reply.
#[allow(dead_code)]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct RuntimeOpts {
    pub jit: Option<bool>,
    pub jit_min_iters: Option<u64>,
    pub jit_loop_iters: Option<u64>,
    pub min_warm_iters: Option<u64>,
    pub min_warm_ms: Option<u64>,
}

impl RuntimeOpts {
    const fn is_empty(&self) -> bool {
        self.jit.is_none()
            && self.jit_min_iters.is_none()
            && self.jit_loop_iters.is_none()
            && self.min_warm_iters.is_none()
            && self.min_warm_ms.is_none()
    }
}

/// Optional per-case hints advertised in the `init` reply.
#[allow(dead_code)]
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CaseOpts {
    pub group: Option<String>,
    pub cold: bool,
    pub iters: Option<u64>,
    pub min_iters: Option<u64>,
    pub max_iters: Option<u64>,
    pub warmup_iters: Option<u64>,
    pub max_warmup_ms: Option<u64>,
    pub rounds: Option<u64>,
    pub target_ms: Option<u64>,
    /// Single-line pre-serialized JSON object string for static per-case `extra_info`.
    pub extra_info_json: Option<String>,
    /// Single-line pre-serialized JSON object string for static per-case `diagnostics`.
    pub diagnostics_json: Option<String>,
}

/// Per-iteration / per-run parity and telemetry payload returned by a case.
#[allow(dead_code)]
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct RunOut {
    pub parity: Option<String>,
    /// Optional single-line pre-serialized JSON object string for `extra_info`.
    pub extra_info_json: Option<String>,
    /// Optional single-line pre-serialized JSON object string for non-gating `diagnostics`.
    pub diagnostics_json: Option<String>,
}

#[allow(dead_code)]
impl RunOut {
    #[must_use]
    pub fn parity(s: impl Into<String>) -> Self {
        Self {
            parity: Some(s.into()),
            extra_info_json: None,
            diagnostics_json: None,
        }
    }

    #[must_use]
    pub fn with_diagnostics_json(mut self, json_obj: impl Into<String>) -> Self {
        self.diagnostics_json = Some(json_obj.into());
        self
    }

    #[must_use]
    pub fn with_extra_info_json(mut self, json_obj: impl Into<String>) -> Self {
        self.extra_info_json = Some(json_obj.into());
        self
    }
}

/// Explicitly timed case result returned by [`Suite::case_timed`].
#[allow(dead_code)]
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct TimedOut {
    pub total_ns: u64,
    pub out: RunOut,
}

#[allow(dead_code)]
impl TimedOut {
    #[must_use]
    pub const fn new(total_ns: u64, out: RunOut) -> Self {
        Self { total_ns, out }
    }
}

/// Per-iteration timed-section controller passed to [`RunCtx::measure_scoped`] and friends.
#[allow(dead_code)]
pub struct ScopeTimer<'a> {
    elapsed_ns: u64,
    bracket_ns: u64,
    calls: u64,
    bracket_timing: bool,
    _marker: std::marker::PhantomData<&'a mut ()>,
}

impl fmt::Debug for ScopeTimer<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScopeTimer")
            .field("elapsed_ns", &self.elapsed_ns)
            .field("bracket_ns", &self.bracket_ns)
            .field("calls", &self.calls)
            .field("bracket_timing", &self.bracket_timing)
            .finish()
    }
}

#[allow(dead_code)]
impl ScopeTimer<'_> {
    const fn new(bracket_timing: bool) -> Self {
        Self {
            elapsed_ns: 0,
            bracket_ns: 0,
            calls: 0,
            bracket_timing,
            _marker: std::marker::PhantomData,
        }
    }

    /// Times `work` with `black_box`, accumulating elapsed nanoseconds into this iteration's
    /// timed total and bracketing `[READY, DONE]` on `MEL_TIMING_FD` during live profiling.
    pub fn time<R, F>(&mut self, work: F) -> R
    where
        F: FnOnce() -> R,
    {
        let (guard, begin_ns) = if self.bracket_timing {
            let b0 = Instant::now();
            let g = TimingWindowGuard::begin_if(true);
            (g, duration_to_u64_ns(b0.elapsed()))
        } else {
            (TimingWindowGuard::begin_if(false), 0)
        };
        let t0 = Instant::now();
        let val = black_box(work());
        let dt = duration_to_u64_ns(t0.elapsed());
        let end_ns = if self.bracket_timing {
            let e0 = Instant::now();
            guard.end();
            duration_to_u64_ns(e0.elapsed())
        } else {
            guard.end();
            0
        };
        self.elapsed_ns = self.elapsed_ns.saturating_add(dt);
        self.bracket_ns = self
            .bracket_ns
            .saturating_add(begin_ns)
            .saturating_add(end_ns);
        self.calls = self.calls.saturating_add(1);
        val
    }

    /// Fallible variant of [`ScopeTimer::time`].
    ///
    /// # Errors
    /// Propagates any error returned by `work` after closing the active timing window.
    pub fn time_try<R, E, F>(&mut self, work: F) -> Result<R, E>
    where
        F: FnOnce() -> Result<R, E>,
    {
        self.time(work)
    }
}

/// Per-command context passed to [`Suite::case_timed`] callbacks.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunCtx<'a> {
    pub id: &'a str,
    pub iters: u64,
    pub phase: Phase,
    pub round: Option<u64>,
}

#[allow(dead_code)]
impl RunCtx<'_> {
    fn timing_armed(&self) -> bool {
        self.phase == Phase::Measure && is_timing_armed()
    }

    /// Times `self.iters` contiguous calls to `work` with `black_box`.
    ///
    /// Returns [`TimedOut::default()`] without calling `work` when `self.iters == 0`.
    #[must_use]
    pub fn measure<F>(&self, work: F) -> TimedOut
    where
        F: FnMut(u64) -> RunOut,
    {
        self.measure_then(work, std::convert::identity)
    }

    /// Times `self.iters` contiguous fallible calls to `work` with `black_box`.
    ///
    /// Returns `Ok(TimedOut::default())` without calling `work` when `self.iters == 0`.
    ///
    /// # Errors
    /// Propagates the first error returned by `work`.
    pub fn measure_try<E, F>(&self, work: F) -> Result<TimedOut, E>
    where
        F: FnMut(u64) -> Result<RunOut, E>,
    {
        self.measure_try_then(work, std::convert::identity)
    }

    /// Times `self.iters` contiguous calls to `work` with `black_box`, then invokes `finish` once
    /// with the final iteration's output strictly outside the timer.
    ///
    /// Returns [`TimedOut::default()`] without calling `work` or `finish` when `self.iters == 0`.
    #[must_use]
    pub fn measure_then<T, Work, Finish>(&self, mut work: Work, finish: Finish) -> TimedOut
    where
        Work: FnMut(u64) -> T,
        Finish: FnOnce(T) -> RunOut,
    {
        match self.measure_try_then::<T, Infallible, _, _>(|i| Ok(work(i)), finish) {
            Ok(res) => res,
            Err(never) => match never {},
        }
    }

    /// Times `self.iters` contiguous fallible calls to `work` with `black_box`, then invokes
    /// `finish` once with the final iteration's output strictly outside the timer.
    ///
    /// Returns `Ok(TimedOut::default())` without calling `work` or `finish` when `self.iters == 0`.
    ///
    /// # Errors
    /// Propagates the first error returned by `work`.
    pub fn measure_try_then<T, E, Work, Finish>(
        &self,
        mut work: Work,
        finish: Finish,
    ) -> Result<TimedOut, E>
    where
        Work: FnMut(u64) -> Result<T, E>,
        Finish: FnOnce(T) -> RunOut,
    {
        if self.iters == 0 {
            return Ok(TimedOut::default());
        }
        let mut last: Option<T> = None;
        let guard = TimingWindowGuard::begin_if(self.timing_armed());
        let t0 = Instant::now();
        for iter_idx in 0..self.iters {
            last = Some(black_box(work(black_box(iter_idx))?));
        }
        let total_ns = duration_to_u64_ns(t0.elapsed());
        guard.end();
        let out = last.map_or_else(RunOut::default, finish);
        Ok(TimedOut::new(total_ns, out))
    }

    /// Runs untimed `prep(iter_idx)` before each iteration, times only `work(&mut state)`, and
    /// drops both `state` and any prior [`RunOut`] strictly outside the timer.
    ///
    /// Returns [`TimedOut::default()`] without calling `prep` or `work` when `self.iters == 0`.
    #[must_use]
    pub fn measure_each<S, Prep, Work>(&self, prep: Prep, work: Work) -> TimedOut
    where
        Prep: FnMut(u64) -> S,
        Work: FnMut(&mut S) -> RunOut,
    {
        self.measure_each_then(prep, work, std::convert::identity)
    }

    /// Runs untimed fallible `prep(iter_idx)` before each iteration, times only `work(&mut state)`,
    /// and drops both `state` and any prior [`RunOut`] strictly outside the timer.
    ///
    /// Returns `Ok(TimedOut::default())` without calling `prep` or `work` when `self.iters == 0`.
    ///
    /// # Errors
    /// Propagates the first error returned by `prep` or `work`.
    pub fn measure_each_try<S, E, Prep, Work>(&self, prep: Prep, work: Work) -> Result<TimedOut, E>
    where
        Prep: FnMut(u64) -> Result<S, E>,
        Work: FnMut(&mut S) -> Result<RunOut, E>,
    {
        self.measure_each_try_then(prep, work, std::convert::identity)
    }

    /// Runs untimed `prep(iter_idx)` before each iteration, times only `work(&mut state)`, drops
    /// `state` and any prior `T` strictly outside the timer, and invokes `finish` once with the
    /// final iteration's output strictly outside the timer.
    ///
    /// Returns [`TimedOut::default()`] without calling `prep`, `work`, or `finish` when
    /// `self.iters == 0`.
    #[must_use]
    pub fn measure_each_then<S, T, Prep, Work, Finish>(
        &self,
        mut prep: Prep,
        mut work: Work,
        finish: Finish,
    ) -> TimedOut
    where
        Prep: FnMut(u64) -> S,
        Work: FnMut(&mut S) -> T,
        Finish: FnOnce(T) -> RunOut,
    {
        match self.measure_each_try_then::<S, T, Infallible, _, _, _>(
            |i| Ok(prep(i)),
            |s| Ok(work(s)),
            finish,
        ) {
            Ok(res) => res,
            Err(never) => match never {},
        }
    }

    /// Runs untimed fallible `prep(iter_idx)` before each iteration, times only `work(&mut state)`,
    /// drops both `state` and any prior `T` strictly outside the timer, and invokes `finish` once
    /// with the final iteration's output strictly outside the timer.
    ///
    /// Returns `Ok(TimedOut::default())` without calling `prep`, `work`, or `finish` when
    /// `self.iters == 0`.
    ///
    /// # Errors
    /// Propagates the first error returned by `prep` or `work`.
    pub fn measure_each_try_then<S, T, E, Prep, Work, Finish>(
        &self,
        mut prep: Prep,
        mut work: Work,
        finish: Finish,
    ) -> Result<TimedOut, E>
    where
        Prep: FnMut(u64) -> Result<S, E>,
        Work: FnMut(&mut S) -> Result<T, E>,
        Finish: FnOnce(T) -> RunOut,
    {
        if self.iters == 0 {
            return Ok(TimedOut::default());
        }
        let mut total_ns: u64 = 0;
        let mut last: Option<T> = None;
        if self.timing_armed() {
            let p0 = Instant::now();
            let mut state0 = black_box(prep(black_box(0))?);
            let prep0_ns = duration_to_u64_ns(p0.elapsed());
            let guard0 = TimingWindowGuard::begin_if(true);
            let t0 = Instant::now();
            let out0 = black_box(work(black_box(&mut state0))?);
            let work0_ns = duration_to_u64_ns(t0.elapsed());
            guard0.end();
            last = Some(out0);
            let d0 = Instant::now();
            drop(black_box(state0));
            let drop0_ns = duration_to_u64_ns(d0.elapsed());
            total_ns = total_ns.saturating_add(work0_ns);

            if self.iters > 1 {
                let untimed0_ns = prep0_ns.saturating_add(drop0_ns);
                if should_bracket_per_iter(self.iters, work0_ns, untimed0_ns) {
                    for iter_idx in 1..self.iters {
                        let mut state = black_box(prep(black_box(iter_idx))?);
                        let guard = TimingWindowGuard::begin_if(true);
                        let ti = Instant::now();
                        let out = black_box(work(black_box(&mut state))?);
                        let dt = duration_to_u64_ns(ti.elapsed());
                        guard.end();
                        total_ns = total_ns.saturating_add(dt);
                        last = Some(out);
                        drop(black_box(state));
                    }
                } else {
                    let span_guard = TimingWindowGuard::begin_if(true);
                    for iter_idx in 1..self.iters {
                        let mut state = black_box(prep(black_box(iter_idx))?);
                        let ti = Instant::now();
                        let out = black_box(work(black_box(&mut state))?);
                        total_ns = total_ns.saturating_add(duration_to_u64_ns(ti.elapsed()));
                        last = Some(out);
                        drop(black_box(state));
                    }
                    span_guard.end();
                }
            }
        } else {
            for iter_idx in 0..self.iters {
                let mut state = black_box(prep(black_box(iter_idx))?);
                let t0 = Instant::now();
                let out = black_box(work(black_box(&mut state))?);
                total_ns = total_ns.saturating_add(duration_to_u64_ns(t0.elapsed()));
                last = Some(out);
                drop(black_box(state));
            }
        }
        let out = last.map_or_else(RunOut::default, finish);
        Ok(TimedOut::new(total_ns, out))
    }

    /// Runs `work(iter_idx, &mut timer)` per iteration, timing only sections bracketed by
    /// [`ScopeTimer::time`] / [`ScopeTimer::time_try`].
    ///
    /// Returns [`TimedOut::default()`] without calling `work` when `self.iters == 0`.
    ///
    /// # Panics
    /// Panics if an iteration returns normally without calling [`ScopeTimer::time`] or
    /// [`ScopeTimer::time_try`] at least once.
    #[must_use]
    pub fn measure_scoped<F>(&self, work: F) -> TimedOut
    where
        F: FnMut(u64, &mut ScopeTimer<'_>) -> RunOut,
    {
        self.measure_scoped_then(work, std::convert::identity)
    }

    /// Fallible variant of [`RunCtx::measure_scoped`].
    ///
    /// # Errors
    /// Propagates the first error returned by `work`.
    ///
    /// # Panics
    /// Panics if an iteration returns `Ok(_)` without calling [`ScopeTimer::time`] or
    /// [`ScopeTimer::time_try`] at least once.
    pub fn measure_scoped_try<E, F>(&self, work: F) -> Result<TimedOut, E>
    where
        F: FnMut(u64, &mut ScopeTimer<'_>) -> Result<RunOut, E>,
    {
        self.measure_scoped_try_then(work, std::convert::identity)
    }

    /// Runs `work(iter_idx, &mut timer)` per iteration (timing only `timer.time(...)` sections),
    /// then invokes `finish` once with the final iteration's output strictly outside the timer.
    ///
    /// Returns [`TimedOut::default()`] without calling `work` or `finish` when `self.iters == 0`.
    ///
    /// # Panics
    /// Panics if an iteration returns normally without calling [`ScopeTimer::time`] or
    /// [`ScopeTimer::time_try`] at least once.
    #[must_use]
    pub fn measure_scoped_then<T, Work, Finish>(&self, mut work: Work, finish: Finish) -> TimedOut
    where
        Work: FnMut(u64, &mut ScopeTimer<'_>) -> T,
        Finish: FnOnce(T) -> RunOut,
    {
        match self.measure_scoped_try_then::<T, Infallible, _, _>(|i, t| Ok(work(i, t)), finish) {
            Ok(res) => res,
            Err(never) => match never {},
        }
    }

    /// Fallible variant of [`RunCtx::measure_scoped_then`].
    ///
    /// # Errors
    /// Propagates the first error returned by `work`.
    ///
    /// # Panics
    /// Panics if an iteration returns `Ok(_)` without calling [`ScopeTimer::time`] or
    /// [`ScopeTimer::time_try`] at least once.
    pub fn measure_scoped_try_then<T, E, Work, Finish>(
        &self,
        mut work: Work,
        finish: Finish,
    ) -> Result<TimedOut, E>
    where
        Work: FnMut(u64, &mut ScopeTimer<'_>) -> Result<T, E>,
        Finish: FnOnce(T) -> RunOut,
    {
        if self.iters == 0 {
            return Ok(TimedOut::default());
        }
        let mut total_ns: u64 = 0;
        let mut last: Option<T> = None;
        if self.timing_armed() {
            let s0 = Instant::now();
            let mut timer0 = ScopeTimer::new(true);
            let out0 = black_box(work(black_box(0), &mut timer0)?);
            assert!(
                timer0.calls > 0,
                "measure_scoped iteration completed without calling timer.time()"
            );
            let work0_ns = timer0.elapsed_ns;
            let bracket0_ns = timer0.bracket_ns;
            last = Some(out0);
            let iter0_ns = duration_to_u64_ns(s0.elapsed());
            total_ns = total_ns.saturating_add(work0_ns);

            if self.iters > 1 {
                let untimed0_ns = iter0_ns.saturating_sub(work0_ns.saturating_add(bracket0_ns));
                if should_bracket_per_iter(self.iters, work0_ns, untimed0_ns) {
                    for iter_idx in 1..self.iters {
                        let mut timer = ScopeTimer::new(true);
                        let out = black_box(work(black_box(iter_idx), &mut timer)?);
                        assert!(
                            timer.calls > 0,
                            "measure_scoped iteration completed without calling timer.time()"
                        );
                        total_ns = total_ns.saturating_add(timer.elapsed_ns);
                        last = Some(out);
                    }
                } else {
                    let span_guard = TimingWindowGuard::begin_if(true);
                    for iter_idx in 1..self.iters {
                        let mut timer = ScopeTimer::new(false);
                        let out = black_box(work(black_box(iter_idx), &mut timer)?);
                        assert!(
                            timer.calls > 0,
                            "measure_scoped iteration completed without calling timer.time()"
                        );
                        total_ns = total_ns.saturating_add(timer.elapsed_ns);
                        last = Some(out);
                    }
                    span_guard.end();
                }
            }
        } else {
            for iter_idx in 0..self.iters {
                let mut timer = ScopeTimer::new(false);
                let out = black_box(work(black_box(iter_idx), &mut timer)?);
                assert!(
                    timer.calls > 0,
                    "measure_scoped iteration completed without calling timer.time()"
                );
                total_ns = total_ns.saturating_add(timer.elapsed_ns);
                last = Some(out);
            }
        }
        let out = last.map_or_else(RunOut::default, finish);
        Ok(TimedOut::new(total_ns, out))
    }
}

type CaseFn = Box<dyn FnMut(&RunCtx<'_>) -> Result<TimedOut, String>>;

struct CaseEntry {
    id: String,
    group: String,
    skipped: Option<String>,
    opts: CaseOpts,
    func: Option<CaseFn>,
}

/// Composable Worker Protocol v1 benchmark suite builder.
#[allow(dead_code)]
#[derive(Default)]
pub struct Suite {
    runtime: RuntimeOpts,
    cases: Vec<CaseEntry>,
    seen: HashSet<String>,
}

impl fmt::Debug for Suite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let case_ids: Vec<&str> = self.cases.iter().map(|entry| entry.id.as_str()).collect();
        f.debug_struct("Suite")
            .field("runtime", &self.runtime)
            .field("cases", &case_ids)
            .finish_non_exhaustive()
    }
}

impl Suite {
    #[allow(dead_code)]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Configures optional runtime hints reported in the `init` reply.
    #[allow(dead_code)]
    pub const fn set_runtime(&mut self, runtime: RuntimeOpts) -> &mut Self {
        self.runtime = runtime;
        self
    }

    /// Registers an infallible synchronous benchmark case.
    #[allow(dead_code)]
    pub fn case<F>(&mut self, id: impl Into<String>, opts: CaseOpts, mut func: F)
    where
        F: FnMut() -> RunOut + 'static,
    {
        self.case_timed::<Infallible, _>(id, opts, move |ctx| Ok(ctx.measure(|_| func())));
    }

    /// Registers a fallible synchronous benchmark case. Errors are reported cleanly via JSONL.
    #[allow(dead_code)]
    pub fn case_try<E, F>(&mut self, id: impl Into<String>, opts: CaseOpts, mut func: F)
    where
        E: Display,
        F: FnMut() -> Result<RunOut, E> + 'static,
    {
        self.case_timed(id, opts, move |ctx| ctx.measure_try(|_| func()));
    }

    /// Registers a case with explicit per-round / per-iteration timing control via [`RunCtx`].
    #[allow(dead_code)]
    pub fn case_timed<E, F>(&mut self, id: impl Into<String>, opts: CaseOpts, mut func: F)
    where
        E: Display,
        F: FnMut(&RunCtx<'_>) -> Result<TimedOut, E> + 'static,
    {
        let boxed: CaseFn = Box::new(move |ctx| func(ctx).map_err(|err| err.to_string()));
        self.push_entry(id.into(), opts, None, Some(boxed));
    }

    /// Registers metadata for a case without a runnable body (for fast `init.is_list()` discovery).
    #[allow(dead_code)]
    pub fn case_meta(&mut self, id: impl Into<String>, opts: CaseOpts) {
        self.push_entry(id.into(), opts, None, None);
    }

    /// Registers a skipped case with an explanatory reason.
    #[allow(dead_code)]
    pub fn skip(&mut self, id: impl Into<String>, reason: impl Into<String>, opts: CaseOpts) {
        let reason_str = reason.into();
        let trimmed = reason_str.trim();
        let reason_final = if trimmed.is_empty() {
            "skipped".to_owned()
        } else {
            trimmed.to_owned()
        };
        self.push_entry(id.into(), opts, Some(reason_final), None);
    }

    fn push_entry(
        &mut self,
        id: String,
        opts: CaseOpts,
        skipped: Option<String>,
        func: Option<CaseFn>,
    ) {
        assert!(!id.trim().is_empty(), "suite case id must be non-blank");
        assert!(
            self.seen.insert(id.clone()),
            "{}",
            format_args!("duplicate suite case id: {id}")
        );
        let group = opts
            .group
            .as_deref()
            .map(str::trim)
            .filter(|g| !g.is_empty())
            .map_or_else(|| default_group(&id), str::to_owned);
        self.cases.push(CaseEntry {
            id,
            group,
            skipped,
            opts,
            func,
        });
    }

    /// Runs the Worker Protocol v1 loop against arbitrary `reader` and `writer` streams (with
    /// `MEL_TIMING_FD` disabled). Useful for deterministic in-process testing.
    ///
    /// # Examples
    /// ```
    /// use std::io::Cursor;
    /// use mel_suite::{CaseOpts, RunOut, Suite};
    ///
    /// let mut suite = Suite::new();
    /// suite.case("add", CaseOpts::default(), || RunOut::parity("42"));
    ///
    /// let req = "{\"cmd\":\"init\",\"mode\":\"bench\"}\n\
    ///            {\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"measure\"}\n\
    ///            {\"cmd\":\"quit\"}\n";
    /// let mut reply = Vec::new();
    /// suite.run_io(Cursor::new(req.as_bytes()), &mut reply).unwrap();
    /// let text = String::from_utf8(reply).unwrap();
    /// assert!(text.contains("\"parity\":\"42\""));
    /// ```
    ///
    /// # Errors
    /// Returns an error if stream I/O fails, a request violates Worker Protocol v1, or a
    /// benchmark case fails.
    #[allow(dead_code)]
    pub fn run_io<R: BufRead, W: Write>(self, reader: R, writer: W) -> Result<(), String> {
        drive_worker_io(reader, writer, TimingFd::disabled(), |_| Ok(self))
    }

    /// Runs the Worker Protocol v1 loop, returning a descriptive error instead of panicking.
    ///
    /// # Errors
    /// Returns an error if stdin/stdout I/O fails, a request violates Worker Protocol v1, or a
    /// benchmark case fails.
    #[allow(dead_code)]
    pub fn run_main_result(self) -> Result<(), String> {
        let stdin = io::stdin();
        let stdout = io::stdout();
        drive_worker_io(stdin.lock(), stdout.lock(), TimingFd::from_env(), |_| {
            Ok(self)
        })
    }

    /// Runs the Worker Protocol v1 loop, exiting with status 1 on protocol or case errors.
    #[allow(dead_code)]
    pub fn run_main(self) {
        if let Err(err) = self.run_main_result() {
            eprintln!("mel_suite error: {err}");
            std::process::exit(1);
        }
    }
}

/// Runs a Worker Protocol v1 session with lazy registration after reading Melpomene's `init`
/// request (`mode`, `filter`, `jit`, `seed`), so `--list` and filtered runs skip expensive setup.
///
/// # Errors
/// Returns an error if `setup` fails, stdin/stdout I/O fails, a request violates Worker Protocol
/// v1, or a benchmark case fails.
#[allow(dead_code)]
pub fn run_with<E, F>(setup: F) -> Result<(), String>
where
    E: Display,
    F: FnOnce(&InitCtx, &mut Suite) -> Result<(), E>,
{
    let stdin = io::stdin();
    let stdout = io::stdout();
    drive_worker_io(stdin.lock(), stdout.lock(), TimingFd::from_env(), |init| {
        let mut suite = Suite::new();
        setup(init, &mut suite).map_err(|err| err.to_string())?;
        Ok(suite)
    })
}

/// Runs a Worker Protocol v1 session with lazy registration against arbitrary `reader` and
/// `writer` streams (with `MEL_TIMING_FD` disabled). Useful for deterministic in-process testing.
///
/// # Errors
/// Returns an error if `setup` fails, stream I/O fails, a request violates Worker Protocol v1,
/// or a benchmark case fails.
#[allow(dead_code)]
pub fn run_with_io<R, W, E, F>(reader: R, writer: W, setup: F) -> Result<(), String>
where
    R: BufRead,
    W: Write,
    E: Display,
    F: FnOnce(&InitCtx, &mut Suite) -> Result<(), E>,
{
    drive_worker_io(reader, writer, TimingFd::disabled(), |init| {
        let mut suite = Suite::new();
        setup(init, &mut suite).map_err(|err| err.to_string())?;
        Ok(suite)
    })
}

#[allow(dead_code)]
fn contains_ignore_ascii_case(haystack: &str, needle: &str) -> bool {
    let needle = needle.as_bytes();
    needle.is_empty()
        || haystack
            .as_bytes()
            .windows(needle.len())
            .any(|w| w.eq_ignore_ascii_case(needle))
}

/// Matches `target` against Melpomene's case-insensitive filter syntax (comma-separated OR
/// clauses, `+`-separated AND terms within a clause, leading `!` NOT exclusions).
#[allow(dead_code)]
#[must_use]
pub fn matches_filter(pattern: &str, target: &str) -> bool {
    let mut has_pos = false;
    let mut pos_matched = false;
    for raw_part in pattern.split(',') {
        let part = raw_part.trim();
        if part.is_empty() {
            continue;
        }
        if let Some(rest) = part.strip_prefix('!') {
            let term = rest.trim();
            if !term.is_empty() && contains_ignore_ascii_case(target, term) {
                return false;
            }
        } else {
            let mut terms = part.split('+').map(str::trim).filter(|t| !t.is_empty());
            if let Some(first) = terms.next() {
                has_pos = true;
                if !pos_matched
                    && contains_ignore_ascii_case(target, first)
                    && terms.all(|term| contains_ignore_ascii_case(target, term))
                {
                    pos_matched = true;
                }
            }
        }
    }
    !has_pos || pos_matched
}

fn drive_worker_io<R, W, F>(
    reader: R,
    writer: W,
    timing_fd: TimingFd,
    on_init: F,
) -> Result<(), String>
where
    R: BufRead,
    W: Write,
    F: FnOnce(&InitCtx) -> Result<Suite, String>,
{
    let _slot_guard = ActiveTimingSlotGuard::install(timing_fd);
    let mut out = io::BufWriter::new(writer);
    let mut suite: Option<Suite> = None;
    let mut on_init = Some(on_init);

    for raw_line in reader.lines() {
        let line = raw_line.map_err(|err| format!("worker read error: {err}"))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !validate_json_object(trimmed) {
            let err = "malformed JSON request".to_owned();
            let _ = write_error_reply(&mut out, &err);
            return Err(err);
        }
        match extract_json_str(trimmed, "cmd").as_deref() {
            Some("init") => {
                let init_ctx = parse_init_ctx(trimmed);
                let init_res = on_init
                    .take()
                    .ok_or_else(|| "duplicate init command".to_owned())
                    .and_then(|init_fn| init_fn(&init_ctx))
                    .and_then(|built| format_init_reply(&built).map(|reply| (built, reply)));
                match init_res {
                    Ok((built, reply)) => {
                        write_reply(&mut out, &reply)?;
                        suite = Some(built);
                    }
                    Err(err) => {
                        let _ = write_error_reply(&mut out, &err);
                        return Err(err);
                    }
                }
            }
            Some("run") => {
                let Some(active_suite) = suite.as_mut() else {
                    let err = "received 'run' before 'init'".to_owned();
                    let _ = write_error_reply(&mut out, &err);
                    return Err(err);
                };
                match handle_run(trimmed, active_suite) {
                    Ok(reply) => write_reply(&mut out, &reply)?,
                    Err(err) => {
                        let _ = write_error_reply(&mut out, &err);
                        return Err(err);
                    }
                }
            }
            Some("quit") => {
                close_active_timing();
                return Ok(());
            }
            other => {
                let err = format!("unknown worker command: {other:?}");
                let _ = write_error_reply(&mut out, &err);
                return Err(err);
            }
        }
    }
    close_active_timing();
    Ok(())
}

fn parse_init_ctx(line: &str) -> InitCtx {
    let mode = InitMode::from_wire(extract_json_str(line, "mode").as_deref());
    let filter = extract_json_str(line, "filter").filter(|s| !s.trim().is_empty());
    let jit = extract_json_bool(line, "jit").unwrap_or(false);
    let seed: u32 = extract_json_u64(line, "seed")
        .and_then(|v| std::convert::TryFrom::try_from(v).ok())
        .unwrap_or(1);
    InitCtx {
        mode,
        filter,
        jit,
        seed,
    }
}

fn format_init_reply(suite: &Suite) -> Result<String, String> {
    format_init_reply_with_caps(suite, supports_timing_fd())
}

fn format_init_reply_with_caps(suite: &Suite, advertise_timing_fd: bool) -> Result<String, String> {
    let mut buf = format!("{{\"protocol\":{PROTOCOL_VERSION},\"cases\":[");
    for (idx, entry) in suite.cases.iter().enumerate() {
        if idx > 0 {
            buf.push(',');
        }
        buf.push_str("{\"id\":");
        push_json_str(&mut buf, &entry.id);
        buf.push_str(",\"group\":");
        push_json_str(&mut buf, &entry.group);
        if let Some(reason) = &entry.skipped {
            buf.push_str(",\"skipped\":");
            push_json_str(&mut buf, reason);
        }
        append_case_opts_json(&mut buf, &entry.opts)?;
        buf.push('}');
    }
    buf.push(']');
    if advertise_timing_fd {
        buf.push_str(",\"capabilities\":[\"timing_fd\"]");
    }
    if !suite.runtime.is_empty() {
        append_runtime_opts_json(&mut buf, suite.runtime);
    }
    buf.push_str("}\n");
    Ok(buf)
}

fn append_case_opts_json(buf: &mut String, opts: &CaseOpts) -> Result<(), String> {
    if opts.cold {
        buf.push_str(",\"cold\":true");
    }
    push_opt_u64(buf, "iters", opts.iters);
    push_opt_u64(buf, "min_iters", opts.min_iters);
    push_opt_u64(buf, "max_iters", opts.max_iters);
    push_opt_u64(buf, "warmup_iters", opts.warmup_iters);
    push_opt_u64(buf, "max_warmup_ms", opts.max_warmup_ms);
    push_opt_u64(buf, "rounds", opts.rounds);
    push_opt_u64(buf, "target_ms", opts.target_ms);
    if let Some(ei) = &opts.extra_info_json {
        let clean = validate_raw_json_obj("extra_info", ei, None)?;
        buf.push_str(",\"extra_info\":");
        buf.push_str(clean);
    }
    if let Some(diag) = &opts.diagnostics_json {
        let clean = validate_raw_json_obj("diagnostics", diag, Some(MAX_DIAGNOSTICS_BYTES))?;
        buf.push_str(",\"diagnostics\":");
        buf.push_str(clean);
    }
    Ok(())
}

fn append_runtime_opts_json(buf: &mut String, rt: RuntimeOpts) {
    buf.push_str(",\"runtime\":{");
    let mut first = true;
    push_obj_opt(buf, &mut first, "jit", rt.jit);
    push_obj_opt(buf, &mut first, "jit_min_iters", rt.jit_min_iters);
    push_obj_opt(buf, &mut first, "jit_loop_iters", rt.jit_loop_iters);
    push_obj_opt(buf, &mut first, "min_warm_iters", rt.min_warm_iters);
    push_obj_opt(buf, &mut first, "min_warm_ms", rt.min_warm_ms);
    buf.push('}');
}

fn handle_run(line: &str, suite: &mut Suite) -> Result<String, String> {
    let idx_u64 = extract_json_u64(line, "idx").ok_or_else(|| "missing idx".to_owned())?;
    let idx: usize = std::convert::TryFrom::try_from(idx_u64)
        .map_err(|_| format!("case idx out of range: {idx_u64}"))?;
    let iters = extract_json_u64(line, "iters").ok_or_else(|| "missing iters".to_owned())?;
    if iters < 1 {
        return Err(format!("invalid iters: {iters}"));
    }
    let phase = Phase::from_wire(extract_json_str(line, "phase").as_deref());
    let round = extract_json_u64(line, "round");

    let entry = suite
        .cases
        .get_mut(idx)
        .ok_or_else(|| format!("case idx out of range: {idx}"))?;
    let case_id = entry.id.as_str();
    let func = entry
        .func
        .as_mut()
        .ok_or_else(|| format!("cannot run skipped or metadata-only case '{case_id}'"))?;

    let armed_guard = RunTimingArmGuard::arm_if(phase == Phase::Measure);
    let ctx = RunCtx {
        id: case_id,
        iters,
        phase,
        round,
    };
    let timed = func(&ctx)?;
    drop(armed_guard);
    format_run_reply(iters, &timed, entry.opts.extra_info_json.as_deref())
}

fn format_run_reply(
    iters: u64,
    timed: &TimedOut,
    default_extra_info: Option<&str>,
) -> Result<String, String> {
    let mut buf = format!("{{\"iters\":{iters},\"total_ns\":{}", timed.total_ns);
    if let Some(parity) = &timed.out.parity {
        buf.push_str(",\"parity\":");
        push_json_str(&mut buf, parity);
    }
    if let Some(ei) = timed.out.extra_info_json.as_deref().or(default_extra_info) {
        let clean = validate_raw_json_obj("extra_info", ei, None)?;
        buf.push_str(",\"extra_info\":");
        buf.push_str(clean);
    }
    if let Some(diag) = &timed.out.diagnostics_json {
        let clean = validate_raw_json_obj("diagnostics", diag, Some(MAX_DIAGNOSTICS_BYTES))?;
        buf.push_str(",\"diagnostics\":");
        buf.push_str(clean);
    }
    buf.push_str("}\n");
    Ok(buf)
}

fn write_reply(out: &mut impl Write, payload: &str) -> Result<(), String> {
    out.write_all(payload.as_bytes())
        .and_then(|()| out.flush())
        .map_err(|err| format!("worker write error: {err}"))
}

fn write_error_reply(out: &mut impl Write, message: &str) -> Result<(), String> {
    let mut buf = String::from("{\"ok\":false,\"error\":");
    push_json_str(&mut buf, message);
    buf.push_str("}\n");
    write_reply(out, &buf)
}

#[allow(dead_code)]
fn duration_to_u64_ns(dur: Duration) -> u64 {
    std::convert::TryFrom::try_from(dur.as_nanos()).unwrap_or(u64::MAX)
}

fn default_group(id: &str) -> String {
    let mut best = id.len();
    for sep in &["[", "::"] {
        if let Some(pos) = id.find(sep).filter(|&p| p > 0 && p < best) {
            best = pos;
        }
    }
    id[..best].to_owned()
}

fn validate_raw_json_obj<'a>(
    field: &str,
    raw: &'a str,
    max_bytes: Option<usize>,
) -> Result<&'a str, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(format!("{field} JSON must be non-empty"));
    }
    if trimmed.contains('\n') || trimmed.contains('\r') {
        return Err(format!("{field} JSON must be single-line (no newlines)"));
    }
    if let Some(limit) = max_bytes.filter(|&limit| trimmed.len() > limit) {
        return Err(format!(
            "{field} JSON exceeds maximum size of {limit} bytes (got {})",
            trimmed.len()
        ));
    }
    if !validate_json_object(trimmed) {
        return Err(format!("{field} must be a valid JSON object"));
    }
    Ok(trimmed)
}

fn push_opt_u64(buf: &mut String, key: &str, val: Option<u64>) {
    if let Some(v) = val {
        let _ = write!(buf, ",\"{key}\":{v}");
    }
}

fn push_obj_opt<T: Display>(buf: &mut String, first: &mut bool, key: &str, val: Option<T>) {
    if let Some(v) = val {
        if !*first {
            buf.push(',');
        }
        let _ = write!(buf, "\"{key}\":{v}");
        *first = false;
    }
}

fn push_json_str(buf: &mut String, s: &str) {
    buf.push('"');
    for ch in s.chars() {
        match ch {
            '"' => buf.push_str("\\\""),
            '\\' => buf.push_str("\\\\"),
            '\n' => buf.push_str("\\n"),
            '\r' => buf.push_str("\\r"),
            '\t' => buf.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(buf, "\\u{:04x}", u32::from(c));
            }
            c => buf.push(c),
        }
    }
    buf.push('"');
}

thread_local! {
    static TIMING_ARMED: Cell<bool> = const { Cell::new(false) };
    static ACTIVE_TIMING: RefCell<Option<TimingFd>> = const { RefCell::new(None) };
}

#[allow(dead_code)]
fn is_timing_armed() -> bool {
    TIMING_ARMED.with(Cell::get)
}

#[allow(dead_code)]
fn begin_active_timing_window() -> bool {
    ACTIVE_TIMING.with(|slot| {
        slot.borrow_mut().as_mut().is_some_and(|tfd| {
            let opened = tfd.begin_window();
            if !tfd.is_enabled() {
                TIMING_ARMED.with(|armed| armed.set(false));
            }
            opened
        })
    })
}

fn end_active_timing_window() {
    ACTIVE_TIMING.with(|slot| {
        if let Some(tfd) = slot.borrow_mut().as_mut() {
            tfd.end_window();
            if !tfd.is_enabled() {
                TIMING_ARMED.with(|armed| armed.set(false));
            }
        }
    });
}

fn close_active_timing() {
    TIMING_ARMED.with(|armed| armed.set(false));
    ACTIVE_TIMING.with(|slot| {
        if let Some(tfd) = slot.borrow_mut().as_mut() {
            tfd.close();
        }
    });
}

struct ActiveTimingSlotGuard {
    prev_fd: Option<TimingFd>,
    prev_armed: bool,
}

impl ActiveTimingSlotGuard {
    fn install(tfd: TimingFd) -> Self {
        let prev_armed = TIMING_ARMED.with(|a| a.replace(false));
        let prev_fd = ACTIVE_TIMING.with(|slot| slot.borrow_mut().replace(tfd));
        Self {
            prev_fd,
            prev_armed,
        }
    }
}

impl Drop for ActiveTimingSlotGuard {
    fn drop(&mut self) {
        let current = ACTIVE_TIMING
            .with(|slot| std::mem::replace(&mut *slot.borrow_mut(), self.prev_fd.take()));
        drop(current);
        TIMING_ARMED.with(|a| a.set(self.prev_armed));
    }
}

struct RunTimingArmGuard {
    prev_armed: bool,
}

impl RunTimingArmGuard {
    fn arm_if(measure_phase: bool) -> Self {
        let can_arm = measure_phase
            && ACTIVE_TIMING.with(|slot| slot.borrow().as_ref().is_some_and(TimingFd::is_enabled));
        let prev_armed = TIMING_ARMED.with(|a| a.replace(can_arm));
        Self { prev_armed }
    }
}

impl Drop for RunTimingArmGuard {
    fn drop(&mut self) {
        end_active_timing_window();
        TIMING_ARMED.with(|a| a.set(self.prev_armed));
    }
}

#[allow(dead_code)]
struct TimingWindowGuard {
    active: bool,
}

#[allow(dead_code)]
impl TimingWindowGuard {
    fn begin_if(enabled: bool) -> Self {
        Self {
            active: enabled && begin_active_timing_window(),
        }
    }

    fn end(self) {
        drop(self);
    }
}

impl Drop for TimingWindowGuard {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            end_active_timing_window();
        }
    }
}

#[cfg(unix)]
const TIMING_FD_DIRS: &[&str] = &["/dev/fd", "/proc/self/fd"];

#[cfg(unix)]
fn has_timing_fd_dir(candidates: &[&str]) -> bool {
    candidates.iter().any(|dir| std::path::Path::new(dir).is_dir())
}

#[cfg(unix)]
fn supports_timing_fd() -> bool {
    has_timing_fd_dir(TIMING_FD_DIRS)
}

#[cfg(not(unix))]
const fn supports_timing_fd() -> bool {
    false
}

#[cfg(unix)]
fn parse_timing_fd_str(raw: &str) -> Option<u32> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    trimmed.parse::<u32>().ok().filter(|&v| v >= 3)
}

#[cfg(unix)]
fn open_timing_fd_file(fd_num: u32) -> Option<std::fs::File> {
    for dir in TIMING_FD_DIRS {
        let path = format!("{dir}/{fd_num}");
        if let Ok(file) = std::fs::OpenOptions::new().append(true).open(path) {
            return Some(file);
        }
    }
    None
}

struct TimingFd {
    #[cfg(unix)]
    file: Option<std::fs::File>,
    active_depth: usize,
}

impl TimingFd {
    const fn disabled() -> Self {
        Self {
            #[cfg(unix)]
            file: None,
            active_depth: 0,
        }
    }

    #[cfg(unix)]
    fn from_raw_fd_num(fd_num: u32) -> Self {
        if fd_num < 3 {
            return Self::disabled();
        }
        open_timing_fd_file(fd_num).map_or_else(Self::disabled, |opened| Self {
            file: Some(opened),
            active_depth: 0,
        })
    }

    #[cfg(unix)]
    fn from_env() -> Self {
        let Some(fd_num) = std::env::var("MEL_TIMING_FD")
            .ok()
            .and_then(|raw| parse_timing_fd_str(&raw))
        else {
            return Self::disabled();
        };
        Self::from_raw_fd_num(fd_num)
    }

    #[cfg(not(unix))]
    const fn from_env() -> Self {
        Self::disabled()
    }

    #[cfg(unix)]
    const fn is_enabled(&self) -> bool {
        self.file.is_some()
    }

    #[cfg(not(unix))]
    #[allow(clippy::unused_self)]
    const fn is_enabled(&self) -> bool {
        false
    }

    #[allow(dead_code)]
    fn begin_window(&mut self) -> bool {
        if !self.is_enabled() {
            return false;
        }
        if self.active_depth > 0 {
            self.active_depth += 1;
            return true;
        }
        if self.write_signal(b"READY\n") {
            self.active_depth = 1;
            true
        } else {
            false
        }
    }

    fn end_window(&mut self) {
        if self.active_depth == 0 {
            return;
        }
        self.active_depth -= 1;
        if self.active_depth == 0 && self.is_enabled() {
            let _ = self.write_signal(b"DONE\n");
        }
    }

    fn close(&mut self) {
        if self.active_depth > 0 {
            self.active_depth = 1;
            self.end_window();
        }
        #[cfg(unix)]
        {
            self.file = None;
        }
    }

    #[cfg(unix)]
    fn write_signal(&mut self, payload: &[u8]) -> bool {
        let Some(file) = self.file.as_mut() else {
            return false;
        };
        if file.write_all(payload).is_ok() && file.flush().is_ok() {
            true
        } else {
            self.file = None;
            false
        }
    }

    #[cfg(not(unix))]
    #[allow(clippy::unused_self)]
    const fn write_signal(&mut self, _payload: &[u8]) -> bool {
        false
    }
}

impl Drop for TimingFd {
    fn drop(&mut self) {
        self.close();
    }
}

fn parse_hex4(s: &str, start: usize) -> Option<u16> {
    let slice = s.get(start..start.checked_add(4)?)?;
    if !slice.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u16::from_str_radix(slice, 16).ok()
}

fn parse_json_string_at(s: &str, start: usize) -> Option<(String, usize)> {
    let b = s.as_bytes();
    if b.get(start) != Some(&b'"') {
        return None;
    }
    let mut out = String::new();
    let mut pos = start + 1;
    while pos < b.len() {
        let byte = b[pos];
        if byte == b'"' {
            return Some((out, pos + 1));
        }
        if byte == b'\\' {
            pos += 1;
            let esc = *b.get(pos)?;
            pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000c}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let code = parse_hex4(s, pos)?;
                    pos += 4;
                    if (0xD800..=0xDBFF).contains(&code) {
                        if b.get(pos) == Some(&b'\\') && b.get(pos + 1) == Some(&b'u') {
                            let lo = parse_hex4(s, pos + 2)?;
                            if (0xDC00..=0xDFFF).contains(&lo) {
                                pos += 6;
                                let cp = 0x10000
                                    + (u32::from(code - 0xD800) << 10)
                                    + u32::from(lo - 0xDC00);
                                out.push(char::from_u32(cp)?);
                                continue;
                            }
                        }
                        out.push('\u{FFFD}');
                    } else if (0xDC00..=0xDFFF).contains(&code) {
                        out.push('\u{FFFD}');
                    } else {
                        out.push(char::from_u32(u32::from(code))?);
                    }
                }
                _ => return None,
            }
        } else if byte < 0x20 {
            return None;
        } else {
            let ch = s[pos..].chars().next()?;
            out.push(ch);
            pos += ch.len_utf8();
        }
    }
    None
}

const fn skip_ws(s: &str, mut i: usize) -> usize {
    let b = s.as_bytes();
    while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
        i += 1;
    }
    i
}

fn is_json_delim(s: &str, idx: usize) -> bool {
    s.as_bytes()
        .get(idx)
        .is_none_or(|&b| matches!(b, b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n'))
}

fn skip_json_number(s: &str, start: usize) -> Option<usize> {
    let b = s.as_bytes();
    let mut i = start;
    if b.get(i) == Some(&b'-') {
        i += 1;
    }
    match *b.get(i)? {
        b'0' => i += 1,
        b'1'..=b'9' => {
            i += 1;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
        }
        _ => return None,
    }
    if b.get(i) == Some(&b'.') {
        i += 1;
        let frac_start = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        if i == frac_start {
            return None;
        }
    }
    if matches!(b.get(i), Some(&b'e' | &b'E')) {
        i += 1;
        if matches!(b.get(i), Some(&b'+' | &b'-')) {
            i += 1;
        }
        let exp_start = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        if i == exp_start {
            return None;
        }
    }
    is_json_delim(s, i).then_some(i)
}

fn skip_json_object(s: &str, start: usize, depth: usize) -> Option<usize> {
    let b = s.as_bytes();
    let mut i = skip_ws(s, start + 1);
    if b.get(i) == Some(&b'}') {
        return Some(i + 1);
    }
    loop {
        let (_, after_key) = parse_json_string_at(s, i)?;
        let colon = skip_ws(s, after_key);
        if b.get(colon) != Some(&b':') {
            return None;
        }
        let after_val = skip_json_value(s, colon + 1, depth + 1)?;
        i = skip_ws(s, after_val);
        match *b.get(i)? {
            b',' => i = skip_ws(s, i + 1),
            b'}' => return Some(i + 1),
            _ => return None,
        }
    }
}

fn skip_json_array(s: &str, start: usize, depth: usize) -> Option<usize> {
    let b = s.as_bytes();
    let mut i = skip_ws(s, start + 1);
    if b.get(i) == Some(&b']') {
        return Some(i + 1);
    }
    loop {
        let after_val = skip_json_value(s, i, depth + 1)?;
        i = skip_ws(s, after_val);
        match *b.get(i)? {
            b',' => i = skip_ws(s, i + 1),
            b']' => return Some(i + 1),
            _ => return None,
        }
    }
}

fn skip_json_value(s: &str, start: usize, depth: usize) -> Option<usize> {
    if depth > MAX_JSON_DEPTH {
        return None;
    }
    let i = skip_ws(s, start);
    let b = s.as_bytes();
    match *b.get(i)? {
        b'"' => parse_json_string_at(s, i).map(|(_, next)| next),
        b'{' => skip_json_object(s, i, depth),
        b'[' => skip_json_array(s, i, depth),
        b't' => (s[i..].starts_with("true") && is_json_delim(s, i + 4)).then_some(i + 4),
        b'f' => (s[i..].starts_with("false") && is_json_delim(s, i + 5)).then_some(i + 5),
        b'n' => (s[i..].starts_with("null") && is_json_delim(s, i + 4)).then_some(i + 4),
        b'-' | b'0'..=b'9' => skip_json_number(s, i),
        _ => None,
    }
}

fn validate_json_object(s: &str) -> bool {
    let i = skip_ws(s, 0);
    if s.as_bytes().get(i) != Some(&b'{') {
        return false;
    }
    skip_json_object(s, i, 0).is_some_and(|end| skip_ws(s, end) == s.len())
}

/// Top-level JSON object scanner that respects string literals and nested `{}`/`[]`.
fn find_json_field<'a>(line: &'a str, target_key: &str) -> Option<&'a str> {
    let mut i = skip_ws(line, 0);
    if line.as_bytes().get(i) != Some(&b'{') {
        return None;
    }
    i = skip_ws(line, i + 1);
    if line.as_bytes().get(i) == Some(&b'}') {
        return None;
    }
    while i < line.len() {
        let (key, after_key) = parse_json_string_at(line, i)?;
        let colon = skip_ws(line, after_key);
        if line.as_bytes().get(colon) != Some(&b':') {
            return None;
        }
        let val_start = skip_ws(line, colon + 1);
        if key == target_key {
            return Some(&line[val_start..]);
        }
        let after_val = skip_json_value(line, val_start, 1)?;
        i = skip_ws(line, after_val);
        if line.as_bytes().get(i) == Some(&b',') {
            i = skip_ws(line, i + 1);
        } else {
            return None;
        }
    }
    None
}

fn extract_json_str(line: &str, key: &str) -> Option<String> {
    let val = find_json_field(line, key)?;
    parse_json_string_at(val, 0).map(|(s, _)| s)
}

fn extract_json_u64(line: &str, key: &str) -> Option<u64> {
    let val = find_json_field(line, key)?;
    let end = val.bytes().take_while(u8::is_ascii_digit).count();
    if end == 0 || !is_json_delim(val, end) || (end > 1 && val.as_bytes()[0] == b'0') {
        return None;
    }
    val[..end].parse().ok()
}

fn extract_json_bool(line: &str, key: &str) -> Option<bool> {
    let val = find_json_field(line, key)?;
    if val.starts_with("true") && is_json_delim(val, 4) {
        Some(true)
    } else if val.starts_with("false") && is_json_delim(val, 5) {
        Some(false)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::io::Cursor;
    use std::rc::Rc;
    use std::thread;

    fn ctx_with_iters(iters: u64) -> RunCtx<'static> {
        RunCtx {
            id: "test_case",
            iters,
            phase: Phase::Measure,
            round: Some(1),
        }
    }

    fn run_suite_str(suite: Suite, input: &str) -> (Result<(), String>, String) {
        let mut out = Vec::new();
        let res = suite.run_io(Cursor::new(input.as_bytes()), &mut out);
        let text = String::from_utf8(out).expect("valid utf-8 reply");
        (res, text)
    }

    fn run_with_str<E, F>(input: &str, setup: F) -> (Result<(), String>, String)
    where
        E: Display,
        F: FnOnce(&InitCtx, &mut Suite) -> Result<(), E>,
    {
        let mut out = Vec::new();
        let res = run_with_io(Cursor::new(input.as_bytes()), &mut out, setup);
        let text = String::from_utf8(out).expect("valid utf-8 reply");
        (res, text)
    }

    struct FailReader;

    impl io::Read for FailReader {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "read_boom"))
        }
    }

    impl BufRead for FailReader {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "read_boom"))
        }
        fn consume(&mut self, _amt: usize) {}
    }

    struct FailWriter;

    impl Write for FailWriter {
        fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "write_boom"))
        }
        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "write_boom"))
        }
    }

    struct EventDrop {
        sleep_ms: u64,
        label: &'static str,
        iter_idx: u64,
        events: Rc<RefCell<Vec<(&'static str, u64)>>>,
    }

    impl Drop for EventDrop {
        fn drop(&mut self) {
            if self.sleep_ms > 0 {
                thread::sleep(Duration::from_millis(self.sleep_ms));
            }
            self.events.borrow_mut().push((self.label, self.iter_idx));
        }
    }

    #[test]
    fn matches_filter_rules() {
        assert!(matches_filter("", "anything"));
        assert!(matches_filter("   ,  ", "anything"));
        assert!(matches_filter("Parse", "json_PARSE_small"));
        assert!(!matches_filter("Parse", "encode_small"));

        // OR clauses
        assert!(matches_filter("alpha, beta", "my_beta_case"));
        assert!(!matches_filter("alpha, beta", "my_gamma_case"));

        // AND terms
        assert!(matches_filter("json+large", "parse_json_large_v2"));
        assert!(!matches_filter("json+large", "parse_json_small"));

        // NOT exclusions (standalone and combined)
        assert!(matches_filter("!slow", "fast_case"));
        assert!(!matches_filter("!slow", "very_SLOW_case"));
        assert!(matches_filter("!slow, !cold", "warm_fast"));
        assert!(!matches_filter("!slow, !cold", "cold_fast"));

        // Whitespace and combined OR + AND + NOT + empty tokens
        let pat = " , parse + small , encode + fast , !legacy , ! ";
        assert!(matches_filter(pat, "PARSE_small_v1"));
        assert!(matches_filter(pat, "encode_fast"));
        assert!(!matches_filter(pat, "parse_small_legacy"));
        assert!(!matches_filter(pat, "encode_small"));
        assert!(matches_filter(" + ,   + ", "anything"));
        assert!(!matches_filter("!beta, alpha", "alpha_beta"));
        assert!(!matches_filter("very_long_needle", "short"));
        assert!(matches_filter("\u{1F600}+emoji", "my_EMOJI_\u{1F600}"));

        let ctx_none = InitCtx {
            mode: InitMode::Bench,
            filter: None,
            jit: false,
            seed: 1,
        };
        assert!(ctx_none.selected("anything"));
        let ctx_some = InitCtx {
            mode: InitMode::Bench,
            filter: Some("foo+bar,!baz".to_owned()),
            jit: false,
            seed: 1,
        };
        assert!(ctx_some.selected("foo_bar"));
        assert!(!ctx_some.selected("foo_bar_baz"));
    }

    #[test]
    fn default_group_delimiters() {
        assert_eq!(default_group("sort[1000]"), "sort");
        assert_eq!(default_group("parser::json"), "parser");
        assert_eq!(default_group("a::b[c]"), "a");
        assert_eq!(default_group("a[b]::c"), "a");
        assert_eq!(default_group("plain_case"), "plain_case");
        assert_eq!(default_group("[leading]"), "[leading]");
        assert_eq!(default_group("::leading"), "::leading");
        assert_eq!(default_group("[lead]::sub"), "[lead]");
    }

    #[test]
    fn measure_and_measure_try_basic() {
        let ctx = ctx_with_iters(4);
        let mut seen = Vec::new();
        let res = ctx.measure(|i| {
            seen.push(i);
            RunOut::parity(format!("i={i}"))
        });
        assert_eq!(seen, vec![0, 1, 2, 3]);
        assert_eq!(res.out.parity.as_deref(), Some("i=3"));

        let mut ok_seen = Vec::new();
        let ok_res = ctx
            .measure_try::<&str, _>(|i| {
                ok_seen.push(i);
                Ok(RunOut::parity(format!("ok={i}")))
            })
            .expect("ok");
        assert_eq!(ok_seen, vec![0, 1, 2, 3]);
        assert_eq!(ok_res.out.parity.as_deref(), Some("ok=3"));

        let mut err_seen = Vec::new();
        let err = ctx.measure_try(|i| {
            err_seen.push(i);
            if i == 2 {
                Err("boom")
            } else {
                Ok(RunOut::parity("ok"))
            }
        });
        assert_eq!(err, Err("boom"));
        assert_eq!(err_seen, vec![0, 1, 2]);
    }

    #[test]
    fn measure_accumulates_work_time_across_iters() {
        let ctx = ctx_with_iters(3);

        let mut try_then_iters = Vec::with_capacity(3);
        let res_then = ctx
            .measure_try_then::<u64, &str, _, _>(
                |i| {
                    try_then_iters.push(i);
                    thread::sleep(Duration::from_millis(10));
                    Ok(i * 2)
                },
                |last| RunOut::parity(format!("last={last}")),
            )
            .expect("ok");
        assert_eq!(try_then_iters, vec![0, 1, 2]);
        assert_eq!(res_then.out.parity.as_deref(), Some("last=4"));
        assert!(
            res_then.total_ns >= 20_000_000,
            "measure_try_then did not accumulate work time: total_ns={}",
            res_then.total_ns
        );

        let mut each_iters = Vec::with_capacity(3);
        let res_each = ctx
            .measure_each_try_then::<u64, u64, &str, _, _, _>(
                Ok,
                |state| {
                    each_iters.push(*state);
                    thread::sleep(Duration::from_millis(10));
                    Ok(*state + 10)
                },
                |last| RunOut::parity(format!("each={last}")),
            )
            .expect("ok");
        assert_eq!(each_iters, vec![0, 1, 2]);
        assert_eq!(res_each.out.parity.as_deref(), Some("each=12"));
        assert!(
            res_each.total_ns >= 20_000_000,
            "measure_each_try_then did not accumulate work time: total_ns={}",
            res_each.total_ns
        );
    }

    #[test]
    fn measure_then_and_try_then_exclude_finish() {
        let ctx = ctx_with_iters(5);
        let events = Rc::new(RefCell::new(Vec::with_capacity(8)));
        let events_work = Rc::clone(&events);
        let events_fin = Rc::clone(&events);

        let res = ctx.measure_then(
            move |i| {
                events_work.borrow_mut().push(("work", i));
                i * 10 + 1
            },
            move |last| {
                thread::sleep(Duration::from_millis(40));
                events_fin.borrow_mut().push(("finish", last));
                RunOut::parity(format!("last={last}"))
            },
        );
        assert_eq!(
            *events.borrow(),
            vec![
                ("work", 0),
                ("work", 1),
                ("work", 2),
                ("work", 3),
                ("work", 4),
                ("finish", 41),
            ]
        );
        assert_eq!(res.out.parity.as_deref(), Some("last=41"));
        assert!(
            res.total_ns < 25_000_000,
            "finish sleep leaked into measure_then total_ns={}",
            res.total_ns
        );

        let try_events = Rc::new(RefCell::new(Vec::with_capacity(8)));
        let try_work = Rc::clone(&try_events);
        let try_fin = Rc::clone(&try_events);
        let try_res = ctx
            .measure_try_then::<u64, &str, _, _>(
                move |i| {
                    try_work.borrow_mut().push(("work", i));
                    Ok(i + 100)
                },
                move |last| {
                    thread::sleep(Duration::from_millis(40));
                    try_fin.borrow_mut().push(("finish", last));
                    RunOut::parity(format!("try={last}"))
                },
            )
            .expect("ok");
        assert_eq!(
            *try_events.borrow(),
            vec![
                ("work", 0),
                ("work", 1),
                ("work", 2),
                ("work", 3),
                ("work", 4),
                ("finish", 104),
            ]
        );
        assert_eq!(try_res.out.parity.as_deref(), Some("try=104"));
        assert!(
            try_res.total_ns < 25_000_000,
            "finish sleep leaked into measure_try_then total_ns={}",
            try_res.total_ns
        );

        // Error in work stops loop early and never invokes finish.
        let mut seen = Vec::with_capacity(4);
        let mut finish_on_err = false;
        let err = ctx.measure_try_then(
            |i| {
                seen.push(i);
                if i == 1 { Err("work_err") } else { Ok(i) }
            },
            |_| {
                finish_on_err = true;
                RunOut::parity("never")
            },
        );
        assert_eq!(err, Err("work_err"));
        assert_eq!(seen, vec![0, 1]);
        assert!(!finish_on_err);
    }

    #[test]
    fn measure_zero_iters_skips_callbacks() {
        let ctx = ctx_with_iters(0);
        let called = Cell::new(false);
        let mark = || called.set(true);

        assert_eq!(
            ctx.measure(|_| {
                mark();
                RunOut::parity("x")
            }),
            TimedOut::default()
        );
        assert_eq!(
            ctx.measure_try::<&str, _>(|_| {
                mark();
                Ok(RunOut::parity("x"))
            }),
            Ok(TimedOut::default())
        );
        assert_eq!(
            ctx.measure_then(
                |_| {
                    mark();
                    1u64
                },
                |_| {
                    mark();
                    RunOut::parity("x")
                }
            ),
            TimedOut::default()
        );
        assert_eq!(
            ctx.measure_try_then::<u64, &str, _, _>(
                |_| {
                    mark();
                    Ok(1)
                },
                |_| {
                    mark();
                    RunOut::parity("x")
                },
            ),
            Ok(TimedOut::default())
        );
        assert_eq!(
            ctx.measure_each(
                |_| mark(),
                |()| {
                    mark();
                    RunOut::parity("x")
                }
            ),
            TimedOut::default()
        );
        assert_eq!(
            ctx.measure_each_try::<(), &str, _, _>(
                |_| {
                    mark();
                    Ok(())
                },
                |()| {
                    mark();
                    Ok(RunOut::parity("x"))
                },
            ),
            Ok(TimedOut::default())
        );
        assert_eq!(
            ctx.measure_each_then(
                |_| mark(),
                |()| {
                    mark();
                    1u64
                },
                |_| {
                    mark();
                    RunOut::parity("x")
                },
            ),
            TimedOut::default()
        );
        assert_eq!(
            ctx.measure_each_try_then::<(), u64, &str, _, _, _>(
                |_| {
                    mark();
                    Ok(())
                },
                |()| {
                    mark();
                    Ok(1)
                },
                |_| {
                    mark();
                    RunOut::parity("x")
                },
            ),
            Ok(TimedOut::default())
        );
        assert!(!called.get());
    }

    #[test]
    fn measure_each_and_try_then_exclude_prep_drops_and_finish() {
        let ctx = ctx_with_iters(2);

        // Basic measure_each + measure_each_try delegation check
        let each_res = ctx.measure_each(|i| i + 10, |s| RunOut::parity(format!("s={s}")));
        assert_eq!(each_res.out.parity.as_deref(), Some("s=11"));
        let each_try_res = ctx
            .measure_each_try::<u64, &str, _, _>(
                |i| Ok(i + 20),
                |s| Ok(RunOut::parity(format!("t={s}"))),
            )
            .expect("ok");
        assert_eq!(each_try_res.out.parity.as_deref(), Some("t=21"));

        // Verify prep (40ms), Drop(S) (40ms), Drop(prev T) (40ms), and finish (40ms)
        // are ALL strictly excluded from total_ns (< 25ms) and follow exact lifecycle order.
        let events = Rc::new(RefCell::new(Vec::with_capacity(16)));
        let ev_prep = Rc::clone(&events);
        let ev_work = Rc::clone(&events);
        let ev_fin = Rc::clone(&events);

        let timed = ctx
            .measure_each_try_then::<(u64, EventDrop), (u64, EventDrop), &str, _, _, _>(
                move |i| {
                    thread::sleep(Duration::from_millis(40));
                    ev_prep.borrow_mut().push(("prep", i));
                    Ok((
                        i,
                        EventDrop {
                            sleep_ms: 40,
                            label: "drop_state",
                            iter_idx: i,
                            events: Rc::clone(&ev_prep),
                        },
                    ))
                },
                move |state| {
                    let idx = state.0;
                    ev_work.borrow_mut().push(("work", idx));
                    Ok((
                        idx + 100,
                        EventDrop {
                            sleep_ms: 40,
                            label: "drop_out",
                            iter_idx: idx,
                            events: Rc::clone(&ev_work),
                        },
                    ))
                },
                move |final_out| {
                    thread::sleep(Duration::from_millis(40));
                    ev_fin.borrow_mut().push(("finish", final_out.0 - 100));
                    RunOut::parity(format!("final={}", final_out.0))
                },
            )
            .expect("ok");

        assert_eq!(
            *events.borrow(),
            vec![
                ("prep", 0),
                ("work", 0),
                ("drop_state", 0),
                ("prep", 1),
                ("work", 1),
                ("drop_out", 0),
                ("drop_state", 1),
                ("finish", 1),
                ("drop_out", 1),
            ]
        );
        assert_eq!(timed.out.parity.as_deref(), Some("final=101"));
        assert!(
            timed.total_ns < 25_000_000,
            "untimed phase leaked into measure_each_try_then total_ns={}",
            timed.total_ns
        );

        // Infallible measure_each_then wrapper
        let mut inf_finish = 0u64;
        let inf = ctx.measure_each_then(
            |i| i * 3,
            |s| *s + 1,
            |v| {
                inf_finish += 1;
                RunOut::parity(format!("v={v}"))
            },
        );
        assert_eq!(inf_finish, 1);
        assert_eq!(inf.out.parity.as_deref(), Some("v=4"));
    }

    #[test]
    fn measure_each_try_then_error_propagation() {
        let ctx = ctx_with_iters(4);

        // Error in prep on iter 1 stops loop, skips work on iter 1, never calls finish.
        let mut prep_seen = Vec::with_capacity(4);
        let mut work_seen = Vec::with_capacity(4);
        let mut finished = false;
        let prep_err = ctx.measure_each_try_then(
            |i| {
                prep_seen.push(i);
                if i == 1 { Err("prep_fail") } else { Ok(i) }
            },
            |s| {
                work_seen.push(*s);
                Ok(*s)
            },
            |_| {
                finished = true;
                RunOut::parity("never")
            },
        );
        assert_eq!(prep_err, Err("prep_fail"));
        assert_eq!(prep_seen, vec![0, 1]);
        assert_eq!(work_seen, vec![0]);
        assert!(!finished);

        // Error in work on iter 1 drops state, stops loop, never calls finish.
        let events = Rc::new(RefCell::new(Vec::with_capacity(8)));
        let ev_prep = Rc::clone(&events);
        let mut work_err_iters = Vec::with_capacity(4);
        let mut finished2 = false;
        let work_err = ctx.measure_each_try_then(
            move |i| {
                Ok((
                    i,
                    EventDrop {
                        sleep_ms: 0,
                        label: "drop_state",
                        iter_idx: i,
                        events: Rc::clone(&ev_prep),
                    },
                ))
            },
            |state| {
                work_err_iters.push(state.0);
                if state.0 == 1 {
                    Err("work_fail")
                } else {
                    Ok(state.0)
                }
            },
            |_| {
                finished2 = true;
                RunOut::parity("never")
            },
        );
        assert_eq!(work_err, Err("work_fail"));
        assert_eq!(work_err_iters, vec![0, 1]);
        assert_eq!(*events.borrow(), vec![("drop_state", 0), ("drop_state", 1)]);
        assert!(!finished2);
    }

    #[test]
    fn run_with_io_init_modes_and_opts() {
        // List mode with filter, jit, seed, RuntimeOpts, CaseOpts, case_meta, skip
        let list_in = "{\"cmd\":\"init\",\"mode\":\"list\",\"filter\":\"alpha\",\"jit\":true,\"seed\":42}\n{\"cmd\":\"quit\"}\n";
        let mut captured_ctx: Option<InitCtx> = None;
        let (res, out) = run_with_str(list_in, |init, s| -> Result<(), String> {
            captured_ctx = Some(init.clone());
            assert!(init.is_list());
            assert!(!init.is_smoke());
            assert!(init.selected("alpha[1]"));
            assert!(!init.selected("beta[1]"));
            s.set_runtime(RuntimeOpts {
                jit: Some(true),
                jit_min_iters: Some(100),
                jit_loop_iters: Some(10),
                min_warm_iters: Some(2),
                min_warm_ms: Some(5),
            });
            s.case_meta(
                "alpha[1]",
                CaseOpts {
                    group: Some("custom_grp".to_owned()),
                    cold: true,
                    iters: Some(8),
                    min_iters: Some(2),
                    max_iters: Some(64),
                    warmup_iters: Some(1),
                    max_warmup_ms: Some(50),
                    rounds: Some(3),
                    target_ms: Some(20),
                    extra_info_json: Some("{\"k\":1}".to_owned()),
                    diagnostics_json: Some("{\"d\":\"ok\"}".to_owned()),
                },
            );
            s.skip("skip_named", "no gpu", CaseOpts::default());
            s.skip("skip_blank", "", CaseOpts::default());
            Ok(())
        });
        assert_eq!(res, Ok(()));
        assert_eq!(
            captured_ctx,
            Some(InitCtx {
                mode: InitMode::List,
                filter: Some("alpha".to_owned()),
                jit: true,
                seed: 42,
            })
        );
        assert!(out.contains("\"protocol\":1"));
        assert!(out.contains("\"id\":\"alpha[1]\",\"group\":\"custom_grp\""));
        assert!(out.contains("\"cold\":true,\"iters\":8,\"min_iters\":2,\"max_iters\":64"));
        assert!(
            out.contains("\"warmup_iters\":1,\"max_warmup_ms\":50,\"rounds\":3,\"target_ms\":20")
        );
        assert!(out.contains("\"extra_info\":{\"k\":1}"));
        assert!(out.contains("\"diagnostics\":{\"d\":\"ok\"}"));
        assert!(
            out.contains("\"id\":\"skip_named\",\"group\":\"skip_named\",\"skipped\":\"no gpu\"")
        );
        assert!(
            out.contains("\"id\":\"skip_blank\",\"group\":\"skip_blank\",\"skipped\":\"skipped\"")
        );
        assert!(out.contains(
            "\"runtime\":{\"jit\":true,\"jit_min_iters\":100,\"jit_loop_iters\":10,\"min_warm_iters\":2,\"min_warm_ms\":5}"
        ));

        // Smoke mode with blank filter -> None, missing jit/seed -> defaults (false, 1), no runtime block
        let smoke_in = "{\"cmd\":\"init\",\"mode\":\"smoke\",\"filter\":\"   \"}\n";
        let mut smoke_ctx: Option<InitCtx> = None;
        let (res2, out2) = run_with_str(smoke_in, |init, s| -> Result<(), String> {
            smoke_ctx = Some(init.clone());
            assert!(init.is_smoke());
            assert!(!init.is_list());
            s.case("a::b", CaseOpts::default(), || RunOut::parity("p"));
            Ok(())
        });
        assert_eq!(res2, Ok(()));
        assert_eq!(
            smoke_ctx,
            Some(InitCtx {
                mode: InitMode::Smoke,
                filter: None,
                jit: false,
                seed: 1,
            })
        );
        assert!(out2.contains("\"id\":\"a::b\",\"group\":\"a\""));
        assert!(!out2.contains("\"runtime\":"));
    }

    #[test]
    fn suite_run_io_parity_extra_info_and_diagnostics() {
        let mut suite = Suite::new();
        let phases = Rc::new(RefCell::new(Vec::new()));
        let phases_cb = Rc::clone(&phases);

        suite.case_timed(
            "work[default_ei]",
            CaseOpts {
                extra_info_json: Some("{\"src\":\"static\"}".to_owned()),
                ..Default::default()
            },
            move |ctx| -> Result<TimedOut, String> {
                phases_cb
                    .borrow_mut()
                    .push((ctx.phase, ctx.round, ctx.iters));
                let out = if ctx.phase == Phase::Measure {
                    RunOut::parity("q=\"\\\n\t\x01")
                        .with_extra_info_json("{\"src\":\"override\"}")
                        .with_diagnostics_json("{\"n\":7}")
                } else {
                    RunOut::parity("warm_ok")
                };
                Ok(TimedOut::new(123, out))
            },
        );

        let input = concat!(
            "\n",
            "{\"cmd\":\"init\",\"mode\":\"bench\"}\n",
            "{\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"warm\",\"round\":1}\n",
            "{\"cmd\":\"run\",\"idx\":0,\"iters\":3,\"phase\":\"calibrate\"}\n",
            "{\"cmd\":\"run\",\"idx\":0,\"iters\":4,\"phase\":\"smoke\",\"round\":2}\n",
            "{\"cmd\":\"run\",\"idx\":0,\"iters\":5,\"phase\":\"measure\",\"round\":3}\n",
            "{\"cmd\":\"run\",\"idx\":0,\"iters\":1}\n",
            "{\"cmd\":\"quit\"}\n",
            "{\"cmd\":\"bogus_ignored_after_quit\"}\n"
        );
        let (res, out) = run_suite_str(suite, input);
        assert_eq!(res, Ok(()));
        assert_eq!(
            *phases.borrow(),
            vec![
                (Phase::Warm, Some(1), 2),
                (Phase::Calibrate, None, 3),
                (Phase::Smoke, Some(2), 4),
                (Phase::Measure, Some(3), 5),
                (Phase::Measure, None, 1),
            ]
        );
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.len(), 6);
        // Warm inherits static extra_info_json
        assert!(lines[1].contains("\"iters\":2,\"total_ns\":123,\"parity\":\"warm_ok\""));
        assert!(lines[1].contains("\"extra_info\":{\"src\":\"static\"}"));
        // Measure overrides extra_info_json, emits diagnostics, and escapes parity control chars
        assert!(lines[4].contains("\"parity\":\"q=\\\"\\\\\\n\\t\\u0001\""));
        assert!(lines[4].contains("\"extra_info\":{\"src\":\"override\"}"));
        assert!(lines[4].contains("\"diagnostics\":{\"n\":7}"));

        // Clean EOF without quit
        let mut eof_suite = Suite::new();
        eof_suite.case("eof", CaseOpts::default(), || RunOut::parity("ok"));
        let (eof_res, eof_out) = run_suite_str(eof_suite, "{\"cmd\":\"init\"}\n");
        assert_eq!(eof_res, Ok(()));
        assert_eq!(eof_out.lines().count(), 1);
    }

    #[test]
    fn diagnostics_and_extra_info_validation_errors() {
        let init_and_run =
            "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":1,\"phase\":\"measure\"}\n";

        // > 16 KiB diagnostics_json rejected
        let huge = format!("{{\"pad\":\"{}\"}}", "x".repeat(MAX_DIAGNOSTICS_BYTES));
        let mut s_huge = Suite::new();
        s_huge.case("c", CaseOpts::default(), move || {
            RunOut::parity("ok").with_diagnostics_json(huge.clone())
        });
        let (res, out) = run_suite_str(s_huge, init_and_run);
        assert!(res.is_err());
        assert!(out.contains("\"ok\":false") && out.contains("exceeds maximum size"));

        // Embedded LF / CR in diagnostics_json rejected
        for multiline in &["{\"a\":\n1}", "{\"a\":\r1}"] {
            let mut s_nl = Suite::new();
            let raw = (*multiline).to_owned();
            s_nl.case("c", CaseOpts::default(), move || {
                RunOut::parity("ok").with_diagnostics_json(raw.clone())
            });
            let (res, out) = run_suite_str(s_nl, init_and_run);
            assert!(res.is_err());
            assert!(out.contains("\"ok\":false") && out.contains("single-line"));
        }

        // Malformed diagnostics_json (not object / syntax error / empty) rejected on run and init
        for bad in &["{bad", "[1,2]", "   "] {
            let mut s_bad = Suite::new();
            let bad_s = (*bad).to_owned();
            s_bad.case("c", CaseOpts::default(), move || {
                RunOut::parity("ok").with_diagnostics_json(bad_s.clone())
            });
            let (res, out) = run_suite_str(s_bad, init_and_run);
            assert!(res.is_err(), "expected error for bad diagnostics {bad:?}");
            assert!(out.contains("\"ok\":false"));
        }

        // Invalid static extra_info_json fails closed on init
        let mut s_bad_ei = Suite::new();
        s_bad_ei.case_meta(
            "c",
            CaseOpts {
                extra_info_json: Some("[1,2,3]".to_owned()),
                ..Default::default()
            },
        );
        let (res, out) = run_suite_str(s_bad_ei, "{\"cmd\":\"init\"}\n");
        assert!(res.is_err());
        assert!(out.contains("\"ok\":false") && out.contains("extra_info"));
    }

    #[test]
    fn json_parser_edge_cases() {
        // Nested objects/arrays and string literals with decoy keys
        let decoy = concat!(
            "{\"nested\":{\"cmd\":\"fake\",\"arr\":[{\"cmd\":\"fake2\",\"iters\":999}]},",
            "\"escaped\":\"{\\\"cmd\\\":\\\"fake3\\\"}\",",
            "\"cmd\":\"init\",\"filter\":\"a\\\"b\\\\c\\/d\\b\\f\\n\\r\\t\\u0041\",",
            "\"seed\":7,\"jit\":true}"
        );
        assert!(validate_json_object(decoy));
        assert_eq!(extract_json_str(decoy, "cmd").as_deref(), Some("init"));
        assert_eq!(
            extract_json_str(decoy, "filter").as_deref(),
            Some("a\"b\\c/d\u{0008}\u{000c}\n\r\tA")
        );
        assert_eq!(extract_json_u64(decoy, "seed"), Some(7));
        assert_eq!(extract_json_bool(decoy, "jit"), Some(true));

        // Surrogate pairs + lone high/low surrogates
        assert_eq!(
            extract_json_str("{\"s\":\"\\uD83D\\uDE00\"}", "s").as_deref(),
            Some("\u{1F600}")
        );
        assert_eq!(
            extract_json_str("{\"s\":\"\\uD83D\"}", "s").as_deref(),
            Some("\u{FFFD}")
        );
        assert_eq!(
            extract_json_str("{\"s\":\"\\uD83D\\u0041\"}", "s").as_deref(),
            Some("\u{FFFD}A")
        );
        assert_eq!(
            extract_json_str("{\"s\":\"\\uDE00\"}", "s").as_deref(),
            Some("\u{FFFD}")
        );

        // Depth limit: 64 nested values inside root object ok; 65 exceeds MAX_JSON_DEPTH
        let depth_ok = format!("{{\"a\":{}{}}}", "[".repeat(63), "]".repeat(63));
        assert!(validate_json_object(&depth_ok));
        let depth_too_deep = format!("{{\"a\":{}{}}}", "[".repeat(65), "]".repeat(65));
        assert!(!validate_json_object(&depth_too_deep));

        // Invalid numbers for u64 extraction and JSON validation
        assert!(validate_json_object("{\"n\":1.5}"));
        assert!(validate_json_object("{\"n\":1e3}"));
        assert!(validate_json_object("{\"n\":-1}"));
        assert_eq!(extract_json_u64("{\"n\":1.5}", "n"), None);
        assert_eq!(extract_json_u64("{\"n\":01}", "n"), None);
        assert_eq!(extract_json_u64("{\"n\":1e3}", "n"), None);
        assert_eq!(extract_json_u64("{\"n\":-1}", "n"), None);
        assert!(!validate_json_object("{\"n\":01}"));
        assert!(!validate_json_object("{\"n\":1.}"));
        assert!(!validate_json_object("{\"n\":1e}"));
        assert!(!validate_json_object("{\"n\":-}"));

        // Invalid booleans, unescaped control chars, trailing commas, trailing garbage
        assert!(!validate_json_object("{\"b\":true_x}"));
        assert!(!validate_json_object("{\"b\":false1}"));
        assert_eq!(extract_json_bool("{\"b\":true_x}", "b"), None);
        assert!(!validate_json_object("{\"s\":\"bad\nchar\"}"));
        assert!(!validate_json_object("{\"a\":1,}"));
        assert!(!validate_json_object("{\"a\":[1,]}"));
        assert!(!validate_json_object("{\"a\":1} trailing"));

        // End-to-end surrogate pair filter through run_with_io
        let grin_in = "{\"nested\":{\"cmd\":\"bogus\"},\"cmd\":\"init\",\"filter\":\"\\uD83D\\uDE00\"}\n{\"cmd\":\"quit\"}\n";
        let (res, out) = run_with_str(grin_in, |init, s| -> Result<(), String> {
            assert!(init.selected("emoji[\u{1F600}]"));
            s.case_meta("emoji[\u{1F600}]", CaseOpts::default());
            Ok(())
        });
        assert_eq!(res, Ok(()));
        assert!(out.contains("emoji[\u{1F600}]"));
    }

    #[test]
    fn protocol_error_replies() {
        let cases: &[(&str, &str)] = &[
            ("{not json\n", "malformed JSON"),
            ("{\"cmd\":\"init\"}\n{\"cmd\":\"init\"}\n", "duplicate init"),
            ("{\"cmd\":\"run\",\"idx\":0,\"iters\":1}\n", "before 'init'"),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"iters\":1}\n",
                "missing idx",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":0}\n",
                "missing iters",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":9,\"iters\":1}\n",
                "out of range",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":0}\n",
                "invalid iters",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":1,\"iters\":1}\n",
                "skipped or metadata",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":2,\"iters\":1}\n",
                "skipped or metadata",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"unknown\"}\n",
                "unknown worker command",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"not_cmd\":1}\n",
                "unknown worker command",
            ),
            (
                "{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":3,\"iters\":1}\n",
                "case_boom",
            ),
        ];

        for &(payload, expected) in cases {
            let mut s = Suite::new();
            s.case("ok", CaseOpts::default(), || RunOut::parity("ok"));
            s.skip("sk", "why", CaseOpts::default());
            s.case_meta("meta", CaseOpts::default());
            s.case_try("fail", CaseOpts::default(), || -> Result<RunOut, &str> {
                Err("case_boom")
            });

            let (res, out) = run_suite_str(s, payload);
            assert!(
                res.is_err(),
                "expected Err for payload {payload:?}, got Ok({out:?})"
            );
            assert!(
                out.contains("\"ok\":false") && out.contains(expected),
                "payload {payload:?}: expected {expected:?} in reply {out:?}"
            );
        }

        // run_with_io setup error emits structured error reply
        let (setup_res, setup_out) = run_with_str("{\"cmd\":\"init\"}\n", |_, _| Err("setup_err"));
        assert_eq!(setup_res, Err("setup_err".to_owned()));
        assert!(setup_out.contains("\"ok\":false") && setup_out.contains("setup_err"));

        // Reader and writer I/O errors propagate with worker prefix
        let read_err = Suite::new().run_io(FailReader, Vec::new());
        assert!(read_err.unwrap_err().contains("worker read error"));

        let write_err = Suite::new().run_io(Cursor::new(b"{\"cmd\":\"init\"}\n"), FailWriter);
        assert!(write_err.unwrap_err().contains("worker write error"));
    }

    #[test]
    fn group_skip_trimming_and_debug_impls() {
        let mut suite = Suite::new();
        suite.set_runtime(RuntimeOpts {
            min_warm_iters: Some(2),
            ..Default::default()
        });
        let full_opts = CaseOpts {
            group: Some("  trimmed_grp  ".to_owned()),
            cold: true,
            iters: Some(4),
            min_iters: Some(1),
            max_iters: Some(8),
            warmup_iters: Some(1),
            max_warmup_ms: Some(25),
            rounds: Some(2),
            target_ms: Some(10),
            extra_info_json: Some("{\"a\":1}".to_owned()),
            diagnostics_json: Some("{\"b\":2}".to_owned()),
        };
        let opts_dbg = format!("{full_opts:?}");
        assert!(opts_dbg.contains("max_warmup_ms: Some(25)"));
        assert!(opts_dbg.contains("diagnostics_json: Some"));

        suite.case_meta("case_trim[1]", full_opts);
        suite.case_meta(
            "blank_grp[1]",
            CaseOpts {
                group: Some("   \t ".to_owned()),
                ..Default::default()
            },
        );
        suite.case_meta(
            "empty_grp::sub",
            CaseOpts {
                group: Some(String::new()),
                ..Default::default()
            },
        );
        suite.skip("skip_ws", "   \t  ", CaseOpts::default());
        suite.skip("skip_trim", "  no gpu  ", CaseOpts::default());

        let suite_dbg = format!("{suite:?}");
        assert!(suite_dbg.contains("min_warm_iters: Some(2)"));
        assert!(suite_dbg.contains("case_trim[1]"));
        assert!(suite_dbg.contains("skip_ws"));

        let (res, out) = run_suite_str(suite, "{\"cmd\":\"init\"}\n{\"cmd\":\"quit\"}\n");
        assert_eq!(res, Ok(()));
        assert!(out.contains("\"id\":\"case_trim[1]\",\"group\":\"trimmed_grp\""));
        assert!(out.contains("\"id\":\"blank_grp[1]\",\"group\":\"blank_grp\""));
        assert!(out.contains("\"id\":\"empty_grp::sub\",\"group\":\"empty_grp\""));
        assert!(out.contains("\"id\":\"skip_ws\",\"group\":\"skip_ws\",\"skipped\":\"skipped\""));
        assert!(
            out.contains("\"id\":\"skip_trim\",\"group\":\"skip_trim\",\"skipped\":\"no gpu\"")
        );
    }

    #[test]
    #[should_panic(expected = "suite case id must be non-blank")]
    fn panic_on_blank_case_id() {
        let mut s = Suite::new();
        s.case_meta("", CaseOpts::default());
    }

    #[test]
    #[should_panic(expected = "suite case id must be non-blank")]
    fn panic_on_whitespace_case_id() {
        let mut s = Suite::new();
        s.case_meta("   \t ", CaseOpts::default());
    }

    #[test]
    #[should_panic(expected = "duplicate suite case id: dup")]
    fn panic_on_duplicate_case_id() {
        let mut s = Suite::new();
        s.case_meta("dup", CaseOpts::default());
        s.case_meta("dup", CaseOpts::default());
    }

    #[test]
    fn measure_scoped_excludes_untimed_sections_and_propagates_errors() {
        let ctx = ctx_with_iters(2);
        let events = Rc::new(RefCell::new(Vec::new()));
        let ev_body = Rc::clone(&events);
        let ev_fin = Rc::clone(&events);

        let timed = ctx.measure_scoped_then(
            move |i, timer| {
                thread::sleep(Duration::from_millis(30));
                ev_body.borrow_mut().push(("pre", i));
                let a = timer.time(|| {
                    ev_body.borrow_mut().push(("time1", i));
                    i + 1
                });
                thread::sleep(Duration::from_millis(30));
                let b = timer.time(|| {
                    ev_body.borrow_mut().push(("time2", i));
                    a * 10
                });
                let timer_dbg = format!("{timer:?}");
                assert!(timer_dbg.contains("ScopeTimer"));
                assert!(timer_dbg.contains("calls: 2"));
                thread::sleep(Duration::from_millis(30));
                ev_body.borrow_mut().push(("post", i));
                b
            },
            move |last| {
                thread::sleep(Duration::from_millis(30));
                ev_fin.borrow_mut().push(("finish", last));
                RunOut::parity(format!("scoped={last}"))
            },
        );
        assert_eq!(timed.out.parity.as_deref(), Some("scoped=20"));
        assert!(
            timed.total_ns < 25_000_000,
            "untimed work leaked into measure_scoped_then total_ns={}",
            timed.total_ns
        );
        assert_eq!(
            *events.borrow(),
            vec![
                ("pre", 0),
                ("time1", 0),
                ("time2", 0),
                ("post", 0),
                ("pre", 1),
                ("time1", 1),
                ("time2", 1),
                ("post", 1),
                ("finish", 20),
            ]
        );

        // Zero iters skips callbacks.
        let ctx0 = ctx_with_iters(0);
        let mut ran = false;
        assert_eq!(
            ctx0.measure_scoped(|_, _| {
                ran = true;
                RunOut::parity("never")
            }),
            TimedOut::default()
        );
        assert!(!ran);

        // Fallible time_try propagates error before calling finish.
        let mut finish_called = false;
        let err = ctx.measure_scoped_try_then(
            |i, timer| {
                if i == 1 {
                    timer.time_try(|| Err::<u64, &str>("scoped_boom"))
                } else {
                    timer.time_try(|| Ok(i))
                }
            },
            |_| {
                finish_called = true;
                RunOut::parity("never")
            },
        );
        assert_eq!(err, Err("scoped_boom"));
        assert!(!finish_called);

        // Error before timer.time() propagates cleanly without panicking.
        let pre_err: Result<TimedOut, &str> = ctx.measure_scoped_try(|_, _| Err("pre_setup_boom"));
        assert_eq!(pre_err, Err("pre_setup_boom"));
    }

    #[test]
    #[should_panic(expected = "measure_scoped iteration completed without calling timer.time()")]
    fn panic_when_measure_scoped_never_calls_time() {
        let ctx = ctx_with_iters(1);
        let _ = ctx.measure_scoped(|_, _timer| RunOut::parity("forgot"));
    }

    #[test]
    fn should_bracket_per_iter_thresholds() {
        assert!(should_bracket_per_iter(1, 0, 0));
        assert!(should_bracket_per_iter(64, 1_000, 100));
        assert!(should_bracket_per_iter(500, 5_000, 100_000));
        assert!(should_bracket_per_iter(500, 60_000, 6_000));
        assert!(!should_bracket_per_iter(500, 60_000, 5_999));
        // 83% untimed with 60 us total iter stays per-iter bracketed; sub-50 us total iter coalesces.
        assert!(should_bracket_per_iter(500, 10_000, 50_000));
        assert!(!should_bracket_per_iter(500, 10_000, 10_000));
    }

    #[test]
    fn timing_fd_capability_reflects_platform_fd_dir_support() {
        let mut suite = Suite::new();
        suite.case_meta("alpha", CaseOpts::default());

        let with_cap = format_init_reply_with_caps(&suite, true).expect("init reply with cap");
        assert!(validate_json_object(with_cap.trim()));
        assert!(with_cap.contains("\"capabilities\":[\"timing_fd\"]"));

        let without_cap =
            format_init_reply_with_caps(&suite, false).expect("init reply without cap");
        assert!(validate_json_object(without_cap.trim()));
        assert!(!without_cap.contains("\"capabilities\""));
        assert!(!without_cap.contains("timing_fd"));

        let default_reply = format_init_reply(&suite).expect("default init reply");
        assert_eq!(
            default_reply.contains("\"capabilities\":[\"timing_fd\"]"),
            supports_timing_fd()
        );

        #[cfg(unix)]
        {
            assert!(!has_timing_fd_dir(&[]));
            assert!(!has_timing_fd_dir(&["/nonexistent/mel_timing_fd_dir_12345"]));
            let tmp = std::env::temp_dir();
            let tmp_str = tmp.to_str().expect("utf-8 temp_dir");
            assert!(has_timing_fd_dir(&[
                "/nonexistent/mel_timing_fd_dir_12345",
                tmp_str,
            ]));
            let expected_live = std::path::Path::new("/dev/fd").is_dir()
                || std::path::Path::new("/proc/self/fd").is_dir();
            assert_eq!(supports_timing_fd(), expected_live);
        }
    }

    #[cfg(unix)]
    #[test]
    fn timing_fd_parsing_opening_and_window_lifecycle() {
        use std::os::fd::AsRawFd;

        struct TempFileGuard(std::path::PathBuf);
        impl Drop for TempFileGuard {
            fn drop(&mut self) {
                let _ = std::fs::remove_file(&self.0);
            }
        }

        for bad in ["", "   ", "0", "1", "2", "-1", "+3", "+42", "abc", "3x", "999999999999"] {
            assert_eq!(parse_timing_fd_str(bad), None, "expected None for {bad:?}");
        }
        assert_eq!(parse_timing_fd_str("3"), Some(3));
        assert_eq!(parse_timing_fd_str("  17 \n"), Some(17));

        assert!(open_timing_fd_file(u32::MAX).is_none());
        assert!(!TimingFd::from_raw_fd_num(0).is_enabled());
        assert!(!TimingFd::from_raw_fd_num(2).is_enabled());
        assert!(!TimingFd::from_raw_fd_num(u32::MAX).is_enabled());

        if !supports_timing_fd() {
            return;
        }

        let unique = format!(
            "mel_suite_timing_fd_{}_{}.tmp",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        );
        let path = std::env::temp_dir().join(unique);
        let _guard = TempFileGuard(path.clone());
        let backing = std::fs::OpenOptions::new()
            .create_new(true)
            .read(true)
            .append(true)
            .open(&path)
            .expect("create temp timing_fd file");
        let raw_fd = u32::try_from(backing.as_raw_fd()).expect("non-negative raw fd");
        assert!(raw_fd >= 3, "expected temp file fd >= 3, got {raw_fd}");

        // Repeatable + nested windows, then explicit close() on an active window.
        let mut tfd = TimingFd::from_raw_fd_num(raw_fd);
        assert!(tfd.is_enabled());
        assert!(tfd.begin_window());
        assert!(tfd.begin_window());
        tfd.end_window();
        tfd.end_window();
        assert!(tfd.begin_window());
        tfd.end_window();
        assert!(tfd.begin_window());
        tfd.close();
        assert!(!tfd.is_enabled());
        assert!(!tfd.begin_window());

        // Drop closes an active window cleanly too.
        {
            let mut drop_tfd = TimingFd::from_raw_fd_num(raw_fd);
            assert!(drop_tfd.is_enabled());
            assert!(drop_tfd.begin_window());
            assert!(drop_tfd.begin_window());
        }

        drop(backing);
        let contents = std::fs::read_to_string(&path).expect("read temp timing_fd file");
        assert_eq!(
            contents,
            "READY\nDONE\nREADY\nDONE\nREADY\nDONE\nREADY\nDONE\n"
        );
    }
}
