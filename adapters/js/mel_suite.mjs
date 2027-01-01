#!/usr/bin/env node
// Zero-dependency Melpomene Worker Protocol v1 adapter for JavaScript / TypeScript (Node.js).
//
// Use either as a composable library:
//   import { Suite } from './mel_suite.mjs';
//   const s = new Suite();
//   s.case('parse', () => parseDoc(doc), { expect: true });
//   await s.runMain();
//
// For lazy fixture initialization (skipping heavy setup on `--list` or filtered runs),
// untimed per-iteration setup/teardown/finalization (`measureEachThen`, `measureScoped`,
// `measureScopedThen`), or custom-stream testing, use `runWith`, `runWithIo`,
// `Suite.caseMeta`, and `Suite.caseTimed`:
//   import { runWith } from './mel_suite.mjs';
//
//   await runWith(async (init, s) => {
//     if (init.isList) {
//       s.caseMeta('db[cold]', { cold: true });
//       return;
//     }
//     s.caseTimed('db[cold]', (ctx) =>
//       ctx.measureEachThen(
//         () => resetCache(),
//         (cache) => queryDb(cache),
//         (rows) => ({ parity: rows.length }),
//       ),
//       { cold: true },
//     );
//   });
//
// Or as a thin CLI runner discovering `export function bench_*(b, init)` or `export default (b, init)`:
//   node mel_suite.mjs path/to/bench.mjs [-- <extra_args>...]

import fs from 'node:fs';
import path from 'node:path';
import readline from 'node:readline';
import { Readable } from 'node:stream';
import { pathToFileURL } from 'node:url';

export const PROTOCOL_VERSION = 1;
export const MAX_DIAGNOSTICS_BYTES = 16_384;

const DEFAULT_JIT_MIN_ITERS = 2000;
const MIN_TIMING_FD = 3;
const MAX_UINT32 = 0xffff_ffff;
const TIMING_PER_ITER_MAX_ITERS = 64;
const TIMING_MIN_UNTIMED_NS = 100_000n;
const TIMING_MIN_ITER_NS = 50_000n;
const TIMING_UNTIMED_RATIO_MUL = 10n;
const identity = (x) => x;

let _blackholeSink = null;

/** Prevents dead-code elimination of computed benchmark values. */
export function blackhole(value) {
  _blackholeSink = value;
}

function isPlainObject(val) {
  if (val === null || typeof val !== 'object' || Array.isArray(val)) return false;
  const proto = Object.getPrototypeOf(val);
  return proto === Object.prototype || proto === null;
}

function assertNotThenable(val, what) {
  if (val !== null && (typeof val === 'object' || typeof val === 'function') && typeof val.then === 'function') {
    throw new Error(`${what} returned a Promise/thenable; timed benchmark callbacks must be synchronous`);
  }
}

function parseTimingFd() {
  const rawFd = (process.env.MEL_TIMING_FD ?? '').trim();
  if (/^\d+$/.test(rawFd)) {
    const fd = Number.parseInt(rawFd, 10);
    if (fd >= MIN_TIMING_FD) return fd;
  }
  return -1;
}

function shouldBracketPerIter(iters, work0Ns, untimed0Ns) {
  return (
    iters <= TIMING_PER_ITER_MAX_ITERS ||
    untimed0Ns >= TIMING_MIN_UNTIMED_NS ||
    (work0Ns + untimed0Ns >= TIMING_MIN_ITER_NS && untimed0Ns * TIMING_UNTIMED_RATIO_MUL >= work0Ns)
  );
}

class TimingFd {
  #fd;
  #activeDepth = 0;

  constructor(fd = -1) {
    this.#fd = fd >= MIN_TIMING_FD ? fd : -1;
  }

  get enabled() {
    return this.#fd >= MIN_TIMING_FD;
  }

  begin() {
    if (this.#fd < MIN_TIMING_FD) return false;
    if (this.#activeDepth > 0) {
      this.#activeDepth += 1;
      return true;
    }
    try {
      fs.writeSync(this.#fd, 'READY\n');
      this.#activeDepth = 1;
      return true;
    } catch {
      this.#fd = -1;
      return false;
    }
  }

  end() {
    if (this.#activeDepth === 0) return;
    this.#activeDepth -= 1;
    if (this.#activeDepth === 0 && this.#fd >= MIN_TIMING_FD) {
      try {
        fs.writeSync(this.#fd, 'DONE\n');
      } catch {
        this.#fd = -1;
      }
    }
  }

  close() {
    if (this.#activeDepth > 0) {
      this.#activeDepth = 1;
      this.end();
    }
    this.#fd = -1;
  }
}

function defaultGroup(id) {
  const b = id.indexOf('[');
  const c = id.indexOf('::');
  const idx = b > 0 && c > 0 ? Math.min(b, c) : Math.max(b, c);
  return idx > 0 ? id.slice(0, idx) : id;
}

function parseFilter(pattern) {
  const inc = [];
  const exc = [];
  for (const raw of String(pattern ?? '').split(',')) {
    const term = raw.trim().toLowerCase();
    if (!term) continue;
    if (term.startsWith('!')) {
      const sub = term.slice(1).trim();
      if (sub) exc.push(sub);
    } else {
      const parts = term
        .split('+')
        .map((p) => p.trim())
        .filter(Boolean);
      if (parts.length > 0) inc.push(parts);
    }
  }
  return { inc, exc };
}

function matchesParsedFilter(parsed, target) {
  const lo = String(target).toLowerCase();
  if (parsed.exc.some((t) => lo.includes(t))) return false;
  return parsed.inc.length === 0 || parsed.inc.some((clause) => clause.every((p) => lo.includes(p)));
}

/** Matches `target` against Melpomene's case-insensitive filter syntax (`,` OR, `+` AND, `!` NOT). */
export function matchesFilter(pattern, target) {
  if (!pattern) return true;
  return matchesParsedFilter(parseFilter(pattern), target);
}

function normalizePhase(raw) {
  if (raw === 'warm' || raw === 'calibrate' || raw === 'smoke') return raw;
  return 'measure';
}

function normalizeInitMode(raw) {
  if (raw === 'list' || raw === 'smoke') return raw;
  return 'bench';
}

function encodeStrictJson(val, ctx) {
  return JSON.stringify(val, (_key, v) => {
    if (typeof v === 'number' && !Number.isFinite(v)) {
      throw new Error(`${ctx} contains non-finite number: ${String(v)}`);
    }
    if (typeof v === 'bigint') {
      throw new Error(`${ctx} contains unsupported bigint value`);
    }
    return v;
  });
}

function validateDiagnostics(diag, ctx = 'diagnostics') {
  if (!isPlainObject(diag)) {
    throw new Error(`${ctx} must be a JSON object`);
  }
  const encoded = encodeStrictJson(diag, ctx);
  if (encoded === undefined) {
    throw new Error(`${ctx} is not JSON-serializable`);
  }
  const byteLen = Buffer.byteLength(encoded, 'utf8');
  if (byteLen > MAX_DIAGNOSTICS_BYTES) {
    throw new Error(`${ctx} JSON exceeds maximum size of ${MAX_DIAGNOSTICS_BYTES} bytes (got ${byteLen})`);
  }
  return diag;
}

function validateOptNonNegInt(name, val) {
  if (val === undefined) return undefined;
  if (!Number.isSafeInteger(val) || val < 0) {
    throw new Error(`${name} must be a non-negative integer, got ${String(val)}`);
  }
  return val;
}

function toJsonParity(val, caseId) {
  if (val === undefined || val === null) return undefined;
  if (typeof val === 'number') {
    if (!Number.isFinite(val)) {
      throw new Error(`case '${caseId}' returned non-finite numeric parity: ${String(val)}`);
    }
    return val;
  }
  if (typeof val === 'string' || typeof val === 'boolean') return val;
  const serialized = encodeStrictJson(val, `case '${caseId}' parity`);
  if (serialized === undefined) {
    throw new Error(`case '${caseId}' returned non-serializable parity value`);
  }
  return serialized;
}

function resolveDiagnostics(overrideDiag, optDiag, arg, caseId) {
  if (overrideDiag !== undefined) {
    return validateDiagnostics(overrideDiag, `case '${caseId}' diagnostics`);
  }
  if (optDiag !== undefined) {
    const rawDiag = typeof optDiag === 'function' ? optDiag(arg) : optDiag;
    return validateDiagnostics(rawDiag, `case '${caseId}' diagnostics`);
  }
  return undefined;
}

function buildRuntimeReply(runtimeOpts) {
  if (!runtimeOpts) {
    return { jit: true, jit_min_iters: DEFAULT_JIT_MIN_ITERS };
  }
  const jit = runtimeOpts.jit !== undefined ? Boolean(runtimeOpts.jit) : true;
  const rt = { jit };
  const jitMin = validateOptNonNegInt('jitMinIters', runtimeOpts.jitMinIters);
  if (jitMin !== undefined) {
    rt.jit_min_iters = jitMin;
  } else if (jit) {
    rt.jit_min_iters = DEFAULT_JIT_MIN_ITERS;
  }
  const jitLoop = validateOptNonNegInt('jitLoopIters', runtimeOpts.jitLoopIters);
  if (jitLoop !== undefined) rt.jit_loop_iters = jitLoop;
  const minWarm = validateOptNonNegInt('minWarmIters', runtimeOpts.minWarmIters);
  if (minWarm !== undefined) rt.min_warm_iters = minWarm;
  const minWarmMs = validateOptNonNegInt('minWarmMs', runtimeOpts.minWarmMs);
  if (minWarmMs !== undefined) rt.min_warm_ms = minWarmMs;
  return rt;
}

/** Context parsed from Melpomene's `init` command before case registration. */
export class InitCtx {
  #parsedFilter;

  constructor({ mode = 'bench', filter = null, jit = false, seed = 1 } = {}) {
    this.mode = normalizeInitMode(mode);
    const trimmedFilter = typeof filter === 'string' ? filter.trim() : '';
    this.filter = trimmedFilter || null;
    this.jit = Boolean(jit);
    this.seed = Number.isInteger(seed) && seed >= 0 && seed <= MAX_UINT32 ? seed : 1;
    this.#parsedFilter = this.filter !== null ? parseFilter(this.filter) : null;
  }

  get isList() {
    return this.mode === 'list';
  }

  get isSmoke() {
    return this.mode === 'smoke';
  }

  selected(id) {
    return this.#parsedFilter === null || matchesParsedFilter(this.#parsedFilter, id);
  }
}

const SCOPE_TIMER_KEY = Symbol('ScopeTimer');
let readScopeTimer;
let expireScopeTimer;

/** Per-iteration timed-section controller passed to `RunCtx.measureScoped*` callbacks. */
export class ScopeTimer {
  #caseId;
  #timingFd;
  #bracketTiming;
  #elapsedNs = 0n;
  #bracketNs = 0n;
  #calls = 0;
  #inTime = false;
  #expired = false;

  static {
    readScopeTimer = (timer) => ({
      elapsedNs: timer.#elapsedNs,
      bracketNs: timer.#bracketNs,
      calls: timer.#calls,
    });
    expireScopeTimer = (timer) => {
      timer.#expired = true;
    };
  }

  constructor(key, caseId, timingFd = null, bracketTiming = false) {
    if (key !== SCOPE_TIMER_KEY) {
      throw new TypeError('ScopeTimer cannot be constructed directly');
    }
    this.#caseId = caseId;
    this.#timingFd = timingFd;
    this.#bracketTiming = bracketTiming;
  }

  /** Times `work()`, blackholes its result, and brackets `[READY, DONE]` during live profiling. */
  time(work) {
    if (this.#expired) {
      throw new Error('ScopeTimer cannot be used outside its measureScoped iteration');
    }
    if (this.#inTime) {
      throw new Error('nested ScopeTimer.time() calls are not allowed');
    }
    this.#inTime = true;
    let opened = false;
    let value;
    try {
      if (this.#bracketTiming && this.#timingFd?.enabled) {
        const b0 = process.hrtime.bigint();
        opened = this.#timingFd.begin();
        const bdt = process.hrtime.bigint() - b0;
        if (bdt > 0n) this.#bracketNs += bdt;
      }
      const t0 = process.hrtime.bigint();
      try {
        value = work();
        _blackholeSink = value;
      } finally {
        const dt = process.hrtime.bigint() - t0;
        if (opened) {
          const e0 = process.hrtime.bigint();
          opened = false;
          this.#timingFd?.end();
          const edt = process.hrtime.bigint() - e0;
          if (edt > 0n) this.#bracketNs += edt;
        }
        if (dt > 0n) this.#elapsedNs += dt;
        this.#calls += 1;
      }
    } finally {
      if (opened) {
        opened = false;
        this.#timingFd?.end();
      }
      this.#inTime = false;
    }
    assertNotThenable(value, `case '${this.#caseId}'`);
    return value;
  }
}

/** Per-command timing context passed to `Suite.caseTimed` callbacks. */
export class RunCtx {
  #timingFd;

  constructor(id, iters, phase, round = null, timingFd = null) {
    if (!Number.isSafeInteger(iters) || iters < 0) {
      throw new Error(`iters must be a non-negative integer, got ${String(iters)}`);
    }
    this.id = id;
    this.iters = iters;
    this.phase = normalizePhase(phase);
    this.round = round;
    this.#timingFd = timingFd instanceof TimingFd ? timingFd : null;
  }

  #activeTimingFd() {
    return this.phase === 'measure' && this.#timingFd?.enabled ? this.#timingFd : null;
  }

  /** Times `this.iters` contiguous calls to `work(iterIdx)` returning a `RunOut` object. */
  measure(work) {
    return this.measureThen(work, identity);
  }

  /** Times `this.iters` calls to `work(iterIdx)`, then invokes `finish(last)` outside the timer. */
  measureThen(work, finish) {
    if (this.iters === 0) return { totalNs: 0, out: {} };
    let last;
    const tfd = this.#activeTimingFd();
    const opened = tfd?.begin() ?? false;
    const t0 = process.hrtime.bigint();
    let totalNs;
    try {
      for (let i = 0; i < this.iters; i++) {
        last = work(i);
        _blackholeSink = last;
      }
      totalNs = Number(process.hrtime.bigint() - t0);
    } finally {
      if (opened) tfd?.end();
    }
    assertNotThenable(last, `case '${this.id}'`);
    return this.#finishTimed(totalNs, last, finish);
  }

  /** Runs untimed `setup(iterIdx)` / optional `teardown(state)` around each timed `work(state)`. */
  measureEach(setup, work, opts = {}) {
    return this.measureEachThen(setup, work, identity, opts);
  }

  #runEachIter(i, setup, work, teardown, bracketFd, measureUntimed = false) {
    const u0 = measureUntimed ? process.hrtime.bigint() : 0n;
    const state = setup(i);
    let untimedNs = measureUntimed ? process.hrtime.bigint() - u0 : 0n;
    if (untimedNs < 0n) untimedNs = 0n;
    assertNotThenable(state, `case '${this.id}' setup`);
    let hasBodyErr = false;
    let elapsed = 0n;
    let value;
    try {
      const opened = bracketFd?.begin() ?? false;
      const t0 = process.hrtime.bigint();
      try {
        value = work(state);
        _blackholeSink = value;
        elapsed = process.hrtime.bigint() - t0;
      } finally {
        if (opened) bracketFd?.end();
      }
      assertNotThenable(value, `case '${this.id}'`);
    } catch (err) {
      hasBodyErr = true;
      throw err;
    } finally {
      if (typeof teardown === 'function') {
        if (!hasBodyErr) {
          const td0 = measureUntimed ? process.hrtime.bigint() : 0n;
          const tdRes = teardown(state);
          if (measureUntimed) {
            const tdt = process.hrtime.bigint() - td0;
            if (tdt > 0n) untimedNs += tdt;
          }
          assertNotThenable(tdRes, `case '${this.id}' teardown`);
        } else {
          try {
            teardown(state);
          } catch {
            // Preserve primary body error.
          }
        }
      }
    }
    return [elapsed > 0n ? elapsed : 0n, value, untimedNs];
  }

  /** Runs untimed `setup(iterIdx)` / optional `teardown(state)` per iter and `finish(last)` after. */
  measureEachThen(setup, work, finish, opts = {}) {
    if (this.iters === 0) return { totalNs: 0, out: {} };
    const teardown = opts?.teardown;
    const tfd = this.#activeTimingFd();
    let totalNs = 0n;
    let last;
    if (tfd === null) {
      for (let i = 0; i < this.iters; i++) {
        const [dt, value] = this.#runEachIter(i, setup, work, teardown, null);
        totalNs += dt;
        last = value;
      }
    } else {
      const [work0Ns, firstVal, untimed0Ns] = this.#runEachIter(0, setup, work, teardown, tfd, true);
      totalNs += work0Ns;
      last = firstVal;
      if (this.iters > 1) {
        if (shouldBracketPerIter(this.iters, work0Ns, untimed0Ns)) {
          for (let i = 1; i < this.iters; i++) {
            const [dt, value] = this.#runEachIter(i, setup, work, teardown, tfd);
            totalNs += dt;
            last = value;
          }
        } else {
          const opened = tfd.begin();
          try {
            for (let i = 1; i < this.iters; i++) {
              const [dt, value] = this.#runEachIter(i, setup, work, teardown, null);
              totalNs += dt;
              last = value;
            }
          } finally {
            if (opened) tfd.end();
          }
        }
      }
    }
    return this.#finishTimed(Number(totalNs), last, finish);
  }

  #runScopedIter(i, work, tfd, bracketTiming) {
    const timer = new ScopeTimer(SCOPE_TIMER_KEY, this.id, tfd, bracketTiming);
    let value;
    try {
      value = work(i, timer);
    } finally {
      expireScopeTimer(timer);
    }
    assertNotThenable(value, `case '${this.id}'`);
    const { elapsedNs, bracketNs, calls } = readScopeTimer(timer);
    if (calls === 0) {
      throw new Error('measureScoped iteration completed without calling timer.time()');
    }
    _blackholeSink = value;
    return [elapsedNs, value, bracketNs];
  }

  /** Runs `work(iterIdx, timer)` per iter, timing only sections bracketed by `timer.time(...)`. */
  measureScoped(work) {
    return this.measureScopedThen(work, identity);
  }

  /** Runs `work(iterIdx, timer)` per iter and invokes `finish(last)` strictly outside the timer. */
  measureScopedThen(work, finish) {
    if (this.iters === 0) return { totalNs: 0, out: {} };
    const tfd = this.#activeTimingFd();
    let totalNs = 0n;
    let last;
    if (tfd === null) {
      for (let i = 0; i < this.iters; i++) {
        const [dt, value] = this.#runScopedIter(i, work, null, false);
        totalNs += dt;
        last = value;
      }
    } else {
      const s0 = process.hrtime.bigint();
      const [work0Ns, firstVal, bracket0Ns] = this.#runScopedIter(0, work, tfd, true);
      const iter0Ns = process.hrtime.bigint() - s0;
      totalNs += work0Ns;
      last = firstVal;
      if (this.iters > 1) {
        const accounted0Ns = work0Ns + bracket0Ns;
        const untimed0Ns = iter0Ns > accounted0Ns ? iter0Ns - accounted0Ns : 0n;
        if (shouldBracketPerIter(this.iters, work0Ns, untimed0Ns)) {
          for (let i = 1; i < this.iters; i++) {
            const [dt, value] = this.#runScopedIter(i, work, tfd, true);
            totalNs += dt;
            last = value;
          }
        } else {
          const opened = tfd.begin();
          try {
            for (let i = 1; i < this.iters; i++) {
              const [dt, value] = this.#runScopedIter(i, work, null, false);
              totalNs += dt;
              last = value;
            }
          } finally {
            if (opened) tfd.end();
          }
        }
      }
    }
    return this.#finishTimed(Number(totalNs), last, finish);
  }

  #finishTimed(totalNs, last, finish) {
    const out = finish(last);
    assertNotThenable(out, `case '${this.id}' finish`);
    if (out !== undefined && !isPlainObject(out)) {
      throw new Error(`case '${this.id}' finish callback must return a RunOut object`);
    }
    return { totalNs, out: out ?? {} };
  }
}

function parseInitCtx(req) {
  return new InitCtx({
    mode: typeof req.mode === 'string' ? req.mode : 'bench',
    filter: typeof req.filter === 'string' ? req.filter : null,
    jit: typeof req.jit === 'boolean' ? req.jit : false,
    seed: req.seed,
  });
}

function writeErrorReply(writeFn, err) {
  try {
    let msg = 'worker error';
    if (err && typeof err.message === 'string' && err.message.trim()) {
      msg = err.message;
    } else if (err !== undefined && err !== null) {
      msg = String(err) || 'worker error';
    }
    writeFn(JSON.stringify({ ok: false, error: msg }) + '\n');
  } catch {
    // Preserve original failure if output stream is closed or err cannot be stringified.
  }
}

async function driveWorkerIo(input, writeFn, { onInit, timingFd = -1 }) {
  const hasGc = typeof globalThis.gc === 'function';
  const tfd = new TimingFd(timingFd);
  let suite = null;

  const streamInput = typeof input === 'string' ? Readable.from([input]) : input;
  const rl = readline.createInterface({ input: streamInput, crlfDelay: Infinity });

  try {
    for await (const raw of rl) {
      const line = raw.trim();
      if (!line) continue;
      try {
        let req;
        try {
          req = JSON.parse(line);
        } catch (err) {
          throw new Error(`malformed JSON request: ${err.message}`);
        }
        if (!isPlainObject(req)) {
          throw new Error('malformed JSON request: expected JSON object');
        }

        switch (req.cmd) {
          case 'init': {
            if (suite !== null) {
              throw new Error('duplicate init command');
            }
            const initCtx = parseInitCtx(req);
            suite = await onInit(initCtx);
            for (const entry of suite._cases) {
              if (entry.meta.diagnostics !== undefined) {
                validateDiagnostics(entry.meta.diagnostics, `case '${entry.meta.id}' diagnostics`);
              }
            }
            const capabilities = hasGc ? ['gc', 'timing_fd'] : ['timing_fd'];
            const reply = {
              protocol: PROTOCOL_VERSION,
              cases: suite._cases.map((c) => c.meta),
              capabilities,
              runtime: buildRuntimeReply(suite._runtime),
            };
            writeFn(encodeStrictJson(reply, 'init reply') + '\n');
            break;
          }
          case 'gc': {
            if (suite === null) {
              throw new Error("received 'gc' before 'init'");
            }
            _blackholeSink = null;
            if (hasGc) globalThis.gc();
            writeFn('{"ok":true}\n');
            break;
          }
          case 'run': {
            if (suite === null) {
              throw new Error("received 'run' before 'init'");
            }
            if (!Number.isInteger(req.idx) || req.idx < 0 || req.idx >= suite._cases.length) {
              throw new Error(`case idx out of range: ${String(req.idx)}`);
            }
            if (!Number.isSafeInteger(req.iters) || req.iters < 1) {
              throw new Error(`invalid iters: ${String(req.iters)}`);
            }
            const entry = suite._cases[req.idx];
            if (!entry || !entry.active || !entry.fn) {
              throw new Error(`cannot run skipped or metadata-only case '${entry?.meta?.id ?? req.idx}'`);
            }
            const phase = normalizePhase(typeof req.phase === 'string' ? req.phase : undefined);
            const round =
              Number.isSafeInteger(req.round) && req.round >= 0 ? req.round : null;
            const activeTfd = phase === 'measure' && tfd.enabled ? tfd : null;

            const caseId = entry.meta.id;
            const iters = req.iters;
            const cpu0 = process.cpuUsage();
            let totalNs;
            let cpu;
            let jsonPar;
            let effExtraInfo;
            let effDiag;

            if (entry.isTimed) {
              const ctx = new RunCtx(caseId, iters, phase, round, activeTfd);
              let timed;
              try {
                timed = entry.fn(ctx);
              } finally {
                activeTfd?.end();
              }
              assertNotThenable(timed, `case '${caseId}'`);
              cpu = process.cpuUsage(cpu0);
              if (!isPlainObject(timed) || !Number.isSafeInteger(timed.totalNs) || timed.totalNs < 0) {
                throw new Error(`case '${caseId}' timed callback must return { totalNs >= 0, out? }`);
              }
              if (timed.out !== undefined && !isPlainObject(timed.out)) {
                throw new Error(`case '${caseId}' TimedOut.out must be an object`);
              }
              const out = timed.out ?? {};
              totalNs = timed.totalNs;
              jsonPar = toJsonParity(out.parity, caseId);
              effExtraInfo = out.extraInfo !== undefined ? out.extraInfo : entry.opts.extraInfo;
              effDiag = resolveDiagnostics(out.diagnostics, entry.opts.diagnostics, out, caseId);
            } else {
              const opened = activeTfd?.begin() ?? false;
              const t0 = process.hrtime.bigint();
              let last;
              try {
                for (let i = 0; i < iters; i++) {
                  last = entry.fn();
                }
                totalNs = Number(process.hrtime.bigint() - t0);
              } finally {
                if (opened) activeTfd?.end();
              }
              cpu = process.cpuUsage(cpu0);
              assertNotThenable(last, `case '${caseId}'`);
              if (Object.hasOwn(entry.opts, 'expect')) {
                const exp = entry.opts.expect;
                const ok = typeof exp === 'function' ? Boolean(exp(last)) : last === exp;
                if (!ok) throw new Error(`case '${caseId}' failed expect check: got ${String(last)}`);
              }
              const par =
                typeof entry.opts.parity === 'function'
                  ? entry.opts.parity(last)
                  : entry.opts.parity !== undefined
                    ? entry.opts.parity
                    : last;
              assertNotThenable(par, `case '${caseId}' parity`);
              jsonPar = toJsonParity(par, caseId);
              effExtraInfo = entry.opts.extraInfo;
              effDiag = resolveDiagnostics(undefined, entry.opts.diagnostics, last, caseId);
            }

            const rep = {
              iters,
              total_ns: totalNs,
              user_ns: cpu.user * 1000,
              sys_ns: cpu.system * 1000,
            };
            if (jsonPar !== undefined) rep.parity = jsonPar;
            if (effExtraInfo !== undefined) rep.extra_info = effExtraInfo;
            if (effDiag !== undefined) rep.diagnostics = effDiag;
            writeFn(encodeStrictJson(rep, `case '${caseId}' reply`) + '\n');
            break;
          }
          case 'quit':
            return;
          default:
            throw new Error(`unknown worker command: ${String(req.cmd)}`);
        }
      } catch (err) {
        writeErrorReply(writeFn, err);
        throw err;
      }
    }
  } finally {
    tfd.close();
    rl.close();
  }
}

async function withStdoutIsolated(fn) {
  const hadOwnWrite = Object.hasOwn(process.stdout, 'write');
  const origStdout = process.stdout.write;
  const stdoutWrite = origStdout.bind(process.stdout);
  const stderrWrite = process.stderr.write.bind(process.stderr);
  // Route user `console.log` / `process.stdout.write` to stderr while keeping protocol replies on real stdout.
  process.stdout.write = stderrWrite;
  try {
    return await fn(stdoutWrite);
  } finally {
    if (hadOwnWrite) process.stdout.write = origStdout;
    else delete process.stdout.write;
  }
}

export class Suite {
  #filter;
  #seen = new Set();

  constructor(group = '', args = process.argv.slice(2), opts = {}) {
    this._group = group;
    this.args = [...args];
    this.init = opts?.init ?? null;
    this._runtime = opts?.runtime ?? null;
    const filterSrc = this.init !== null ? (this.init.filter ?? '') : (process.env.MEL_SUITE_FILTER ?? '');
    this.#filter = filterSrc ? parseFilter(filterSrc) : null;
    this._cases = [];
  }

  /** Configures optional runtime hints reported in the `init` reply. */
  setRuntime(runtime) {
    this._runtime = runtime;
    return this;
  }

  #computeFullId(name) {
    const g = String(this._group ?? '').trim();
    const n = String(name ?? '').trim();
    if (!g) return n;
    if (!n || n === g) return g;
    if (n.startsWith(`${g}[`)) return n;
    return `${g}[${n}]`;
  }

  _fullId(name) {
    const id = this.#computeFullId(name);
    if (!id) throw new Error('suite case id must be non-blank');
    return id;
  }

  /** Optional pre-filter hint so benchmarks can skip expensive fixture setup. */
  selected(name) {
    const id = this.#computeFullId(name);
    if (!id) return false;
    return this.#filter === null || matchesParsedFilter(this.#filter, id);
  }

  #buildMeta(name, opts = {}, skipped = undefined) {
    const id = this._fullId(name);
    if (this.#seen.has(id)) throw new Error(`duplicate suite case id: ${id}`);
    const grpRaw = opts.group !== undefined ? String(opts.group).trim() : String(this._group ?? '').trim();
    const meta = { id, group: grpRaw || defaultGroup(id) };
    if (skipped !== undefined) meta.skipped = skipped;
    if (opts.cold) meta.cold = true;
    if (opts.iters !== undefined) meta.iters = opts.iters;
    if (opts.minIters !== undefined) meta.min_iters = opts.minIters;
    if (opts.maxIters !== undefined) meta.max_iters = opts.maxIters;
    if (opts.warmupIters !== undefined) meta.warmup_iters = opts.warmupIters;
    if (opts.maxWarmupMs !== undefined) meta.max_warmup_ms = opts.maxWarmupMs;
    if (opts.rounds !== undefined) meta.rounds = opts.rounds;
    if (opts.targetMs !== undefined) meta.target_ms = opts.targetMs;
    if (opts.extraInfo !== undefined) meta.extra_info = opts.extraInfo;
    if (opts.diagnostics !== undefined && typeof opts.diagnostics !== 'function') {
      meta.diagnostics = validateDiagnostics(opts.diagnostics, `case '${id}' diagnostics`);
    }
    this.#seen.add(id);
    return meta;
  }

  #applyInit(initCtx) {
    this.init = initCtx;
    this.#filter = initCtx.filter !== null ? parseFilter(initCtx.filter) : null;
    return this;
  }

  skip(name, reason = 'skipped', opts = {}) {
    const cleanReason = String(reason ?? '').trim() || 'skipped';
    const meta = this.#buildMeta(name, opts, cleanReason);
    this._cases.push({ meta, fn: null, opts, active: false, isTimed: false });
  }

  /** Registers metadata for a case without a runnable body (for fast `init.isList` discovery). */
  caseMeta(name, opts = {}) {
    const meta = this.#buildMeta(name, opts);
    this._cases.push({ meta, fn: null, opts, active: false, isTimed: false });
  }

  case(name, fn, opts = {}) {
    const meta = this.#buildMeta(name, opts);
    this._cases.push({ meta, fn, opts, active: true, isTimed: false });
  }

  /** Registers a case with explicit per-round / per-iteration timing control via `RunCtx`. */
  caseTimed(name, fn, opts = {}) {
    const meta = this.#buildMeta(name, opts);
    this._cases.push({ meta, fn, opts, active: true, isTimed: true });
  }

  /** Runs the Worker Protocol v1 loop over custom streams (no stdout hijack or `MEL_TIMING_FD`). */
  async runIo(input, output) {
    await driveWorkerIo(input, (chunk) => output.write(chunk), {
      onInit: (initCtx) => this.#applyInit(initCtx),
      timingFd: -1,
    });
  }

  async runMain() {
    await withStdoutIsolated((stdoutWrite) =>
      driveWorkerIo(process.stdin, stdoutWrite, {
        onInit: (initCtx) => this.#applyInit(initCtx),
        timingFd: parseTimingFd(),
      }),
    );
  }
}

async function initSuiteWith(initCtx, setup, args, runtime) {
  const suite = new Suite('', args, { init: initCtx, runtime: runtime ?? null });
  await setup(initCtx, suite);
  return suite;
}

/** Runs a Worker Protocol v1 session with lazy registration after reading Melpomene's `init`. */
export async function runWith(setup, opts = {}) {
  await withStdoutIsolated((stdoutWrite) =>
    driveWorkerIo(process.stdin, stdoutWrite, {
      onInit: (initCtx) => initSuiteWith(initCtx, setup, opts.args ?? process.argv.slice(2), opts.runtime),
      timingFd: parseTimingFd(),
    }),
  );
}

/** Runs a lazy Worker Protocol v1 session against custom streams for deterministic testing. */
export async function runWithIo(input, output, setup, opts = {}) {
  await driveWorkerIo(input, (chunk) => output.write(chunk), {
    onInit: (initCtx) => initSuiteWith(initCtx, setup, opts.args ?? [], opts.runtime),
    timingFd: -1,
  });
}

function splitCliArgs(argv) {
  const targets = [];
  let extra = [];
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--') {
      extra = argv.slice(i + 1);
      break;
    }
    if (argv[i].startsWith('-')) {
      extra = argv.slice(i);
      break;
    }
    targets.push(argv[i]);
  }
  return { targets, extra };
}

function isSymlinkToDir(full) {
  try {
    return fs.statSync(full).isDirectory();
  } catch {
    return false;
  }
}

function discoverFiles(targets) {
  const out = [];
  const activeDirs = new Set();
  const walkDir = (dir) => {
    let realDir = dir;
    try {
      realDir = fs.realpathSync(dir);
    } catch {
      // Fall back to lexical path if realpath cannot be resolved.
    }
    if (activeDirs.has(realDir)) return;
    activeDirs.add(realDir);
    try {
      const entries = fs
        .readdirSync(dir, { withFileTypes: true })
        .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
      for (const ent of entries) {
        if (ent.name.startsWith('_')) continue;
        const full = path.join(dir, ent.name);
        if (ent.isDirectory() || (ent.isSymbolicLink() && isSymlinkToDir(full))) {
          walkDir(full);
        } else if (ent.name.endsWith('.mjs') || ent.name.endsWith('.js')) {
          out.push(full);
        }
      }
    } finally {
      activeDirs.delete(realDir);
    }
  };
  for (const t of targets) {
    if (fs.statSync(t).isDirectory()) walkDir(t);
    else out.push(t);
  }
  return out;
}

function isMainModule() {
  if (!process.argv[1]) return false;
  try {
    return fs.realpathSync(process.argv[1]) === fs.realpathSync(import.meta.filename);
  } catch {
    return path.resolve(process.argv[1]) === import.meta.filename;
  }
}

if (isMainModule()) {
  const { targets, extra } = splitCliArgs(process.argv.slice(2));
  if (targets.length === 0) {
    console.error('usage: mel_suite.mjs <bench_file_or_dir>... [-- <script_args>...]');
    process.exit(1);
  }
  const files = discoverFiles(targets);
  await runWith(
    async (init, suite) => {
      for (const file of files) {
        const mod = await import(pathToFileURL(path.resolve(file)).href);
        if (typeof mod.default === 'function') {
          await mod.default(suite, init);
        }
        for (const key of Object.keys(mod).sort()) {
          if (key.startsWith('bench_') && typeof mod[key] === 'function') {
            const prev = suite._group;
            suite._group = key;
            try {
              await mod[key](suite, init);
            } finally {
              suite._group = prev;
            }
          }
        }
      }
    },
    { args: extra },
  );
}
