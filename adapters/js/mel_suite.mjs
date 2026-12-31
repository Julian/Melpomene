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
// untimed per-iteration setup/teardown/finalization, or custom-stream testing, use
// `runWith`, `runWithIo`, `Suite.caseMeta`, and `Suite.caseTimed`:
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
import { fileURLToPath, pathToFileURL } from 'node:url';

export const PROTOCOL_VERSION = 1;
export const MAX_DIAGNOSTICS_BYTES = 16_384;

const DEFAULT_JIT_MIN_ITERS = 2000;
const MIN_TIMING_FD = 3;
const MAX_UINT32 = 0xffff_ffff;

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

function emitTimingSignal(fd, msg) {
  if (fd >= MIN_TIMING_FD) {
    try {
      fs.writeSync(fd, msg);
    } catch {
      // Ignore closed/unavailable timing pipe.
    }
  }
}

function defaultGroup(id) {
  let best = id.length;
  for (const sep of ['[', '::']) {
    const idx = id.indexOf(sep);
    if (idx > 0 && idx < best) best = idx;
  }
  return best < id.length ? id.slice(0, best) : id;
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
  constructor({ mode = 'bench', filter = null, jit = false, seed = 1 } = {}) {
    this.mode = normalizeInitMode(mode);
    const trimmedFilter = typeof filter === 'string' ? filter.trim() : '';
    this.filter = trimmedFilter || null;
    this.jit = Boolean(jit);
    this.seed = Number.isInteger(seed) && seed >= 0 && seed <= MAX_UINT32 ? seed : 1;
    this._parsedFilter = parseFilter(this.filter ?? '');
  }

  get isList() {
    return this.mode === 'list';
  }

  get isSmoke() {
    return this.mode === 'smoke';
  }

  selected(id) {
    if (this.filter === null) return true;
    return matchesParsedFilter(this._parsedFilter, id);
  }
}

/** Per-command timing context passed to `Suite.caseTimed` callbacks. */
export class RunCtx {
  constructor(id, iters, phase, round = null) {
    if (!Number.isSafeInteger(iters) || iters < 0) {
      throw new Error(`iters must be a non-negative integer, got ${String(iters)}`);
    }
    this.id = id;
    this.iters = iters;
    this.phase = normalizePhase(phase);
    this.round = round;
  }

  /** Times `this.iters` contiguous calls to `work(iterIdx)` returning a `RunOut` object. */
  measure(work) {
    return this.measureThen(work, (r) => r);
  }

  /** Times `this.iters` calls to `work(iterIdx)`, then invokes `finish(last)` outside the timer. */
  measureThen(work, finish) {
    if (this.iters === 0) return { totalNs: 0, out: {} };
    let last;
    const t0 = process.hrtime.bigint();
    for (let i = 0; i < this.iters; i++) {
      const value = work(i);
      _blackholeSink = value;
      last = value;
    }
    const totalNs = Number(process.hrtime.bigint() - t0);
    assertNotThenable(last, `case '${this.id}'`);
    const out = finish(last);
    assertNotThenable(out, `case '${this.id}' finish`);
    if (out !== undefined && !isPlainObject(out)) {
      throw new Error(`case '${this.id}' finish callback must return a RunOut object`);
    }
    return { totalNs, out: out ?? {} };
  }

  /** Runs untimed `setup(iterIdx)` / optional `teardown(state)` around each timed `work(state)`. */
  measureEach(setup, work, opts = {}) {
    return this.measureEachThen(setup, work, (r) => r, opts);
  }

  /** Runs untimed `setup(iterIdx)` / optional `teardown(state)` per iter and `finish(last)` after. */
  measureEachThen(setup, work, finish, opts = {}) {
    if (this.iters === 0) return { totalNs: 0, out: {} };
    const teardown = opts?.teardown;
    let totalNs = 0n;
    let last;
    for (let i = 0; i < this.iters; i++) {
      const state = setup(i);
      assertNotThenable(state, `case '${this.id}' setup`);
      let bodyErr;
      let hasBodyErr = false;
      try {
        const t0 = process.hrtime.bigint();
        const value = work(state);
        _blackholeSink = value;
        const elapsed = process.hrtime.bigint() - t0;
        assertNotThenable(value, `case '${this.id}'`);
        totalNs += elapsed;
        last = value;
      } catch (err) {
        bodyErr = err;
        hasBodyErr = true;
        throw err;
      } finally {
        if (typeof teardown === 'function') {
          if (!hasBodyErr) {
            const tdRes = teardown(state);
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
    }
    const out = finish(last);
    assertNotThenable(out, `case '${this.id}' finish`);
    if (out !== undefined && !isPlainObject(out)) {
      throw new Error(`case '${this.id}' finish callback must return a RunOut object`);
    }
    return { totalNs: Number(totalNs), out: out ?? {} };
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
  let timingReady = false;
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

        if (req.cmd === 'init') {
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
          const capabilities = ['timing_fd'];
          if (hasGc) capabilities.unshift('gc');
          const reply = {
            protocol: PROTOCOL_VERSION,
            cases: suite._cases.map((c) => c.meta),
            capabilities,
            runtime: buildRuntimeReply(suite._runtime),
          };
          writeFn(encodeStrictJson(reply, 'init reply') + '\n');
        } else if (req.cmd === 'gc') {
          if (suite === null) {
            throw new Error("received 'gc' before 'init'");
          }
          _blackholeSink = null;
          if (hasGc) globalThis.gc();
          writeFn('{"ok":true}\n');
        } else if (req.cmd === 'run') {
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
          if (phase === 'measure' && !timingReady) {
            emitTimingSignal(timingFd, 'READY\n');
            timingReady = true;
          }

          const iters = req.iters;
          const cpu0 = process.cpuUsage();
          let totalNs;
          let jsonPar;
          let effExtraInfo;
          let effDiag;

          if (entry.isTimed) {
            const ctx = new RunCtx(entry.meta.id, iters, phase, round);
            const timed = entry.fn(ctx);
            assertNotThenable(timed, `case '${entry.meta.id}'`);
            const cpu = process.cpuUsage(cpu0);
            if (!isPlainObject(timed) || !Number.isSafeInteger(timed.totalNs) || timed.totalNs < 0) {
              throw new Error(`case '${entry.meta.id}' timed callback must return { totalNs >= 0, out? }`);
            }
            if (timed.out !== undefined && !isPlainObject(timed.out)) {
              throw new Error(`case '${entry.meta.id}' TimedOut.out must be an object`);
            }
            const out = timed.out ?? {};
            totalNs = timed.totalNs;
            jsonPar = toJsonParity(out.parity, entry.meta.id);
            effExtraInfo = out.extraInfo !== undefined ? out.extraInfo : entry.opts.extraInfo;
            if (out.diagnostics !== undefined) {
              effDiag = validateDiagnostics(out.diagnostics, `case '${entry.meta.id}' diagnostics`);
            } else if (entry.opts.diagnostics !== undefined) {
              const rawDiag =
                typeof entry.opts.diagnostics === 'function'
                  ? entry.opts.diagnostics(out)
                  : entry.opts.diagnostics;
              effDiag = validateDiagnostics(rawDiag, `case '${entry.meta.id}' diagnostics`);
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
            writeFn(encodeStrictJson(rep, `case '${entry.meta.id}' reply`) + '\n');
          } else {
            const t0 = process.hrtime.bigint();
            let last;
            for (let i = 0; i < iters; i++) {
              last = entry.fn();
            }
            totalNs = Number(process.hrtime.bigint() - t0);
            const cpu = process.cpuUsage(cpu0);
            assertNotThenable(last, `case '${entry.meta.id}'`);
            if ('expect' in entry.opts) {
              const exp = entry.opts.expect;
              const ok = typeof exp === 'function' ? Boolean(exp(last)) : last === exp;
              if (!ok) throw new Error(`case '${entry.meta.id}' failed expect check: got ${String(last)}`);
            }
            const rep = {
              iters,
              total_ns: totalNs,
              user_ns: cpu.user * 1000,
              sys_ns: cpu.system * 1000,
            };
            const par =
              typeof entry.opts.parity === 'function'
                ? entry.opts.parity(last)
                : entry.opts.parity !== undefined
                  ? entry.opts.parity
                  : last;
            assertNotThenable(par, `case '${entry.meta.id}' parity`);
            jsonPar = toJsonParity(par, entry.meta.id);
            if (jsonPar !== undefined) rep.parity = jsonPar;
            if (entry.opts.extraInfo !== undefined) rep.extra_info = entry.opts.extraInfo;
            if (entry.opts.diagnostics !== undefined) {
              const rawDiag =
                typeof entry.opts.diagnostics === 'function'
                  ? entry.opts.diagnostics(last)
                  : entry.opts.diagnostics;
              rep.diagnostics = validateDiagnostics(rawDiag, `case '${entry.meta.id}' diagnostics`);
            }
            writeFn(encodeStrictJson(rep, `case '${entry.meta.id}' reply`) + '\n');
          }
        } else if (req.cmd === 'quit') {
          if (timingReady) {
            emitTimingSignal(timingFd, 'DONE\n');
            timingReady = false;
          }
          rl.close();
          return;
        } else {
          throw new Error(`unknown worker command: ${String(req.cmd)}`);
        }
      } catch (err) {
        writeErrorReply(writeFn, err);
        throw err;
      }
    }
  } finally {
    if (timingReady) {
      emitTimingSignal(timingFd, 'DONE\n');
      timingReady = false;
    }
    rl.close();
  }
}

export class Suite {
  constructor(group = '', args = process.argv.slice(2), opts = {}) {
    this._group = group;
    this.args = [...args];
    this.init = opts?.init ?? null;
    this._runtime = opts?.runtime ?? null;
    const filterSrc = this.init !== null ? (this.init.filter ?? '') : (process.env.MEL_SUITE_FILTER ?? '');
    this._filter = parseFilter(filterSrc);
    this._cases = [];
    this._seen = new Set();
  }

  /** Configures optional runtime hints reported in the `init` reply. */
  setRuntime(runtime) {
    this._runtime = runtime;
    return this;
  }

  _computeFullId(name) {
    const g = String(this._group ?? '').trim();
    const n = String(name ?? '').trim();
    if (!g) return n;
    if (!n || n === g) return g;
    if (n.startsWith(`${g}[`)) return n;
    return `${g}[${n}]`;
  }

  _fullId(name) {
    const id = this._computeFullId(name);
    if (!id) throw new Error('suite case id must be non-blank');
    return id;
  }

  /** Optional pre-filter hint so benchmarks can skip expensive fixture setup. */
  selected(name) {
    const id = this._computeFullId(name);
    if (!id) return false;
    return matchesParsedFilter(this._filter, id);
  }

  _buildMeta(name, opts = {}, skipped = undefined) {
    const id = this._fullId(name);
    if (this._seen.has(id)) throw new Error(`duplicate suite case id: ${id}`);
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
    this._seen.add(id);
    return meta;
  }

  skip(name, reason = 'skipped', opts = {}) {
    const cleanReason = String(reason ?? '').trim() || 'skipped';
    const meta = this._buildMeta(name, opts, cleanReason);
    this._cases.push({ meta, fn: null, opts, active: false, isTimed: false });
  }

  /** Registers metadata for a case without a runnable body (for fast `init.isList` discovery). */
  caseMeta(name, opts = {}) {
    const meta = this._buildMeta(name, opts);
    this._cases.push({ meta, fn: null, opts, active: false, isTimed: false });
  }

  case(name, fn, opts = {}) {
    const meta = this._buildMeta(name, opts);
    this._cases.push({ meta, fn, opts, active: true, isTimed: false });
  }

  /** Registers a case with explicit per-round / per-iteration timing control via `RunCtx`. */
  caseTimed(name, fn, opts = {}) {
    const meta = this._buildMeta(name, opts);
    this._cases.push({ meta, fn, opts, active: true, isTimed: true });
  }

  /** Runs the Worker Protocol v1 loop over custom streams (no stdout hijack or `MEL_TIMING_FD`). */
  async runIo(input, output) {
    await driveWorkerIo(input, (chunk) => output.write(chunk), {
      onInit: (initCtx) => {
        this.init = initCtx;
        this._filter = parseFilter(initCtx.filter ?? '');
        return this;
      },
      timingFd: -1,
    });
  }

  async runMain() {
    const origStdoutWrite = process.stdout.write.bind(process.stdout);
    const stderrWrite = process.stderr.write.bind(process.stderr);
    // Route user `console.log` / `process.stdout.write` to stderr while keeping protocol replies on real stdout.
    process.stdout.write = stderrWrite;
    try {
      await driveWorkerIo(process.stdin, origStdoutWrite, {
        onInit: (initCtx) => {
          this.init = initCtx;
          this._filter = parseFilter(initCtx.filter ?? '');
          return this;
        },
        timingFd: parseTimingFd(),
      });
    } finally {
      process.stdout.write = origStdoutWrite;
    }
  }
}

/** Runs a Worker Protocol v1 session with lazy registration after reading Melpomene's `init`. */
export async function runWith(setup, opts = {}) {
  const origStdoutWrite = process.stdout.write.bind(process.stdout);
  const stderrWrite = process.stderr.write.bind(process.stderr);
  process.stdout.write = stderrWrite;
  try {
    await driveWorkerIo(process.stdin, origStdoutWrite, {
      onInit: async (initCtx) => {
        const suite = new Suite('', opts.args ?? process.argv.slice(2), {
          init: initCtx,
          runtime: opts.runtime ?? null,
        });
        await setup(initCtx, suite);
        return suite;
      },
      timingFd: parseTimingFd(),
    });
  } finally {
    process.stdout.write = origStdoutWrite;
  }
}

/** Runs a lazy Worker Protocol v1 session against custom streams for deterministic testing. */
export async function runWithIo(input, output, setup, opts = {}) {
  await driveWorkerIo(input, (chunk) => output.write(chunk), {
    onInit: async (initCtx) => {
      const suite = new Suite('', opts.args ?? [], {
        init: initCtx,
        runtime: opts.runtime ?? null,
      });
      await setup(initCtx, suite);
      return suite;
    },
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

function discoverFiles(targets) {
  const out = [];
  for (const t of targets) {
    const st = fs.statSync(t);
    if (st.isDirectory()) {
      for (const name of fs.readdirSync(t).sort()) {
        if (name.startsWith('_')) continue;
        const full = path.join(t, name);
        if (fs.statSync(full).isDirectory()) out.push(...discoverFiles([full]));
        else if (name.endsWith('.mjs') || name.endsWith('.js')) out.push(full);
      }
    } else {
      out.push(t);
    }
  }
  return out;
}

function isMainModule() {
  if (!process.argv[1]) return false;
  try {
    return fs.realpathSync(process.argv[1]) === fs.realpathSync(fileURLToPath(import.meta.url));
  } catch {
    return pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;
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
