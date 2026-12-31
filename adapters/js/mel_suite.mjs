#!/usr/bin/env node
// Zero-dependency Melpomene Worker Protocol v1 adapter for JavaScript / TypeScript (Node.js).
//
// Use either as a composable library:
//   import { Suite } from './mel_suite.mjs';
//   const s = new Suite();
//   s.case('parse', () => parseDoc(doc), { expect: true });
//   await s.runMain();
//
// Or as a thin CLI runner discovering `export function bench_*(b)` or `export default (b)`:
//   node mel_suite.mjs path/to/bench.mjs [-- <extra_args>...]

import fs from 'node:fs';
import path from 'node:path';
import readline from 'node:readline';
import { fileURLToPath, pathToFileURL } from 'node:url';

function emitTimingSignal(fd, msg) {
  if (fd >= 0) {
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

function toJsonParity(val, caseId) {
  if (val === undefined || val === null) return undefined;
  if (typeof val === 'number') {
    if (!Number.isFinite(val)) {
      throw new Error(`case '${caseId}' returned non-finite numeric parity: ${String(val)}`);
    }
    return val;
  }
  if (typeof val === 'string' || typeof val === 'boolean') return val;
  const serialized = JSON.stringify(val);
  if (serialized === undefined) {
    throw new Error(`case '${caseId}' returned non-serializable parity value`);
  }
  return serialized;
}

export class Suite {
  constructor(group = '', args = process.argv.slice(2)) {
    this._group = group;
    this.args = [...args];
    this._cases = [];
    this._seen = new Set();
  }

  _fullId(name) {
    return this._group ? `${this._group}[${name}]` : name;
  }

  skip(name, reason = 'skipped', opts = {}) {
    const id = this._fullId(name);
    if (this._seen.has(id)) throw new Error(`duplicate suite case id: ${id}`);
    this._seen.add(id);
    const meta = { id, group: opts.group || this._group || defaultGroup(id), skipped: String(reason || 'skipped') };
    if (opts.extraInfo !== undefined) meta.extra_info = opts.extraInfo;
    if (opts.diagnostics !== undefined) meta.diagnostics = opts.diagnostics;
    this._cases.push({ meta, fn: null, opts, active: false });
  }

  case(name, fn, opts = {}) {
    const id = this._fullId(name);
    if (this._seen.has(id)) throw new Error(`duplicate suite case id: ${id}`);
    this._seen.add(id);
    const meta = { id, group: opts.group || this._group || defaultGroup(id) };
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
      meta.diagnostics = opts.diagnostics;
    }
    this._cases.push({ meta, fn, opts, active: true });
  }

  async runMain() {
    const hasGc = typeof globalThis.gc === 'function';
    const rawFd = (process.env.MEL_TIMING_FD ?? '').trim();
    const timingFd = /^\d+$/.test(rawFd) ? Number.parseInt(rawFd, 10) : -1;
    let timingReady = false;

    // Route user `console.log` / `process.stdout.write` to stderr while keeping protocol replies on real stdout.
    const origStdoutWrite = process.stdout.write.bind(process.stdout);
    const stderrWrite = process.stderr.write.bind(process.stderr);
    process.stdout.write = stderrWrite;
    const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });

    try {
      for await (const raw of rl) {
        const line = raw.trim();
        if (!line) continue;
        const req = JSON.parse(line);
        if (req.cmd === 'init') {
          const capabilities = ['timing_fd'];
          if (hasGc) capabilities.unshift('gc');
          const reply = {
            protocol: 1,
            cases: this._cases.map((c) => c.meta),
            capabilities,
            runtime: { jit: true, jit_min_iters: 2000 },
          };
          origStdoutWrite(JSON.stringify(reply) + '\n');
        } else if (req.cmd === 'gc') {
          if (hasGc) globalThis.gc();
          origStdoutWrite('{"ok":true}\n');
        } else if (req.cmd === 'run') {
          if (!Number.isInteger(req.idx) || req.idx < 0 || req.idx >= this._cases.length) {
            throw new Error(`case idx out of range: ${String(req.idx)}`);
          }
          if (!Number.isInteger(req.iters) || req.iters < 1) {
            throw new Error(`invalid iters: ${String(req.iters)}`);
          }
          const entry = this._cases[req.idx];
          if (!entry || !entry.active || !entry.fn) {
            throw new Error(`cannot run skipped case '${entry?.meta?.id ?? req.idx}'`);
          }
          if (req.phase === 'measure' && !timingReady) {
            emitTimingSignal(timingFd, 'READY\n');
            timingReady = true;
          }
          const iters = req.iters;
          const cpu0 = process.cpuUsage();
          const t0 = process.hrtime.bigint();
          let last;
          for (let i = 0; i < iters; i++) {
            last = entry.fn();
          }
          const totalNs = Number(process.hrtime.bigint() - t0);
          const cpu = process.cpuUsage(cpu0);
          if (last !== null && (typeof last === 'object' || typeof last === 'function') && typeof last.then === 'function') {
            throw new Error(`case '${entry.meta.id}' returned a Promise/thenable; suite cases must be synchronous`);
          }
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
          const par = typeof entry.opts.parity === 'function'
            ? entry.opts.parity(last)
            : (entry.opts.parity !== undefined ? entry.opts.parity : last);
          const jsonPar = toJsonParity(par, entry.meta.id);
          if (jsonPar !== undefined) rep.parity = jsonPar;
          if (entry.opts.extraInfo !== undefined) rep.extra_info = entry.opts.extraInfo;
          if (entry.opts.diagnostics !== undefined) {
            rep.diagnostics = typeof entry.opts.diagnostics === 'function' ? entry.opts.diagnostics(last) : entry.opts.diagnostics;
          }
          origStdoutWrite(JSON.stringify(rep) + '\n');
        } else if (req.cmd === 'quit') {
          if (timingReady) {
            emitTimingSignal(timingFd, 'DONE\n');
            timingReady = false;
          }
          rl.close();
          return;
        } else {
          throw new Error(`unknown worker command: ${req.cmd}`);
        }
      }
    } finally {
      if (timingReady) {
        emitTimingSignal(timingFd, 'DONE\n');
        timingReady = false;
      }
      process.stdout.write = origStdoutWrite;
      rl.close();
    }
  }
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
  const suite = new Suite('', extra);
  for (const file of discoverFiles(targets)) {
    const mod = await import(pathToFileURL(path.resolve(file)).href);
    if (typeof mod.default === 'function') {
      await mod.default(suite);
    }
    for (const key of Object.keys(mod).sort()) {
      if (key.startsWith('bench_') && typeof mod[key] === 'function') {
        const prev = suite._group;
        suite._group = key;
        try {
          await mod[key](suite);
        } finally {
          suite._group = prev;
        }
      }
    }
  }
  await suite.runMain();
}
