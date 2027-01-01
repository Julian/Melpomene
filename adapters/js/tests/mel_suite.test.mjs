import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { pathToFileURL } from 'node:url';

import {
  InitCtx,
  MAX_DIAGNOSTICS_BYTES,
  RunCtx,
  ScopeTimer,
  Suite,
  blackhole,
  matchesFilter,
  runWithIo,
} from '../mel_suite.mjs';

const adapterDir = path.resolve(import.meta.dirname, '..');
const adapterFile = path.join(adapterDir, 'mel_suite.mjs');

function runWorker(cmd, args, requests, opts = {}) {
  const input = requests.map((r) => JSON.stringify(r)).join('\n') + '\n';
  const res = spawnSync(cmd, args, {
    input,
    encoding: 'utf8',
    ...opts,
  });
  const replies = (res.stdout || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean)
    .map((l) => JSON.parse(l));
  return { res, replies };
}

async function runIoLines(requests, runner) {
  const input = requests.map((r) => (typeof r === 'string' ? r : JSON.stringify(r) + '\n')).join('');
  let out = '';
  const writer = {
    write(chunk) {
      out += String(chunk);
    },
  };
  let err = null;
  try {
    await runner(input, writer);
  } catch (e) {
    err = e;
  }
  const replies = out
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean)
    .map((l) => JSON.parse(l));
  return { replies, err };
}

function busyWaitMs(ms) {
  const end = process.hrtime.bigint() + BigInt(ms) * 1_000_000n;
  while (process.hrtime.bigint() < end) {
    // spin
  }
}

test('duplicate and blank case IDs throw', () => {
  const s = new Suite();
  s.case('dup', () => 1);
  assert.throws(() => s.case('dup', () => 2), /duplicate suite case id/);
  assert.throws(() => s.caseTimed('dup', () => ({ totalNs: 0 })), /duplicate suite case id/);
  assert.throws(() => s.caseMeta('dup'), /duplicate suite case id/);
  assert.throws(() => s.skip('dup', 'reason'), /duplicate suite case id/);
  assert.throws(() => s.case('   ', () => 1), /non-blank/);
  assert.throws(() => s.caseMeta(''), /non-blank/);
  assert.throws(() => s.skip('', 'reason'), /non-blank/);
});

test('_fullId handles empty, matching, and prefixed names without empty brackets', () => {
  const s = new Suite('bench_iter_errors');
  assert.equal(s._fullId(''), 'bench_iter_errors');
  assert.equal(s._fullId('   '), 'bench_iter_errors');
  assert.equal(s._fullId('bench_iter_errors'), 'bench_iter_errors');
  assert.equal(s._fullId('bench_iter_errors[fast]'), 'bench_iter_errors[fast]');
  assert.equal(s._fullId('fast'), 'bench_iter_errors[fast]');
  s.case('', () => 1);
  assert.equal(s._cases[0].meta.id, 'bench_iter_errors');
  assert.equal(s._cases[0].meta.group, 'bench_iter_errors');
});

test('matchesFilter and Suite.selected follow Melpomene filter syntax', () => {
  assert.equal(matchesFilter(null, 'anything'), true);
  assert.equal(matchesFilter('', 'anything'), true);
  assert.equal(matchesFilter('parse+json, !slow', 'Parse[JSON_fast]'), true);
  assert.equal(matchesFilter('parse+json, !slow', 'parse[json_slow]'), false);
  assert.equal(matchesFilter('xml, parse+json', 'xml[fast]'), true);

  const prev = process.env.MEL_SUITE_FILTER;
  process.env.MEL_SUITE_FILTER = 'parse+json, !slow';
  try {
    const s = new Suite('parse');
    assert.equal(s.selected('json_fast'), true);
    assert.equal(s.selected('json_slow'), false);
    assert.equal(s.selected('xml_fast'), false);
  } finally {
    if (prev === undefined) delete process.env.MEL_SUITE_FILTER;
    else process.env.MEL_SUITE_FILTER = prev;
  }
});

test('diagnostics validation rejects non-objects, non-finite numbers, and >16 KiB payloads', () => {
  const s = new Suite();
  assert.throws(() => s.case('bad_type', () => 1, { diagnostics: ['not-obj'] }), /JSON object/);
  assert.throws(() => s.case('bad_nan', () => 1, { diagnostics: { x: Number.NaN } }), /non-finite/);
  assert.throws(
    () => s.caseMeta('too_big', { diagnostics: { blob: 'x'.repeat(MAX_DIAGNOSTICS_BYTES + 1) } }),
    /maximum size/,
  );
});

test('RunCtx measureThen and measureEachThen exclude setup/teardown/finish and handle errors', () => {
  blackhole(123);

  // Zero iterations skips all callbacks.
  const called = [];
  const ctx0 = new RunCtx('z', 0, 'measure', null);
  const res0 = ctx0.measureEachThen(
    (i) => called.push(['setup', i]),
    (st) => called.push(['work', st]),
    () => ({ parity: 'never' }),
    { teardown: (st) => called.push(['teardown', st]) },
  );
  assert.deepEqual(res0, { totalNs: 0, out: {} });
  assert.deepEqual(called, []);

  // measureThen excludes finish from timer.
  const events = [];
  const ctx = new RunCtx('mt', 3, 'measure', 2);
  const timed = ctx.measureThen(
    (i) => {
      events.push(['w', i]);
      return i * 10;
    },
    (last) => {
      busyWaitMs(15);
      events.push(['f', last]);
      return { parity: last };
    },
  );
  assert.deepEqual(events, [
    ['w', 0],
    ['w', 1],
    ['w', 2],
    ['f', 20],
  ]);
  assert.equal(timed.out.parity, 20);
  assert.ok(timed.totalNs < 10_000_000, `expected <10ms, got ${timed.totalNs}`);

  // measureEachThen excludes setup/teardown/finish from timer.
  const seq = [];
  const timedEach = ctx.measureEachThen(
    (i) => {
      busyWaitMs(8);
      seq.push(['s', i]);
      return i + 1;
    },
    (st) => {
      seq.push(['w', st]);
      return st * 3;
    },
    (last) => {
      seq.push(['f', last]);
      return { parity: last };
    },
    {
      teardown: (st) => {
        busyWaitMs(8);
        seq.push(['t', st]);
      },
    },
  );
  assert.deepEqual(seq, [
    ['s', 0],
    ['w', 1],
    ['t', 1],
    ['s', 1],
    ['w', 2],
    ['t', 2],
    ['s', 2],
    ['w', 3],
    ['t', 3],
    ['f', 9],
  ]);
  assert.equal(timedEach.out.parity, 9);
  assert.ok(timedEach.totalNs < 15_000_000, `expected <15ms, got ${timedEach.totalNs}`);

  // Teardown runs on body error; primary body error wins even if teardown throws.
  const tdCalled = [];
  assert.throws(
    () =>
      ctx.measureEach(
        (i) => `state-${i}`,
        () => {
          throw new Error('primary-boom');
        },
        {
          teardown: (st) => {
            tdCalled.push(st);
            throw new Error('td-boom');
          },
        },
      ),
    /primary-boom/,
  );
  assert.deepEqual(tdCalled, ['state-0']);

  // Setup error skips teardown.
  const tdSkip = [];
  assert.throws(
    () =>
      ctx.measureEach(
        () => {
          throw new Error('setup-boom');
        },
        () => ({}),
        { teardown: (st) => tdSkip.push(st) },
      ),
    /setup-boom/,
  );
  assert.deepEqual(tdSkip, []);

  // Rejects thenable inside measure work.
  assert.throws(
    () => ctx.measure(() => Promise.resolve({ parity: 1 })),
    /Promise\/thenable/,
  );

  // measureScopedThen excludes pre/post/finish work and guards missing/nested/expired timer.
  const scEvents = [];
  const scRes = ctx.measureScopedThen(
    (i, timer) => {
      busyWaitMs(8);
      scEvents.push(['pre', i]);
      const a = timer.time(() => {
        scEvents.push(['t1', i]);
        return i + 1;
      });
      busyWaitMs(8);
      const b = timer.time(() => {
        scEvents.push(['t2', i]);
        return a * 10;
      });
      busyWaitMs(8);
      scEvents.push(['post', i]);
      return b;
    },
    (last) => {
      busyWaitMs(10);
      scEvents.push(['f', last]);
      return { parity: last };
    },
  );
  assert.equal(scRes.out.parity, 30);
  assert.ok(scRes.totalNs < 15_000_000, `expected scoped <15ms, got ${scRes.totalNs}`);
  assert.equal(scEvents[0][0], 'pre');
  assert.deepEqual(scEvents.at(-1), ['f', 30]);

  assert.throws(
    () => ctx.measureScoped(() => ({ parity: 'forgot' })),
    /without calling timer\.time/,
  );
  assert.throws(
    () => ctx.measureScoped((_i, t) => t.time(() => t.time(() => ({ parity: 1 })))),
    /nested/,
  );
  let leakedTimer = null;
  ctx.measureScoped((_i, t) => {
    leakedTimer = t;
    return t.time(() => ({ parity: 1 }));
  });
  assert.throws(() => new ScopeTimer(), TypeError);
  for (const prop of ['_elapsedNs', '_bracketNs', '_calls', '_expire']) {
    assert.equal(prop in ScopeTimer.prototype, false);
    assert.equal(prop in leakedTimer, false);
  }
  assert.deepEqual(Object.getOwnPropertyNames(ScopeTimer.prototype).sort(), ['constructor', 'time']);
  assert.throws(() => leakedTimer.time(() => 1), /outside its measureScoped/);
  assert.throws(
    () => ctx.measureScoped((_i, t) => t.time(() => Promise.resolve({ parity: 1 }))),
    /Promise\/thenable/,
  );
});

test('runWithIo supports lazy list, filter, caseMeta, caseTimed, and RuntimeOpts', async () => {
  const heavySetupRuns = [];
  const setup = async (init, s) => {
    assert.equal(init.seed, 99);
    s.setRuntime({ jit: false, minWarmIters: 4, minWarmMs: 12 });
    if (init.isList) {
      s.caseMeta('db[fast]', { cold: true, iters: 1 });
      s.caseMeta('db[slow]');
      return;
    }
    heavySetupRuns.push(init.mode);
    if (init.selected('db[fast]')) {
      s.caseTimed(
        'db[fast]',
        (ctx) =>
          ctx.measureEachThen(
            (i) => i + 1,
            (st) => st * 2,
            (last) => ({
              parity: `${ctx.id}:${ctx.phase}:r${ctx.round}:${last}`,
              diagnostics: { iters: ctx.iters },
            }),
          ),
        { cold: true, extraInfo: { static: 1 } },
      );
    }
    if (init.selected('db[slow]')) {
      s.case('db[slow]', () => 'slow');
    }
  };

  // 1. List mode skips heavy setup and registers metadata-only cases.
  const listRes = await runIoLines(
    [
      { cmd: 'init', protocol: 1, mode: 'list', filter: null, jit: false, seed: 99 },
      { cmd: 'quit' },
    ],
    (inp, out) => runWithIo(inp, out, setup),
  );
  assert.equal(listRes.err, null);
  assert.deepEqual(heavySetupRuns, []);
  assert.equal(listRes.replies.length, 1);
  assert.deepEqual(
    listRes.replies[0].cases.map((c) => c.id),
    ['db[fast]', 'db[slow]'],
  );
  assert.deepEqual(listRes.replies[0].runtime, { jit: false, min_warm_iters: 4, min_warm_ms: 12 });

  // 2. Filtered bench mode builds only the selected case and executes caseTimed.
  const benchRes = await runIoLines(
    [
      { cmd: 'init', protocol: 1, mode: 'bench', filter: 'fast', jit: false, seed: 99 },
      { cmd: 'gc' },
      { cmd: 'run', idx: 0, iters: 4, phase: 'measure', round: 7 },
      { cmd: 'quit' },
    ],
    (inp, out) => runWithIo(inp, out, setup),
  );
  assert.equal(benchRes.err, null);
  assert.deepEqual(heavySetupRuns, ['bench']);
  assert.equal(benchRes.replies.length, 3);
  assert.deepEqual(
    benchRes.replies[0].cases.map((c) => c.id),
    ['db[fast]'],
  );
  assert.deepEqual(benchRes.replies[1], { ok: true });
  assert.equal(benchRes.replies[2].iters, 4);
  assert.equal(benchRes.replies[2].parity, 'db[fast]:measure:r7:8');
  assert.deepEqual(benchRes.replies[2].extra_info, { static: 1 });
  assert.deepEqual(benchRes.replies[2].diagnostics, { iters: 4 });
});

test('runWithIo ignores ambient MEL_SUITE_FILTER when init.filter is null', async () => {
  const prev = process.env.MEL_SUITE_FILTER;
  process.env.MEL_SUITE_FILTER = 'only_this_would_match';
  try {
    const seen = [];
    const { replies, err } = await runIoLines(
      [
        { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: false, seed: 1 },
        { cmd: 'quit' },
      ],
      (inp, out) =>
        runWithIo(inp, out, (init, s) => {
          seen.push([init.selected('other_case'), s.selected('other_case')]);
          s.case('other_case', () => 1);
        }),
    );
    assert.equal(err, null);
    assert.deepEqual(seen, [[true, true]]);
    assert.deepEqual(
      replies[0].cases.map((c) => c.id),
      ['other_case'],
    );
  } finally {
    if (prev === undefined) delete process.env.MEL_SUITE_FILTER;
    else process.env.MEL_SUITE_FILTER = prev;
  }
});

test('MEL_TIMING_FD < 3 (stdin/stdout/stderr) is ignored and does not corrupt JSONL', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-fd1-'));
  try {
    const bench = path.join(tmpDir, 'bench.mjs');
    fs.writeFileSync(bench, "export default (b) => b.case('one', () => 42);\n");
    for (const badFd of ['0', '1', '2']) {
      const { res, replies } = runWorker(
        process.execPath,
        [adapterFile, bench],
        [
          { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 1 },
          { cmd: 'run', idx: 0, iters: 1, phase: 'measure' },
          { cmd: 'quit' },
        ],
        { env: { ...process.env, MEL_TIMING_FD: badFd } },
      );
      assert.equal(res.status, 0, res.stderr);
      assert.equal(replies.length, 2);
      assert.equal(replies[1].parity, 42);
      assert.doesNotMatch(res.stderr, /READY|DONE/);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('Suite.runIo emits structured {"ok":false,"error":...} replies on protocol and case errors', async () => {
  const makeSuite = () => {
    const s = new Suite();
    s.caseMeta('meta_only');
    s.case('ok', () => 1);
    s.caseTimed('bad_ret', () => 'not-timed');
    s.caseTimed('bad_diag', () => ({ totalNs: 1, out: { diagnostics: 'oops' } }));
    s.case('async_parity', () => 1, { parity: () => Promise.resolve(1) });
    return s;
  };

  const scenarios = [
    [['not-json\n'], /malformed JSON/],
    [['[]\n'], /expected JSON object/],
    [[{ cmd: 'run', idx: 0, iters: 1 }], /before 'init'/],
    [[{ cmd: 'gc' }], /before 'init'/],
    [[{ cmd: 'init' }, { cmd: 'init' }], /duplicate init/],
    [[{ cmd: 'init' }, { cmd: 'run', idx: 0, iters: 1 }], /metadata-only/],
    [[{ cmd: 'init' }, { cmd: 'run', idx: 2, iters: 1 }], /totalNs/],
    [[{ cmd: 'init' }, { cmd: 'run', idx: 3, iters: 1 }], /JSON object/],
    [[{ cmd: 'init' }, { cmd: 'run', idx: 4, iters: 1 }], /Promise\/thenable/],
    [[{ cmd: 'init' }, { cmd: 'run', idx: 1, iters: 1e20 }], /invalid iters/],
    [[{ cmd: 'init' }, { cmd: 'bogus' }], /unknown worker command/],
  ];

  for (const [reqs, expectedRe] of scenarios) {
    const s = makeSuite();
    const { replies, err } = await runIoLines(reqs, (inp, out) => s.runIo(inp, out));
    assert.notEqual(err, null, `expected error for ${JSON.stringify(reqs)}`);
    assert.ok(replies.length >= 1, `expected error reply for ${JSON.stringify(reqs)}`);
    assert.equal(replies.at(-1).ok, false);
    assert.match(replies.at(-1).error, expectedRe);
  }
});

test('CLI discovery, protocol lifecycle, stdout isolation, empty name, init arg, and gc capability', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, '_ignored.mjs'),
      "export function bench_ignored(b) { b.case('bad', () => 0); }\n",
    );
    fs.writeFileSync(
      path.join(tmpDir, 'bench_sample.mjs'),
      `export default function (b, init) {
        const scale = b.args[0] === '--scale' ? Number(b.args[1]) : 1;
        b.case('def_case', () => {
          console.log('isolated-log');
          return { n: scale * 5 };
        }, {
          group: 'custom',
          cold: true,
          iters: 2,
          minIters: 1,
          maxIters: 10,
          warmupIters: 0,
          maxWarmupMs: 50,
          rounds: 2,
          targetMs: 25,
          expect: (r) => r.n === scale * 5,
          extraInfo: { scale, seed: init.seed },
          diagnostics: (r) => ({ doubled: r.n * 2 }),
        });
        b.skip('skipped_case', 'not ready', { group: 'custom' });
      }
      export function bench_grp(b) {
        b.case('sub', () => 'ok', {
          parity: (r) => 'p:' + r,
          diagnostics: { staticDiag: true },
        });
      }
      export function bench_single(b) {
        b.case('', () => 77, { expect: 77 });
      }\n`,
    );

    const { res, replies } = runWorker(
      process.execPath,
      ['--expose-gc', adapterFile, tmpDir, '--scale', '4'],
      [
        { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 7 },
        { cmd: 'gc' },
        { cmd: 'run', idx: 0, iters: 2, phase: 'measure' },
        { cmd: 'run', idx: 2, iters: 3, phase: 'measure' },
        { cmd: 'run', idx: 3, iters: 1, phase: 'measure' },
        { cmd: 'quit' },
      ],
    );

    assert.equal(res.status, 0, res.stderr);
    assert.match(res.stderr, /isolated-log/);
    assert.equal(replies.length, 5);

    const [initRep, gcRep, defRep, grpRep, singleRep] = replies;
    assert.equal(initRep.protocol, 1);
    assert.deepEqual(initRep.capabilities, ['gc', 'timing_fd']);
    assert.equal(initRep.runtime.jit, true);
    assert.equal(initRep.runtime.jit_min_iters, 2000);
    assert.deepEqual(
      initRep.cases.map((c) => c.id),
      ['def_case', 'skipped_case', 'bench_grp[sub]', 'bench_single'],
    );
    assert.equal(initRep.cases[0].group, 'custom');
    assert.equal(initRep.cases[0].cold, true);
    assert.equal(initRep.cases[0].iters, 2);
    assert.equal(initRep.cases[1].skipped, 'not ready');

    assert.deepEqual(gcRep, { ok: true });
    assert.equal(defRep.iters, 2);
    assert.equal(defRep.parity, JSON.stringify({ n: 20 }));
    assert.deepEqual(defRep.extra_info, { scale: 4, seed: 7 });
    assert.deepEqual(defRep.diagnostics, { doubled: 40 });

    assert.equal(grpRep.parity, 'p:ok');
    assert.deepEqual(grpRep.diagnostics, { staticDiag: true });
    assert.equal(singleRep.parity, 77);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('MEL_TIMING_FD receives READY and DONE and symlinked bin executes main', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-bin-'));
  try {
    const bench = path.join(tmpDir, 'bench.mjs');
    fs.writeFileSync(bench, "export default (b) => b.case('one', () => 42);\n");

    const binLink = path.join(tmpDir, 'mel-suite');
    fs.symlinkSync(adapterFile, binLink);

    const timingPath = path.join(tmpDir, 'timing.log');
    const timingFd = fs.openSync(timingPath, 'w');
    try {
      const { res, replies } = runWorker(
        process.execPath,
        [binLink, bench],
        [
          { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 1 },
          { cmd: 'run', idx: 0, iters: 1, phase: 'warm' },
          { cmd: 'run', idx: 0, iters: 1, phase: 'measure' },
          { cmd: 'quit' },
        ],
        {
          env: { ...process.env, MEL_TIMING_FD: '3' },
          stdio: ['pipe', 'pipe', 'pipe', timingFd],
        },
      );
      assert.equal(res.status, 0, res.stderr);
      assert.equal(replies.length, 3);
      assert.deepEqual(replies[0].capabilities, ['timing_fd']);
      assert.equal(replies[2].parity, 42);
    } finally {
      fs.closeSync(timingFd);
    }

    assert.equal(fs.readFileSync(timingPath, 'utf8'), 'READY\nDONE\n');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('fail-closed on Promise, non-finite parity, expect mismatch, skipped case, and bad requests', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-err-'));
  try {
    const bench = path.join(tmpDir, 'bench_err.mjs');
    fs.writeFileSync(
      bench,
      `export default function (b) {
        b.case('async_case', () => Promise.resolve(1));
        b.case('nan_case', () => Number.NaN);
        b.case('bad_expect', () => 1, { expect: 2 });
        b.skip('sk', 'reason');
      }\n`,
    );

    const initCmd = { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 1 };
    const failingSequences = [
      [{ cmd: 'run', idx: 0, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 0, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 1, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 2, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 3, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 99, iters: 1, phase: 'measure' }],
      [initCmd, { cmd: 'run', idx: 2, iters: 0, phase: 'measure' }],
      [initCmd, { cmd: 'unknown_cmd' }],
    ];

    for (const seq of failingSequences) {
      const { res, replies } = runWorker(process.execPath, [adapterFile, bench], seq);
      assert.notEqual(res.status, 0, `expected non-zero exit for ${JSON.stringify(seq)}`);
      assert.ok(replies.length >= 1, `expected error reply for ${JSON.stringify(seq)}`);
      assert.equal(replies.at(-1).ok, false);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('expect uses own property check, defaultGroup handles delimiter precedence, and private fields stay encapsulated', async () => {
  const s = new Suite();
  const inheritedOpts = Object.create({ expect: 'must-not-run' });
  s.case('inherited_expect', () => 'actual', inheritedOpts);
  s.case('own_undef_expect', () => undefined, { expect: undefined });
  s.case('own_undef_mismatch', () => 1, { expect: undefined });
  s.caseMeta('a::b[c]');
  s.caseMeta('a[b]::c');
  s.caseMeta('[lead]::sub');
  s.caseMeta('::lead[sub]');
  s.caseMeta('[leading]');
  s.caseMeta('::leading');
  s.setRuntime({ jit: false }).setRuntime(null);

  assert.equal('_seen' in s, false);
  assert.equal('_filter' in s, false);
  assert.equal('_parsedFilter' in new InitCtx({ filter: 'a' }), false);

  const okRes = await runIoLines(
    [
      { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 1 },
      { cmd: 'run', idx: 0, iters: 1, phase: 'measure' },
      { cmd: 'run', idx: 1, iters: 1, phase: 'measure' },
      { cmd: 'quit' },
    ],
    (inp, out) => s.runIo(inp, out),
  );
  assert.equal(okRes.err, null);
  assert.deepEqual(okRes.replies[0].runtime, { jit: true, jit_min_iters: 2000 });
  assert.deepEqual(
    okRes.replies[0].cases.slice(3).map((c) => c.group),
    ['a', 'a', '[lead]', '::lead', '[leading]', '::leading'],
  );
  assert.equal(okRes.replies[1].parity, 'actual');
  assert.equal('parity' in okRes.replies[2], false);

  const badRes = await runIoLines(
    [
      { cmd: 'init', protocol: 1, mode: 'bench', filter: null, jit: true, seed: 1 },
      { cmd: 'run', idx: 2, iters: 1, phase: 'measure' },
      { cmd: 'quit' },
    ],
    (inp, out) => s.runIo(inp, out),
  );
  assert.notEqual(badRes.err, null);
  assert.match(badRes.replies.at(-1).error, /failed expect check/);

  const ctx = new RunCtx('undef_out', 2, 'measure', 0);
  assert.deepEqual(ctx.measure(() => undefined).out, {});
});

test('CLI discovery traverses nested directories, symlinked directories, and symlinked files in sorted order', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-walk-'));
  try {
    const rootDir = path.join(tmpDir, 'root');
    const nestedDir = path.join(rootDir, 'a_nested');
    const ignoredDir = path.join(rootDir, '_ignored_dir');
    const externalDir = path.join(tmpDir, 'external_dir');
    const externalFile = path.join(tmpDir, 'external_file.mjs');

    fs.mkdirSync(nestedDir, { recursive: true });
    fs.mkdirSync(ignoredDir, { recursive: true });
    fs.mkdirSync(externalDir, { recursive: true });

    fs.writeFileSync(path.join(nestedDir, 'b1.mjs'), "export default (b) => b.case('nested', () => 1);\n");
    fs.writeFileSync(path.join(ignoredDir, 'bad.mjs'), "export default (b) => b.case('ignored', () => 0);\n");
    fs.writeFileSync(path.join(externalDir, 'b2.mjs'), "export default (b) => b.case('sym_dir', () => 2);\n");
    fs.writeFileSync(externalFile, "export default (b) => b.case('sym_file', () => 3);\n");

    fs.symlinkSync(externalDir, path.join(rootDir, 'b_symdir'));
    fs.symlinkSync(externalFile, path.join(rootDir, 'c_symfile.mjs'));
    fs.symlinkSync(path.join(tmpDir, 'does_not_exist'), path.join(rootDir, 'd_dangling_non_js'));
    fs.symlinkSync('e_self_loop', path.join(rootDir, 'e_self_loop'));
    fs.symlinkSync(rootDir, path.join(rootDir, 'f_dir_cycle'));
    fs.symlinkSync(rootDir, path.join(nestedDir, 'g_ancestor_cycle'));

    const { res, replies } = runWorker(
      process.execPath,
      [adapterFile, rootDir],
      [
        { cmd: 'init', protocol: 1, mode: 'list', filter: null, jit: true, seed: 1 },
        { cmd: 'quit' },
      ],
    );
    assert.equal(res.status, 0, res.stderr);
    assert.deepEqual(
      replies[0].cases.map((c) => c.id),
      ['nested', 'sym_dir', 'sym_file'],
    );

    // A broken .mjs symlink still fails closed when imported.
    const brokenJsDir = path.join(tmpDir, 'broken_js');
    fs.mkdirSync(brokenJsDir, { recursive: true });
    fs.symlinkSync(path.join(tmpDir, 'missing.mjs'), path.join(brokenJsDir, 'broken.mjs'));
    const brokenRun = runWorker(
      process.execPath,
      [adapterFile, brokenJsDir],
      [{ cmd: 'init', protocol: 1, mode: 'list', filter: null, jit: true, seed: 1 }],
    );
    assert.notEqual(brokenRun.res.status, 0);
    assert.equal(brokenRun.replies.at(-1).ok, false);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('runMain preserves process.stdout.write own-property and prototype state', () => {
  const adapterUrl = JSON.stringify(pathToFileURL(adapterFile).href);
  const protoCheck = `
    import assert from 'node:assert/strict';
    import { Suite } from ${adapterUrl};
    const hadOwnBefore = Object.hasOwn(process.stdout, 'write');
    const origWrite = process.stdout.write;
    const s = new Suite();
    await s.runMain();
    assert.equal(Object.hasOwn(process.stdout, 'write'), hadOwnBefore);
    assert.equal(process.stdout.write, origWrite);
  `;
  const resProto = spawnSync(process.execPath, ['--input-type=module', '-e', protoCheck], {
    input: '{"cmd":"quit"}\n',
    encoding: 'utf8',
  });
  assert.equal(resProto.status, 0, resProto.stderr);

  const ownCheck = `
    import assert from 'node:assert/strict';
    import { Suite } from ${adapterUrl};
    const origWrite = process.stdout.write;
    const customWrite = function (...args) { return origWrite.apply(this, args); };
    process.stdout.write = customWrite;
    assert.equal(Object.hasOwn(process.stdout, 'write'), true);
    const s = new Suite();
    await s.runMain();
    assert.equal(Object.hasOwn(process.stdout, 'write'), true);
    assert.equal(process.stdout.write, customWrite);
  `;
  const resOwn = spawnSync(process.execPath, ['--input-type=module', '-e', ownCheck], {
    input: '{"cmd":"quit"}\n',
    encoding: 'utf8',
  });
  assert.equal(resOwn.status, 0, resOwn.stderr);
});
