import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { Suite } from '../mel_suite.mjs';

const adapterDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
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

test('duplicate case and skip IDs throw', () => {
  const s = new Suite();
  s.case('dup', () => 1);
  assert.throws(() => s.case('dup', () => 2), /duplicate suite case id/);
  assert.throws(() => s.skip('dup', 'reason'), /duplicate suite case id/);
});

test('CLI discovery, protocol lifecycle, stdout isolation, and gc capability', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mel-suite-js-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, '_ignored.mjs'),
      "export function bench_ignored(b) { b.case('bad', () => 0); }\n",
    );
    fs.writeFileSync(
      path.join(tmpDir, 'bench_sample.mjs'),
      `export default function (b) {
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
          extraInfo: { scale },
          diagnostics: (r) => ({ doubled: r.n * 2 }),
        });
        b.skip('skipped_case', 'not ready', { group: 'custom' });
      }
      export function bench_grp(b) {
        b.case('sub', () => 'ok', {
          parity: (r) => 'p:' + r,
          diagnostics: { staticDiag: true },
        });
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
        { cmd: 'quit' },
      ],
    );

    assert.equal(res.status, 0, res.stderr);
    assert.match(res.stderr, /isolated-log/);
    assert.equal(replies.length, 4);

    const [initRep, gcRep, defRep, grpRep] = replies;
    assert.equal(initRep.protocol, 1);
    assert.deepEqual(initRep.capabilities, ['gc', 'timing_fd']);
    assert.equal(initRep.runtime.jit, true);
    assert.equal(initRep.runtime.jit_min_iters, 2000);
    assert.deepEqual(
      initRep.cases.map((c) => c.id),
      ['def_case', 'skipped_case', 'bench_grp[sub]'],
    );
    assert.equal(initRep.cases[0].group, 'custom');
    assert.equal(initRep.cases[0].cold, true);
    assert.equal(initRep.cases[0].iters, 2);
    assert.equal(initRep.cases[1].skipped, 'not ready');

    assert.deepEqual(gcRep, { ok: true });
    assert.equal(defRep.iters, 2);
    assert.equal(defRep.parity, JSON.stringify({ n: 20 }));
    assert.deepEqual(defRep.extra_info, { scale: 4 });
    assert.deepEqual(defRep.diagnostics, { doubled: 40 });

    assert.equal(grpRep.parity, 'p:ok');
    assert.deepEqual(grpRep.diagnostics, { staticDiag: true });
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

    const failingSequences = [
      [{ cmd: 'run', idx: 0, iters: 1, phase: 'measure' }],
      [{ cmd: 'run', idx: 1, iters: 1, phase: 'measure' }],
      [{ cmd: 'run', idx: 2, iters: 1, phase: 'measure' }],
      [{ cmd: 'run', idx: 3, iters: 1, phase: 'measure' }],
      [{ cmd: 'run', idx: 99, iters: 1, phase: 'measure' }],
      [{ cmd: 'run', idx: 2, iters: 0, phase: 'measure' }],
      [{ cmd: 'unknown_cmd' }],
    ];

    for (const seq of failingSequences) {
      const { res } = runWorker(process.execPath, [adapterFile, bench], seq);
      assert.notEqual(res.status, 0, `expected non-zero exit for ${JSON.stringify(seq)}`);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
