// Canonical Worker Protocol v1 conformance fixture for the JS/TS adapter.

import fs from 'node:fs';
import { runWith } from '../../js/mel_suite.mjs';

const UNTIMED_WAIT_NS = 40_000_000n;
const HUGE_DIAG_BLOB = 'x'.repeat(16_500);

function busyWaitNs(ns) {
  const end = process.hrtime.bigint() + ns;
  while (process.hrtime.bigint() < end) {
    // spin outside the timer
  }
}

await runWith(async (init, s) => {
  s.setRuntime({ jit: false, minWarmIters: 4, minWarmMs: 12 });

  const fastOpts = {
    group: 'core',
    cold: true,
    iters: 2,
    minIters: 1,
    maxIters: 8,
    warmupIters: 0,
    maxWarmupMs: 50,
    rounds: 2,
    targetMs: 25,
    extraInfo: { flavor: 'fast' },
    diagnostics: { static_key: 1 },
  };

  if (init.isList) {
    s.caseMeta('core[fast]', fastOpts);
    s.caseMeta('core[slow]', { group: 'core', extraInfo: { flavor: 'slow' } });
    s.caseMeta('core[scoped]', { group: 'core', iters: 2, warmupIters: 0, extraInfo: { flavor: 'scoped' } });
    s.caseMeta('math::sum', { iters: 3, warmupIters: 0 });
    s.caseMeta('meta[only]');
    s.skip('disabled[one]', 'not enabled', { group: 'disabled' });
    s.caseMeta('bad[diag]');
    s.caseMeta('err[boom]');
    s.caseMeta('timing[coalesce]', { group: 'timing', warmupIters: 0 });
    s.caseMeta('timing[scoped_multi]', { group: 'timing', iters: 2, warmupIters: 0 });
    s.caseMeta('err[scoped_boom]');
    return;
  }

  if (process.env.MEL_CONF_FAIL_ON_SETUP === '1') {
    throw new Error('setup-failed: heavy init disabled');
  }

  if (init.selected('core[fast]')) {
    s.caseTimed(
      'core[fast]',
      (ctx) =>
        ctx.measureEachThen(
          (i) => {
            busyWaitNs(UNTIMED_WAIT_NS);
            return i + 1;
          },
          (st) => st * 10,
          (last) => {
            busyWaitNs(UNTIMED_WAIT_NS);
            const r = ctx.round ?? 0;
            return {
              parity: `fast:${ctx.phase}:r${r}:s${init.seed}:v${last}`,
              diagnostics: { iters: ctx.iters, phase: ctx.phase },
            };
          },
          {
            teardown: () => {
              busyWaitNs(UNTIMED_WAIT_NS);
            },
          },
        ),
      fastOpts,
    );
  }

  if (init.selected('core[slow]')) {
    s.caseTimed(
      'core[slow]',
      (ctx) => ctx.measure(() => ({ parity: 'slow_ok', extraInfo: { override: true } })),
      { group: 'core', extraInfo: { flavor: 'slow' } },
    );
  }

  if (init.selected('core[scoped]')) {
    s.caseTimed(
      'core[scoped]',
      (ctx) =>
        ctx.measureScopedThen(
          (i, timer) => {
            busyWaitNs(UNTIMED_WAIT_NS);
            const val = timer.time(() => (i + 1) * 7);
            busyWaitNs(UNTIMED_WAIT_NS);
            return val;
          },
          (last) => {
            busyWaitNs(UNTIMED_WAIT_NS);
            const r = ctx.round ?? 0;
            return { parity: `scoped:${ctx.phase}:r${r}:s${init.seed}:v${last}` };
          },
        ),
      { group: 'core', iters: 2, warmupIters: 0, extraInfo: { flavor: 'scoped' } },
    );
  }

  if (init.selected('math::sum')) {
    s.case('math::sum', () => 'sum=42', { iters: 3, warmupIters: 0 });
  }

  if (init.selected('meta[only]')) {
    s.caseMeta('meta[only]');
  }

  if (init.selected('disabled[one]')) {
    s.skip('disabled[one]', 'not enabled', { group: 'disabled' });
  }

  if (init.selected('bad[diag]')) {
    s.caseTimed('bad[diag]', () => ({
      totalNs: 1,
      out: { diagnostics: { blob: HUGE_DIAG_BLOB } },
    }));
  }

  if (init.selected('err[boom]')) {
    const marker = process.env.MEL_CONF_TEARDOWN_MARKER ?? '';
    s.caseTimed('err[boom]', (ctx) =>
      ctx.measureEach(
        (i) => i,
        () => {
          throw new Error('primary-work-boom');
        },
        {
          teardown: () => {
            if (marker) fs.writeFileSync(marker, 'teardown-ran\n', 'utf8');
            throw new Error('secondary-teardown-boom');
          },
        },
      ),
    );
  }

  if (init.selected('timing[coalesce]')) {
    s.caseTimed(
      'timing[coalesce]',
      (ctx) =>
        ctx.measureEachThen(
          (i) => i,
          (st) => st,
          (last) => ({ parity: `coalesce:${last}` }),
        ),
      { group: 'timing', warmupIters: 0 },
    );
  }

  if (init.selected('timing[scoped_multi]')) {
    s.caseTimed(
      'timing[scoped_multi]',
      (ctx) =>
        ctx.measureScopedThen(
          (i, timer) => {
            const a = timer.time(() => {
              busyWaitNs(1_000_000n);
              return (i + 1) * 10;
            });
            busyWaitNs(UNTIMED_WAIT_NS);
            const b = timer.time(() => i + 1);
            return a + b;
          },
          (last) => ({ parity: `multi:${last}` }),
        ),
      { group: 'timing', iters: 2, warmupIters: 0 },
    );
  }

  if (init.selected('err[scoped_boom]')) {
    s.caseTimed('err[scoped_boom]', (ctx) =>
      ctx.measureScoped((_i, timer) =>
        timer.time(() => {
          throw new Error('scoped-primary-boom');
        }),
      ),
    );
  }
});
