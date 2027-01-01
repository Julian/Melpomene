# `mel-suite` (JavaScript / TypeScript)

Zero-dependency JavaScript / TypeScript (Node.js) adapter for the [**Melpomene Worker Protocol v1**](https://github.com/Julian/Melpomene/blob/main/adapters/README.md) (`mel diagnose --suite` / `mel compare --suite`).

- **Zero runtime dependencies**: pure Node.js ESM (`>= 22`) with bundled TypeScript declarations (`mel_suite.d.ts`).
- **Single source of truth**: `mel_suite.mjs` works identically as an npm package (`mel-suite`), via the `mel-suite` CLI runner, or as a drop-in single file.
- **Full Worker Protocol v1 support**: `gc` (when launched with `--expose-gc`), `MEL_TIMING_FD` (`READY` / `DONE`), configurable V8 JIT warmup defaults (`RuntimeOpts`, default `jitMinIters: 2000`), stdout-to-stderr isolation, `expect` checks, per-case `diagnostics`, lazy `runWith` initialization (`InitCtx`, `caseMeta`), untimed setup/teardown/finalization (`caseTimed` + `RunCtx`), `blackhole`, `matchesFilter`, and custom-stream in-process testing (`Suite.runIo` / `runWithIo`).

## Usage

### As an npm package (`pnpm`)

```sh
pnpm add -D mel-suite
```

Run a file or directory exporting `export default (suite, init)` or `export function bench_*(suite, init)` with the `mel-suite` CLI:

```sh
mel diagnose --suite --cmd "pnpm exec mel-suite benches/"
```

Or drive `Suite` directly as a library:

```js
import { Suite } from 'mel-suite';

const s = new Suite();
s.case('parse', () => parseDoc(doc), { expect: true });
s.case('cold_init', () => coldInit(), { cold: true });
s.skip('disabled', 'pending fixture');
await s.runMain();
```

### Lazy initialization, untimed setup/teardown, and in-process testing

Use `runWith` (which accepts an `async` setup callback) to skip heavy fixture setup on `--list` or filtered runs, `caseMeta` for metadata-only discovery, and `caseTimed` (`RunCtx.measureThen` / `measureEach` / `measureEachThen`, or `measureScoped` / `measureScopedThen` with `ScopeTimer.time` for structured try/finally scopes) to keep setup, teardown, and result finalization strictly outside both the timer and `MEL_TIMING_FD` profiling windows:

```js
import { runWith } from 'mel-suite';

await runWith(async (init, s) => {
  if (init.isList) {
    s.caseMeta('db[cold]', { cold: true });
    return;
  }
  if (init.selected('db[cold]')) {
    const fixture = await loadFixture();
    s.caseTimed(
      'db[cold]',
      (ctx) =>
        ctx.measureEachThen(
          () => resetCache(fixture),
          (cache) => queryDb(cache),
          (rows) => ({ parity: rows.length }),
          { teardown: (cache) => cache.close() },
        ),
      { cold: true },
    );
  }
});
```

Use `suite.runIo(input, output)` or `runWithIo(input, output, setup)` to test suites deterministically in-process without redirecting `process.stdout` or touching `MEL_TIMING_FD`.

### As a single-file drop-in

Copy [`mel_suite.mjs`](https://github.com/Julian/Melpomene/blob/main/adapters/js/mel_suite.mjs) directly into your repository and run `node path/to/mel_suite.mjs benches/` or `import { Suite } from './mel_suite.mjs'`.

> **Note:** Benchmark case functions must be synchronous (returning a Promise or thenable fails closed).

### Passing extra arguments

Melpomene appends arguments after `--` to the suite command (`mel compare -- --scale 2`). Flag-prefixed arguments are parsed into `suite.args` automatically; pass positional extra arguments after a second `--` (`mel compare -- -- my_pos_arg`).

## Versioning

`mel-suite` is versioned in lockstep with [Melpomene](https://github.com/Julian/Melpomene) (`vYYYY.MM.PATCH`), normalized to SemVer 2.0.0 for January–September releases (`v2027.01.0` → `2027.1.0`).

## License

MIT — see [`LICENSE`](https://github.com/Julian/Melpomene/blob/main/adapters/js/LICENSE).
