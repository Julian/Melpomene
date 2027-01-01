export type JsonPrimitive = string | number | boolean | null;
export type JsonValue = JsonPrimitive | JsonObject | readonly JsonValue[];
export interface JsonObject {
  [key: string]: JsonValue;
}

export type Phase = 'warm' | 'calibrate' | 'measure' | 'smoke';
export type InitMode = 'bench' | 'list' | 'smoke';

export const PROTOCOL_VERSION: 1;
export const MAX_DIAGNOSTICS_BYTES: 16384;

export interface RuntimeOpts {
  jit?: boolean;
  jitMinIters?: number;
  jitLoopIters?: number;
  minWarmIters?: number;
  minWarmMs?: number;
}

export interface SkipOpts {
  group?: string;
  extraInfo?: JsonValue;
  diagnostics?: JsonObject;
}

export interface CaseMetaOpts {
  group?: string;
  cold?: boolean;
  iters?: number;
  minIters?: number;
  maxIters?: number;
  warmupIters?: number;
  maxWarmupMs?: number;
  rounds?: number;
  targetMs?: number;
  extraInfo?: JsonValue;
  diagnostics?: JsonObject;
}

export interface CaseOpts<T = unknown> extends Omit<CaseMetaOpts, 'diagnostics'> {
  expect?: T | ((result: T) => boolean);
  parity?: JsonValue | ((result: T) => JsonValue | undefined);
  diagnostics?: JsonObject | ((result: T) => JsonObject);
}

export interface CaseTimedOpts extends Omit<CaseMetaOpts, 'diagnostics'> {
  diagnostics?: JsonObject | ((out: RunOut) => JsonObject);
}

export interface RunOut {
  parity?: JsonValue;
  extraInfo?: JsonValue;
  diagnostics?: JsonObject;
}

export interface TimedOut {
  totalNs: number;
  out?: RunOut;
}

export interface MeasureEachOpts<S> {
  teardown?: (state: S) => void;
}

export interface SuiteOpts {
  init?: InitCtx | null;
  runtime?: RuntimeOpts | null;
}

export interface RunWithOpts {
  args?: readonly string[];
  runtime?: RuntimeOpts | null;
}

export interface TextReader {
  readonly readable: boolean;
  pause(): unknown;
  resume(): unknown;
  on(event: string, listener: (...args: unknown[]) => void): unknown;
  removeListener(event: string, listener: (...args: unknown[]) => void): unknown;
}

export interface TextWriter {
  write(chunk: string): unknown;
}

export declare function blackhole(value: unknown): void;

export declare function matchesFilter(pattern: string | null | undefined, target: string): boolean;

export declare class InitCtx {
  readonly mode: InitMode;
  readonly filter: string | null;
  readonly jit: boolean;
  readonly seed: number;
  constructor(opts?: { mode?: InitMode; filter?: string | null; jit?: boolean; seed?: number });
  get isList(): boolean;
  get isSmoke(): boolean;
  selected(id: string): boolean;
}

export declare class ScopeTimer {
  private constructor();
  time<R>(work: () => R): R;
}

export declare class RunCtx {
  readonly id: string;
  readonly iters: number;
  readonly phase: Phase;
  readonly round: number | null;
  constructor(id: string, iters: number, phase: Phase, round?: number | null);
  measure(work: (iterIdx: number) => RunOut | undefined | void): TimedOut;
  measureThen<T>(work: (iterIdx: number) => T, finish: (last: T) => RunOut | undefined | void): TimedOut;
  measureEach<S>(
    setup: (iterIdx: number) => S,
    work: (state: S) => RunOut | undefined | void,
    opts?: MeasureEachOpts<S>,
  ): TimedOut;
  measureEachThen<S, T>(
    setup: (iterIdx: number) => S,
    work: (state: S) => T,
    finish: (last: T) => RunOut | undefined | void,
    opts?: MeasureEachOpts<S>,
  ): TimedOut;
  measureScoped(work: (iterIdx: number, timer: ScopeTimer) => RunOut | undefined | void): TimedOut;
  measureScopedThen<T>(
    work: (iterIdx: number, timer: ScopeTimer) => T,
    finish: (last: T) => RunOut | undefined | void,
  ): TimedOut;
}

export declare class Suite {
  args: string[];
  init: InitCtx | null;
  constructor(group?: string, args?: readonly string[], opts?: SuiteOpts);
  setRuntime(runtime: RuntimeOpts | null): this;
  selected(name: string): boolean;
  skip(name: string, reason?: string, opts?: SkipOpts): void;
  caseMeta(name: string, opts?: CaseMetaOpts): void;
  case<T = unknown>(name: string, fn: () => T, opts?: CaseOpts<T>): void;
  caseTimed(name: string, fn: (ctx: RunCtx) => TimedOut, opts?: CaseTimedOpts): void;
  runIo(input: TextReader | string, output: TextWriter): Promise<void>;
  runMain(): Promise<void>;
}

export declare function runWith(
  setup: (init: InitCtx, suite: Suite) => void | Promise<void>,
  opts?: RunWithOpts,
): Promise<void>;

export declare function runWithIo(
  input: TextReader | string,
  output: TextWriter,
  setup: (init: InitCtx, suite: Suite) => void | Promise<void>,
  opts?: RunWithOpts,
): Promise<void>;
