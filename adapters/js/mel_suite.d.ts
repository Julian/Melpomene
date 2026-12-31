export type JsonPrimitive = string | number | boolean | null;
export type JsonValue = JsonPrimitive | JsonObject | readonly JsonValue[];
export interface JsonObject {
  [key: string]: JsonValue;
}

export interface SkipOpts {
  group?: string;
  extraInfo?: JsonValue;
  diagnostics?: JsonObject;
}

export interface CaseOpts<T = unknown> {
  group?: string;
  cold?: boolean;
  iters?: number;
  minIters?: number;
  maxIters?: number;
  warmupIters?: number;
  maxWarmupMs?: number;
  rounds?: number;
  targetMs?: number;
  expect?: T | ((result: T) => boolean);
  parity?: JsonValue | ((result: T) => JsonValue | undefined);
  extraInfo?: JsonValue;
  diagnostics?: JsonObject | ((result: T) => JsonObject);
}

export declare class Suite {
  args: string[];
  constructor(group?: string, args?: readonly string[]);
  skip(name: string, reason?: string, opts?: SkipOpts): void;
  case<T = unknown>(name: string, fn: () => T, opts?: CaseOpts<T>): void;
  runMain(): Promise<void>;
}
