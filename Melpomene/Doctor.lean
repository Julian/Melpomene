import Lean.Data.Json
import Melpomene.Exec
import Melpomene.Config
import Melpomene.Profile
import Melpomene.Format

namespace Melpomene.Doctor

open Lean Melpomene.Exec Melpomene.Config Melpomene.Profile Melpomene.Format

/-!
# Environment, Profiler & Noise-Floor Preflight (`mel doctor`)

Inspects host OS/arch, power/thermal/governor state, CoW clone support, native/JVM/Python
profilers and symbol demanglers, optional `melpomene.toml` stack-specific hazards (such as
JVM benchmarks with native JNI/FFI `owned_prefixes` running without `async-profiler`), and
an optional ~200 ms deterministic CPU noise-floor micro-probe.
-/

inductive DoctorStatus where
  | ok
  | warn
  | missing
  | info
  deriving BEq, Repr, Inhabited

def DoctorStatus.asStr : DoctorStatus → String
  | .ok      => "ok"
  | .warn    => "warn"
  | .missing => "missing"
  | .info    => "info"

def DoctorStatus.tag : DoctorStatus → String
  | .ok      => "[ok]  "
  | .warn    => "[warn]"
  | .missing => "[miss]"
  | .info    => "[info]"

structure DoctorCheck where
  category : String
  name     : String
  status   : DoctorStatus
  detail   : String
  fixHint? : Option String := none
  deriving Repr, BEq, Inhabited

structure NoiseProbeResult where
  samples     : Nat
  medianNs    : Nat
  iqrNs       : Nat
  iqrRatioBps : Nat
  rating      : String
  pCoreBps?   : Option Nat := none
  deriving Repr, BEq, Inhabited

structure DoctorReport where
  os     : String
  arch   : String
  checks : Array DoctorCheck
  noise? : Option NoiseProbeResult := none
  deriving Repr, BEq, Inhabited

/-- Pure check: true when an `owned_prefixes` pattern targets native C/C++/Rust/JNI symbols or
    native source paths (which JDK JFR cannot attribute without `async-profiler`). Explicitly
    excludes JVM source extensions and JVM source trees so normal Java/Kotlin paths never
    false-positive. -/
def isNativeOwnedPattern (pat : String) : Bool :=
  let p := pat.trimAscii
  if p.isEmpty || p.startsWith "!" then false
  else
    let isJvmSource :=
      p.endsWith ".java" || p.endsWith ".kt" || p.endsWith ".kts" ||
      p.endsWith ".scala" || p.endsWith ".groovy" ||
      p.contains "src/main/java/" || p.contains "src/main/kotlin/" ||
      p.contains "src/test/java/" || p.contains "src/test/kotlin/" ||
      p.contains "src/jvmMain/" || p.contains "src/commonMain/" ||
      p.contains "src/androidMain/"
    if isJvmSource then false
    else
      p.contains "::" ||
      p.startsWith "Java_" ||
      p.endsWith ".rs" || p.endsWith ".c" || p.endsWith ".cc" || p.endsWith ".cpp" ||
      p.endsWith ".cxx" || p.endsWith ".h" || p.endsWith ".hpp" || p.endsWith ".m" ||
      p.endsWith ".mm" || p.endsWith ".S" || p.endsWith ".zig" ||
      p.contains "crates/" || p.contains "ffi/" ||
      p.contains "jni/" || p.contains "native/" || p.contains "csrc/" ||
      p.contains "cpp/" || p.contains "rust/"

private def effectiveBenchRuntimes (cfg : Config) (b : BenchmarkSpec) : List String :=
  b.runtimes ++ ((cfg.effectiveMatrixFor b).map (·.runtimes) |>.getD [])

private def doctorBaseBindings (cfg : Config) : List (String × String) :=
  (if cfg.repoRoot.isEmpty then []
   else [("repo_root", cfg.repoRoot), ("harness_root", cfg.repoRoot)]) ++ cfg.vars

private def resolveRuntimeAlias (cfg : Config) (rt : String) : String :=
  let raw := match cfg.lookupCmdRuntime rt with
    | some spec => spec.exe
    | none      => (cfg.runtimeAliases.find? (·.1 == rt)).map Prod.snd |>.getD rt
  expandBracedPlaceholders raw (doctorBaseBindings cfg)

private def expandBenchCommandForDoctor (cfg : Config) (b : BenchmarkSpec)
    (rt? : Option String) : Array String := Id.run do
  let baseBindings := doctorBaseBindings cfg
  let (rtExe?, rtArgs) := match rt? with
    | some rt =>
      match cfg.lookupCmdRuntime rt with
      | some spec =>
        (some (expandBracedPlaceholders spec.exe baseBindings),
         spec.args.toArray.map (expandBracedPlaceholders · baseBindings))
      | none =>
        (some (resolveRuntimeAlias cfg rt), #[])
    | none => (none, #[])
  let bindings := baseBindings ++
    (match rtExe? with | some e => [("runtime", e), ("runtime_exe", e)] | none => [])
  let mut out : Array String := #[]
  for tok in splitArgv b.command do
    if tok == "{runtime}" then
      match rtExe? with
      | some e =>
        out := out.push e
        for a in rtArgs do out := out.push a
      | none => out := out.push tok
    else
      out := out.push (expandBracedPlaceholders tok bindings)
  return out

/-- Re-exported canonical POSIX/BSD/GNU `env` launcher unwrapper from `Melpomene.Exec`. -/
abbrev unwrapEnvLauncher := Melpomene.Exec.unwrapEnvLauncher

/-- Pure check: true when a benchmark command (including `[vars]`, `[runtimes]` aliases, and
    effective matrix runtimes) invokes a `java` launcher. -/
def benchUsesJava (cfg : Config) (b : BenchmarkSpec) : Bool :=
  let rts := effectiveBenchRuntimes cfg b
  if isJavaCommand (unwrapEnvLauncher (expandBenchCommandForDoctor cfg b none)) then true
  else rts.any fun rt =>
    let resolved := resolveRuntimeAlias cfg rt
    isJavaCommand #[resolved] || isJavaCommand (unwrapEnvLauncher (expandBenchCommandForDoctor cfg b (some rt)))

/-- Pure check: true when a benchmark invokes a Python interpreter, Python runtime alias, or `uv:`
    runtime (including effective matrix runtimes). -/
def benchUsesPython (cfg : Config) (b : BenchmarkSpec) : Bool :=
  let rts := effectiveBenchRuntimes cfg b
  let isUvRt (rt : String) : Bool := rt.startsWith "uv:" || cfg.uvRuntimes.any (·.1 == rt)
  if isPythonCommand (unwrapEnvLauncher (expandBenchCommandForDoctor cfg b none)) then true
  else rts.any fun rt =>
    isUvRt rt ||
    let resolved := resolveRuntimeAlias cfg rt
    isPythonCommand #[resolved] || isPythonCommand (unwrapEnvLauncher (expandBenchCommandForDoctor cfg b (some rt)))

/-- Pure check: true when any benchmark or matrix in `cfg` uses `uv:*` runtimes. -/
def projectUsesUv (cfg : Config) : Bool :=
  !cfg.uvRuntimes.isEmpty ||
  (cfg.matrix?.any fun m => m.runtimes.any (·.startsWith "uv:")) ||
  cfg.benchmarks.any fun b =>
    (effectiveBenchRuntimes cfg b).any fun rt =>
      rt.startsWith "uv:" || cfg.uvRuntimes.any (·.1 == rt)

private def findConfiguredJavaExe? (cfg? : Option Config) : Option String :=
  cfg?.bind fun cfg =>
    cfg.benchmarks.findSome? fun b =>
      let direct := unwrapEnvLauncher (expandBenchCommandForDoctor cfg b none)
      if isJavaCommand direct then direct[0]?
      else
        (effectiveBenchRuntimes cfg b).findSome? fun rt =>
          let resolved := resolveRuntimeAlias cfg rt
          if isJavaCommand #[resolved] then some resolved
          else
            let expanded := unwrapEnvLauncher (expandBenchCommandForDoctor cfg b (some rt))
            if isJavaCommand expanded then expanded[0]? else none

/-- Pure check: return native C/C++/Rust/JNI patterns from a benchmark's effective `owned_prefixes`. -/
def nativeOwnedPatternsForBench (cfg : Config) (b : BenchmarkSpec) : List String :=
  let pats := b.ownedPrefixes?.getD cfg.ownedPrefixes
  pats.filter isNativeOwnedPattern

/-- Pure classifier for noise-floor IQR/median ratio in basis points. -/
def classifyNoiseFloor (iqrRatioBps : Nat) : String :=
  if iqrRatioBps < 150 then "low"
  else if iqrRatioBps <= 400 then "moderate"
  else "high"

/-- Parse `pmset -g batt` stdout into `some true` (AC Power), `some false` (Battery Power), or `none`. -/
def parseMacOsAcPower? (pmsetOut : String) : Option Bool :=
  let target := (pmsetOut.splitOn "\n").find? (·.contains "Now drawing from") |>.getD pmsetOut
  if target.contains "AC Power" then some true
  else if target.contains "Battery Power" then some false
  else none

/-- Parse `pmset -g therm` stdout for `CPU_Speed_Limit = <N>`. -/
def parseMacOsCpuSpeedLimit? (thermOut : String) : Option Nat := Id.run do
  for line in thermOut.splitOn "\n" do
    if line.contains "CPU_Speed_Limit" then
      match line.splitOn "=" with
      | [_, rhs] =>
        if let some n := (rhs.trimAscii.takeWhile Char.isDigit).toNat? then return some n
      | _ => pure ()
  return none

/-- Parse Linux `/proc/sys/kernel/perf_event_paranoid` text into a signed integer. -/
def parsePerfEventParanoid? (text : String) : Option Int :=
  text.trimAscii.toInt?

private def firstLineTrimmed (s : String) : String :=
  match s.splitOn "\n" with
  | l :: _ => l.trimAscii.copy
  | []     => ""

private def runTempDirProbe (k : System.FilePath → IO Bool) : IO Bool := do
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      k tmpAbs
  catch _ => return false

private def probeToolVersion (bin : String) (args : Array String := #["--version"])
    (cwd : String := "") (env : Array (String × String) := #[])
    (unsetEnv : Array String := #[]) : IO String := do
  let r ← execTimed (#[bin] ++ args) cwd 5000 env unsetEnv
  if r.succeeded then
    let line := firstLineTrimmed r.stdout
    return if line.isEmpty then bin else line
  return bin

/-- Deterministic in-process CPU micro-kernel (11 batches, ~180–250 ms total) measuring scheduler
    and frequency-scaling jitter via `IO.monoNanosNow` plus self P-core cycle share on macOS. -/
def runNoiseFloorProbe (itersPerBatch : Nat := 12000000) (batches : Nat := 11) : IO NoiseProbeResult := do
  let runBatch (seed : UInt64) : IO (Nat × UInt64) := do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := seed ^^^ 0x9e3779b97f4a7c15
    for i in 0...<itersPerBatch do
      acc := acc * 6364136223846793005 + (i.toUInt64 ||| 1)
      acc := acc ^^^ (acc >>> 29)
    let t1 ← IO.monoNanosNow
    return (if t1 >= t0 then t1 - t0 else 0, acc)
  -- Warm up 2 batches before recording.
  let (_, s0) ← runBatch 1
  let (_, s1) ← runBatch s0
  let selfPid ← IO.Process.getPID
  let ru0 ← pidRusage selfPid
  let mut samples : Array Nat := Array.emptyWithCapacity batches
  let mut state := s1
  for b in 0...<batches do
    let (dt, st') ← runBatch (state + b.toUInt64)
    state := st'
    samples := samples.push dt
  let ru1 ← pidRusage selfPid
  -- Anchor `state` so the loop can never be optimized away.
  if state == 0xdeadbeefcafebabe then IO.eprintln ""
  let med := medianNat samples
  let iqr := iqrNat samples
  let ratioBps := divRoundBps iqr med
  let pCoreBps? : Option Nat :=
    match ru0.cycles, ru1.cycles, ru0.pCoreCycles, ru1.pCoreCycles with
    | some c0, some c1, some p0, some p1 =>
      if c1 > c0 && c1 - c0 >= 1000000 then
        let dc := c1 - c0
        let dp := if p1 >= p0 then p1 - p0 else 0
        some (min 10000 (divRound (dp * 10000) dc))
      else none
    | _, _, _, _ => none
  return {
    samples := samples.size,
    medianNs := med,
    iqrNs := iqr,
    iqrRatioBps := ratioBps,
    rating := classifyNoiseFloor ratioBps,
    pCoreBps?
  }

private def checkHostEnvironment (os arch anchorDir : String) : IO (Array DoctorCheck) := do
  let mut checks : Array DoctorCheck := #[
    { category := "host", name := "platform", status := .ok, detail := s!"{os} {arch}" }
  ]
  if System.Platform.isOSX then
    let battR ← execTimed #["pmset", "-g", "batt"] "" 5000
    if battR.succeeded then
      match parseMacOsAcPower? battR.stdout with
      | some true =>
        checks := checks.push { category := "host", name := "power", status := .ok, detail := "AC Power" }
      | some false =>
        checks := checks.push {
          category := "host", name := "power", status := .warn, detail := "Battery Power",
          fixHint? := some "connect AC power to prevent macOS Low Power / E-core frequency throttling"
        }
      | none => pure ()
    let thermR ← execTimed #["pmset", "-g", "therm"] "" 5000
    if thermR.succeeded then
      match parseMacOsCpuSpeedLimit? thermR.stdout with
      | some lim =>
        if lim < 100 then
          checks := checks.push {
            category := "host", name := "thermal", status := .warn,
            detail := s!"CPU_Speed_Limit={lim}% (thermal throttling active)",
            fixHint? := some "let machine cool down before running statistical comparisons"
          }
        else
          checks := checks.push { category := "host", name := "thermal", status := .ok, detail := "CPU_Speed_Limit=100%" }
      | none => pure ()
    let caff? ← findInPath "caffeinate"
    checks := checks.push <| match caff? with
      | some p => { category := "host", name := "caffeinate", status := .ok, detail := p }
      | none   => { category := "host", name := "caffeinate", status := .warn, detail := "not found in PATH" }
    let devSecR ← execTimed #["DevToolsSecurity", "-status"] "" 5000
    if devSecR.succeeded then
      let ln := firstLineTrimmed devSecR.stdout
      let enabled := ln.toLower.contains "enabled"
      checks := checks.push {
        category := "host", name := "DevToolsSecurity",
        status := if enabled then .ok else .info,
        detail := ln,
        fixHint? := if enabled then none else some "sudo DevToolsSecurity -enable  # optional: needed for xctrace/Instruments"
      }
  else
    let paranoidStr? ← try pure (some (← IO.FS.readFile ⟨"/proc/sys/kernel/perf_event_paranoid"⟩)) catch _ => pure none
    if let some raw := paranoidStr? then
      match parsePerfEventParanoid? raw with
      | some lvl =>
        if lvl <= 1 then
          checks := checks.push { category := "host", name := "perf_event_paranoid", status := .ok, detail := s!"{lvl}" }
        else
          checks := checks.push {
            category := "host", name := "perf_event_paranoid", status := .warn,
            detail := s!"{lvl} (restricts unprivileged perf / hardware PMU counters)",
            fixHint? := some "sudo sysctl -w kernel.perf_event_paranoid=1"
          }
      | none => pure ()
    let govStr? ← try pure (some (← IO.FS.readFile ⟨"/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"⟩)) catch _ => pure none
    if let some raw := govStr? then
      let gov := firstLineTrimmed raw
      if !gov.isEmpty then
        let isPerf := gov == "performance"
        checks := checks.push {
          category := "host", name := "cpu_governor",
          status := if isPerf then .ok else .info,
          detail := gov,
          fixHint? := if isPerf then none else some "sudo cpupower frequency-set -g performance  # optional for lower variance"
        }
  let cowOk ← try supportsCowClone anchorDir anchorDir catch _ => pure false
  checks := checks.push {
    category := "host", name := "cow_clones",
    status := if cowOk then .ok else .info,
    detail := if cowOk then "supported (fast worktree cache sharing)" else "unavailable (will copy shared caches)"
  }
  return checks

private def checkNativeProfilers (workCwd : String)
    (cfgEnv : Array (String × String)) : IO (Array DoctorCheck) := do
  let mut checks : Array DoctorCheck := #[]
  match ← findInEnvPath "samply" workCwd cfgEnv with
  | some bin =>
    let ver ← probeToolVersion bin #["--version"] workCwd cfgEnv
    let helpR ← execTimed #[bin, "record", "--help"] workCwd 5000 cfgEnv
    let hasPresym := helpR.succeeded && helpR.stdout.contains "unstable-presymbolicate"
    let eventsDesc := if System.Platform.isOSX then "cpu, wall" else "cpu"
    let detail :=
      if hasPresym then s!"{ver} ({bin}; events: {eventsDesc}; --unstable-presymbolicate)"
      else s!"{ver} ({bin}; events: {eventsDesc}; lacks --unstable-presymbolicate)"
    checks := checks.push {
      category := "profiler", name := "samply",
      status := if hasPresym then .ok else .warn,
      detail,
      fixHint? := if hasPresym then none else some "upgrade samply for --unstable-presymbolicate symbolication"
    }
  | none =>
    checks := checks.push {
      category := "profiler", name := "samply", status := .missing,
      detail := "not found in PATH",
      fixHint? := some (if System.Platform.isOSX then "brew install samply  # or: cargo install --locked samply"
                        else "cargo install --locked samply")
    }
  if System.Platform.isOSX then
    match ← findInEnvPath "xctrace" workCwd cfgEnv with
    | some bin =>
      let showR ← execTimed #[bin, "help", "show"] workCwd 10000 cfgEnv
      if showR.succeeded then
        checks := checks.push { category := "profiler", name := "xctrace", status := .ok, detail := s!"{bin} (xctrace show supported; events: cpu)" }
      else
        checks := checks.push {
          category := "profiler", name := "xctrace", status := .info,
          detail := s!"{bin} (missing 'xctrace show'; requires Xcode 26+)",
          fixHint? := some "use samply (recommended) or upgrade to Xcode 26+"
        }
    | none =>
      checks := checks.push { category := "profiler", name := "xctrace", status := .info, detail := "not found" }
  else
    match ← findInEnvPath "perf" workCwd cfgEnv with
    | some bin =>
      let ver ← probeToolVersion bin #["--version"] workCwd cfgEnv
      checks := checks.push { category := "profiler", name := "perf", status := .ok, detail := s!"{ver} ({bin}; events: cpu)" }
    | none =>
      checks := checks.push {
        category := "profiler", name := "perf", status := .missing,
        detail := "not found in PATH",
        fixHint? := some "install linux-tools / perf or cargo install --locked samply"
      }
  let mut rustfiltReported := false
  match ← findDemangler cfgEnv with
  | some (bin, flags) =>
    if (System.FilePath.mk bin).fileName == some "rustfilt" then
      checks := checks.push {
        category := "demangler", name := "c++filt", status := .warn,
        detail := s!"not found (falling back to rustfilt at {bin}; C++ symbols will not be demangled)",
        fixHint? := some "install binutils or llvm for C++ symbol demangling"
      }
      checks := checks.push { category := "demangler", name := "rustfilt", status := .ok, detail := bin }
      rustfiltReported := true
    else
      let mode := if flags.contains "--no-verbose" then "GNU binutils" else "LLVM/Apple"
      checks := checks.push {
        category := "demangler", name := "c++filt", status := .ok,
        detail := s!"{bin} ({mode})"
      }
  | none =>
    checks := checks.push {
      category := "demangler", name := "c++filt", status := .warn,
      detail := "no C++/Rust demangler found (c++filt / llvm-cxxfilt / rustfilt)",
      fixHint? := some "install binutils / llvm or: cargo install rustfilt"
    }
  if !rustfiltReported then
    checks := checks.push <| match ← findInEnvPath "rustfilt" workCwd cfgEnv with
      | some bin => { category := "demangler", name := "rustfilt", status := .ok, detail := bin }
      | none     => {
          category := "demangler", name := "rustfilt", status := .info,
          detail := "not found (optional fallback for legacy Rust mangled symbols)",
          fixHint? := some "cargo install rustfilt"
        }
  return checks

private def checkJvmProfilers (cfg? : Option Config) (workCwd : String)
    (cfgEnv : Array (String × String)) : IO (Array DoctorCheck × Bool × Bool) := do
  let mut checks : Array DoctorCheck := #[]
  let projectHasJava := cfg?.any fun cfg => cfg.benchmarks.any (benchUsesJava cfg)
  let javaHint? := findConfiguredJavaExe? cfg?
  let jfrBin? ← findJdkTool javaHint? "jfr" workCwd cfgEnv
  match jfrBin? with
  | none =>
    checks := checks.push {
      category := "profiler", name := "jfr",
      status := if projectHasJava then .warn else .info,
      detail := "JDK 'jfr' tool not found (no JDK detected)",
      fixHint? := if projectHasJava then some "install a JDK (17+) and set JAVA_HOME" else none
    }
    return (checks, false, false)
  | some jfrBin =>
    let javaBin? ← findJdkTool javaHint? "java" workCwd cfgEnv
    let javaExe := javaBin?.getD "java"
    let cleanJvmEnv := cfgEnv.filter fun (k, _) =>
      k != "JAVA_TOOL_OPTIONS" && k != "_JAVA_OPTIONS" && k != "JDK_JAVA_OPTIONS"
    let cleanJvmUnset := #["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"]
    let verR ← execTimed #[javaExe, "-version"] workCwd 5000 cleanJvmEnv cleanJvmUnset
    let javaVer :=
      if verR.succeeded then
        let line := firstLineTrimmed verR.stderr
        if line.isEmpty then firstLineTrimmed verR.stdout else line
      else "JDK"
    let cpuTimeNote ←
      if System.Platform.isOSX || System.Platform.isWindows then pure ""
      else
        let ok ← runTempDirProbe fun tmpAbs =>
          probeJfrCpuTimeSample javaExe jfrBin tmpAbs workCwd cfgEnv #[]
        pure (if ok then "; JEP 509 jdk.CPUTimeSample" else "")
    checks := checks.push {
      category := "profiler", name := "jfr", status := .ok,
      detail := s!"{jfrBin} ({javaVer}; events: cpu, lock, alloc{cpuTimeNote})"
    }
    match ← findAsprofAgent cfgEnv #[] workCwd with
    | some agentLib =>
      let probeOk ← runTempDirProbe fun tmpAbs =>
        probeAsprofAgent javaExe agentLib tmpAbs workCwd cfgEnv #[] .cpu
      if probeOk then
        checks := checks.push {
          category := "profiler", name := "async-profiler", status := .ok,
          detail := s!"{agentLib} (probe ok; events: cpu, wall, lock, alloc + mixed Java/native JNI stacks)"
        }
      else
        checks := checks.push {
          category := "profiler", name := "async-profiler", status := .warn,
          detail := s!"found {agentLib} but JVM agent load probe failed",
          fixHint? := some "verify libasyncProfiler arch matches the active JDK and check OS security permissions"
        }
      return (checks, true, probeOk)
    | none =>
      checks := checks.push {
        category := "profiler", name := "async-profiler",
        status := if projectHasJava then .warn else .info,
        detail := "not found; JVM profiling falls back to JDK JFR (native JNI/FFI frames e.g. Rust/SQLite are invisible to JFR, and --profile-event wall is unavailable)",
        fixHint? := some (if System.Platform.isOSX then "brew install async-profiler  # or set ASPROF_HOME / ASPROF_LIB"
                          else "install async-profiler and set ASPROF_HOME or ASPROF_LIB")
      }
      return (checks, true, false)

private def checkPythonAndUv (cfg? : Option Config) (workCwd : String)
    (cfgEnv : Array (String × String)) : IO (Array DoctorCheck) := do
  let mut checks : Array DoctorCheck := #[]
  let projectHasPy := cfg?.any fun cfg => cfg.benchmarks.any (benchUsesPython cfg)
  let needsUv := cfg?.any projectUsesUv
  let pyBin? ← do
    match ← findInEnvPath "python3" workCwd cfgEnv with
    | some p => pure (some p)
    | none   => findInEnvPath "python" workCwd cfgEnv
  match pyBin? with
  | some py =>
    let ver ← probeToolVersion py #["--version"] workCwd cfgEnv
    let tachOk ← runTempDirProbe fun tmpAbs =>
      probeTachyonPermitted py tmpAbs workCwd cfgEnv #[]
    let mode := if tachOk then "Tachyon --native + ITIMER_PROF" else "ITIMER_PROF (unprivileged)"
    checks := checks.push {
      category := "profiler", name := "python", status := .ok,
      detail := s!"{ver} ({py}; {mode}; events: cpu)"
    }
  | none =>
    checks := checks.push {
      category := "profiler", name := "python",
      status := if projectHasPy then .warn else .info,
      detail := "python3 not found in PATH"
    }
  match ← findInEnvPath "uv" workCwd cfgEnv with
  | some uvBin =>
    let ver ← probeToolVersion uvBin #["--version"] workCwd cfgEnv
    checks := checks.push { category := "runtime", name := "uv", status := .ok, detail := s!"{ver} ({uvBin})" }
  | none =>
    if needsUv then
      checks := checks.push {
        category := "runtime", name := "uv", status := .warn,
        detail := "not found in PATH (required by uv:* runtimes in melpomene.toml)",
        fixHint? := some "curl -LsSf https://astral.sh/uv/install.sh | sh  # or: brew install uv"
      }
  return checks

/-- Pure project manifest audit: summarizes configured benchmarks/suites and flags Java benchmarks
    missing a JDK profiler or declaring native JNI/FFI `owned_prefixes` without `async-profiler`. -/
def checkProjectManifest (cfg : Config) (jfrUsable asprofUsable : Bool) : Array DoctorCheck := Id.run do
  let nBenches := cfg.benchmarks.length
  let nOptIn := cfg.benchmarks.countP (!·.default)
  let nSuites := cfg.benchmarks.countP (·.suite)
  let optInNote := if nOptIn > 0 then s!", {nOptIn} opt-in" else ""
  let warmNote := if cfg.warmWorktrees then ", warm_worktrees=true" else ""
  let mut checks : Array DoctorCheck := #[{
    category := "project", name := "manifest", status := .ok,
    detail := s!"{nBenches} {plural nBenches "benchmark" "benchmarks"} ({nSuites} {plural nSuites "suite" "suites"}{optInNote}{warmNote})"
  }]
  for b in cfg.benchmarks do
    if benchUsesJava cfg b then
      if !jfrUsable && !asprofUsable then
        checks := checks.push {
          category := "project", name := s!"bench:{b.id}", status := .warn,
          detail := "java benchmark configured but neither async-profiler nor JDK jfr is available",
          fixHint? := some "install a JDK (17+) and async-profiler"
        }
      else
        let natPats := nativeOwnedPatternsForBench cfg b
        if !natPats.isEmpty && !asprofUsable then
          let sample := String.intercalate ", " (natPats.take 4)
          checks := checks.push {
            category := "project", name := s!"bench:{b.id}", status := .warn,
            detail := s!"java benchmark declares native owned_prefixes ({sample}) that get 0% attribution under JFR fallback",
            fixHint? := some (if System.Platform.isOSX then "brew install async-profiler  # unlocks mixed Java + Rust/C FFI stacks"
                              else "install async-profiler and set ASPROF_HOME or ASPROF_LIB")
          }
  return checks

private def checkNoiseFloor : IO (DoctorCheck × NoiseProbeResult) := do
  let np ← runNoiseFloorProbe
  let lowPCore := np.pCoreBps?.any (· < 9000)
  let nStatus : DoctorStatus := if np.rating == "low" && !lowPCore then .ok else .warn
  let pPart := match np.pCoreBps? with
    | some bp => s!", P-core {fmtFixed2 bp}%"
    | none    => ""
  let hint? : Option String :=
    if lowPCore then
      some "in-process probe ran partly on E-cores (benchmark children are P-core promoted; connect AC power / disable Low Power Mode for stable comparisons)"
    else if np.rating != "low" then
      some "close background CPU-heavy apps, verify AC power, or increase --blocks for comparisons"
    else none
  let chk : DoctorCheck := {
    category := "noise", name := "cpu_jitter", status := nStatus,
    detail := s!"{np.rating} (IQR/median {fmtFixed2 np.iqrRatioBps}%, median {fmtDurationNs np.medianNs} across {np.samples} batches{pPart})",
    fixHint? := hint?
  }
  return (chk, np)

/-- Run full host, profiler, demangler, runtime, project, and noise-floor diagnostics. -/
def runDoctorReport (cfg? : Option Config := none) (anchorDir : String := ".")
    (runNoise : Bool := true) : IO DoctorReport := do
  let (os, arch) ← captureHostMeta
  let cfgEnv : Array (String × String) := (cfg?.map (·.env.toArray)).getD #[]
  let workCwd : String := if anchorDir == "." then "" else anchorDir
  let hostChecks ← checkHostEnvironment os arch anchorDir
  let nativeChecks ← checkNativeProfilers workCwd cfgEnv
  let (jvmChecks, jfrUsable, asprofUsable) ← checkJvmProfilers cfg? workCwd cfgEnv
  let pyChecks ← checkPythonAndUv cfg? workCwd cfgEnv
  let projectChecks := match cfg? with
    | some cfg => checkProjectManifest cfg jfrUsable asprofUsable
    | none     => #[]
  let (noiseChecks, noise?) ←
    if runNoise then
      let (chk, np) ← checkNoiseFloor
      pure (#[chk], some np)
    else pure (#[], none)
  let checks := hostChecks ++ nativeChecks ++ jvmChecks ++ pyChecks ++ projectChecks ++ noiseChecks
  return { os, arch, checks, noise? }

def renderDoctorReport (rep : DoctorReport) (jsonMode : Bool) : IO Unit := do
  let warnCount := rep.checks.countP (·.status == .warn)
  let missCount := rep.checks.countP (·.status == .missing)
  if jsonMode then
    let checksJson := rep.checks.map fun c =>
      let base : List (String × Json) := [
        ("category", Json.str c.category),
        ("name", Json.str c.name),
        ("status", Json.str c.status.asStr),
        ("detail", Json.str c.detail)
      ]
      Json.mkObj <| match c.fixHint? with
        | some h => base ++ [("fix_hint", Json.str h)]
        | none   => base
    let mut fields : List (String × Json) := [
      ("command", Json.str "doctor"),
      ("os", Json.str rep.os),
      ("arch", Json.str rep.arch),
      ("warnings", toJson warnCount),
      ("missing", toJson missCount),
      ("checks", Json.arr checksJson)
    ]
    if let some np := rep.noise? then
      let mut nf : List (String × Json) := [
        ("samples", toJson np.samples),
        ("median_ns", toJson np.medianNs),
        ("iqr_ns", toJson np.iqrNs),
        ("iqr_ratio_bps", toJson np.iqrRatioBps),
        ("rating", Json.str np.rating)
      ]
      if let some bp := np.pCoreBps? then nf := nf ++ [("p_core_share_bps", toJson bp)]
      fields := fields ++ [("noise_probe", Json.mkObj nf)]
    IO.println <| (Json.mkObj fields).pretty
  else
    IO.println s!"Melpomene Doctor ({rep.os} {rep.arch})"
    let nameW := min 28 (colWidth 12 (rep.checks.map (·.name)))
    for c in rep.checks do
      IO.println s!"  {c.status.tag} {padRight c.name nameW}  {c.detail}"
      if let some h := c.fixHint? then
        IO.println s!"         fix: {h}"
    if warnCount == 0 && missCount == 0 then
      IO.println "Summary: environment ready (0 warnings)."
    else
      let hasAnyProfiler := rep.checks.any fun c => c.category == "profiler" && c.status == .ok
      let missLbl := if hasAnyProfiler then "missing optional" else "missing"
      IO.println s!"Summary: {warnCount} {plural warnCount "warning" "warnings"}, {missCount} {missLbl} {plural missCount "tool" "tools"}."

end Melpomene.Doctor
