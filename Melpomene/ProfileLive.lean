import Lean.Data.Json
import Std.Data.HashMap
import Melpomene.Exec
import Melpomene.Format
import Melpomene.ProfileTiming
import Melpomene.ProfileCore
import Melpomene.ProfileImport

namespace Melpomene.Profile

open Melpomene.Exec Melpomene.ProfileTiming

/-!
# Live Profiler Backends & Multi-Rep Orchestration

Live profiling across Python (CPython 3.15 Tachyon `--gecko` with `[READY, DONE]` attach
and lock-free single-threaded `ITIMER_PROF` fallback with synchronous in-process `[READY, DONE]`
gating), JVM (`async-profiler` native agent and built-in JDK Flight Recorder with Linux JDK 25+
`jdk.CPUTimeSample` structured JSON probing), and native profilers (`samply` using outer
FIFO monitoring on both macOS and Linux so `samply` launches target binaries directly
without SIP interference, Linux `perf`, and Apple `xctrace` with shared post-processing
timeout budget).
-/

inductive ProfilerOpt where
  | auto | samply | perf | xctrace | python | jvm | jfr | asprof | none
  deriving BEq, Inhabited

def ProfilerOpt.asStr : ProfilerOpt → String
  | .auto    => "auto"
  | .samply  => "samply"
  | .perf    => "perf"
  | .xctrace => "xctrace"
  | .python  => "python"
  | .jvm     => "jvm"
  | .jfr     => "jfr"
  | .asprof  => "asprof"
  | .none    => "none"

inductive ProfilerSubBackend where
  | pyTachyon
  | pyItimer
  | jvmAsprof
  | jvmJfr
  deriving BEq, Repr, Inhabited

def ProfilerSubBackend.asStr : ProfilerSubBackend → String
  | .pyTachyon => "python/tachyon"
  | .pyItimer  => "python/itimer"
  | .jvmAsprof => "jvm/asprof"
  | .jvmJfr    => "jvm/jfr"

def ProfilerSubBackend.fallback? : ProfilerSubBackend → Option ProfilerSubBackend
  | .pyTachyon => some .pyItimer
  | .jvmAsprof => some .jvmJfr
  | .pyItimer | .jvmJfr => none

def ProfilerSubBackend.profilerOpt : ProfilerSubBackend → ProfilerOpt
  | .pyTachyon | .pyItimer => .python
  | .jvmAsprof             => .asprof
  | .jvmJfr                => .jfr

/-- Family backend opt used to lock a paired probe or multi-rep capture to `sub` while still
    preserving symmetric fallback semantics (`.unavailable` vs `.failed`) for fallback-capable
    sub-backends (`pyTachyon`, `jvmAsprof`). -/
def ProfilerSubBackend.lockOpt : ProfilerSubBackend → ProfilerOpt
  | .pyTachyon | .pyItimer => .python
  | .jvmAsprof | .jvmJfr   => .jvm

/-- Lock a flexible backend request (`auto`, `python`, `jvm`) to the captured backend or
    sub-backend family for subsequent captures (multi-rep, per-case, paired probe, scaling). -/
def ProfilerOpt.lockAfterCapture (requested captured : ProfilerOpt)
    (sub? : Option ProfilerSubBackend) : ProfilerOpt :=
  if requested == .auto || requested == .python || requested == .jvm then
    (sub?.map ProfilerSubBackend.lockOpt).getD captured
  else captured

/-- Execution and capture configuration shared across live profiler backends with consistent
    `(env, unsetEnv, timingScope)` field ordering. -/
structure LiveCaptureOpts where
  timeoutMs         : Nat := 120000
  cwd               : String := ""
  env               : Array (String × String) := #[]
  unsetEnv          : Array String := #[]
  timingScope       : Bool := false
  subLock?          : Option ProfilerSubBackend := none
  minStackBytes     : Nat := 0
  stdinFile?        : Option String := none
  event             : ProfileEvent := .cpu
  offlineFlagHint   : String := "--profile <file>"
  allowLangAuto     : Bool := true
  failOnUnavailable : Bool := true
  deriving Inhabited

/-- Structured diagnostic accumulator for live profile captures. Replaces stringly-typed
    multi-rep note rewriting: distinct warnings are preserved without drops, zero-sample notes
    are emitted iff the final merged profile has zero total cost, and JFR native-frame share
    is computed from exact summed `(jfrNativeWeight, jfrTotalWeight)` totals across all reps. -/
structure CaptureNoteMeta where
  warnings           : Array String := #[]
  zeroSampleNote?    : Option String := none
  jfrFallbackReason? : Option String := none
  jfrNativeWeight    : Nat := 0
  jfrTotalWeight     : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Append a non-empty diagnostic warning if not already present (preserving insertion order). -/
def CaptureNoteMeta.addWarning (m : CaptureNoteMeta) (w : String) : CaptureNoteMeta :=
  let t := w.trimAscii
  if t.isEmpty then m
  else
    let s := t.copy
    if m.warnings.contains s then m
    else { m with warnings := m.warnings.push s }

/-- Merge structured capture diagnostics across repeated runs without dropping earlier warnings
    or losing JFR fallback context, summing raw JFR native/total sample weights across reps. -/
def CaptureNoteMeta.merge (a b : CaptureNoteMeta) : CaptureNoteMeta :=
  let withWarnings := b.warnings.foldl CaptureNoteMeta.addWarning a
  { warnings           := withWarnings.warnings
    zeroSampleNote?    := a.zeroSampleNote? <|> b.zeroSampleNote?
    jfrFallbackReason? := a.jfrFallbackReason? <|> b.jfrFallbackReason?
    jfrNativeWeight    := a.jfrNativeWeight + b.jfrNativeWeight
    jfrTotalWeight     := a.jfrTotalWeight + b.jfrTotalWeight }

/-- Render accumulated capture diagnostics once after all reps complete, using `finalTotalCost`
    to suppress transient zero-sample notices when the merged profile captured samples. -/
def CaptureNoteMeta.render (m : CaptureNoteMeta) (finalTotalCost : Nat) : Option String :=
  let zeroClause? := if finalTotalCost == 0 then m.zeroSampleNote? else none
  let natBps :=
    if m.jfrNativeWeight > 0 && m.jfrTotalWeight > 0 then
      min 10000 (divRoundBps m.jfrNativeWeight m.jfrTotalWeight)
    else 0
  let jfrClause? : Option String :=
    if natBps > 0 then
      let pfx := match m.jfrFallbackReason? with
        | some reason => s!"{reason} (using JFR fallback); "
        | none        => "JFR: "
      some s!"{pfx}{fmtBpsPct natBps} of samples were in native JNI/FFI frames invisible to JFR (install async-profiler for mixed Java+native stacks)"
    else match m.jfrFallbackReason? with
      | some reason => some s!"{reason} (using JFR fallback; native JNI/FFI frames are invisible to JFR)"
      | none        => none
  joinNotes? ((m.warnings.toList.map some) ++ [zeroClause?, jfrClause?])

inductive LiveCaptureResult where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (note? : Option String := none)
      (subBackend? : Option ProfilerSubBackend := none) (steadyScoped : Bool := false)
  | unavailable (reason : String)
  | failed (err : String)

private structure PyInvocation where
  pyExe      : String
  pyFlags    : Array String
  mode       : String
  target     : String
  targetArgs : Array String

private def parsePythonInvocation (cmdArgv : Array String) : Option PyInvocation := Id.run do
  if !isPythonCommand cmdArgv || cmdArgv.size < 2 then return none
  let pyExe := cmdArgv[0]!
  let mut flags : Array String := #[]
  let mut i : Nat := 1
  while i < cmdArgv.size do
    let tok := cmdArgv[i]!
    if tok == "-m" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "module", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-c" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "code", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-X" || tok == "-W" || tok == "--check-hash-based-pycs" then
      if i + 1 >= cmdArgv.size then return none
      flags := flags.push tok |>.push cmdArgv[i + 1]!
      i := i + 2
    else if tok == "-B" || tok == "-E" || tok == "-I" || tok == "-O" || tok == "-OO" ||
            tok == "-P" || tok == "-S" || tok == "-s" || tok == "-u" || tok == "-v" ||
            tok == "-q" || tok == "-b" || tok == "-bb" || tok == "-d" || tok == "-R" ||
            tok.startsWith "-X" || tok.startsWith "-W" || tok.startsWith "--check-hash-based-pycs=" then
      flags := flags.push tok
      i := i + 1
    else if tok == "-" || tok.startsWith "-" then
      return none
    else
      return some { pyExe, pyFlags := flags, mode := "script", target := tok,
                    targetArgs := cmdArgv.extract (i + 1) cmdArgv.size }
  return none

/-- Embedded pure-stdlib single-threaded lock-free Python `ITIMER_PROF` sampler script. -/
private def melPyProfScript : String :=
  include_str "scripts" / "mel_pyprof.py"

/-- Embedded CPython 3.15 Tachyon steady-state `[READY, DONE]` attach wrapper script. -/
private def melTachyonAttachScript : String :=
  include_str "scripts" / "mel_tachyon_attach.py"

/-- Unified outcome shared by all live capture backends (`python`, `jvm`, `samply`, `perf`,
    `xctrace`), distinguishing target benchmark crashes/timeouts (never double-run under fallback
    backends) from profiler unavailability or OS permission denials. -/
private inductive CaptureOutcome where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (noteMeta : CaptureNoteMeta := {})
      (subBackend? : Option ProfilerSubBackend := none) (steadyScoped : Bool := false)
  | targetFailed (err : String)
  | unavailable (reason : String)

private inductive LiveCaptureCoreResult where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (noteMeta : CaptureNoteMeta := {})
      (subBackend? : Option ProfilerSubBackend := none) (steadyScoped : Bool := false)
  | unavailable (reason : String)
  | failed (err : String)

private def CaptureOutcome.toCoreResult (failOnUnavailable : Bool) :
    CaptureOutcome → LiveCaptureCoreResult
  | .captured p ir noteMeta sub? isScoped => .captured p ir noteMeta sub? isScoped
  | .targetFailed err                     => .failed err
  | .unavailable reason                   =>
    if failOnUnavailable then .failed reason else .unavailable reason

private def LiveCaptureCoreResult.toLiveResult : LiveCaptureCoreResult → LiveCaptureResult
  | .captured p ir noteMeta sub? isScoped =>
    .captured p ir (noteMeta.render (totalSelfNs ir.cctNodes)) sub? isScoped
  | .unavailable reason => .unavailable reason
  | .failed err         => .failed err

private def fileHasNonZeroBytes (p : String) : IO Bool := do
  try
    let md ← System.FilePath.metadata ⟨p⟩
    return md.type == .file && md.byteSize > 0
  catch _ => return false

private abbrev LiveCaptureFn :=
  String → Array String → (String → Option String → Bool) → LiveCaptureOpts → IO CaptureOutcome

private initialize tachyonProbeCacheRef :
    IO.Ref (Std.HashMap (String × String × Array (String × String) × Array String) Bool) ← IO.mkRef {}

/-- Fast (~40 ms) bounded-cached probe checking whether CPython 3.15 Tachyon (`profiling.sampling`)
    is both installed and permitted by OS memory-access policy (avoiding running a long suite twice
    on unprivileged macOS where `task_for_pid` is denied, and letting us distinguish target crashes
    from profiler unavailability). Runs in the target `cwd` so relative interpreter paths resolve
    identically to the benchmark command. -/
def probeTachyonPermitted (pyExe : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  let cacheKey := (pyExe, cwd, env, unsetEnv)
  if let some cached := (← tachyonProbeCacheRef.get).get? cacheKey then
    return cached
  let probeScript := (tmpAbs / "tach_probe.py").toString
  let probeOut := (tmpAbs / "tach_probe.json").toString
  IO.FS.writeFile ⟨probeScript⟩ "sum(range(50000))\n"
  let r ← execTimed #[pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a",
                      "-r", "5khz", "-o", probeOut, probeScript] cwd 5000 env unsetEnv
  let ok := r.succeeded && (← System.FilePath.pathExists ⟨probeOut⟩)
  if !r.timedOut then
    tachyonProbeCacheRef.modify fun m => boundedCacheInsert m cacheKey ok
  return ok

/-- `opts.subLock?`: `none` tries CPython 3.15 Tachyon (`--native --all-threads`, using steady-state
    `[READY, DONE]` attach when `opts.timingScope` is active and OS permissions allow) then falls
    back to lock-free single-threaded `ITIMER_PROF` with synchronous in-process `[READY, DONE]`
    gating; `some .pyTachyon` requires Tachyon; `some .pyItimer` runs `ITIMER_PROF` directly so
    multi-rep and base/cand never mix modes. Never silently double-runs a crashing or timed-out
    benchmark. -/
private def captureWithPython (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (opts : LiveCaptureOpts) : IO CaptureOutcome := do
  if opts.event != .cpu then
    return .unavailable s!"python profiler only supports --profile-event cpu (got '{opts.event.asStr}')"
  let pyLock? : Option Bool ← match opts.subLock? with
    | none            => pure none
    | some .pyTachyon => pure (some true)
    | some .pyItimer  => pure (some false)
    | some other      =>
      return .unavailable s!"python profiler cannot satisfy sub-backend '{other.asStr}'"
  let some inv := parsePythonInvocation cmdArgv
    | return .unavailable "python profiler requires a Python command (<python> [flags] <script|-m mod|-c code> ...)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tachPath := (tmpAbs / "tachyon_profile.json").toString
      let itimerPath := (tmpAbs / "itimer_profile.json").toString
      let statusPath := (tmpAbs / "tach.status").toString
      let canTachyon := inv.pyFlags.isEmpty && (inv.mode == "script" || inv.mode == "module")
      let tryTachyon := (pyLock? == some true) || (pyLock? != some false && canTachyon)
      if tryTachyon && canTachyon then
        let permitted ← probeTachyonPermitted inv.pyExe tmpAbs opts.cwd opts.env opts.unsetEnv
        if permitted then
          if opts.timingScope then
            let attachScript := (tmpAbs / "mel_tachyon_attach.py").toString
            IO.FS.writeFile ⟨attachScript⟩ melTachyonAttachScript
            let tachArgv := #[inv.pyExe, attachScript] ++ cmdArgv
            let cleanT := opts.env.filter fun (k, _) =>
              k != "MEL_TACHYON_OUT" && k != "MEL_TACHYON_STATUS_OUT"
            let tEnv := cleanT.push ("MEL_TACHYON_OUT", tachPath)
              |>.push ("MEL_TACHYON_STATUS_OUT", statusPath)
            let rt ← execTimed tachArgv opts.cwd opts.timeoutMs tEnv opts.unsetEnv
              (minStackBytes := opts.minStackBytes) (stdinFile? := opts.stdinFile?)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              -- `mel_tachyon_attach.py` exits non-zero if `saw_ready` is false or attach failed,
              -- so exit 0 with `tachPath` guarantees steady-state `[READY, DONE]` scoping.
              match ← loadProfileFile tachPath isOwnedFn none opts.unsetEnv opts.env with
              | .ok ir =>
                let noteMeta : CaptureNoteMeta := {
                  zeroSampleNote? := some "python tachyon captured 0 samples in [READY, DONE] window"
                }
                return .captured .python ir noteMeta (some .pyTachyon) true
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              let statusStr ←
                if ← System.FilePath.pathExists ⟨statusPath⟩ then
                  try IO.FS.readFile ⟨statusPath⟩ catch _ => pure ""
                else pure ""
              let statusTrim := statusStr.trimAscii.copy
              if rt.timedOut || statusTrim.startsWith "child_failed:" then
                return .targetFailed s!"python profile capture failed {rt.errSummary}"
              if statusTrim == "attach_failed" || statusTrim == "no_ready" then
                if pyLock? == some true then
                  return .unavailable s!"python tachyon steady-state attach unavailable ({statusTrim})"
              else
                return .targetFailed s!"python tachyon steady-state attach failed {rt.errSummary}"
          else
            let tachArgv :=
              #[inv.pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a", "-r", "5khz", "-o", tachPath] ++
              (if inv.mode == "module" then #["-m", inv.target] else #[inv.target]) ++ inv.targetArgs
            let rt ← execTimed tachArgv opts.cwd opts.timeoutMs opts.env opts.unsetEnv
              (minStackBytes := opts.minStackBytes) (stdinFile? := opts.stdinFile?)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              match ← loadProfileFile tachPath isOwnedFn none opts.unsetEnv opts.env with
              | .ok ir =>
                let noteMeta : CaptureNoteMeta := {
                  zeroSampleNote? := some "python tachyon captured 0 samples (command may have exited faster than the sampling interval)"
                }
                return .captured .python ir noteMeta (some .pyTachyon) false
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              -- Since `probeTachyonPermitted` already verified Tachyon works, a non-zero target
              -- exit or timeout is a real benchmark failure rather than backend unavailability.
              return .targetFailed s!"python profile capture failed {rt.errSummary}"
        else if pyLock? == some true then
          return .unavailable "python tachyon backend is unavailable or lacks OS permissions"
      else if pyLock? == some true then
        return .unavailable "python tachyon backend is unavailable for commands with interpreter flags or -c"
      let scriptPath := (tmpAbs / "mel_py_prof.py").toString
      IO.FS.writeFile ⟨scriptPath⟩ melPyProfScript
      let itimerArgv := #[inv.pyExe] ++ inv.pyFlags ++ #[scriptPath, inv.mode, inv.target] ++ inv.targetArgs
      let cleanEnv := opts.env.filter fun (k, _) =>
        k != "MEL_PY_PROF_OUT" && k != "MEL_PY_PROF_TIMING_SCOPE"
      let pyEnv :=
        let e1 := cleanEnv.push ("MEL_PY_PROF_OUT", itimerPath)
        if opts.timingScope then e1.push ("MEL_PY_PROF_TIMING_SCOPE", "1")
        else e1
      let pyUnset := opts.unsetEnv ++ (if opts.timingScope then #[] else #["MEL_PY_PROF_TIMING_SCOPE"])
      let r ← execTimed itimerArgv opts.cwd opts.timeoutMs pyEnv pyUnset
        (minStackBytes := opts.minStackBytes) (stdinFile? := opts.stdinFile?)
      if !r.succeeded then
        return .targetFailed s!"python profile capture failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨itimerPath⟩) then
        return .targetFailed s!"python profiler exited cleanly but did not write '{itimerPath}'"
      let rawBytes ← try IO.FS.readBinFile ⟨itimerPath⟩
        catch e => return .targetFailed s!"failed to read python profile: {e}"
      let root ← match Lean.Json.parse (String.fromUTF8Lossy rawBytes) with
        | .ok j    => pure j
        | .error e => return .targetFailed s!"failed to parse python profile JSON: {e}"
      let wasScoped : Bool :=
        match root.getObjVal? "meta" with
        | .ok m    => (m.getObjValAs? Bool "melSteadyScoped").toOption.getD false
        | .error _ => false
      match importFirefoxProfilerJsonValue root isOwnedFn none none opts.event with
      | .ok ir =>
        let noteMeta : CaptureNoteMeta := {
          zeroSampleNote? :=
            if wasScoped then
              some "python sampler captured 0 samples in [READY, DONE] window (steady-state window may be shorter than the 1 ms sampling interval)"
            else
              some "python sampler captured 0 samples (command may have exited faster than the sampling interval)"
        }
        return .captured .python ir noteMeta (some .pyItimer) wasScoped
      | .error e => return .targetFailed s!"failed to load python profile: {e}"
  catch e =>
    return .unavailable s!"python profiler workspace error: {e}"

private def mkJfrConfigXml (desc : String)
    (events : List (String × List (String × String))) : String :=
  let evXml := events.map fun (evName, settings) =>
    let stXml := settings.map fun (k, v) => s!"    <setting name=\"{k}\">{v}</setting>\n"
    s!"  <event name=\"{evName}\">\n{String.join stXml}  </event>\n"
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  s!"<configuration version=\"2.0\" label=\"Melpomene\" description=\"{desc}\" provider=\"Melpomene\">\n" ++
  String.join evXml ++
  "</configuration>\n"

/-- Minimal JFC configuration enabling 1 ms `jdk.ExecutionSample` and `jdk.NativeMethodSample`
    without `jdk.CPUTimeSample` (avoiding macOS VM warnings on unsupported Linux-only events). -/
private def melJfrConfigXml : String :=
  mkJfrConfigXml "Melpomene 1ms CPU sampling" [
    ("jdk.ExecutionSample", [("enabled", "true"), ("period", "1 ms")]),
    ("jdk.NativeMethodSample", [("enabled", "true"), ("period", "1 ms")])
  ]

/-- Minimal JFC configuration enabling ONLY Linux JDK 25+ `jdk.CPUTimeSample` (JEP 509,
    1ms throttle with stack traces), omitting `jdk.ExecutionSample` so samples are never
    double-counted. -/
private def melJfrCpuTimeConfigXml : String :=
  mkJfrConfigXml "Melpomene 1ms CPU-time sampling" [
    ("jdk.CPUTimeSample", [("enabled", "true"), ("stackTrace", "true"), ("throttle", "1ms")])
  ]

/-- Minimal JFC configuration enabling lock-contention events (`jdk.JavaMonitorEnter` and
    `jdk.ThreadPark`, threshold 10 us). -/
private def melJfrLockConfigXml : String :=
  mkJfrConfigXml "Melpomene lock contention profiling" [
    ("jdk.JavaMonitorEnter", [("enabled", "true"), ("stackTrace", "true"), ("threshold", "10 us")]),
    ("jdk.ThreadPark", [("enabled", "true"), ("stackTrace", "true"), ("threshold", "10 us")])
  ]

/-- Minimal JFC configuration enabling throttled heap allocation sampling (`jdk.ObjectAllocationSample`,
    available on JDK 16+). -/
private def melJfrAllocConfigXml : String :=
  mkJfrConfigXml "Melpomene allocation profiling" [
    ("jdk.ObjectAllocationSample", [("enabled", "true"), ("stackTrace", "true"), ("throttle", "1000/s")])
  ]

/-- Build `-agentpath:libasyncProfiler=<opts>` option string for `event` and output `jfrPath`. -/
def asprofAgentOpts (event : ProfileEvent) (jfrPath : String) : String :=
  match event with
  | .cpu   => s!"start,event=cpu,interval=1ms,file={jfrPath}"
  | .wall  => s!"start,event=wall,interval=1ms,file={jfrPath}"
  | .lock  => s!"start,event=lock,lock=10us,file={jfrPath}"
  | .alloc => s!"start,event=alloc,alloc=512k,file={jfrPath}"

private def melCpuProbeJavaSource : String :=
  "public class MelCpuProbe {\n" ++
  "  public static volatile long sink;\n" ++
  "  public static void main(String[] args) {\n" ++
  "    long end = System.nanoTime() + 35_000_000L;\n" ++
  "    long acc = 0;\n" ++
  "    while (System.nanoTime() < end) {\n" ++
  "      for (int i = 0; i < 1000; i++) acc = acc * 31 + i;\n" ++
  "    }\n" ++
  "    sink = acc;\n" ++
  "  }\n" ++
  "}\n"

/-- Structured predicate evaluating `jfr print --json --events jdk.CPUTimeSample` output:
    returns `true` iff the recording contains at least one valid (non-failed, non-empty stack)
    `jdk.CPUTimeSample` event, avoiding brittle ASCII table column or English log scraping. -/
def jfrProbeJsonHasCpuTimeSample (jfrJsonText : String) : Bool :=
  match Lean.Json.parse jfrJsonText with
  | .ok root => jfrJsonHasValidCpuTimeSample root none
  | .error _ => false

private def hasJvmtiSpecialChars (s : String) (forAsprof : Bool := false) : Bool :=
  s.any fun c =>
    c == ',' || c == '=' || c == '"' || c == '\'' ||
    c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
    (forAsprof && c == '%')

private def isAsprofInitError (r : ExecResult) : Bool :=
  -- HotSpot JVM emits agent initialization diagnostics on stdout as well as stderr.
  let msg := r.stderr ++ "\n" ++ r.stdout
  msg.contains "libasyncProfiler" ||
  msg.contains "Could not find agent library" ||
  msg.contains "agent library failed to init" ||
  msg.contains "Agent_OnLoad"

private initialize asprofProbeCacheRef :
    IO.Ref (Std.HashMap (String × String × String × String × Array (String × String) × Array String) Bool) ← IO.mkRef {}

/-- Fast (~80 ms) bounded-cached probe verifying that `libasyncProfiler` and
    `-XX:+DebugNonSafepoints` load cleanly on this JVM/arch/OS for `event` and write a non-empty
    `.jfr` file BEFORE launching the user benchmark (avoiding double-running a crashing Java
    benchmark during fallback). Strips `JAVA_TOOL_OPTIONS`/`_JAVA_OPTIONS`/`JDK_JAVA_OPTIONS` so
    target agent flags cannot poison the probe. -/
def probeAsprofAgent (javaExe agentLib : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String)
    (event : ProfileEvent := .cpu) : IO Bool := do
  let probeJfr := (tmpAbs / "asprof_probe.jfr").toString
  if hasJvmtiSpecialChars probeJfr true || hasJvmtiSpecialChars agentLib true then
    return false
  let (probeEnv, probeUnset) := sanitizeJvmProbeEnv env unsetEnv
  let cacheKey := (javaExe, agentLib, cwd, event.asStr, probeEnv, probeUnset)
  if let some cached := (← asprofProbeCacheRef.get).get? cacheKey then
    if !cached || (← System.FilePath.pathExists ⟨agentLib⟩) then
      return cached
  let r ← execTimed #[javaExe, "-XX:+UnlockDiagnosticVMOptions", "-XX:+DebugNonSafepoints",
                      s!"-agentpath:{agentLib}={asprofAgentOpts event probeJfr}",
                      "-version"] cwd 10000 probeEnv probeUnset
  let ok := r.succeeded && (← fileHasNonZeroBytes probeJfr)
  if !r.timedOut then
    asprofProbeCacheRef.modify fun m => boundedCacheInsert m cacheKey ok
  return ok

private initialize jfrCpuTimeProbeCacheRef :
    IO.Ref (Std.HashMap (String × String × String × Array (String × String) × Array String) Bool) ← IO.mkRef {}

/-- Fast bounded-cached probe on Linux checking whether the target JVM supports JEP 509
    `jdk.CPUTimeSample` (JDK 25+ kernel CPU-timer sampling) by executing a tiny ~35 ms
    CPU-burning single-file Java probe (`MelCpuProbe.java`, no `javac` needed on JDK 11+) and
    confirming at least one valid `jdk.CPUTimeSample` event via structured
    `jfr print --json --events jdk.CPUTimeSample`. Strips `JAVA_TOOL_OPTIONS` / `_JAVA_OPTIONS` /
    `JDK_JAVA_OPTIONS`, caches in a bounded table, and returns `false` immediately on
    macOS/Windows (0 ms). -/
def probeJfrCpuTimeSample (javaExe jfrBin : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  if System.Platform.isOSX || System.Platform.isWindows then
    return false
  let (probeEnv, probeUnset) := sanitizeJvmProbeEnv env unsetEnv
  let cacheKey := (javaExe, cwd, jfrBin, probeEnv, probeUnset)
  if let some cached := (← jfrCpuTimeProbeCacheRef.get).get? cacheKey then
    return cached
  let probeJfr := (tmpAbs / "probe_cputime.jfr").toString
  let probeJfc := (tmpAbs / "probe_cputime.jfc").toString
  let probeJava := (tmpAbs / "MelCpuProbe.java").toString
  let probeJson := (tmpAbs / "probe_cputime.json").toString
  if hasJvmtiSpecialChars probeJfr false || hasJvmtiSpecialChars probeJfc false then
    return false
  IO.FS.writeFile ⟨probeJfc⟩ melJfrCpuTimeConfigXml
  IO.FS.writeFile ⟨probeJava⟩ melCpuProbeJavaSource
  let r ← execTimed #[javaExe, "-Xlog:jfr+startup=error",
                      s!"-XX:StartFlightRecording=filename={probeJfr},dumponexit=true,settings={probeJfc}",
                      probeJava] cwd 5000 probeEnv probeUnset
  let (supported, timedOut) ←
    if !r.succeeded || !(← fileHasNonZeroBytes probeJfr) then
      pure (false, r.timedOut)
    else
      let (jfrEnv, jfrUnset) := sanitizeJfrEnv env unsetEnv
      let pr ← execTimedToFile #[jfrBin, "print", "--json", "--events", "jdk.CPUTimeSample", probeJfr]
        probeJson "" 5000 jfrEnv jfrUnset
      if !pr.succeeded then
        pure (false, pr.timedOut)
      else
        let jsonBytes ← try IO.FS.readBinFile ⟨probeJson⟩ catch _ => pure ByteArray.empty
        pure (jfrProbeJsonHasCpuTimeSample (String.fromUTF8Lossy jsonBytes), false)
  if !timedOut then
    jfrCpuTimeProbeCacheRef.modify fun m => boundedCacheInsert m cacheKey supported
  return supported

/-- Live JVM profiling supporting `async-profiler` (`cpu`, `wall`, `lock`, `alloc` with
    `-agentpath:libasyncProfiler`, `DebugNonSafepoints`, and an upfront cached load probe) and
    built-in JDK Flight Recorder (`cpu`, `lock`, `alloc`, auto-selecting `jdk.CPUTimeSample` on
    Linux JDK 25+ for `cpu`), both exporting JFR decoded via `decodeJfrFileWithMeta` and scoped
    to `[READY, DONE]` windows via `execTimedMaybeFifo` when `opts.timingScope = true`. Emits
    structured `CaptureNoteMeta` whenever JFR fallback hides native JNI/FFI frames. -/
private def captureWithJvm (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (opts : LiveCaptureOpts) : IO CaptureOutcome := do
  if !isJavaCommand cmdArgv || cmdArgv.isEmpty then
    return .unavailable "jvm profiler requires a java command"
  let (forceAsprof, forceJfr) ← match opts.subLock? with
    | none            => pure (false, false)
    | some .jvmAsprof => pure (true, false)
    | some .jvmJfr    => pure (false, true)
    | some other      =>
      return .unavailable s!"jvm profiler cannot satisfy sub-backend '{other.asStr}'"
  let some jfrBin ← findJdkTool (some cmdArgv[0]!) "jfr" opts.cwd opts.env opts.unsetEnv
    | return .unavailable "JDK 'jfr' tool not found (checked sibling of java, JAVA_HOME, /usr/libexec/java_home, and PATH)"
  let agentLib? ← if forceJfr then pure none else findAsprofAgent opts.env opts.unsetEnv opts.cwd
  if forceAsprof && agentLib?.isNone then
    return .unavailable "async-profiler native agent (libasyncProfiler) not found"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let runOneJvm (useAsprof : Bool) (agentLib : String) (fallbackReason? : Option String) : IO CaptureOutcome := do
        let jfrPath := (tmpAbs / (if useAsprof then "asprof.jfr" else "jfr.jfr")).toString
        let jfcPath := (tmpAbs / "mel.jfc").toString
        if hasJvmtiSpecialChars jfrPath useAsprof then
          return .unavailable s!"temporary JFR path '{jfrPath}' contains characters unsupported by JVM option syntax"
        if useAsprof && hasJvmtiSpecialChars agentLib true then
          return .unavailable s!"async-profiler agent path '{agentLib}' contains characters unsupported by -agentpath"
        if !useAsprof && hasJvmtiSpecialChars jfcPath false then
          return .unavailable s!"temporary JFC path '{jfcPath}' contains characters unsupported by -XX:StartFlightRecording"
        let flags : Array String ←
          if useAsprof then
            pure #["-XX:+UnlockDiagnosticVMOptions", "-XX:+DebugNonSafepoints",
                   s!"-agentpath:{agentLib}={asprofAgentOpts opts.event jfrPath}"]
          else
            let jfcXml ← match opts.event with
              | .wall =>
                return .unavailable "JDK JFR does not support --profile-event wall (off-CPU/wall sampling); install async-profiler"
              | .cpu =>
                let useCpuTime ← probeJfrCpuTimeSample cmdArgv[0]! jfrBin tmpAbs opts.cwd opts.env opts.unsetEnv
                pure (if useCpuTime then melJfrCpuTimeConfigXml else melJfrConfigXml)
              | .lock  => pure melJfrLockConfigXml
              | .alloc => pure melJfrAllocConfigXml
            IO.FS.writeFile ⟨jfcPath⟩ jfcXml
            pure #["-Xlog:jfr+startup=error",
                   s!"-XX:StartFlightRecording=filename={jfrPath},dumponexit=true,settings={jfcPath}"]
        let jvmArgv := #[cmdArgv[0]!] ++ flags ++ cmdArgv.extract 1 cmdArgv.size
        let (r, windows) ← match ← execTimedMaybeFifo tmpAbs opts.timingScope
            (fun f? => match f? with | some f => f.wrapArgv jvmArgv | none => jvmArgv)
            opts.cwd opts.timeoutMs opts.env opts.unsetEnv opts.minStackBytes opts.stdinFile? with
          | .ok x    => pure x
          | .error e => return .unavailable s!"jvm timing FIFO error: {e}"
        let wroteJfr ← fileHasNonZeroBytes jfrPath
        if !r.succeeded then
          if useAsprof && !r.timedOut && !wroteJfr && isAsprofInitError r then
            return .unavailable s!"async-profiler agent failed to initialize {r.errSummary}"
          return .targetFailed s!"jvm profile capture failed {r.errSummary}"
        if !wroteJfr then
          if useAsprof then
            return .unavailable s!"async-profiler exited cleanly but did not write '{jfrPath}'"
          return .targetFailed s!"jfr exited cleanly but did not write '{jfrPath}'"
        let epochWs? := TimingWindow.toEpochIntervals? windows
        let (ir, nativeW) ← match ← decodeJfrFileWithMeta jfrBin jfrPath isOwnedFn opts.timeoutMs
            opts.env opts.unsetEnv epochWs? opts.event with
          | .ok x    => pure x
          | .error e => return .targetFailed e
        let wasScoped := epochWs?.isSome
        let label := if useAsprof then "asprof" else "jfr"
        let totW := totalSelfNs ir.cctNodes
        let zeroNote :=
          if wasScoped then
            s!"{label} captured 0 {opts.event.asStr} samples in [READY, DONE] window"
          else
            s!"{label} captured 0 {opts.event.asStr} samples"
        let noteMeta : CaptureNoteMeta :=
          if useAsprof || opts.event != .cpu then
            { zeroSampleNote? := some zeroNote }
          else
            { zeroSampleNote?    := some zeroNote
              jfrFallbackReason? := fallbackReason?
              jfrNativeWeight    := nativeW
              jfrTotalWeight     := totW }
        return .captured (if useAsprof then .asprof else .jfr) ir noteMeta
          (some (if useAsprof then .jvmAsprof else .jvmJfr)) wasScoped
      if forceAsprof then
        let some agentLib := agentLib?
          | return .unavailable "async-profiler native agent (libasyncProfiler) not found"
        if !(← probeAsprofAgent cmdArgv[0]! agentLib tmpAbs opts.cwd opts.env opts.unsetEnv opts.event) then
          return .unavailable s!"async-profiler agent '{agentLib}' failed initialization probe on this JVM/host"
        runOneJvm true agentLib none
      else if forceJfr then
        runOneJvm false "" none
      else
        match agentLib? with
        | some agentLib =>
          if ← probeAsprofAgent cmdArgv[0]! agentLib tmpAbs opts.cwd opts.env opts.unsetEnv opts.event then
            match ← runOneJvm true agentLib none with
            | .unavailable r => runOneJvm false "" (some s!"async-profiler unavailable ({r})")
            | other          => return other
          else
            runOneJvm false "" (some "async-profiler initialization probe failed")
        | none =>
          runOneJvm false "" (some "async-profiler not found")
  catch e =>
    return .unavailable s!"jvm profiler workspace error: {e}"

/-- Classify `samply record` failures caused by OS/SIP/permission unavailability (allowing `.auto`
    to fall through to `xctrace`/`perf`) rather than target benchmark crashes or timeouts.
    Inspects ONLY `r.stderr` (never `r.stdout`) so benchmark stdout output like
    `"Permission denied"` can never masquerade as profiler unavailability. -/
def isSamplyUnavailableErr (r : ExecResult) (wroteProfile : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else if wroteProfile then false
  else
    let msg := r.stderr
    msg.contains "task_for_pid" || msg.contains "not permitted" ||
    msg.contains "Operation not permitted" || msg.contains "Permission denied" ||
    msg.contains "Hardened Runtime" || msg.contains "could not attach" ||
    msg.contains "perf_event_paranoid" ||
    msg.contains "Could not obtain the root task" ||
    msg.contains "cannot profile system commands" ||
    msg.contains "DYLD_INSERT_LIBRARIES" ||
    msg.contains "Unexpected Shutdown message for root task"

private def captureWithSamply : LiveCaptureFn := fun samplyBin cmdArgv isOwnedFn opts => do
  if opts.event != .cpu && !(opts.event == .wall && System.Platform.isOSX) then
    return .unavailable (if opts.event == .wall then
      "samply wall-clock sampling is only supported on macOS (Linux samply captures on-CPU samples; use JVM async-profiler for wall sampling on Linux)"
      else s!"samply does not support --profile-event {opts.event.asStr}")
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let profPath := (tmpAbs / "profile.json.gz").toString
      let runAttempt (presym : Bool) : IO (Except String (ExecResult × Array TimingWindow)) := do
        let baseFlags : Array String :=
          if presym then #[samplyBin, "record", "--save-only", "--unstable-presymbolicate", "-o", profPath, "--"]
          else #[samplyBin, "record", "--save-only", "-o", profPath, "--"]
        -- Wrap OUTSIDE `samply` (never around `cmdArgv`) so `/bin/sh` opens fd 3, exports
        -- `MEL_TIMING_FD=3`, and `exec`s `samply`; `samply` then launches `cmdArgv` directly
        -- with `DYLD_INSERT_LIBRARIES` (zero macOS SIP conflict) while supporting repeatable
        -- multi-window `[READY, DONE]` pairs on both macOS and Linux.
        execTimedMaybeFifo tmpAbs opts.timingScope
          (fun f? => match f? with
            | some f => f.wrapArgv (baseFlags ++ cmdArgv)
            | none   => baseFlags ++ cmdArgv)
          opts.cwd opts.timeoutMs opts.env opts.unsetEnv opts.minStackBytes opts.stdinFile?
      let (r1, ws1) ← match ← runAttempt true with
        | .ok x    => pure x
        | .error e => return .unavailable s!"samply timing FIFO error: {e}"
      let mut usedPresym := true
      let (r, windows) ←
        if r1.spawnErrno == 0 && !r1.timedOut && r1.exitCode != 0 &&
           r1.stderr.contains "unstable-presymbolicate" then
          usedPresym := false
          match ← runAttempt false with
          | .ok x    => pure x
          | .error e => return .unavailable s!"samply timing FIFO error: {e}"
        else pure (r1, ws1)
      let wroteProfile ← fileHasNonZeroBytes profPath
      if !r.succeeded then
        if isSamplyUnavailableErr r wroteProfile then
          return .unavailable s!"samply capture unavailable {r.errSummary}"
        return .targetFailed s!"samply capture failed {r.errSummary}"
      if !wroteProfile then
        return .unavailable s!"samply exited cleanly but did not write '{profPath}'"
      let epochWs? := TimingWindow.toEpochIntervals? windows
      match ← loadFirefoxProfileWithSidecar profPath isOwnedFn epochWs? none opts.event with
      | .error e => return .targetFailed s!"failed to load samply profile: {e}"
      | .ok (ir0, wasScoped) =>
        let ir ← demangleProfileIR ir0 isOwnedFn opts.unsetEnv opts.env
        let mut noteMeta : CaptureNoteMeta := {
          zeroSampleNote? :=
            if wasScoped then some "samply captured 0 samples in [READY, DONE] window"
            else none
        }
        if !usedPresym then
          noteMeta := noteMeta.addWarning "samply lacks --unstable-presymbolicate; native frames may be unsymbolicated"
        return .captured .samply ir noteMeta none wasScoped
  catch e =>
    return .unavailable s!"samply workspace error: {e}"

private def isPerfClockIdError (r : ExecResult) : Bool :=
  r.spawnErrno == 0 && !r.timedOut && r.exitCode != 0 &&
  (r.stderr.contains "unknown switch `k'" ||
   r.stderr.contains "unknown switch 'k'" ||
   r.stderr.contains "invalid clockid" ||
   r.stderr.contains "clockid" ||
   r.stderr.contains "CLOCK_MONOTONIC" ||
   r.stderr.contains "--clockid")

/-- Classify `perf record` failures caused by OS/kernel permission or event-support unavailability
    rather than target benchmark failures. Inspects ONLY `r.stderr` (never `r.stdout`) so target
    stdout output like `"Permission denied"` is never misclassified as profiler unavailability. -/
def isPerfUnavailableErr (r : ExecResult) (wroteData : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else if wroteData then false
  else
    let msg := r.stderr
    msg.contains "perf_event_paranoid" || msg.contains "Permission denied" ||
    msg.contains "Permission error" || msg.contains "Operation not permitted" ||
    msg.contains "not permitted" || msg.contains "perf_event_open" ||
    msg.contains "Access to performance monitoring" || msg.contains "not supported" ||
    msg.contains "You may not have permission"

private def captureWithPerf : LiveCaptureFn := fun perfBin cmdArgv isOwnedFn opts => do
  if opts.event != .cpu then
    return .unavailable s!"perf backend currently only supports --profile-event cpu (got '{opts.event.asStr}')"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let perfData := (tmpAbs / "perf.data").toString
      let scriptOut := (tmpAbs / "perf.script").toString
      let runPerf (useClockMono useFifo : Bool) : IO (Except String (ExecResult × Array TimingWindow)) := do
        let clockArgs : Array String := if useClockMono then #["-k", "CLOCK_MONOTONIC"] else #[]
        let baseFlags := #[perfBin, "record", "-e", "cpu-clock", "-F", "999", "-g"] ++ clockArgs ++ #["-o", perfData, "--"]
        execTimedMaybeFifo tmpAbs useFifo
          (fun f? => baseFlags ++ match f? with | some f => f.wrapArgv cmdArgv | none => cmdArgv)
          opts.cwd opts.timeoutMs opts.env opts.unsetEnv opts.minStackBytes opts.stdinFile?
      let (r1, ws1) ← match ← runPerf opts.timingScope opts.timingScope with
        | .ok x    => pure x
        | .error e => return .unavailable s!"perf timing FIFO error: {e}"
      let mut clockFallbackNote? : Option String := none
      let (r, windows) ←
        if opts.timingScope && isPerfClockIdError r1 then
          clockFallbackNote? := some "perf lacks -k CLOCK_MONOTONIC; showing full-run profile"
          match ← runPerf false false with
          | .ok x    => pure x
          | .error e => return .unavailable s!"perf retry error: {e}"
        else pure (r1, ws1)
      let wroteData ← fileHasNonZeroBytes perfData
      if !r.succeeded then
        if isPerfUnavailableErr r wroteData then
          return .unavailable s!"perf record unavailable {r.errSummary}"
        return .targetFailed s!"perf record failed {r.errSummary}"
      let scr ← execTimedToFile #[perfBin, "script", "-i", perfData, "-F", "comm,pid,time,period,event,ip,sym,dso"]
        scriptOut "" opts.timeoutMs #[] opts.unsetEnv
      if !scr.succeeded then
        return .unavailable s!"perf script failed {scr.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨scriptOut⟩
        catch e => return .targetFailed s!"failed to read perf script output: {e}"
      let monoWs? := TimingWindow.toMonoOffsetWindows? windows
      let (ir0, dsoHints) := importPerfScriptWithDsos (String.fromUTF8Lossy raw) 1000000 isOwnedFn monoWs?
      let ir ← demangleProfileIRWithHints ir0 isOwnedFn (some dsoHints) opts.unsetEnv opts.env
      let wasScoped := monoWs?.isSome
      let mut noteMeta : CaptureNoteMeta := {
        zeroSampleNote? :=
          if wasScoped then some "perf captured 0 samples in [READY, DONE] window"
          else none
      }
      if let some w := clockFallbackNote? then
        noteMeta := noteMeta.addWarning w
      return .captured .perf ir noteMeta none wasScoped
  catch e =>
    return .unavailable s!"perf workspace error: {e}"

private def isXctraceUnavailableErr (r : ExecResult) (wroteTrace : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else
    -- `xctrace record` runs with `--target-stdout /dev/null`, so stdout only contains xctrace's own messages.
    let msg := r.stderr ++ "\n" ++ r.stdout
    if msg.contains "exited with" then false
    else
      msg.contains "Developer mode" || msg.contains "DevToolsSecurity" ||
      msg.contains "not authorized" || msg.contains "Cannot record" ||
      msg.contains "Recording failed" || msg.contains "Run issues were detected" ||
      msg.contains "xcrun: error" || msg.contains "xcode-select" ||
      msg.contains "Unable to locate" || msg.contains "requires Xcode" ||
      msg.contains "permission to run" || msg.contains "Instruments Analysis Core" ||
      (!wroteTrace && msg.contains "Path not found")

private def dedupTargetEnv (env : Array (String × String)) :
    Array (String × String) := Id.run do
  let mut idxByKey : Std.HashMap String Nat := {}
  let mut out : Array (String × String) := #[]
  for (k, v) in env do
    if Process.Env.isValidKey k && Process.Env.isValidValue v && k != "MEL_TIMING_FD" then
      match idxByKey.get? k with
      | some idx => out := out.set! idx (k, v)
      | none =>
        idxByKey := idxByKey.insert k out.size
        out := out.push (k, v)
  return out

private def captureWithXctrace : LiveCaptureFn := fun xctraceBin cmdArgv isOwnedFn opts => do
  if opts.event != .cpu then
    return .unavailable s!"xctrace backend currently only supports --profile-event cpu (got '{opts.event.asStr}')"
  -- Fail fast on older Xcode (< 26) or CLT-only macOS where `xctrace show` is absent.
  let probe ← execTimed #[xctraceBin, "help", "show"] "" 10000 #[] opts.unsetEnv
  if !probe.succeeded then
    return .unavailable "xctrace 'show' is unavailable (requires Xcode 26+; install samply or upgrade Xcode)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tracePath := (tmpAbs / "profile.trace").toString
      -- Resolve relative paths against `cwd` and bare command names via `env` PATH so Instruments
      -- XPC always receives an absolute executable path without losing venv symlinks.
      let launchArgv ←
        if cmdArgv.isEmpty then pure cmdArgv
        else
          let exe0 := cmdArgv[0]!
          if exe0.contains '/' then
            if !exe0.startsWith "/" then do
              let baseDir ← if opts.cwd.isEmpty then IO.currentDir else IO.FS.realPath ⟨opts.cwd⟩
              pure (cmdArgv.set! 0 (baseDir / exe0).toString)
            else pure cmdArgv
          else
            match ← findInEnvPath exe0 opts.cwd opts.env opts.unsetEnv with
            | some resolved => pure (cmdArgv.set! 0 resolved)
            | none          => pure cmdArgv
      let absIn? ← match opts.stdinFile? with
        | none   => pure none
        | some p =>
          let a ← try pure (← IO.FS.realPath ⟨p⟩).toString catch _ => pure p
          pure (some a)
      let targetEnvArgs : Array String := Id.run do
        let mut args : Array String := #[]
        for (k, v) in dedupTargetEnv opts.env do
          args := args.push "--env" |>.push s!"{k}={v}"
        return args
      let buildRecArgv (fifo? : Option TimingFifoHandle) : Array String :=
        match fifo? with
        | some fifo =>
          #[xctraceBin, "record", "--template", "Time Profiler", "--no-prompt",
            "--output", tracePath, "--target-stdout", "/dev/null"] ++ targetEnvArgs ++
          #["--launch", "--"] ++ fifo.wrapArgv launchArgv (redirectStdin? := absIn?)
        | none =>
          let stdinArgs := match absIn? with
            | none   => (#[] : Array String)
            | some a => #["--target-stdin", a]
          #[xctraceBin, "record", "--template", "Time Profiler", "--no-prompt",
            "--output", tracePath] ++ stdinArgs ++ #["--target-stdout", "/dev/null"] ++ targetEnvArgs ++
          #["--launch", "--"] ++ launchArgv
      let (r, windows) ← match ← execTimedMaybeFifo tmpAbs opts.timingScope buildRecArgv
          opts.cwd opts.timeoutMs opts.env opts.unsetEnv opts.minStackBytes none with
        | .ok x    => pure x
        | .error e => return .unavailable s!"xctrace timing FIFO error: {e}"
      let wroteTrace ← System.FilePath.pathExists ⟨tracePath⟩
      if !r.succeeded then
        if isXctraceUnavailableErr r wroteTrace then
          return .unavailable s!"xctrace record unavailable {r.errSummary}"
        return .targetFailed s!"xctrace record failed {r.errSummary}"
      if !wroteTrace then
        return .unavailable s!"xctrace exited cleanly but did not write '{tracePath}'"
      -- Share ONE total wall-clock timeout budget across `xctrace export --toc` and all
      -- `xctrace show` window calls (up to 32) instead of granting full `timeoutMs` to each call.
      let postStartNs ← IO.monoNanosNow
      let postBudgetNs : Nat := opts.timeoutMs * 1_000_000
      let remainingPostMs : IO (Option Nat) := do
        if opts.timeoutMs == 0 then return some 0
        let nowNs ← IO.monoNanosNow
        let elapsedNs := nowNs - postStartNs
        if elapsedNs >= postBudgetNs then return none
        return some (max 1 ((postBudgetNs - elapsedNs) / 1_000_000))
      let runShow (range? : Option OffsetWindow) (idx : Nat) : IO (Except String ProfileIR) := do
        let some remMs ← remainingPostMs
          | return .error s!"xctrace show exceeded total timeout budget ({opts.timeoutMs} ms)"
        let jsonPath := (tmpAbs / s!"calltree_{idx}.json").toString
        let rangeArgs : Array String := match range? with
          | none   => #[]
          | some w => #["--time-start", s!"{w.startNs}ns", "--time-end", s!"{w.endNs}ns"]
        let showArgv := #[xctraceBin, "show", tracePath, "--track", "Time Profiler",
                          "--calltree", "Profile", "--include-source-info", "--format", "json"] ++ rangeArgs
        let sh ← execTimedToFile showArgv jsonPath "" remMs #[] opts.unsetEnv
        if !sh.succeeded then
          return .error s!"xctrace show failed {sh.errSummary}"
        let raw ← try IO.FS.readBinFile ⟨jsonPath⟩
          catch e => return .error s!"failed to read xctrace calltree JSON: {e}"
        match importXctraceShowJson (String.fromUTF8Lossy raw) isOwnedFn with
        | .ok ir   => return .ok ir
        | .error e => return .error s!"failed to parse xctrace calltree JSON: {e}"
      let offsets? : Option (Array OffsetWindow) ←
        if windows.isEmpty then pure none
        else do
          match ← remainingPostMs with
          | none => pure none
          | some remMs =>
            let tocPath := (tmpAbs / "toc.xml").toString
            let tocBudget := if remMs == 0 then 30000 else min remMs 30000
            let tocRes ← execTimedToFile #[xctraceBin, "export", "--input", tracePath, "--toc"]
              tocPath "" tocBudget #[] opts.unsetEnv
            if !tocRes.succeeded then pure none
            else
              let tocBytes ← try IO.FS.readBinFile ⟨tocPath⟩ catch _ => pure ByteArray.empty
              let tocXml := String.fromUTF8Lossy tocBytes
              match parseXctraceTocStartEpochNs? tocXml with
              | none => pure none
              | some startEpochNs =>
                let durNs? := parseXctraceTocDurationNs? tocXml
                let offs := epochWindowsToOffsetWindows startEpochNs
                  (windows.map fun w => (w.startEpochNs, w.endEpochNs)) durNs?
                pure (if offs.isEmpty then none else some offs)
      match offsets? with
      | some offsets =>
        let posOffsets := offsets.filter fun w => w.startNs < w.endNs
        if posOffsets.isEmpty then
          return .captured .xctrace emptyProfileIR
            { zeroSampleNote? := some "xctrace captured 0 samples in [READY, DONE] window" } none true
        let (showOffsets, bridgedGaps) := coalesceOffsetWindowsForXctrace posOffsets 1_000_000 32
        let mut irs : Array ProfileIR := Array.emptyWithCapacity showOffsets.size
        for h : idx in 0...<showOffsets.size do
          match ← runShow (some (showOffsets[idx]'((Std.Rco.mem_iff.mp h).2))) idx with
          | .ok ir   => irs := irs.push ir
          | .error e => return .targetFailed e
        let merged := match irs.toList with
          | [single] => single
          | _        => mergeProfileIRs irs
        let ir ← demangleProfileIR merged isOwnedFn opts.unsetEnv opts.env
        let mut noteMeta : CaptureNoteMeta := {
          zeroSampleNote? := some "xctrace captured 0 samples in [READY, DONE] window"
        }
        if bridgedGaps then
          let rawSpanNs := posOffsets.foldl (fun acc w => acc + (w.endNs - w.startNs)) 0
          let showSpanNs := showOffsets.foldl (fun acc w => acc + (w.endNs - w.startNs)) 0
          let bridgedNs := showSpanNs - rawSpanNs
          let pctStr :=
            if showSpanNs > 0 && bridgedNs > 0 then
              s!", +{Melpomene.Format.fmtDurationNs bridgedNs} ({fmtBpsPct (divRoundBps bridgedNs showSpanNs)}) untimed gaps bridged"
            else ""
          noteMeta := noteMeta.addWarning
            s!"xctrace coalesced {posOffsets.size} [READY, DONE] windows into {showOffsets.size} spans{pctStr}"
        return .captured .xctrace ir noteMeta none true
      | none =>
        let ir0 ← match ← runShow none 0 with
          | .ok ir   => pure ir
          | .error e => return .targetFailed e
        let ir ← demangleProfileIR ir0 isOwnedFn opts.unsetEnv opts.env
        let mut noteMeta : CaptureNoteMeta := {
          zeroSampleNote? :=
            if windows.isEmpty then
              some "xctrace captured 0 samples (command may have exited faster than the 1 ms sampling interval)"
            else none
        }
        if !windows.isEmpty then
          noteMeta := noteMeta.addWarning
            "xctrace steady-state window could not be aligned with trace TOC; showing full trace"
        return .captured .xctrace ir noteMeta none false
  catch e =>
    return .unavailable s!"xctrace workspace error: {e}"

private def liveBackends : List (ProfilerOpt × LiveCaptureFn) := [
  (.samply, captureWithSamply),
  (.perf, captureWithPerf),
  (.xctrace, captureWithXctrace)
]

private def captureNativeAuto (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (opts : LiveCaptureOpts) (priorErrs : Array String := #[]) : IO LiveCaptureCoreResult := do
  let mut errs := priorErrs
  for (opt, fn) in liveBackends do
    if let some bin ← findInEnvPath opt.asStr "" #[] opts.unsetEnv then
      match ← fn bin cmdArgv isOwnedFn opts with
      | .captured p ir noteMeta sub? isScoped => return .captured p ir noteMeta sub? isScoped
      | .targetFailed err                     => return .failed err
      | .unavailable reason                   => errs := errs.push reason
  if !errs.isEmpty then
    let joined := String.intercalate "; " errs.toList
    return .unavailable s!"live capture skipped ({joined}; pass --profiler samply|perf|xctrace|python|jvm|jfr|asprof to fail hard or {opts.offlineFlagHint})"
  return .unavailable s!"neither 'samply', 'perf', nor 'xctrace' found in PATH; install samply or pass {opts.offlineFlagHint}"

private def captureLiveProfileCore (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool) (backend : ProfilerOpt)
    (opts : LiveCaptureOpts) : IO LiveCaptureCoreResult := do
  if cmdArgv.isEmpty then
    return .failed "cannot profile empty command"
  let runOne (opt : ProfilerOpt) (fn : LiveCaptureFn) : IO LiveCaptureCoreResult := do
    if let some other := opts.subLock? then
      return .failed s!"profiler '{opt.asStr}' cannot satisfy sub-backend '{other.asStr}'"
    let name := opt.asStr
    match ← findInEnvPath name "" #[] opts.unsetEnv with
    | none =>
      let msg := s!"profiler '{name}' not found in PATH"
      return if opts.failOnUnavailable then .failed msg else .unavailable msg
    | some bin =>
      let out ← fn bin cmdArgv isOwnedFn opts
      return out.toCoreResult opts.failOnUnavailable
  let allowSubFallback := (opts.subLock?.bind ProfilerSubBackend.fallback?).isSome
  match backend with
  | .none => return .unavailable "live profiling disabled"
  | .python =>
    let out ← captureWithPython cmdArgv isOwnedFn opts
    return out.toCoreResult (opts.failOnUnavailable && !allowSubFallback)
  | .jvm =>
    let out ← captureWithJvm cmdArgv isOwnedFn opts
    return out.toCoreResult (opts.failOnUnavailable && !allowSubFallback)
  | .jfr =>
    match opts.subLock? with
    | none | some .jvmJfr =>
      let out ← captureWithJvm cmdArgv isOwnedFn { opts with subLock? := some .jvmJfr }
      return out.toCoreResult opts.failOnUnavailable
    | some other =>
      return .failed s!"profiler 'jfr' cannot satisfy sub-backend '{other.asStr}'"
  | .asprof =>
    match opts.subLock? with
    | none | some .jvmAsprof =>
      let out ← captureWithJvm cmdArgv isOwnedFn { opts with subLock? := some .jvmAsprof }
      return out.toCoreResult opts.failOnUnavailable
    | some other =>
      return .failed s!"profiler 'asprof' cannot satisfy sub-backend '{other.asStr}'"
  | .samply  => runOne .samply captureWithSamply
  | .perf    => runOne .perf captureWithPerf
  | .xctrace => runOne .xctrace captureWithXctrace
  | .auto =>
    -- When a sub-backend lock is explicitly requested under `.auto`, enforce it strictly and
    -- never fall through to an unrelated native profiler.
    if let some sub := opts.subLock? then
      let out ← match sub with
        | .pyTachyon | .pyItimer =>
          captureWithPython cmdArgv isOwnedFn { opts with subLock? := some sub }
        | .jvmAsprof | .jvmJfr =>
          captureWithJvm cmdArgv isOwnedFn { opts with subLock? := some sub }
      return out.toCoreResult false
    let mut errs : Array String := #[]
    if opts.allowLangAuto then
      if isPythonCommand cmdArgv then
        match ← captureWithPython cmdArgv isOwnedFn { opts with subLock? := none } with
        | .captured p ir noteMeta sub? isScoped => return .captured p ir noteMeta sub? isScoped
        | .targetFailed err                     => return .failed err
        | .unavailable err                      => errs := errs.push err
        -- Never silently fall through from `python` to native profilers (e.g. macOS `samply`
        -- capturing CPython C frames) when a non-CPU event was requested and unavailable on Python.
        if opts.event != .cpu then
          return .unavailable (String.intercalate "; " errs.toList)
      else if isJavaCommand cmdArgv then
        match ← captureWithJvm cmdArgv isOwnedFn { opts with subLock? := none } with
        | .captured p ir noteMeta sub? isScoped => return .captured p ir noteMeta sub? isScoped
        | .targetFailed err                     => return .failed err
        | .unavailable err                      => errs := errs.push err
        -- Never silently fall through from `java` to native CPU profilers when a JVM-specific
        -- non-CPU event (`wall`/`lock`/`alloc`) was explicitly requested and unavailable on JVM.
        if opts.event != .cpu then
          return .unavailable (String.intercalate "; " errs.toList)
    captureNativeAuto cmdArgv isOwnedFn opts errs

/-- Live-profile `cmdArgv` with `python`, `jvm` (`asprof`/`jfr`), `samply`, `perf`, or `xctrace`
    for profiling channel `event` (`cpu`, `wall`, `lock`, `alloc`).
    In `.auto` mode (when `allowLangAuto = true`), Python commands prefer the Python profiler
    (Tachyon `--gecko` with unprivileged `ITIMER_PROF` fallback) and Java commands prefer the JVM
    profiler (`async-profiler` with built-in JDK `jfr` fallback) before native profilers; passing
    `allowLangAuto = false` goes straight to native auto (useful for cross-language paired probes).
    When `failOnUnavailable = false`, backend unavailability degrades to `.unavailable` instead of
    `.failed` (while target crashes/timeouts still return `.failed`). -/
def captureLiveProfile (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (timeoutMs : Nat := 120000) (cwd : String := "")
    (env : Array (String × String) := #[]) (subLock? : Option ProfilerSubBackend := none)
    (timingScope : Bool := false) (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (allowLangAuto : Bool := true)
    (failOnUnavailable : Bool := true) (event : ProfileEvent := .cpu) : IO LiveCaptureResult := do
  let opts : LiveCaptureOpts := {
    timeoutMs, cwd, env, unsetEnv, timingScope, subLock?, minStackBytes,
    stdinFile?, event, offlineFlagHint, allowLangAuto, failOnUnavailable
  }
  return (← captureLiveProfileCore cmdArgv isOwnedFn backend opts).toLiveResult

/-- Capture `reps` (≥ 1) live profiles with the same backend and locked sub-backend,
    merge their CCTs via `mergeProfileIRs`, and normalize back to per-run nanoseconds.
    Accumulates structured `CaptureNoteMeta` across all reps and renders diagnostics once at the
    end. Rejects mixed steady-state/whole-process reps rather than blending incompatible scopes. -/
def captureLiveProfileMulti (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (reps : Nat := 1) (timeoutMs : Nat := 120000)
    (cwd : String := "") (env : Array (String × String) := #[])
    (subLock? : Option ProfilerSubBackend := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (allowLangAuto : Bool := true)
    (failOnUnavailable : Bool := true) (event : ProfileEvent := .cpu) : IO LiveCaptureResult := do
  let n := max 1 reps
  let opts : LiveCaptureOpts := {
    timeoutMs, cwd, env, unsetEnv, timingScope, subLock?, minStackBytes,
    stdinFile?, event, offlineFlagHint, allowLangAuto, failOnUnavailable
  }
  let firstRes ← captureLiveProfileCore cmdArgv isOwnedFn backend opts
  if n == 1 then return firstRes.toLiveResult
  match firstRes with
  | .unavailable r => return .unavailable r
  | .failed e      => return .failed e
  | .captured opt ir0 meta0 sub0? scoped0 =>
    let mut irs : Array ProfileIR := #[ir0]
    let mut accMeta := meta0
    let repBackend : ProfilerOpt := backend.lockAfterCapture opt sub0?
    let repOpts : LiveCaptureOpts := {
      opts with
      subLock?          := sub0?
      failOnUnavailable := failOnUnavailable && backend != .auto
    }
    for _ in 1...<n do
      let nextRes ← captureLiveProfileCore cmdArgv isOwnedFn repBackend repOpts
      match nextRes with
      | .captured _ irK metaK _ scopedK =>
        if scopedK != scoped0 then
          if !failOnUnavailable || backend == .auto then
            let partialIr := scaleProfileIR (mergeProfileIRs irs) irs.size
            let stopMeta := accMeta.addWarning
              s!"stopped after {irs.size}/{n} captures: inconsistent [READY, DONE] scoping"
            return .captured opt partialIr (stopMeta.render (totalSelfNs partialIr.cctNodes)) sub0? scoped0
          else
            return .failed s!"capture {irs.size + 1}/{n} had inconsistent [READY, DONE] scoping"
        irs := irs.push irK
        accMeta := accMeta.merge metaK
      | .failed err =>
        return .failed err
      | .unavailable r =>
        if !failOnUnavailable || backend == .auto then
          let partialIr := scaleProfileIR (mergeProfileIRs irs) irs.size
          let stopMeta := accMeta.addWarning s!"stopped after {irs.size}/{n} captures: {r}"
          return .captured opt partialIr (stopMeta.render (totalSelfNs partialIr.cctNodes)) sub0? scoped0
        else
          return .failed r
    let merged := scaleProfileIR (mergeProfileIRs irs) irs.size
    return .captured opt merged (accMeta.render (totalSelfNs merged.cctNodes)) sub0? scoped0

end Melpomene.Profile
