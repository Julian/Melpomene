import Std.Data.HashMap
import Std.Sync.Channel
import Std.Sync.Mutex
import Std.Async.Select
import Std.Async.Timer

namespace Melpomene.Exec

private structure ExecWire where
  ints   : Array Int
  nats   : Array Nat
  stdout : ByteArray
  stderr : ByteArray

@[extern "lean_mel_prepare_pcores"]
private opaque preparePCores : IO Bool

@[extern "lean_mel_build_version"]
opaque buildVersion : IO String

@[extern "lean_mel_exec"]
private opaque execRaw (argv : @& Array String) (cwd : @& String) (outPath : @& String)
  (env : @& Array String) (timeoutMs : UInt64) (enableTiming : Bool) : IO ExecWire

@[extern "lean_mel_is_executable"]
opaque isExecutable (path : @& String) : IO Bool

@[extern "lean_mel_unlink_symlink_safe"]
private opaque unlinkSymlinkSafeRaw (wtRoot : @& String) (components : @& Array String) : IO Bool

/-- Unlink a symlink at relative path `relPath` under `wtRoot` using `O_DIRECTORY | O_NOFOLLOW`
    at every intermediate directory component so a swapped parent symlink can never escape. -/
def unlinkSymlinkSafeInDir (wtRoot : String) (relPath : String) : IO Bool := do
  if wtRoot.isEmpty || wtRoot.contains '\x00' || (wtRoot.length > 1 && wtRoot.endsWith "/") then
    return false
  if relPath.contains '\x00' then
    return false
  let parts := relPath.splitOn "/"
  if parts.any (fun p => p.isEmpty || p == "." || p == "..") then
    return false
  unlinkSymlinkSafeRaw wtRoot parts.toArray

/-- Recursively restore owner `rwx`/`rw` permissions inside `root` without following or
    modifying any symlinks. -/
@[extern "lean_mel_chmod_tree_nofollow"]
opaque chmodTreeNoFollow (root : @& String) : IO Bool

/-- O(1) check that `srcDir` and `dstParent` share a filesystem supporting Copy-on-Write clones. -/
@[extern "lean_mel_supports_cow_clone"]
opaque supportsCowClone (srcDir : @& String) (dstParent : @& String) : IO Bool

@[extern "lean_mel_pid_rusage"]
private opaque pidRusageRaw (pid : UInt32) : IO (Array Nat)

structure PidRusage where
  peakMemBytes      : Nat := 0
  instructions      : Nat := 0
  cycles            : Nat := 0
  pCoreInstructions : Nat := 0
  pCoreCycles       : Nat := 0
  hasPCore          : Bool := false
  deriving Repr, BEq

def pidRusage (pid : UInt32) : IO PidRusage := do
  let a ← pidRusageRaw pid
  return {
    peakMemBytes      := a[0]?.getD 0
    instructions      := a[1]?.getD 0
    cycles            := a[2]?.getD 0
    pCoreInstructions := a[3]?.getD 0
    pCoreCycles       := a[4]?.getD 0
    hasPCore          := a[5]?.getD 0 != 0
  }

private def maxCaptureBytes : Nat := 4 * 1024 * 1024
private def workerMaxStderr : Nat := 64 * 1024

private def clampTimeoutMs (timeoutMs : Nat) : UInt64 :=
  (min timeoutMs (UInt64.size - 1)).toUInt64

/-- Wait for `t` to finish within `timeoutMs` milliseconds (`0` = wait indefinitely).
    Never throws `IO.Error` (timer setup failures fail closed to `none` unless `t` already finished)
    and always stops the libuv timer on completion so no timer handle stays pending. -/
private def waitTaskWithTimeout (t : Task α) (timeoutMs : Nat) : BaseIO (Option α) := do
  if timeoutMs == 0 then
    return some (← IO.wait t)
  if ← IO.hasFinished t then
    return some t.get
  let timer ← match ← (Std.Internal.UV.Timer.mk (clampTimeoutMs timeoutMs) false).toBaseIO with
    | .ok tm   => pure tm
    | .error _ => return if ← IO.hasFinished t then some t.get else none
  let res ←
    try
      match ← timer.nextResult.toBaseIO with
      | .error _ => pure none
      | .ok p =>
        let tRes : Task (Option α) := t.map (sync := true) some
        let tTimeout : Task (Option α) := p.result?.map (sync := true) (fun _ => none)
        IO.waitAny [tRes, tTimeout]
    finally
      discard <| timer.stop.toBaseIO
  match res with
  | some a => return some a
  | none =>
    if ← IO.hasFinished t then return some t.get
    return none

inductive AtomicWriteResult where
  | ok
  | alreadyExists
  | nonRegularTarget
  | ioError (msg : String)
  deriving Repr, BEq

/-- Atomically write `content` to `dir/fileName`, refusing symlinked directories and non-regular
    targets and enforcing kernel-level `EEXIST` via `hardLink` (or `renameIfNew` fallback) when
    `overwrite = false`. -/
def writeFileAtomicLocked (dir fileName : String) (content : ByteArray)
    (overwrite : Bool := false) : IO AtomicWriteResult := do
  if dir.isEmpty || fileName.isEmpty ||
      dir.contains '\x00' || fileName.contains '\x00' ||
      (dir.length > 1 && dir.endsWith "/") ||
      fileName.contains '/' || fileName == "." || fileName == ".." then
    return .ioError "invalid directory or filename"
  let dirPath : System.FilePath := ⟨dir⟩
  match ← dirPath.symlinkMetadata.toBaseIO with
  | .ok m =>
    if m.type != .dir then
      return .ioError "target directory is not a real directory"
  | .error e =>
    return .ioError (toString e)
  let dstPath := dirPath / fileName
  match ← dstPath.symlinkMetadata.toBaseIO with
  | .ok m =>
    if m.type != .file then
      return .nonRegularTarget
    if !overwrite then
      return .alreadyExists
  | .error (.noFileOrDirectory ..) => pure ()
  | .error e =>
    return .ioError (toString e)
  let pid ← IO.Process.getPID
  let mut tmpPath? : Option System.FilePath := none
  let mut createErr? : Option String := none
  for attempt in [0:32] do
    let ns ← IO.monoNanosNow
    let longName := s!".{fileName}.{pid}.{ns}.{attempt}.tmp"
    let tmpName :=
      if longName.utf8ByteSize < 240 then longName
      else s!".mel.{pid}.{ns}.{attempt}.tmp"
    let cand := dirPath / tmpName
    match ← (IO.FS.Handle.mk cand .writeNew).toBaseIO with
    | .ok h =>
      try IO.setAccessRights cand { user := { read := true, write := true } } catch _ => pure ()
      let writeRes ← (do h.write content; h.flush).toBaseIO
      match writeRes with
      | .ok () =>
        tmpPath? := some cand
        break
      | .error e =>
        try IO.FS.removeFile cand catch _ => pure ()
        return .ioError (toString e)
    | .error (.alreadyExists ..) => continue
    | .error e =>
      createErr? := some (toString e)
      break
  let some tmpPath := tmpPath?
    | return .ioError (createErr?.getD "failed to allocate unique temp file")
  let cleanupTmp : IO Unit :=
    try IO.FS.removeFile tmpPath catch _ => pure ()
  let classifyExisting : IO AtomicWriteResult := do
    match ← dstPath.symlinkMetadata.toBaseIO with
    | .ok m => return if m.type != .file then .nonRegularTarget else .alreadyExists
    | .error _ => return .alreadyExists
  if !overwrite then
    match ← (IO.FS.hardLink tmpPath dstPath).toBaseIO with
    | .ok () =>
      cleanupTmp
      return .ok
    | .error (.alreadyExists ..) =>
      cleanupTmp
      classifyExisting
    | .error (.permissionDenied ..) | .error (.unsupportedOperation ..) =>
      -- Filesystem disallows hard links: fall back to atomic no-clobber rename.
      match ← (IO.FS.renameIfNew tmpPath dstPath).toBaseIO with
      | .ok () => return .ok
      | .error (.alreadyExists ..) =>
        cleanupTmp
        classifyExisting
      | .error e =>
        cleanupTmp
        return .ioError (toString e)
    | .error e =>
      cleanupTmp
      return .ioError (toString e)
  else
    match ← dstPath.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type != .file then
        cleanupTmp
        return .nonRegularTarget
    | .error (.noFileOrDirectory ..) => pure ()
    | .error e =>
      cleanupTmp
      return .ioError (toString e)
    match ← (IO.FS.rename tmpPath dstPath).toBaseIO with
    | .ok () => return .ok
    | .error e =>
      cleanupTmp
      return .ioError (toString e)

private def openFileLockHandle (lockPath : String) : IO (Except String IO.FS.Handle) := do
  if lockPath.isEmpty || lockPath.contains '\x00' ||
      (lockPath.length > 1 && lockPath.endsWith "/") then
    return .error "invalid lock file path"
  let p : System.FilePath := ⟨lockPath⟩
  match ← p.symlinkMetadata.toBaseIO with
  | .ok m =>
    if m.type != .file then
      return .error s!"refusing to lock non-regular file '{lockPath}'"
  | .error (.noFileOrDirectory ..) => pure ()
  | .error e => return .error (toString e)
  try
    let h ← IO.FS.Handle.mk p .append
    match ← p.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type != .file then
        return .error s!"refusing to lock non-regular file '{lockPath}'"
      return .ok h
    | .error e => return .error (toString e)
  catch e =>
    return .error (toString e)

private def lockHandleRetry (h : IO.FS.Handle) (exclusive : Bool) : IO Unit := do
  while true do
    try
      h.lock (exclusive := exclusive)
      break
    catch
      | .interrupted .. => continue
      | e => throw e

private def tryLockHandleRetry (h : IO.FS.Handle) (exclusive : Bool) : IO Bool := do
  while true do
    try
      return ← h.tryLock (exclusive := exclusive)
    catch
      | .interrupted .. => continue
      | e => throw e
  return false

/-- Run `k` while holding an exclusive `flock(LOCK_EX)` on `lockPath`, always releasing in `finally`. -/
def withFileLock (lockPath : String) (k : IO α) : IO (Except String α) := do
  let h ← match ← openFileLockHandle lockPath with
    | .ok x    => pure x
    | .error e => return .error e
  match ← (lockHandleRetry h true).toBaseIO with
  | .error e => return .error (toString e)
  | .ok () =>
    try
      return .ok (← k)
    finally
      try h.unlock catch _ => pure ()

/-- Try to acquire an exclusive non-blocking `flock(LOCK_EX | LOCK_NB)` on `lockPath`.
    Returns `.ok none` immediately if another process holds a conflicting lock, or
    `.ok (some result)` after running `k` and releasing the lock in `finally`. -/
def tryWithFileLock (lockPath : String) (k : IO α) : IO (Except String (Option α)) := do
  let h ← match ← openFileLockHandle lockPath with
    | .ok x    => pure x
    | .error e => return .error e
  match ← (tryLockHandleRetry h true).toBaseIO with
  | .error e    => return .error (toString e)
  | .ok false   => return .ok none
  | .ok true    =>
    try
      return .ok (some (← k))
    finally
      try h.unlock catch _ => pure ()

/-- Acquire a shared `flock(LOCK_SH)` on `lockPath` and return the open handle (caller must keep
    the handle alive for the lock duration and call `h.unlock` when finished). -/
def acquireSharedFileLock (lockPath : String) : IO (Except String IO.FS.Handle) := do
  let h ← match ← openFileLockHandle lockPath with
    | .ok x    => pure x
    | .error e => return .error e
  match ← (lockHandleRetry h false).toBaseIO with
  | .error e => return .error (toString e)
  | .ok ()   => return .ok h

inductive WorkerReadLine where
  | line (text : String)
  | eof
  | timedOut
  | lineTooLong
  deriving Repr, BEq

/-- Process execution outcome and resource telemetry. On macOS, `instructions`/`cycles` and
    `pCore*` counters come from `proc_pid_rusage` (`RUSAGE_INFO_V6`/`V4`) and track the direct
    child task (whereas `userNs`/`sysNs` include reaped descendants). -/
structure ExecResult where
  exitCode          : Int
  timedOut          : Bool
  spawnErrno        : Int
  wallNs            : Nat
  steadyWallNs      : Option Nat := none
  startupWallNs     : Option Nat := none
  userNs            : Nat
  sysNs             : Nat
  peakMemBytes      : Nat
  instructions      : Option Nat := none
  cycles            : Option Nat := none
  pCoreInstructions : Option Nat := none
  pCoreCycles       : Option Nat := none
  stdoutTruncated   : Bool
  stderrTruncated   : Bool
  stdoutBytes       : ByteArray
  stdout            : String
  stderr            : String
  deriving BEq

def ExecResult.effectiveWallNs (r : ExecResult) : Nat :=
  r.steadyWallNs.getD r.wallNs

/-- Instructions per cycle scaled by 100 (e.g. `246` = `2.46 IPC`), when hardware counters are available. -/
def ExecResult.ipcX100 (r : ExecResult) : Option Nat :=
  match r.instructions, r.cycles with
  | some inst, some cyc => if inst > 0 && cyc > 0 then some ((inst * 100) / cyc) else none
  | _, _                => none

/-- Percentage of CPU cycles executed on Performance cores in basis points (`0..10000`),
    populated on heterogeneous Apple Silicon hosts via `RUSAGE_INFO_V6`. -/
def ExecResult.pCoreShareBps (r : ExecResult) : Option Nat :=
  match r.pCoreCycles, r.cycles with
  | some pCyc, some cyc => if cyc > 0 then some (min 10000 ((pCyc * 10000) / cyc)) else none
  | _, _                => none

def ExecResult.succeeded (r : ExecResult) : Bool :=
  r.spawnErrno == 0 && !r.timedOut && r.exitCode == 0

def ExecResult.errSummary (r : ExecResult) : String :=
  let clip (s : String) (cap : Nat) : String :=
    if s.length <= cap then s
    else "...\n" ++ (s.drop (s.length - cap)).toString
  let e := r.stderr.trimAscii.toString
  let o := r.stdout.trimAscii.toString
  let out :=
    if !e.isEmpty && !o.isEmpty then s!"{clip e 1000}\n[stdout]\n{clip o 1000}"
    else if !e.isEmpty then clip e 2000
    else clip o 2000
  let metaStr := s!"exit={r.exitCode}, errno={r.spawnErrno}, timedOut={r.timedOut}"
  if out.isEmpty then s!"({metaStr})" else s!"({metaStr}): {out}"

private def decodeWire (w : ExecWire) : ExecResult :=
  let gi (i : Nat) : Int := w.ints[i]?.getD 0
  let gn (i : Nat) : Nat := w.nats[i]?.getD 0
  let sawReady := gi 5 != 0
  let hasPCore := gi 6 != 0
  let inst := gn 6
  let cyc  := gn 7
  {
    exitCode          := gi 0
    timedOut          := gi 1 != 0
    spawnErrno        := gi 2
    stdoutTruncated   := gi 3 != 0
    stderrTruncated   := gi 4 != 0
    wallNs            := gn 0
    steadyWallNs      := if sawReady then some (gn 4) else none
    startupWallNs     := if sawReady then some (gn 5) else none
    userNs            := gn 1
    sysNs             := gn 2
    peakMemBytes      := gn 3
    instructions      := if inst > 0 then some inst else none
    cycles            := if cyc > 0 then some cyc else none
    pCoreInstructions := if hasPCore && inst > 0 then some (gn 8) else none
    pCoreCycles       := if hasPCore && cyc > 0 then some (gn 9) else none
    stdoutBytes       := w.stdout
    stdout            := String.fromUTF8Lossy w.stdout
    stderr            := String.fromUTF8Lossy w.stderr
  }

private def isValidEnvKey (k : String) : Bool :=
  !k.isEmpty && !k.contains '=' && !k.contains '\x00'

private def envHasNativeUvWithoutExplicitPyPath (validEnv : Array (String × String)) : Bool :=
  let lastNat := validEnv.foldl (fun acc (k, v) => if k == "MEL_UV_NATIVE" then some v else acc) none
  let hasPyPath := validEnv.any fun (k, _) => k == "PYTHONPATH"
  lastNat == some "1" && !hasPyPath

/-- Deduplicate `unsetEnv` + `env` overrides in Lean (last-wins), unset inherited `PYTHONPATH`
    when `MEL_UV_NATIVE=1` is active without an explicit config `PYTHONPATH`, and apply the
    `MEL_TIMING_FD` policy (`=3` when `timingPipe = true`, stripped whenever present or inherited
    when `false`). -/
private def encodeExecEnv (env : Array (String × String)) (unsetEnv : Array String)
    (timingPipe : Bool) : IO (Array String) := do
  let validEnv := env.filter fun (k, v) => isValidEnvKey k && !v.contains '\x00'
  let mut map : Std.HashMap String (Option String) := {}
  for k in unsetEnv do
    if isValidEnvKey k then
      map := map.insert k none
  if envHasNativeUvWithoutExplicitPyPath validEnv then
    map := map.insert "PYTHONPATH" none
  for (k, v) in validEnv do
    map := map.insert k (some v)
  if timingPipe then
    map := map.insert "MEL_TIMING_FD" (some "3")
  else if map.contains "MEL_TIMING_FD" || (← IO.getEnv "MEL_TIMING_FD").isSome then
    map := map.insert "MEL_TIMING_FD" none
  if map.isEmpty then
    return #[]
  let mut out : Array String := Array.mkEmpty map.size
  for (k, v?) in map do
    match v? with
    | some v => out := out.push s!"{k}={v}"
    | none   => out := out.push k
  return out

private def encodeSpawnEnv (env : Array (String × String)) (unsetEnv : Array String) :
    Array (String × Option String) :=
  let validEnv := env.filter fun (k, v) => isValidEnvKey k && !v.contains '\x00'
  let extraUnset : Array String :=
    if envHasNativeUvWithoutExplicitPyPath validEnv then #["PYTHONPATH"] else #[]
  let unsets := ((unsetEnv ++ extraUnset).filter isValidEnvKey).map (·, none)
  let sets := validEnv.map fun (k, v) => (k, some v)
  unsets ++ sets ++ #[("MEL_TIMING_FD", none)]

def execTimed (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (timingPipe : Bool := false) : IO ExecResult := do
  let encodedEnv ← encodeExecEnv env unsetEnv timingPipe
  decodeWire <$> execRaw argv cwd "" encodedEnv (clampTimeoutMs timeoutMs) timingPipe

/-- Normalize `IO.Process.Child.wait` exit status to Melpomene's signed convention (`-sig` on
    signal termination). Note: `Child.wait` encodes POSIX signals as `128 + sig`, which shares the
    `129..255` range with explicit high exit codes. -/
private def normalizePosixExit (code : UInt32) : Int :=
  if code > 128 && code < 256 then -(Int.ofNat (code.toNat - 128))
  else Int.ofNat code.toNat

/-- Resolve `exe` against `cwd` and child `PATH` (honoring `unsetEnv` + `env` overrides).
    Used both to pre-validate before `/usr/sbin/taskpolicy -a --` (which otherwise exits 66) AND
    on non-hetero macOS hosts when child `PATH` is modified (providing consistent error reporting
    and unbounded `PATH` entry lengths). -/
private def resolveWorkerExec (exe cwd : String)
    (env : Array (String × String)) (unsetEnv : Array String) : IO (Except String String) := do
  if !cwd.isEmpty then
    if cwd.contains '\x00' || !(← (System.FilePath.mk cwd).isDir) then
      return .error s!"worker cwd does not exist: '{cwd}'"
  if exe.isEmpty || exe.contains '\x00' then
    return .error "worker executable is empty or contains NUL"
  if exe.contains '/' then
    let target :=
      if exe.startsWith "/" || cwd.isEmpty then exe
      else (System.FilePath.mk cwd / exe).toString
    if !(← isExecutable target) then
      return .error s!"worker exec failed: '{exe}' not found or not executable"
    return .ok exe
  let mut pathVal? ← IO.getEnv "PATH"
  for k in unsetEnv do
    if k == "PATH" then pathVal? := none
  for (k, v) in env do
    if k == "PATH" && !v.contains '\x00' then pathVal? := some v
  let pathStr := pathVal?.getD "/usr/bin:/bin"
  for dir in pathStr.splitOn ":" do
    let cand :=
      if dir.isEmpty then
        if cwd.isEmpty then s!"./{exe}" else (System.FilePath.mk cwd / exe).toString
      else if dir.startsWith "/" || cwd.isEmpty then
        (System.FilePath.mk dir / exe).toString
      else
        (System.FilePath.mk cwd / dir / exe).toString
    if ← isExecutable cand then
      let execPath :=
        if dir.isEmpty then s!"./{exe}"
        else (System.FilePath.mk dir / exe).toString
      return .ok execPath
  return .error s!"worker exec failed: '{exe}' not found in PATH"

/-- Session-isolated POSIX worker process handle built on `IO.Process.spawn { setsid := true }`,
    providing Apple Silicon P-core QoS / `taskpolicy -a --`, process-group cleanup, continuous
    bounded 64 KiB tail stderr draining, and parent-enforced wall-clock IPC timeouts. -/
structure WorkerHandle where private mk ::
  private child          : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  private closedRef      : IO.Ref Bool
  private writeBrokenRef : IO.Ref Bool
  private closePromiseMu : Std.Mutex (Option (IO.Promise (Int × String)))
  private inCh           : Std.CloseableChannel (ByteArray × IO.Promise Bool)
  private outCh          : Std.CloseableChannel WorkerReadLine
  private errTailMu      : Std.Mutex (ByteArray × ByteArray)
  private inTask         : Task (Except IO.Error Unit)
  private outTask        : Task (Except IO.Error Unit)
  private errTask        : Task (Except IO.Error ByteArray)

private def trimTrailingCR (bs : ByteArray) : ByteArray := Id.run do
  let mut n := bs.size
  while n > 0 && bs.get! (n - 1) == 0x0d do
    n := n - 1
  if n == bs.size then bs else bs.extract 0 n

private def combineErrTail (prev curr : ByteArray) : ByteArray :=
  let total := prev.size + curr.size
  if total == 0 then ByteArray.empty
  else if total <= workerMaxStderr then
    if prev.isEmpty then curr
    else if curr.isEmpty then prev
    else
      let out := ByteArray.emptyWithCapacity total
      let out := prev.copySlice 0 out 0 prev.size false
      curr.copySlice 0 out prev.size curr.size false
  else if curr.size >= workerMaxStderr then
    curr.extract (curr.size - workerMaxStderr) curr.size
  else
    let needPrev := workerMaxStderr - curr.size
    let prevStart := prev.size - needPrev
    let out := ByteArray.emptyWithCapacity workerMaxStderr
    let out := prev.copySlice prevStart out 0 needPrev false
    curr.copySlice 0 out needPrev curr.size false

private def updateErrTail (prev curr chunk : ByteArray) : ByteArray × ByteArray :=
  if chunk.isEmpty then (prev, curr)
  else if chunk.size >= workerMaxStderr then
    (ByteArray.empty, chunk.extract (chunk.size - workerMaxStderr) chunk.size)
  else
    let curr' := curr ++ chunk
    if curr'.size >= workerMaxStderr then
      (curr', ByteArray.emptyWithCapacity workerMaxStderr)
    else
      (prev, curr')

private def readHandleRetry (h : IO.FS.Handle) (n : USize) : IO ByteArray := do
  while true do
    try
      return ← h.read n
    catch
      | .interrupted .. => continue
      | _ => return ByteArray.empty
  return ByteArray.empty

def workerSpawn (argv : Array String) (cwd : String := "")
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) :
    IO (Except String WorkerHandle) := do
  if argv.isEmpty || argv[0]!.isEmpty then
    return .error "worker argv must be non-empty"
  let hetero ← preparePCores
  let useTp ←
    if hetero && argv[0]! != "/usr/sbin/taskpolicy" then
      isExecutable "/usr/sbin/taskpolicy"
    else pure false
  let mut spawnExe := argv[0]!
  let pathTouched :=
    unsetEnv.any (· == "PATH") ||
    env.any (fun (k, v) => k == "PATH" && !v.contains '\x00')
  if useTp || (System.Platform.isOSX && !spawnExe.contains '/' && pathTouched) then
    match ← resolveWorkerExec spawnExe cwd env unsetEnv with
    | .error e => return .error e
    | .ok resolved =>
      if !useTp then
        spawnExe := resolved
  let (cmd, args) :=
    if useTp then ("/usr/sbin/taskpolicy", #["-a", "--"] ++ argv)
    else (spawnExe, argv.extract 1 argv.size)
  let spawnArgs : IO.Process.SpawnArgs := {
    cmd
    args
    cwd := if cwd.isEmpty then none else some ⟨cwd⟩
    env := encodeSpawnEnv env unsetEnv
    setsid := true
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let rawChild ← match ← (IO.Process.spawn spawnArgs).toBaseIO with
    | .ok c    => pure c
    | .error e => return .error (toString e)
  let (stdinHandle, child) ← rawChild.takeStdin
  let closedRef ← IO.mkRef false
  let writeBrokenRef ← IO.mkRef false
  let closePromiseMu ← Std.Mutex.new (none : Option (IO.Promise (Int × String)))
  let inCh ← Std.CloseableChannel.new none
  let outCh ← Std.CloseableChannel.new (some 16)
  let errTailMu ← Std.Mutex.new (ByteArray.empty, ByteArray.empty)

  let inTask ← IO.asTask (prio := .dedicated) do
    let h := stdinHandle
    while true do
      match ← IO.wait (← inCh.recv) with
      | none => break
      | some (payload, done) =>
        let ok ← try
          h.write payload
          h.flush
          pure true
        catch _ =>
          pure false
        done.resolve ok
        if !ok then
          try inCh.close catch _ => pure ()
          while true do
            match ← inCh.tryRecv with
            | some (_, pendingDone) => pendingDone.resolve false
            | none => break
          break

  let outTask ← IO.asTask (prio := .dedicated) do
    let sendItem (item : WorkerReadLine) : IO Bool := do
      match ← IO.wait (← outCh.send item) with
      | .ok ()   => return true
      | .error _ => return false
    let drainDiscard : IO Unit := do
      while true do
        let chunk ← readHandleRetry child.stdout 4096
        if chunk.isEmpty then break
    -- Read via `read 1` (buffered inside libc `FILE*`, so interactive JSONL replies return
    -- immediately at `\n` without blocking for 4 KiB while handling raw NUL / non-UTF-8 bytes
    -- and strictly capping per-line memory at `maxCaptureBytes`).
    let mut buf := ByteArray.emptyWithCapacity 512
    let mut overCap := false
    let mut counter : Nat := 0
    while true do
      let b1 ← readHandleRetry child.stdout 1
      if b1.isEmpty then
        if !overCap && !buf.isEmpty then
          let lineBytes := trimTrailingCR buf
          discard <| sendItem (.line (String.fromUTF8Lossy lineBytes))
        try outCh.close catch _ => pure ()
        break
      let byte := b1.get! 0
      if byte == 0x0a then
        if ← closedRef.get then
          drainDiscard
          break
        if overCap then
          overCap := false
          counter := 0
        else
          let lineBytes := trimTrailingCR buf
          buf := ByteArray.emptyWithCapacity 512
          counter := 0
          if !(← sendItem (.line (String.fromUTF8Lossy lineBytes))) then
            drainDiscard
            break
      else if overCap then
        counter := counter + 1
        if counter >= 4096 then
          counter := 0
          if ← closedRef.get then
            drainDiscard
            break
      else if buf.size >= maxCaptureBytes then
        overCap := true
        counter := 0
        buf := ByteArray.empty
        if !(← sendItem .lineTooLong) then
          drainDiscard
          break
      else
        buf := buf.push byte
        counter := counter + 1
        if counter >= 4096 then
          counter := 0
          if ← closedRef.get then
            drainDiscard
            break

  let errTask ← IO.asTask (prio := .dedicated) do
    -- Read via `read 1` (buffered inside libc `FILE*`) so small (< 4 KiB) stderr tracebacks
    -- are delivered immediately instead of blocking inside `fread(..., 4096)` if an orphaned
    -- grandchild keeps the write end open.
    let mut localBuf := ByteArray.emptyWithCapacity 512
    let mut seenBytes : Nat := 0
    let flushLocal (buf : ByteArray) : IO Unit := do
      if buf.isEmpty then return
      errTailMu.atomically do
        let (prev, curr) ← get
        set (ByteArray.empty, ByteArray.empty)
        set (updateErrTail prev curr buf)
    while true do
      let b1 ← readHandleRetry child.stderr 1
      if b1.isEmpty then
        flushLocal localBuf
        break
      seenBytes := seenBytes + 1
      if seenBytes <= 4096 then
        flushLocal b1
      else
        let byte := b1.get! 0
        localBuf := localBuf.push byte
        if byte == 0x0a || localBuf.size >= 512 then
          flushLocal localBuf
          localBuf := ByteArray.emptyWithCapacity 512
    errTailMu.atomically do
      let (prev, curr) ← get
      return combineErrTail prev curr

  return .ok { child, closedRef, writeBrokenRef, closePromiseMu, inCh, outCh, errTailMu, inTask, outTask, errTask }

def workerPid (w : WorkerHandle) : IO UInt32 := do
  if ← w.closedRef.get then return 0
  return w.child.pid

def workerWriteLine (w : WorkerHandle) (line : String) (timeoutMs : Nat := 30000) : IO Bool := do
  if (← w.closedRef.get) || (← w.writeBrokenRef.get) then return false
  let done ← IO.Promise.new
  let payload := (line.push '\n').toUTF8
  match ← IO.wait (← w.inCh.send (payload, done)) with
  | .error _ => return false
  | .ok () =>
    match ← waitTaskWithTimeout done.result? timeoutMs with
    | some (some ok) => return ok
    | some none      => return false
    | none =>
      -- `inTask` is blocked on a full stdin pipe and cannot drop `stdinHandle` to signal EOF.
      w.writeBrokenRef.set true
      return false

def workerReadLine (w : WorkerHandle) (timeoutMs : Nat := 300000) : IO WorkerReadLine := do
  if ← w.closedRef.get then
    return .eof
  if let some r ← w.outCh.tryRecv then
    return r
  if ← w.outCh.isClosed then
    if let some r ← w.outCh.tryRecv then return r
    return .eof
  if timeoutMs == 0 then
    return (← IO.wait (← w.outCh.recv)).getD .eof
  let sel : Std.Async.Async WorkerReadLine := do
    let timerSel ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)
    Std.Async.Selectable.one #[
      .case w.outCh.recvSelector fun
        | some r => pure r
        | none   => pure .eof,
      .case timerSel fun _ => pure .timedOut
    ]
  try sel.wait catch _ => return .eof

def workerClose (w : WorkerHandle) (graceMs : Nat := 2000) : IO (Int × String) := do
  let claim ← w.closePromiseMu.atomically do
    match ← get with
    | some existing => return Sum.inr existing
    | none =>
      let p ← IO.Promise.new
      set (some p)
      return Sum.inl p
  let closePromise : IO.Promise (Int × String) ← match claim with
    | .inr existing => return (← IO.wait existing.result?).getD (-1, "")
    | .inl p        => pure p
  w.closedRef.set true
  try w.inCh.close catch _ => pure ()
  try w.outCh.close catch _ => pure ()
  let effectiveGraceMs := if ← w.writeBrokenRef.get then 0 else graceMs
  let mut killed := false
  let codeRes ←
    if effectiveGraceMs == 0 then
      try w.child.kill (force := true) catch _ => pure ()
      killed := true
      w.child.wait.toBaseIO
    else
      let waitTask ← IO.asTask (prio := .dedicated) w.child.wait
      match ← waitTaskWithTimeout waitTask effectiveGraceMs with
      | some res => pure res
      | none =>
        try w.child.kill (force := true) catch _ => pure ()
        killed := true
        IO.wait waitTask
  let rc : Int := match codeRes with
    | .ok c    => normalizePosixExit c
    | .error _ => -1
  if !killed then
    if !(← IO.hasFinished w.errTask) || !(← IO.hasFinished w.outTask) then
      discard <| waitTaskWithTimeout w.errTask 50
      if !(← IO.hasFinished w.outTask) then
        discard <| waitTaskWithTimeout w.outTask 50
      if !(← IO.hasFinished w.errTask) || !(← IO.hasFinished w.outTask) then
        try w.child.kill (force := true) catch _ => pure ()
  let errBytes ← match ← waitTaskWithTimeout w.errTask 200 with
    | some (.ok bs) => pure bs
    | _ =>
      w.errTailMu.atomically do
        let (prev, curr) ← get
        return combineErrTail prev curr
  discard <| waitTaskWithTimeout w.outTask 200
  discard <| waitTaskWithTimeout w.inTask 200
  let res := (rc, String.fromUTF8Lossy errBytes)
  closePromise.resolve res
  return res

/-- Execute `argv` streaming stdout directly to `outPath` (bypassing the 4 MiB pipe capture cap).
    Relative `outPath` resolves against the caller's working directory (not `cwd`). -/
def execTimedToFile (argv : Array String) (outPath : String)
    (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) : IO ExecResult := do
  if outPath.isEmpty then
    return {
      exitCode := -1, timedOut := false, spawnErrno := 22,
      wallNs := 0, userNs := 0, sysNs := 0, peakMemBytes := 0,
      stdoutTruncated := false, stderrTruncated := false,
      stdoutBytes := ByteArray.empty, stdout := "", stderr := "empty output path"
    }
  let encodedEnv ← encodeExecEnv env unsetEnv false
  decodeWire <$> execRaw argv cwd outPath encodedEnv (clampTimeoutMs timeoutMs) false

/-- Split a command string into argv tokens, respecting single/double quotes and backslash escapes. -/
def splitArgv (template : String) : Array String := Id.run do
  let mut tokens : Array String := #[]
  let mut cur : List Char := []
  let mut hasToken := false
  let mut inSgl := false
  let mut inDbl := false
  let mut esc := false
  for c in template.toList do
    if esc then
      cur := c :: cur; hasToken := true; esc := false
    else if inSgl then
      if c == '\'' then inSgl := false else cur := c :: cur
    else if inDbl then
      if c == '\\' then esc := true
      else if c == '"' then inDbl := false
      else cur := c :: cur
    else
      if c == '\\' then esc := true; hasToken := true
      else if c == '\'' then inSgl := true; hasToken := true
      else if c == '"' then inDbl := true; hasToken := true
      else if c == ' ' || c == '\t' || c == '\n' then
        if hasToken then
          tokens := tokens.push (String.ofList cur.reverse)
          cur := []; hasToken := false
      else
        cur := c :: cur; hasToken := true
  if hasToken then tokens := tokens.push (String.ofList cur.reverse)
  return tokens

/-- Split a command template into argv tokens and substitute `{input}` within each token so
    spaces inside `inputVal` never split into extra arguments. -/
def expandArgv (template : String) (inputVal : String := "") : Array String :=
  (splitArgv template).map (fun tok => tok.replace "{input}" inputVal)

def findInPath (cmd : String) : IO (Option String) := do
  let pathEnv := (← IO.getEnv "PATH").getD "/usr/local/bin:/usr/bin:/bin"
  for dir in pathEnv.splitOn ":" do
    if dir.isEmpty then continue
    let cand := (System.FilePath.mk dir / cmd).toString
    if ← isExecutable cand then
      if cand.startsWith "/" then return some cand
      let abs ← try pure (← IO.FS.realPath ⟨cand⟩).toString catch _ => pure cand
      return some abs
  return none

end Melpomene.Exec
