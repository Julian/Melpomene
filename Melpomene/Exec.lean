namespace Melpomene.Exec

structure ExecWire where
  ints   : Array Int
  nats   : Array Nat
  stdout : ByteArray
  stderr : ByteArray

@[extern "lean_mel_exec"]
opaque execRaw (argv : @& Array String) (cwd : @& String) (outPath : @& String)
  (env : @& Array String) (timeoutMs : UInt64) (enableTiming : Bool) : IO ExecWire

@[extern "lean_mel_is_executable"]
opaque isExecutable (path : @& String) : IO Bool

/-- Unlink a symlink at relative path `relPath` under `wtRoot` using `O_DIRECTORY | O_NOFOLLOW`
    at every intermediate directory component so a swapped parent symlink can never escape. -/
@[extern "lean_mel_unlink_symlink_safe"]
opaque unlinkSymlinkSafeInDir (wtRoot : @& String) (relPath : @& String) : IO Bool

/-- Recursively restore owner `rwx`/`rw` permissions inside `root` without following or
    modifying any symlinks. -/
@[extern "lean_mel_chmod_tree_nofollow"]
opaque chmodTreeNoFollow (root : @& String) : IO Bool

/-- O(1) check that `srcDir` and `dstParent` share a filesystem supporting Copy-on-Write clones. -/
@[extern "lean_mel_supports_cow_clone"]
opaque supportsCowClone (srcDir : @& String) (dstParent : @& String) : IO Bool

@[extern "lean_mel_lstat_mode"]
private opaque lstatModeRaw (path : @& String) : IO UInt32

@[extern "lean_mel_getpid"]
opaque getPid : IO UInt32

@[extern "lean_mel_stderr_isatty"]
opaque stderrIsTty : IO Bool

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

private opaque WorkerHandlePointed : NonemptyType

/-- Session-isolated POSIX worker process handle backed by `c_shim/mel_exec.c`, providing
    macOS P-core QoS unthrottling, `setsid()` + `kill(-pid, SIGKILL)` process-group cleanup,
    continuous bounded stderr draining, and parent-enforced wall-clock IPC timeouts. -/
def WorkerHandle : Type := WorkerHandlePointed.type

instance : Nonempty WorkerHandle := WorkerHandlePointed.property

@[extern "lean_mel_worker_spawn"]
private opaque workerSpawnRaw (argv : @& Array String) (cwd : @& String) (env : @& Array String) :
  IO WorkerHandle

@[extern "lean_mel_worker_pid"]
opaque workerPid (w : @& WorkerHandle) : IO UInt32

@[extern "lean_mel_worker_write_line"]
private opaque workerWriteLineRaw (w : @& WorkerHandle) (line : @& String) (timeoutMs : UInt64) :
  IO Bool

@[extern "lean_mel_worker_read_line"]
private opaque workerReadLineRaw (w : @& WorkerHandle) (timeoutMs : UInt64) :
  IO (UInt32 × ByteArray)

@[extern "lean_mel_worker_close"]
private opaque workerCloseRaw (w : @& WorkerHandle) (graceMs : UInt64) :
  IO (Int × ByteArray)

@[extern "lean_mel_write_file_atomic"]
private opaque writeFileAtomicRaw (dir : @& String) (fileName : @& String)
  (content : @& ByteArray) (overwrite : Bool) : IO (UInt32 × String)

private opaque FlockHandlePointed : NonemptyType

/-- Exclusive advisory `flock(LOCK_EX)` handle backed by `c_shim/mel_exec.c`. -/
def FlockHandle : Type := FlockHandlePointed.type

instance : Nonempty FlockHandle := FlockHandlePointed.property

@[extern "lean_mel_flock_open"]
private opaque flockOpenRaw (path : @& String) : IO FlockHandle

@[extern "lean_mel_flock_close"]
private opaque flockCloseRaw (h : @& FlockHandle) : IO Unit

inductive AtomicWriteResult where
  | ok
  | alreadyExists
  | nonRegularTarget
  | ioError (msg : String)
  deriving Repr, BEq

/-- Atomically write `content` to `dir/fileName` under an exclusive `flock(LOCK_EX)` on `dir`,
    refusing symlinks/non-regular targets and enforcing kernel-level `EEXIST` via `linkat` when
    `overwrite = false`. -/
def writeFileAtomicLocked (dir fileName : String) (content : ByteArray)
    (overwrite : Bool := false) : IO AtomicWriteResult := do
  let (code, msg) ← writeFileAtomicRaw dir fileName content overwrite
  match code with
  | 0 => return .ok
  | 1 => return .alreadyExists
  | 2 => return .nonRegularTarget
  | _ => return .ioError msg

/-- Run `k` while holding an exclusive `flock(LOCK_EX)` on `lockPath`, always releasing in `finally`. -/
def withFileLock (lockPath : String) (k : IO α) : IO (Except String α) := do
  let h ← try flockOpenRaw lockPath catch e => return .error (toString e)
  try
    return .ok (← k)
  finally
    flockCloseRaw h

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
    return .ok (← IO.FS.Handle.mk p .append)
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

/-- Return POSIX permission bits (`st_mode & 0o7777`) via `lstat`, or `none` if absent/inaccessible. -/
def lstatMode? (path : String) : IO (Option UInt32) := do
  let m ← lstatModeRaw path
  return if m == 0xFFFFFFFF then none else some m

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

private def clampTimeoutMs (timeoutMs : Nat) : UInt64 :=
  (min timeoutMs (UInt64.size - 1)).toUInt64

private def isValidEnvKey (k : String) : Bool :=
  !k.isEmpty && !k.contains '=' && !k.contains '\x00'

private def envHasNativeUvWithoutExplicitPyPath (validEnv : Array (String × String)) : Bool :=
  let lastNat := validEnv.foldl (fun acc (k, v) => if k == "MEL_UV_NATIVE" then some v else acc) none
  let hasPyPath := validEnv.any fun (k, _) => k == "PYTHONPATH"
  lastNat == some "1" && !hasPyPath

private def encodeEnv (env : Array (String × String)) (unsetEnv : Array String := #[]) : Array String :=
  let validEnv := env.filter fun (k, v) => isValidEnvKey k && !v.contains '\x00'
  let extraUnset : Array String :=
    if envHasNativeUvWithoutExplicitPyPath validEnv then #["PYTHONPATH"] else #[]
  let unsets := (unsetEnv ++ extraUnset).filter isValidEnvKey
  let sets := validEnv.map fun (k, v) => s!"{k}={v}"
  unsets ++ sets

def execTimed (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (timingPipe : Bool := false) : IO ExecResult :=
  decodeWire <$> execRaw argv cwd "" (encodeEnv env unsetEnv) (clampTimeoutMs timeoutMs) timingPipe

def workerSpawn (argv : Array String) (cwd : String := "")
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[]) :
    IO (Except String WorkerHandle) := do
  try
    let h ← workerSpawnRaw argv cwd (encodeEnv env unsetEnv)
    return .ok h
  catch e =>
    return .error (toString e)

def workerWriteLine (w : WorkerHandle) (line : String) (timeoutMs : Nat := 30000) : IO Bool :=
  workerWriteLineRaw w line (clampTimeoutMs timeoutMs)

def workerReadLine (w : WorkerHandle) (timeoutMs : Nat := 300000) : IO WorkerReadLine := do
  let (st, bytes) ← workerReadLineRaw w (clampTimeoutMs timeoutMs)
  match st with
  | 0 => return .line (String.fromUTF8Lossy bytes)
  | 1 => return .eof
  | 2 => return .timedOut
  | _ => return .lineTooLong

def workerClose (w : WorkerHandle) (graceMs : Nat := 2000) : IO (Int × String) := do
  let (rc, errBytes) ← workerCloseRaw w (clampTimeoutMs graceMs)
  return (rc, String.fromUTF8Lossy errBytes)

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
  decodeWire <$> execRaw argv cwd outPath (encodeEnv env unsetEnv) (clampTimeoutMs timeoutMs) false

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
