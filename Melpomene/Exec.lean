module

public import Process

namespace Melpomene.Exec

/-!
Thin Melpomene adapter over `Process` (`Julian/lean-process`).

Preserves Melpomene-specific policies:
- `timeoutMs == 0` maps to `none` (infinite wait).
- `preferPCores := true` (Apple Silicon P-core promotion / `taskpolicy -a --`).
- `MEL_TIMING_FD` phase-timing pipe (`=3` when enabled, explicitly stripped when disabled or in workers).
- Invalid environment keys/values are silently filtered rather than failing spawn.
- `unlinkSymlinkSafeInDir` unlocks read-only parent directories (`unlockParents := true`).
-/

/-- Inspect file type via `lstat` (never following symlinks, so dangling symlinks are detected). -/
public def lstatType? (p : System.FilePath) : IO (Option IO.FS.FileType) := do
  try return some (← p.symlinkMetadata).type catch _ => return none

/-- Ensure `d` exists as a real directory (refusing symlinks and regular files), handling
    concurrent `mkdir` `EEXIST` races safely. When `createIfMissing = false`, succeeds when `d`
    does not exist yet while still rejecting non-directory entries. -/
public def ensureDirRaceSafe (d : System.FilePath) (createIfMissing : Bool := true)
    (nonDirErr : String := s!"refusing to use '{d}': not a real directory") :
    IO (Except String Unit) := do
  match ← lstatType? d with
  | none =>
    if !createIfMissing then return .ok ()
    try
      IO.FS.createDir d
      return .ok ()
    catch e =>
      match ← lstatType? d with
      | some .dir => return .ok ()
      | some _    => return .error nonDirErr
      | none      => return .error s!"failed to create '{d}': {e}"
  | some .dir => return .ok ()
  | some _    => return .error nonDirErr

public def isExecutable (path : String) : IO Bool :=
  Process.FS.isExecutable ⟨path⟩

/-- Unlink a symlink at relative path `relPath` under `wtRoot` using `O_DIRECTORY | O_NOFOLLOW`
    at every intermediate directory component so a swapped parent symlink can never escape. -/
public def unlinkSymlinkSafeInDir (wtRoot : String) (relPath : String) : IO Bool :=
  Process.FS.unlinkSymlinkSafe ⟨wtRoot⟩ relPath (unlockParents := true)

/-- Recursively restore owner `rwx`/`rw` permissions inside `root` without following or
    modifying any symlinks. -/
public def chmodTreeNoFollow (root : String) : IO Bool :=
  Process.FS.chmodTreeNoFollow ⟨root⟩

/-- O(1) check that `srcDir` and `dstParent` share a filesystem supporting Copy-on-Write clones. -/
public def supportsCowClone (srcDir : String) (dstParent : String) : IO Bool :=
  Process.FS.supportsCowClone ⟨srcDir⟩ ⟨dstParent⟩

def dirSizeBytesNoFollowRec : Nat → System.FilePath → IO Nat
  | 0, _ => return 0
  | fuel + 1, p => do
    match ← p.symlinkMetadata.toBaseIO with
    | .error _ => return 0
    | .ok md =>
      match md.type with
      | .file => return md.byteSize.toNat
      | .dir =>
        let entries ← try p.readDir catch _ => return 0
        let mut tot : Nat := 0
        for e in entries do
          tot := tot + (← dirSizeBytesNoFollowRec fuel e.path)
        return tot
      | _ => return 0

/-- Compute total regular-file bytes under `p` without following symlinks (single `lstat` per entry,
    depth-bounded to 128 levels). -/
public def dirSizeBytesNoFollow (p : System.FilePath) : IO Nat :=
  dirSizeBytesNoFollowRec 128 p

public abbrev PidRusage         := Process.ResourceUsage
public abbrev AtomicWriteResult := Process.FS.AtomicWriteResult
public abbrev FileLockGuard     := Process.Lock.Guard
public abbrev WorkerReadLine    := Process.Worker.ReadLine
public abbrev WorkerHandle      := Process.Worker.Handle
public abbrev ExecResult        := Process.ExecResult

public def pidRusage (pid : UInt32) : IO PidRusage :=
  Process.pidUsage pid

/-- Atomically write `content` to `dir/fileName`, refusing symlinked directories and non-regular
    targets and enforcing kernel-level `EEXIST` via `hardLink` (or `renameIfNew` fallback) when
    `overwrite = false`. -/
public def writeFileAtomicLocked (dir fileName : String) (content : ByteArray)
    (overwrite : Bool := false) : IO AtomicWriteResult :=
  Process.FS.writeFileAtomicInDir ⟨dir⟩ fileName content overwrite

/-- Run `k` while holding an exclusive `flock(LOCK_EX)` on `lockPath`, always releasing in `finally`. -/
public def withFileLock (lockPath : String) (k : IO α) : IO (Except String α) :=
  Process.Lock.withExclusive ⟨lockPath⟩ k

/-- Try to acquire an exclusive non-blocking `flock(LOCK_EX | LOCK_NB)` on `lockPath`.
    Returns `.ok none` immediately if another process holds a conflicting lock, or
    `.ok (some result)` after running `k` and releasing the lock in `finally`. -/
public def tryWithFileLock (lockPath : String) (k : IO α) : IO (Except String (Option α)) :=
  Process.Lock.tryWithExclusive ⟨lockPath⟩ k

/-- Acquire a shared `flock(LOCK_SH)` on `lockPath` and return an idempotent lock guard
    (caller must keep the guard alive for the lock duration and call `g.release` when finished). -/
public def acquireSharedFileLock (lockPath : String) : IO (Except String FileLockGuard) :=
  Process.Lock.acquireShared ⟨lockPath⟩

/-- Build Melpomene's `Process.EnvPolicy`: filter invalid keys/values, apply `unsetEnv` before `env`,
    and strip `MEL_TIMING_FD` whenever `timingPipe = false`. -/
public def buildMelEnvPolicy (env : Array (String × String)) (unsetEnv : Array String)
    (timingPipe : Bool) : Process.EnvPolicy := Id.run do
  let validEnv := env.filter fun (k, v) => Process.Env.isValidKey k && Process.Env.isValidValue v
  let validUnset := unsetEnv.filter Process.Env.isValidKey
  let mut ovs : Array (String × Option String) := Array.emptyWithCapacity (validUnset.size + validEnv.size + 1)
  for k in validUnset do
    ovs := ovs.push (k, none)
  for (k, v) in validEnv do
    if timingPipe || k != "MEL_TIMING_FD" then
      ovs := ovs.push (k, some v)
  if !timingPipe then
    ovs := ovs.push ("MEL_TIMING_FD", none)
  return .inherit ovs

public def execTimed (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (timingPipe : Bool := false) (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) : IO ExecResult :=
  Process.execArgv argv {
    cwd           := if cwd.isEmpty then none else some ⟨cwd⟩
    env           := buildMelEnvPolicy env unsetEnv timingPipe
    stdin         := match stdinFile? with | some p => .file ⟨p⟩ | none => .null
    timeoutMs     := if timeoutMs == 0 then none else some timeoutMs
    phaseTiming   := if timingPipe then some { envVar := "MEL_TIMING_FD" } else none
    preferPCores  := true
    minStackBytes := if minStackBytes == 0 then none else some minStackBytes
  }

/-- Execute `argv` streaming stdout directly to `outPath` (bypassing the 4 MiB pipe capture cap).
    Relative `outPath` resolves against the caller's working directory (not `cwd`). -/
public def execTimedToFile (argv : Array String) (outPath : String)
    (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (minStackBytes : Nat := 0) : IO ExecResult := do
  if outPath.isEmpty then
    return {
      status := .spawnFailed 22, timedOut := false, wallNs := 0,
      stdoutTruncated := false, stderrTruncated := false,
      stdoutBytes := ByteArray.empty, stderrBytes := "empty output path".toUTF8
    }
  Process.execArgv argv {
    cwd           := if cwd.isEmpty then none else some ⟨cwd⟩
    env           := buildMelEnvPolicy env unsetEnv false
    stdout        := .file ⟨outPath⟩ false
    timeoutMs     := if timeoutMs == 0 then none else some timeoutMs
    phaseTiming   := none
    preferPCores  := true
    minStackBytes := if minStackBytes == 0 then none else some minStackBytes
  }

public def workerSpawn (argv : Array String) (cwd : String := "")
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (minStackBytes : Nat := 0) :
    IO (Except String WorkerHandle) :=
  Process.Worker.spawn argv {
    cwd           := if cwd.isEmpty then none else some ⟨cwd⟩
    env           := buildMelEnvPolicy env unsetEnv false
    preferPCores  := true
    minStackBytes := if minStackBytes == 0 then none else some minStackBytes
  }

public def workerPid (w : WorkerHandle) : IO UInt32 :=
  w.pid

public def workerWriteLine (w : WorkerHandle) (line : String) (timeoutMs : Nat := 30000) : IO Bool :=
  w.writeLine line (if timeoutMs == 0 then none else some timeoutMs)

public def workerReadLine (w : WorkerHandle) (timeoutMs : Nat := 300000) : IO WorkerReadLine :=
  w.readLine (if timeoutMs == 0 then none else some timeoutMs)

public def workerClose (w : WorkerHandle) (graceMs : Nat := 2000) : IO (Int × String) := do
  let cr ← w.close graceMs
  return (cr.exitCode, cr.stderr)

/-- Split a command string into argv tokens, respecting single/double quotes and backslash escapes. -/
public def splitArgv (template : String) : Array String :=
  Process.Argv.split template

private def isEnvExecutable (exe : String) : Bool :=
  let base := ((System.FilePath.mk exe).fileName.getD exe).toLower
  base == "env" || base == "env.exe"

private inductive ShortEnvFlagAction where
  | advance1
  | advance2
  | splitNext
  | splitInline (payload : String)

private def classifyShortEnvFlags (tok : String) : ShortEnvFlagAction :=
  let rec go : List Char → ShortEnvFlagAction
    | []      => .advance1
    | c :: cs =>
      if c == 'S' then
        if cs.isEmpty then .splitNext else .splitInline (String.ofList cs)
      else if c == 'u' || c == 'C' || c == 'P' || c == 'a' then
        if cs.isEmpty then .advance2 else .advance1
      else
        go cs
  go (tok.drop 1).copy.toList

private def unwrapEnvLauncherStep (argv : Array String) : Option (Array String) := Id.run do
  let some exe := argv[0]? | return none
  if !isEnvExecutable exe then return none
  let mut i : Nat := 1
  -- Phase 1: consume leading `env` options until `--` or first non-option token.
  while i < argv.size do
    let tok := argv[i]!
    if tok == "--" then
      i := i + 1
      break
    else if tok == "-" then
      i := i + 1
    else if tok == "--split-string" then
      match argv[i + 1]? with
      | some payload =>
        let rest := argv.extract (min argv.size (i + 2)) argv.size
        return some (#[exe] ++ splitArgv payload ++ rest)
      | none =>
        return some #[]
    else if tok.startsWith "--split-string=" then
      let pfx := "--split-string="
      let payload := (tok.drop pfx.length).copy
      let rest := argv.extract (i + 1) argv.size
      return some (#[exe] ++ splitArgv payload ++ rest)
    else if tok == "--unset" || tok == "--chdir" || tok == "--argv0" then
      i := min argv.size (i + 2)
    else if tok.startsWith "--" then
      i := i + 1
    else if tok.startsWith "-" then
      match classifyShortEnvFlags tok with
      | .advance1 => i := i + 1
      | .advance2 => i := min argv.size (i + 2)
      | .splitNext =>
        match argv[i + 1]? with
        | some payload =>
          let rest := argv.extract (min argv.size (i + 2)) argv.size
          return some (#[exe] ++ splitArgv payload ++ rest)
        | none =>
          return some #[]
      | .splitInline payload =>
        let rest := argv.extract (i + 1) argv.size
        return some (#[exe] ++ splitArgv payload ++ rest)
    else
      break
  -- Phase 2: skip `KEY=VAL` environment assignments (non-empty key before first `=`).
  while i < argv.size do
    let tok := argv[i]!
    match tok.splitOn "=" with
    | k :: _ :: _ =>
      if !k.isEmpty then i := i + 1 else break
    | _ => break
  return some (argv.extract i argv.size)

/-- Peel leading POSIX/BSD/GNU `env` wrappers (`env`, `/usr/bin/env`, `env.exe`, nested `env`,
    separate-argument flags `-u`/`--unset`/`-C`/`--chdir`/`-P`/`-a`/`--argv0`, `-S`/
    `--split-string` payload expansion, attached forms, `--`, and `KEY=VAL` assignments) to
    expose the underlying executable and args. -/
public def unwrapEnvLauncher (argv : Array String) : Array String := Id.run do
  let mut cur := argv
  for _ in 0...<8 do
    match unwrapEnvLauncherStep cur with
    | some next => cur := next
    | none      => break
  return cur

public def findInPath (cmd : String) : IO (Option String) :=
  return (← Process.Env.findInPath cmd).map System.FilePath.toString

/-- Query `uname -s` / `uname -m` once for host OS and architecture metadata. -/
public def captureHostMeta : IO (String × String) := do
  let osR ← execTimed #["uname", "-s"] "" 5000
  let archR ← execTimed #["uname", "-m"] "" 5000
  let firstTrim (s : String) : String :=
    match s.splitOn "\n" with
    | l :: _ => l.trimAscii.copy
    | []     => ""
  let os := if osR.succeeded then firstTrim osR.stdout else ""
  let arch := if archR.succeeded then firstTrim archR.stdout else ""
  let osOut := if os.isEmpty then (if System.Platform.isOSX then "Darwin" else "Linux") else os
  let archOut := if arch.isEmpty then "unknown" else arch
  return (osOut, archOut)

end Melpomene.Exec
