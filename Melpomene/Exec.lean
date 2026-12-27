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

/-- Return POSIX permission bits (`st_mode & 0o7777`) via `lstat`, or `none` if absent/inaccessible. -/
def lstatMode? (path : String) : IO (Option UInt32) := do
  let m ← lstatModeRaw path
  return if m == 0xFFFFFFFF then none else some m

structure ExecResult where
  exitCode        : Int
  timedOut        : Bool
  spawnErrno      : Int
  wallNs          : Nat
  steadyWallNs    : Option Nat := none
  startupWallNs   : Option Nat := none
  userNs          : Nat
  sysNs           : Nat
  peakMemBytes    : Nat
  stdoutTruncated : Bool
  stderrTruncated : Bool
  stdoutBytes     : ByteArray
  stdout          : String
  stderr          : String
  deriving BEq

def ExecResult.effectiveWallNs (r : ExecResult) : Nat :=
  r.steadyWallNs.getD r.wallNs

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
  {
    exitCode        := gi 0
    timedOut        := gi 1 != 0
    spawnErrno      := gi 2
    stdoutTruncated := gi 3 != 0
    stderrTruncated := gi 4 != 0
    wallNs          := gn 0
    steadyWallNs    := if sawReady then some (gn 4) else none
    startupWallNs   := if sawReady then some (gn 5) else none
    userNs          := gn 1
    sysNs           := gn 2
    peakMemBytes    := gn 3
    stdoutBytes     := w.stdout
    stdout          := String.fromUTF8Lossy w.stdout
    stderr          := String.fromUTF8Lossy w.stderr
  }

private def clampTimeoutMs (timeoutMs : Nat) : UInt64 :=
  (min timeoutMs (UInt64.size - 1)).toUInt64

private def isValidEnvKey (k : String) : Bool :=
  !k.isEmpty && !k.contains '=' && !k.contains '\x00'

private def encodeEnv (env : Array (String × String)) (unsetEnv : Array String := #[]) : Array String :=
  let unsets := unsetEnv.filter isValidEnvKey
  let sets := env.filterMap fun (k, v) =>
    if isValidEnvKey k && !v.contains '\x00' then some s!"{k}={v}" else none
  unsets ++ sets

def execTimed (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) (unsetEnv : Array String := #[])
    (timingPipe : Bool := false) : IO ExecResult :=
  decodeWire <$> execRaw argv cwd "" (encodeEnv env unsetEnv) (clampTimeoutMs timeoutMs) timingPipe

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
