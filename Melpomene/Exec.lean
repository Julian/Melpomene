namespace Melpomene.Exec

structure ExecWire where
  ints   : Array Int
  nats   : Array Nat
  stdout : String
  stderr : String

@[extern "lean_mel_exec"]
opaque execRaw (argv : @& Array String) (cwd : @& String) (timeoutMs : UInt64) : IO ExecWire

structure ExecResult where
  exitCode        : Int
  timedOut        : Bool
  spawnErrno      : Int
  wallNs          : Nat
  userNs          : Nat
  sysNs           : Nat
  peakMemBytes    : Nat
  stdoutTruncated : Bool
  stderrTruncated : Bool
  stdout          : String
  stderr          : String
  deriving Repr, BEq

def execTimed (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000) : IO ExecResult := do
  let w ← execRaw argv cwd timeoutMs.toUInt64
  let gi (i : Nat) : Int := w.ints[i]?.getD 0
  let gn (i : Nat) : Nat := w.nats[i]?.getD 0
  return {
    exitCode        := gi 0
    timedOut        := gi 1 != 0
    spawnErrno      := gi 2
    stdoutTruncated := gi 3 != 0
    stderrTruncated := gi 4 != 0
    wallNs          := gn 0
    userNs          := gn 1
    sysNs           := gn 2
    peakMemBytes    := gn 3
    stdout          := w.stdout
    stderr          := w.stderr
  }

/-- Split a command template into argv tokens (respecting quotes/escapes) and substitute `{input}`
    within each token so spaces inside `input` never split into extra arguments. -/
def expandArgv (template : String) (inputVal : String := "") : Array String := Id.run do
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
  return tokens.map (fun tok => tok.replace "{input}" inputVal)

def findInPath (cmd : String) : IO (Option String) := do
  let pathEnv := (← IO.getEnv "PATH").getD "/usr/local/bin:/usr/bin:/bin"
  for dir in pathEnv.splitOn ":" do
    if dir.isEmpty then continue
    let cand := s!"{dir}/{cmd}"
    if ← System.FilePath.pathExists ⟨cand⟩ then
      return some cand
  return none

end Melpomene.Exec
