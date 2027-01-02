import Melpomene.Exec

namespace Test.Common

open Melpomene.Exec

/-- Dynamic-linker env vars set by `lake test` (`DYLD_LIBRARY_PATH` / `LD_LIBRARY_PATH` pointing
    at Lean's bundled `libLLVM` / `libuv`) that must be stripped when invoking external toolchains
    (`rustc`, `go`, `node`, or `mel` subprocesses) so Lean's shared libs never hijack them. -/
def extToolchainUnset : Array String := #[
  "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"
]

def execClean (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) : IO ExecResult :=
  execTimed argv cwd timeoutMs env extToolchainUnset

initialize passCountRef : IO.Ref Nat ← IO.mkRef 0

def resetPassCount : IO Unit :=
  passCountRef.set 0

def getPassCount : IO Nat :=
  passCountRef.get

def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw <| IO.userError s!"FAILED: {label}"
  passCountRef.modify (· + 1)
  IO.println s!"[PASS] {label}"

def adapterPath (rel : String) : IO String := do
  return (← IO.FS.realPath ⟨"adapters/" ++ rel⟩).toString

/-- Test-only helper returning POSIX permission bits (`st_mode & 0o7777`) via `stat` (no symlink follow). -/
def lstatMode? (path : String) : IO (Option UInt32) := do
  if path.isEmpty || path.contains '\x00' then return none
  let argv :=
    if System.Platform.isOSX then #["/usr/bin/stat", "-f", "%Lp", "--", path]
    else #["stat", "-c", "%a", "--", path]
  let r ← execTimed argv "" 5000
  if !r.succeeded then return none
  let s := r.stdout.trimAscii.copy
  if s.isEmpty then return none
  let mut acc : UInt32 := 0
  for c in s.toList do
    if c < '0' || c > '7' then return none
    acc := acc * 8 + UInt32.ofNat (c.toNat - '0'.toNat)
  return some (acc &&& 0o7777)

/-- Run a hermetic `git` command in `cwd` with local config overrides and throw on failure. -/
def runGitIn (cwd : String) (args : Array String) : IO String := do
  let r ← execTimed (#["git", "-c", "user.email=t@example.com", "-c", "user.name=Test",
                       "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false",
                       "-c", "core.hooksPath=/dev/null"] ++ args) cwd 15000
  if !r.succeeded then throw <| IO.userError s!"git {args} in '{cwd}' failed: {r.errSummary}"
  return r.stdout.trimAscii.copy

/-- Initialize a fresh hermetic git repository at `dir`. -/
def initTempGitRepo (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  discard <| runGitIn dir.toString #["init", "-q", "--template="]

end Test.Common
