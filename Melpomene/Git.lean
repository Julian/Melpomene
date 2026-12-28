import Melpomene.Exec

namespace Melpomene.Git

open Melpomene.Exec

/-!
# Isolated Git Worktree Orchestration for Ref-vs-Ref Benchmarking

Materializes non-`WORKTREE` git refs in detached temporary worktrees under `IO.FS.withTempDir`
and unconditionally removes them via `git worktree remove --force --force` in a `finally` block
so the caller's working tree is never modified and `.git/worktrees` never accumulates stale entries.
-/

def worktreeRef : String := "WORKTREE"

structure GitRefPair where
  baseRef  : String
  candRef  : String
  baseSha? : Option String
  candSha? : Option String
  baseRoot : String
  candRoot : String
  baseCwd  : String
  candCwd  : String
  liveRoot : String := ""
  deriving Repr, BEq

private def formatRefLabel (ref : String) (sha? : Option String) : String :=
  match sha? with
  | some sha => if sha.startsWith ref then ref else s!"{ref} ({sha.take 7})"
  | none     => ref

def GitRefPair.baseLabel (p : GitRefPair) : String := formatRefLabel p.baseRef p.baseSha?
def GitRefPair.candLabel (p : GitRefPair) : String := formatRefLabel p.candRef p.candSha?

private def stripTrailingNewlines (s : String) : String :=
  (s.dropEndWhile fun c => c == '\n' || c == '\r').toString

private def joinSubdir (root relPrefix : String) : String :=
  let cleanRel := (relPrefix.dropEndWhile (· == '/')).toString
  if cleanRel.isEmpty then root
  else (System.FilePath.mk root / cleanRel).toString

/-- Repo-local Git environment variables (`git rev-parse --local-env-vars`) cleared on every
    internal git invocation so running inside `git rebase -x`, `git bisect`, hooks, or submodule
    shells cannot hijack repository discovery, index paths, or object lookup. -/
def gitLocalEnvVars : Array String := #[
  "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
  "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
  "GIT_PREFIX", "GIT_SHALLOW_FILE", "GIT_GRAFT_FILE",
  "GIT_IMPLICIT_WORK_TREE", "GIT_NAMESPACE", "GIT_SUPER_PREFIX",
  "GIT_CONFIG", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT",
  "GIT_NO_REPLACE_OBJECTS", "GIT_REPLACE_REF_BASE"
]

def gitHardenedEnv : Array (String × String) := #[
  ("GIT_OPTIONAL_LOCKS", "0"),
  ("GIT_NO_LAZY_FETCH", "1"),
  ("GIT_TERMINAL_PROMPT", "0"),
  ("GIT_LFS_SKIP_SMUDGE", "1")
]

/-- Run `git` hermetically: repo-local `GIT_*` env vars cleared, lazy network fetches / protocols /
    fsmonitor / hooks / split-index / sparse-checkout disabled. Caller `env` applies last so
    explicit overrides (e.g. `GIT_INDEX_FILE`) still take effect. -/
private def runGit (args : Array String) (cwd : String) (timeoutMs : Nat := 15000)
    (env : Array (String × String) := #[]) : IO ExecResult :=
  execTimed (#["git", "-c", "core.fsmonitor=false", "-c", "submodule.recurse=false",
               "-c", "core.hooksPath=/dev/null", "-c", "core.splitIndex=false",
               "-c", "core.sparseCheckout=false", "-c", "protocol.allow=never"] ++ args)
    cwd timeoutMs (gitHardenedEnv ++ env) gitLocalEnvVars

/-- Resolve `(repoRoot, relPrefix)` for `dir` using `git rev-parse`. -/
def resolveRepo (dir : String := ".") : IO (Except String (String × String)) := do
  let d := if dir.isEmpty then "." else dir
  if !(← (System.FilePath.mk d).isDir) then
    return .error s!"directory not found: '{d}'"
  let topRes ← runGit #["rev-parse", "--show-toplevel"] d 10000
  if !topRes.succeeded then
    return .error s!"not a git repository (or git unavailable): {topRes.errSummary}"
  let repoRoot := stripTrailingNewlines topRes.stdout
  if repoRoot.isEmpty then
    return .error "git rev-parse --show-toplevel returned empty path"
  let pfxRes ← runGit #["rev-parse", "--show-prefix"] d 10000
  if !pfxRes.succeeded then
    return .error s!"failed to determine repository subdirectory: {pfxRes.errSummary}"
  let relPrefix := stripTrailingNewlines pfxRes.stdout
  return .ok (repoRoot, relPrefix)

/-- Validate that `ref` resolves to a commit in `repoRoot` and return its full commit SHA. -/
def resolveCommitSha (repoRoot ref : String) : IO (Except String String) := do
  if ref.isEmpty || ref.startsWith "-" then
    return .error s!"invalid git ref '{ref}'"
  let res ← runGit #["rev-parse", "--verify", "--quiet", s!"{ref}^\{commit}"] repoRoot 10000
  if !res.succeeded then
    return .error s!"git ref '{ref}' could not be resolved to a commit"
  let sha := stripTrailingNewlines res.stdout
  if sha.isEmpty then
    return .error s!"git ref '{ref}' resolved to empty SHA"
  return .ok sha

private def optFilesEqual (a b : System.FilePath) : IO Bool := do
  let ea ← a.pathExists
  let eb ← b.pathExists
  if !ea && !eb then return true
  if !ea || !eb then return false
  try return (← IO.FS.readBinFile a) == (← IO.FS.readBinFile b)
  catch _ => return false

private def lstatType? (p : System.FilePath) : IO (Option IO.FS.FileType) := do
  try return some (← p.symlinkMetadata).type
  catch _ => return none

private def isPathContained (rootReal candReal : System.FilePath) : Bool :=
  let r := rootReal.toString
  let c := candReal.toString
  c == r || (if r == "/" then c.startsWith "/" else c.startsWith (r ++ "/"))

private def splitRelComponents (rel : String) : Option (List String) :=
  if rel.startsWith "/" then none
  else
    let clean := (rel.dropEndWhile (· == '/')).toString
    if clean.isEmpty then some []
    else
      let parts := clean.splitOn "/"
      if parts.any (fun p => p.isEmpty || p == "." || p == "..") then none
      else some parts

private def joinRel (relPrefix leaf : String) : String :=
  let clean := (relPrefix.dropEndWhile (· == '/')).toString
  if clean.isEmpty then leaf else s!"{clean}/{leaf}"

/-- Verify that `relPath` under `wtRoot` traverses strictly non-symlink directories and resolves
    inside `IO.FS.realPath wtRoot` (prevents git-tracked symlink escapes from nested subdirs). -/
private def verifyContainedDir (wtRoot relPath : String) : IO Bool := do
  if (← lstatType? ⟨wtRoot⟩) != some .dir then return false
  let some parts := splitRelComponents relPath | return false
  let mut cur : System.FilePath := ⟨wtRoot⟩
  for comp in parts do
    cur := cur / comp
    if (← lstatType? cur) != some .dir then return false
  let wtReal ← try IO.FS.realPath ⟨wtRoot⟩ catch _ => return false
  let curReal ← try IO.FS.realPath cur catch _ => return false
  return isPathContained wtReal curReal

/-- Attempt a Copy-on-Write directory clone (`cp -cRpPN` on macOS APFS, `cp -a --reflink=always`
    on Linux btrfs/XFS) after an O(1) same-volume CoW capability preflight. Cleans up any partial
    destination and returns `false` if unsupported or failed. -/
private def tryCowCloneDir (src dst : System.FilePath) : IO Bool := do
  let some dstParent := dst.parent | return false
  if !(← supportsCowClone src.toString dstParent.toString) then
    return false
  let argv :=
    if System.Platform.isOSX then
      #["/bin/cp", "-cRpPN", "--", src.toString, dst.toString]
    else
      #["cp", "-a", "--reflink=always", "--", src.toString, dst.toString]
  let r ← execTimed argv "" 60000
  if r.succeeded then return true
  match ← lstatType? dst with
  | some .dir =>
    let _ ← chmodTreeNoFollow dst.toString
    try IO.FS.removeDirAll dst catch _ => pure ()
  | some _ =>
    try IO.FS.removeFile dst catch _ => pure ()
  | none => pure ()
  return false

/-- Share `<liveProject>/.lake/packages` into `<wtProject>/.lake/packages` when `lake-manifest.json`,
    `lean-toolchain`, and `lakefile.{lean,toml}` match identically. Prefers a Copy-on-Write clone
    for full write isolation; falls back to a symlink (returned as a `wtRoot`-relative path for
    safe `finally` unlinking) only when the filesystem does not support CoW cloning. -/
private def linkLakePackagesIfCompatible (wtRoot liveProject wtProject relPrefix : String) :
    IO (Option String) := do
  let repoPkgs := System.FilePath.mk liveProject / ".lake" / "packages"
  let wtLake := System.FilePath.mk wtProject / ".lake"
  let wtPkgs := wtLake / "packages"
  if !(← repoPkgs.isDir) then return none
  let wtRootReal ← try IO.FS.realPath ⟨wtRoot⟩ catch _ => return none
  let repoPkgsReal ← try IO.FS.realPath repoPkgs catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if !isPathContained wtRootReal wtReal then return none
  -- Reject if `wtProject` is inside `repoPkgs` (e.g. `TMPDIR` inside `.lake/packages`), avoiding cycles.
  if repoPkgsReal.toString == "/" || isPathContained repoPkgsReal wtReal then
    return none
  -- Never follow a tracked `.lake` symlink or overwrite an existing/dangling `packages` entry.
  match ← lstatType? wtLake with
  | none | some .dir => pure ()
  | some _           => return none
  if (← lstatType? wtPkgs).isSome then return none
  let mfA := System.FilePath.mk liveProject / "lake-manifest.json"
  let mfB := System.FilePath.mk wtProject / "lake-manifest.json"
  if !(← mfA.pathExists) || !(← optFilesEqual mfA mfB) then return none
  if !(← optFilesEqual (System.FilePath.mk liveProject / "lean-toolchain")
                       (System.FilePath.mk wtProject / "lean-toolchain")) then return none
  if !(← optFilesEqual (System.FilePath.mk liveProject / "lakefile.lean")
                       (System.FilePath.mk wtProject / "lakefile.lean")) then return none
  if !(← optFilesEqual (System.FilePath.mk liveProject / "lakefile.toml")
                       (System.FilePath.mk wtProject / "lakefile.toml")) then return none
  try
    if (← lstatType? wtLake).isNone then
      IO.FS.createDir wtLake
    if ← tryCowCloneDir repoPkgsReal wtPkgs then
      return none
    -- Do not fall back to `ln -s` if a failed CoW attempt left `wtPkgs` behind (otherwise POSIX
    -- `ln -s` would nest a symlink inside the leftover directory).
    if (← lstatType? wtPkgs).isSome then
      return none
    let r ← execTimed #["ln", "-s", "--", repoPkgsReal.toString, wtPkgs.toString] "" 5000
    if r.succeeded then
      return some (joinRel relPrefix ".lake/packages")
    if (← lstatType? wtPkgs) == some .symlink then
      let _ ← unlinkSymlinkSafeInDir wtRoot (joinRel relPrefix ".lake/packages")
    return none
  catch _ =>
    return none

private def pythonManifestNames : List String := [
  "pyproject.toml", "uv.lock", "uv.toml", "requirements.txt", "setup.py", "setup.cfg",
  "poetry.lock", "pdm.lock", "Pipfile.lock", ".python-version"
]

/-- True when all standard Python manifests and lockfiles in `dirA` and `dirB` match identically
    (and at least one manifest exists when `requireAny = true`). -/
def pythonManifestsMatch (dirA dirB : String) (requireAny : Bool := false) : IO Bool := do
  let mut hasAny := false
  for mf in pythonManifestNames do
    let a := System.FilePath.mk dirA / mf
    let b := System.FilePath.mk dirB / mf
    if ← a.pathExists then hasAny := true
    if !(← optFilesEqual a b) then return false
  return !requireAny || hasAny

/-- Rewrite `#!` shebangs (including multi-line `#!/bin/sh` + `'''exec'` `uv`/`pip` trampolines)
    in regular script wrappers under a CoW-cloned `<wtVenv>/bin/` so console entrypoints
    (e.g. `pytest`, `virtue`) invoke the cloned worktree venv instead of `liveVenv`.
    Refuses to follow a symlinked `wtVenv` or `bin/` directory outside `wtVenvReal`. -/
private def rewriteClonedVenvShebangs (liveVenv liveVenvReal wtVenv : System.FilePath) : IO Unit := do
  if (← lstatType? wtVenv) != some .dir then return
  let wtVenvReal ← try IO.FS.realPath wtVenv catch _ => return
  let binDir := wtVenv / "bin"
  if (← lstatType? binDir) != some .dir then return
  let binReal ← try IO.FS.realPath binDir catch _ => return
  if !isPathContained wtVenvReal binReal then return
  let oldReal := liveVenvReal.toString
  let oldRaw := liveVenv.toString
  let newRoot := wtVenvReal.toString
  if oldReal == newRoot then return
  let shQuote (s : String) : String := "'" ++ s.replace "'" "'\"'\"'" ++ "'"
  let replaceRoot (s : String) (replacement : String) : String :=
    let s1 := s.replace oldReal replacement
    if oldRaw != oldReal then s1.replace oldRaw replacement else s1
  let hasWs (s : String) : Bool := s.any fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n'
  let writeUpdated (p : System.FilePath) (data : ByteArray) : IO Unit := do
    try
      IO.FS.writeBinFile p data
    catch _ =>
      try
        IO.setAccessRights p {
          user := { read := true, write := true, execution := true }
          group := { read := true, execution := true }
          other := { read := true, execution := true }
        }
        IO.FS.writeBinFile p data
      catch _ => pure ()
  let isPythonInterp (interp : String) : Bool :=
    let base := ((System.FilePath.mk interp).fileName.getD interp).toLower
    base.startsWith "python" || base.startsWith "pypy" ||
    base.startsWith "graalpy" || base.startsWith "jython"
  let entries ← try binDir.readDir catch _ => return
  for entry in entries do
    if entry.fileName.startsWith "." then continue
    if (← lstatType? entry.path) != some .file then continue
    let raw ← try IO.FS.readBinFile entry.path catch _ => continue
    if raw.size < 3 || raw.get! 0 != 0x23 || raw.get! 1 != 0x21 then continue -- `#!`
    -- Scan only the leading header (up to 4 KiB) so binary payloads after a shell stub stay intact.
    let scanLim := min raw.size 4096
    let mut nl1 := scanLim
    for k in [2:scanLim] do
      if raw.get! k == 0x0a then nl1 := k; break
    let firstBytes := raw.extract 0 nl1
    let some firstLine := String.fromUTF8? firstBytes | continue
    let firstTrim := firstLine.trimAsciiEnd.toString
    if (firstTrim == "#!/bin/sh" || firstTrim == "#!/usr/bin/env sh") && nl1 + 1 < scanLim then
      -- Multi-line `uv`/`pip`/`distlib` trampoline: rewrite the quoted path on line 2 (`'''exec' ...`).
      let mut nl2 := scanLim
      for k in [nl1 + 1 : scanLim] do
        if raw.get! k == 0x0a then nl2 := k; break
      let some secondLine := String.fromUTF8? (raw.extract (nl1 + 1) nl2) | continue
      if secondLine.startsWith "'''exec' " then
        let newRootInSingleQuote := newRoot.replace "'" "'\"'\"'"
        let rep2 := replaceRoot secondLine newRootInSingleQuote
        if rep2 != secondLine then
          let updated := firstBytes ++ ByteArray.mk #[0x0a] ++ rep2.toUTF8 ++ raw.extract nl2 raw.size
          writeUpdated entry.path updated
      continue
    let replaced := replaceRoot firstLine newRoot
    if replaced != firstLine then
      let bodyNoCr := (firstLine.drop 2).trimAscii.toString
      if hasWs newRoot || replaced.toUTF8.size > 125 then
        let tokenBody := replaceRoot bodyNoCr "__MEL_VENV_ROOT__"
        let (tokInterp, tokArgs) := match tokenBody.splitOn " " with
          | []       => (tokenBody, "")
          | h :: rest =>
            let argsStr := String.intercalate " " (rest.filter (!·.isEmpty))
            (h, if argsStr.isEmpty then "" else " " ++ argsStr)
        let newInterp := tokInterp.replace "__MEL_VENV_ROOT__" newRoot
        let origArgs := tokArgs.replace "__MEL_VENV_ROOT__" newRoot
        if isPythonInterp newInterp then
          -- Python-safe polyglot `#!/bin/sh` + `'''exec'` trampoline (matches `uv`/`pip`).
          let tramp := s!"#!/bin/sh\n'''exec' {shQuote newInterp}{origArgs} \"$0\" \"$@\"\n' '''"
          writeUpdated entry.path (tramp.toUTF8 ++ raw.extract nl1 raw.size)
        else
          -- Non-Python scripts (Node, Perl, Ruby, shell, etc.): preserve the original script in a
          -- hidden sibling file and exec it via a universal POSIX `/bin/sh` trampoline so
          -- Python-only `'''exec'` syntax never breaks non-Python interpreters.
          let targetPath := binDir / s!".{entry.fileName}.mel_target"
          if (← lstatType? targetPath).isNone then
            try
              IO.FS.writeBinFile targetPath raw
              let absTarget := (binReal / s!".{entry.fileName}.mel_target").toString
              let tramp := s!"#!/bin/sh\nexec {shQuote newInterp}{origArgs} {shQuote absTarget} \"$@\"\n"
              writeUpdated entry.path tramp.toUTF8
            catch _ => pure ()
      else
        writeUpdated entry.path (replaced.toUTF8 ++ raw.extract nl1 raw.size)

/-- Copy or CoW-clone a regular file into `dst` so worktree writes cannot mutate the live file. -/
private def tryCloneOrCopyFile (srcReal dst : System.FilePath) : IO Bool := do
  if System.Platform.isOSX then
    let r1 ← execTimed #["/bin/cp", "-c", "-p", "--", srcReal.toString, dst.toString] "" 15000
    if r1.succeeded then return true
    if (← lstatType? dst).isSome then try IO.FS.removeFile dst catch _ => pure ()
    let r2 ← execTimed #["/bin/cp", "-p", "--", srcReal.toString, dst.toString] "" 15000
    if r2.succeeded then return true
  else
    let r1 ← execTimed #["cp", "--reflink=auto", "-p", "--", srcReal.toString, dst.toString] "" 15000
    if r1.succeeded then return true
    if (← lstatType? dst).isSome then try IO.FS.removeFile dst catch _ => pure ()
    let r2 ← execTimed #["cp", "-p", "--", srcReal.toString, dst.toString] "" 15000
    if r2.succeeded then return true
  if (← lstatType? dst).isSome then try IO.FS.removeFile dst catch _ => pure ()
  return false

/-- Share `<liveProject>/.venv` into `<wtProject>/.venv` when Python manifests/lockfiles match
    identically. Prefers an APFS/reflink Copy-on-Write clone (rewriting `bin/*` shebangs to point
    at the cloned worktree venv); falls back to a symlink (returned as a `wtRoot`-relative path
    for safe `finally` unlinking) when CoW cloning is unsupported. -/
private def linkPythonVenvIfCompatible (wtRoot liveProject wtProject relPrefix : String) :
    IO (Option String) := do
  let repoVenv := System.FilePath.mk liveProject / ".venv"
  let wtVenv := System.FilePath.mk wtProject / ".venv"
  if !(← repoVenv.isDir) then return none
  let wtRootReal ← try IO.FS.realPath ⟨wtRoot⟩ catch _ => return none
  let repoVenvReal ← try IO.FS.realPath repoVenv catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if !isPathContained wtRootReal wtReal then return none
  if repoVenvReal.toString == "/" || isPathContained repoVenvReal wtReal then
    return none
  if (← lstatType? wtVenv).isSome then return none
  if !(← pythonManifestsMatch liveProject wtProject (requireAny := true)) then return none
  try
    if ← tryCowCloneDir repoVenvReal wtVenv then
      rewriteClonedVenvShebangs repoVenv repoVenvReal wtVenv
      return none
    if (← lstatType? wtVenv).isSome then
      return none
    let r ← execTimed #["ln", "-s", "--", repoVenvReal.toString, wtVenv.toString] "" 5000
    if r.succeeded then
      return some (joinRel relPrefix ".venv")
    if (← lstatType? wtVenv) == some .symlink then
      let _ ← unlinkSymlinkSafeInDir wtRoot (joinRel relPrefix ".venv")
    return none
  catch _ =>
    return none

/-- Share an explicit relative path from `liveProject` into `wtProject` (from `share_paths` in
    `melpomene.toml`). Validates every intermediate directory component to prevent tracked-symlink
    escape, prefers Copy-on-Write clones for directories and CoW/isolated copies for regular files,
    and tracks any fallback symlinks for kernel-enforced `O_DIRECTORY | O_NOFOLLOW` `finally` unlinking. -/
private def shareExtraPathIfPresent (wtRoot liveProject wtProject relPrefix relPath : String) :
    IO (Option String) := do
  if relPath.contains '\x00' then return none
  let norm := (relPath.dropEndWhile (· == '/')).toString
  if norm.isEmpty || norm.startsWith "/" || norm.startsWith "\\" then return none
  let segs := norm.splitOn "/"
  if segs.any (fun s => s.isEmpty || s == "." || s == ".." || s == ".git" || s.contains '\\') then return none
  let src := System.FilePath.mk liveProject / norm
  if (← lstatType? src).isNone then return none
  let srcReal ← try IO.FS.realPath src catch _ => return none
  let wtRootReal ← try IO.FS.realPath ⟨wtRoot⟩ catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if !isPathContained wtRootReal wtReal then return none
  if srcReal.toString == "/" || isPathContained srcReal wtReal then return none
  -- Walk intermediate parent segments without following symlinks and create missing directories.
  let parentSegs := segs.dropLast
  let mut cur : System.FilePath := ⟨wtProject⟩
  for seg in parentSegs do
    cur := cur / seg
    match ← lstatType? cur with
    | none =>
      try IO.FS.createDir cur catch _ => return none
    | some .dir => pure ()
    | some _    => return none
  let dst := System.FilePath.mk wtProject / norm
  if (← lstatType? dst).isSome then return none
  try
    match ← lstatType? srcReal with
    | some .dir =>
      if ← tryCowCloneDir srcReal dst then
        return none
      if (← lstatType? dst).isSome then
        return none
    | some .file =>
      if ← tryCloneOrCopyFile srcReal dst then
        return none
      if (← lstatType? dst).isSome then
        return none
    | _ =>
      -- Never copy or symlink FIFOs, sockets, or device nodes into temp worktrees.
      return none
    let r ← execTimed #["ln", "-s", "--", srcReal.toString, dst.toString] "" 5000
    if r.succeeded then
      return some (joinRel relPrefix norm)
    if (← lstatType? dst) == some .symlink then
      let _ ← unlinkSymlinkSafeInDir wtRoot (joinRel relPrefix norm)
    return none
  catch _ =>
    return none

/-- Build a `PYTHONPATH` override prepending `wtCwd` (and a PEP-517 `src/` directory without
    `__init__.py` when present, plus `wtRoot` when nested) ahead of site-packages so editable
    `.pth` files inside a shared `.venv` resolve imports from the target worktree. -/
def pythonWorktreeEnv (wtRoot wtCwd : String) (basePyPath? : Option String := none) :
    IO (Array (String × String)) := do
  let mut dirs : Array String := #[]
  let addBase (d : String) (acc : Array String) : IO (Array String) := do
    if d.isEmpty then return acc
    let real ← try pure (← IO.FS.realPath ⟨d⟩).toString catch _ => pure d
    let mut out := acc
    let srcDir := System.FilePath.mk real / "src"
    if (← srcDir.isDir) && !(← (srcDir / "__init__.py").pathExists) then
      let s := srcDir.toString
      if !out.contains s then out := out.push s
    if !out.contains real then out := out.push real
    return out
  dirs ← addBase wtCwd dirs
  if wtRoot != wtCwd then
    dirs ← addBase wtRoot dirs
  if dirs.isEmpty then return #[]
  let existing ← match basePyPath? with
    | some p => pure p
    | none   => pure ((← IO.getEnv "PYTHONPATH").getD "")
  let parts := dirs.toList ++ (if existing.isEmpty then [] else [existing])
  return #[("PYTHONPATH", String.intercalate ":" parts)]

private def isValidCommitHex (sha : String) : Bool :=
  (sha.length == 40 || sha.length == 64) &&
  sha.all fun c => c.isDigit || ('a' <= c && c <= 'f')

private def resolveGitRevDir (gitDirOrCwd flag : String) (isGitDir : Bool := false) : IO (Option String) := do
  let args := if isGitDir then #["--git-dir", gitDirOrCwd, "--work-tree", gitDirOrCwd, "rev-parse", flag]
              else #["rev-parse", flag]
  let res ← runGit args gitDirOrCwd 5000
  if !res.succeeded then return none
  let raw := stripTrailingNewlines res.stdout
  if raw.isEmpty then return none
  let p : System.FilePath := if raw.startsWith "/" then ⟨raw⟩ else System.FilePath.mk gitDirOrCwd / raw
  try return some (← IO.FS.realPath p).toString
  catch _ => return none

private def resolveGitCommonDir (gitDirOrCwd : String) (isGitDir : Bool := false) : IO (Option String) :=
  resolveGitRevDir gitDirOrCwd "--git-common-dir" isGitDir

private def resolveGitDir (cwd : String) : IO (Option String) :=
  resolveGitRevDir cwd "--git-dir" false

/-- Normalize a relative `.gitmodules` path (handling benign `./suite` and `a//b`), rejecting
    leading `/`, NUL bytes, `..` traversal components, and empty results. -/
private def normalizeSubPath (raw : String) : Option String :=
  if raw.isEmpty || raw.startsWith "/" || raw.contains '\x00' then none
  else
    let parts := raw.splitOn "/"
    if parts.any (· == "..") then none
    else
      let clean := parts.filter fun p => !p.isEmpty && p != "."
      if clean.isEmpty then none else some (String.intercalate "/" clean)

/-- Parse `(submoduleName, normalizedSubPath)` pairs from `<wtRoot>/.gitmodules` using
    `git config --no-includes --null` (last-writer-wins per submodule name), requiring `.gitmodules`
    to be a regular file (never following symlinks). -/
private def readGitmodulesEntries (wtRoot : String) : IO (Array (String × String)) := do
  let gmPath := System.FilePath.mk wtRoot / ".gitmodules"
  if (← lstatType? gmPath) != some .file then return #[]
  let res ← runGit #["config", "--no-includes", "--file", gmPath.toString, "--null",
                     "--get-regexp", "^submodule\\..*\\.path$"] wtRoot 5000
  if !res.succeeded || res.stdoutTruncated then return #[]
  let mut out : Array (String × String) := #[]
  for recStr in res.stdout.splitOn "\x00" do
    if recStr.isEmpty then continue
    match recStr.splitOn "\n" with
    | key :: valParts =>
      let rawVal := String.intercalate "\n" valParts
      let pfx := "submodule."
      let sfx := ".path"
      if key.startsWith pfx && key.endsWith sfx && key.length > pfx.length + sfx.length then
        let name := ((key.drop pfx.length).dropEnd sfx.length).toString
        if !name.isEmpty then
          if let some normVal := normalizeSubPath rawVal then
            -- Last-writer-wins per submodule name, matching git config semantics.
            if let some idx := out.findIdx? (·.1 == name) then
              out := out.set! idx (name, normVal)
            else
              out := out.push (name, normVal)
    | [] => pure ()
  return out

/-- Discover configured `filter.<driver>.{smudge,process}` drivers on `gitDirOrCwd` (including
    global/system gitconfig) and return `-c` / `GIT_CONFIG_COUNT` overrides disabling them without
    failing `required` filters. Fails closed on unexpected config errors or truncated output. -/
private def disableFilterOverrides (gitDirOrCwd : String) (isGitDir : Bool := false) :
    IO (Except String (Array String × Array (String × String))) := do
  let cfgArgs :=
    if isGitDir then
      #["--git-dir", gitDirOrCwd, "--work-tree", gitDirOrCwd,
        "config", "--null", "--name-only", "--get-regexp", "^filter\\..*\\.(smudge|process)$"]
    else
      #["config", "--null", "--name-only", "--get-regexp", "^filter\\..*\\.(smudge|process)$"]
  let res ← runGit cfgArgs gitDirOrCwd 5000
  if res.spawnErrno == 0 && !res.timedOut && res.exitCode == 1 then
    return .ok (#[], #[])
  if !res.succeeded || res.stdoutTruncated then
    return .error s!"failed to inspect git filter config: {res.errSummary}"
  let mut drivers : Array String := #[]
  for key in res.stdout.splitOn "\x00" do
    if key.isEmpty then continue
    let pfx := "filter."
    let drv? : Option String :=
      if key.startsWith pfx && key.endsWith ".smudge" && key.length > pfx.length + 7 then
        some ((key.drop pfx.length).dropEnd 7).toString
      else if key.startsWith pfx && key.endsWith ".process" && key.length > pfx.length + 8 then
        some ((key.drop pfx.length).dropEnd 8).toString
      else none
    if let some drv := drv? then
      if !drv.isEmpty && !drv.contains '\n' && !drv.contains '\x00' && !drivers.contains drv then
        drivers := drivers.push drv
  let mut cliArgs : Array String := #[]
  let mut envKvs : Array (String × String) := #[]
  let mut envIdx : Nat := 0
  for drv in drivers do
    if !drv.contains '=' then
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.smudge="
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.process="
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.required=false"
    else
      -- Subsection names containing `=` cannot be passed via `-c`; use `GIT_CONFIG_KEY_<i>`.
      for (sfx, val) in [("smudge", ""), ("process", ""), ("required", "false")] do
        envKvs := envKvs.push (s!"GIT_CONFIG_KEY_{envIdx}", s!"filter.{drv}.{sfx}")
        envKvs := envKvs.push (s!"GIT_CONFIG_VALUE_{envIdx}", val)
        envIdx := envIdx + 1
  if envIdx > 0 then
    envKvs := envKvs.push ("GIT_CONFIG_COUNT", toString envIdx)
  return .ok (cliArgs, envKvs)

/-- Query the exact `160000` gitlink commit SHA for `subPath` inside `treeSha` via `--literal-pathspecs`
    and `--full-tree` (O(1) per submodule, avoiding full-tree `ls-tree -r` output caps). -/
private def lookupGitlinkSha (superGitDir treeSha subPath : String) : IO (Option String) := do
  if !isValidCommitHex treeSha then return none
  let res ← runGit #["--literal-pathspecs", "--git-dir", superGitDir, "--work-tree", superGitDir,
                     "ls-tree", "--full-tree", "-z", treeSha, "--", subPath] superGitDir 5000
  if !res.succeeded || res.stdoutTruncated then return none
  for entry in res.stdout.splitOn "\x00" do
    if entry.isEmpty then continue
    match entry.splitOn "\t" with
    | metaPart :: pathParts =>
      let pathPart := String.intercalate "\t" pathParts
      if pathPart == subPath then
        match metaPart.splitOn " " with
        | ["160000", "commit", sha] =>
          if isValidCommitHex sha then return some sha
        | _ => pure ()
    | [] => pure ()
  return none

private def gitHasCommit (gitDir sha : String) : IO Bool := do
  if !isValidCommitHex sha then return false
  let res ← runGit #["--git-dir", gitDir, "--work-tree", gitDir, "cat-file", "-e", s!"{sha}^\{commit}"] gitDir 5000
  return res.succeeded

/-- Locate a verified local git directory containing `subSha` for submodule `(subName, subPath)`:
    1. Live checked-out submodule at `<liveRoot>/<subPath>` (non-symlink `.git`, matching toplevel,
       git dir strictly inside `superGitCommonDir` or `liveSubDir`).
    2. Local module store at `<superGitCommonDir>/modules/<subName>` (and `<superGitDir>/modules/<subName>`
       for linked worktrees), verified via non-symlink containment.
    Never accesses the network or escapes `liveRoot`/`superGitCommonDir`. -/
private def findLocalSubmoduleGitDir (superGitCommonDir superGitDir liveRoot subName subPath subSha : String) :
    IO (Option String) := do
  let superReal ← try IO.FS.realPath ⟨superGitCommonDir⟩ catch _ => return none
  if !liveRoot.isEmpty && (← verifyContainedDir liveRoot subPath) then
    let liveSubDir := (System.FilePath.mk liveRoot / subPath).toString
    let dotGitType ← lstatType? (System.FilePath.mk liveSubDir / ".git")
    if dotGitType == some .file || dotGitType == some .dir then
      let topRes ← runGit #["rev-parse", "--show-toplevel"] liveSubDir 5000
      let gdRes ← runGit #["rev-parse", "--git-dir"] liveSubDir 5000
      if topRes.succeeded && gdRes.succeeded then
        let topStr := stripTrailingNewlines topRes.stdout
        let gdRaw := stripTrailingNewlines gdRes.stdout
        let liveReal? ← try pure (some (← IO.FS.realPath ⟨liveSubDir⟩)) catch _ => pure none
        let topReal? ← try pure (some (← IO.FS.realPath ⟨topStr⟩)) catch _ => pure none
        let gdPath : System.FilePath :=
          if gdRaw.startsWith "/" then ⟨gdRaw⟩ else System.FilePath.mk liveSubDir / gdRaw
        let gdReal? ← try pure (some (← IO.FS.realPath gdPath)) catch _ => pure none
        if let (some liveReal, some topReal, some gdReal) := (liveReal?, topReal?, gdReal?) then
          if topReal == liveReal && gdReal != superReal && gdReal != liveReal &&
             (isPathContained superReal gdReal || isPathContained liveReal gdReal) then
            if ← gitHasCommit gdReal.toString subSha then
              return some gdReal.toString
  let checkModulesBase (baseGitDir : String) : IO (Option String) := do
    let baseReal ← try IO.FS.realPath ⟨baseGitDir⟩ catch _ => return none
    let modulesRoot := (System.FilePath.mk baseGitDir / "modules").toString
    if ← verifyContainedDir modulesRoot subName then
      let modDir := (System.FilePath.mk modulesRoot / subName).toString
      let modReal? ← try pure (some (← IO.FS.realPath ⟨modDir⟩)) catch _ => pure none
      if let some modReal := modReal? then
        if modReal != baseReal && isPathContained baseReal modReal then
          if ← gitHasCommit modReal.toString subSha then
            return some modReal.toString
    return none
  if let some found ← checkModulesBase superGitCommonDir then return some found
  if superGitDir != superGitCommonDir then
    if let some found ← checkModulesBase superGitDir then return some found
  return none

private def dirIsEmpty (p : System.FilePath) : IO Bool := do
  try return (← p.readDir).isEmpty
  catch _ => return false

/-- Populate locally available tracked git submodules into a detached worktree at their exact
    committed `160000` SHAs using a temporary `GIT_INDEX_FILE` (`read-tree` + `checkout-index`)
    with smudge/process filters, split-index, and sparse-checkout disabled, leaving the caller's
    live submodule working trees, indexes, and `.git/modules` untouched. -/
private def populateSubmodulesRec :
    Nat → String → String → String → String → String → String → IO (Except String Unit)
  | 0, _, _, _, _, _, _ => return .ok ()
  | fuel + 1, superGitCommonDir, superGitDir, liveRoot, wtRoot, treeSha, tmpIdxPath => do
    let entries ← readGitmodulesEntries wtRoot
    if entries.isEmpty then return .ok ()
    for (subName, subPath) in entries do
      if !(← verifyContainedDir wtRoot subPath) then continue
      let wtSubDir := (System.FilePath.mk wtRoot / subPath).toString
      if !(← dirIsEmpty ⟨wtSubDir⟩) then continue
      let some subSha ← lookupGitlinkSha superGitCommonDir treeSha subPath | continue
      let some subGitDir ← findLocalSubmoduleGitDir superGitCommonDir superGitDir liveRoot subName subPath subSha | continue
      let (filterArgs, filterEnv) ← match ← disableFilterOverrides subGitDir (isGitDir := true) with
        | .ok x    => pure x
        | .error e => return .error e
      try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
      let idxEnv := filterEnv ++ #[("GIT_INDEX_FILE", tmpIdxPath)]
      let rtRes ← runGit (#["--git-dir", subGitDir, "--work-tree", wtSubDir,
                            "read-tree", "--no-sparse-checkout", subSha]) wtSubDir 30000 idxEnv
      if !rtRes.succeeded then
        return .error s!"failed to read submodule '{subPath}' at {subSha.take 7}: {rtRes.errSummary}"
      let coRes ← runGit (filterArgs ++ #["--git-dir", subGitDir, "--work-tree", wtSubDir,
                                          "checkout-index", "--ignore-skip-worktree-bits", "-a", "-f"])
                    wtSubDir 60000 idxEnv
      try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
      if !coRes.succeeded then
        return .error s!"failed to populate submodule '{subPath}' at {subSha.take 7}: {coRes.errSummary}"
      if fuel > 0 && (← lstatType? (System.FilePath.mk wtSubDir / ".gitmodules")) == some .file then
        let nextLive :=
          if !liveRoot.isEmpty && (← verifyContainedDir liveRoot subPath) then
            (System.FilePath.mk liveRoot / subPath).toString
          else ""
        let nextGitCommon := (← resolveGitCommonDir subGitDir (isGitDir := true)).getD subGitDir
        if let .error e := ← populateSubmodulesRec fuel nextGitCommon subGitDir nextLive wtSubDir subSha tmpIdxPath then
          return .error e
    return .ok ()

private def removeWorktreeForce (repoRoot wtPath : String) (allowChmod : Bool := true) : IO Bool := do
  let r1 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  if r1.succeeded then return true
  if !allowChmod then return false
  -- Restore owner r/w/x on real directories/files without following any symlinks.
  let _ ← chmodTreeNoFollow wtPath
  let r2 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  return r2.succeeded

/-- Run `action` with working directories prepared for `baseRef` and `candRef`.
    `"WORKTREE"` points directly at the live working tree; any other ref is checked out in a
    temporary detached git worktree and removed before returning. -/
def withGitRefPair (baseRef candRef : String) (dir : String := ".")
    (action : GitRefPair → IO (Except String α)) (shareCaches : Bool := true)
    (sharePaths : List String := []) : IO (Except String α) := do
  let (repoRoot, relPrefix) ← match ← resolveRepo dir with
    | .ok x    => pure x
    | .error e => return .error e
  let liveCwd := joinSubdir repoRoot relPrefix
  let baseSha? ←
    if baseRef == worktreeRef then pure none
    else match ← resolveCommitSha repoRoot baseRef with
      | .ok sha  => pure (some sha)
      | .error e => return .error e
  let candSha? ←
    if candRef == worktreeRef then pure none
    else match ← resolveCommitSha repoRoot candRef with
      | .ok sha  => pure (some sha)
      | .error e => return .error e
  if baseSha?.isNone && candSha?.isNone then
    return ← action { baseRef, candRef, baseSha? := none, candSha? := none,
                      baseRoot := repoRoot, candRoot := repoRoot, baseCwd := liveCwd, candCwd := liveCwd,
                      liveRoot := repoRoot }
  let needPruneRef ← IO.mkRef false
  let actionResRef ← IO.mkRef (none : Option (Except String α))
  try
    let outerRes ← try
      IO.FS.withTempDir fun rawTmpDir => do
        -- Canonicalize temp dir path so macOS `/var -> /private/var` symlinks match git's worktree record.
        let tmpDir ← IO.FS.realPath rawTmpDir
        let createdWtsRef ← IO.mkRef (#[] : Array String)
        let createdLinksRef ← IO.mkRef (#[] : Array (String × String))
        let repoGitDirsRef ← IO.mkRef (none : Option (String × String))
        let (wtFilterArgs, wtFilterEnv) ← match ← disableFilterOverrides repoRoot (isGitDir := false) with
          | .ok x    => pure x
          | .error e => return .error e
        try
          let addDetached (slot sha : String) : IO (Except String String) := do
            let wtPath := (tmpDir / slot).toString
            -- Register before `worktree add` so partial checkout/timeout failures still get removed and pruned.
            createdWtsRef.modify (·.push wtPath)
            let addRes ← runGit (wtFilterArgs ++ #["worktree", "add", "--detach", "--", wtPath, sha])
                           repoRoot 60000 wtFilterEnv
            if !addRes.succeeded then
              needPruneRef.set true
              return .error s!"failed to create git worktree for '{sha.take 7}': {addRes.errSummary}"
            if (← lstatType? (System.FilePath.mk wtPath / ".gitmodules")) == some .file then
              let dirs? ← match ← repoGitDirsRef.get with
                | some cached => pure (some cached)
                | none =>
                  match ← resolveGitCommonDir repoRoot, ← resolveGitDir repoRoot with
                  | some gc, some gd =>
                    repoGitDirsRef.set (some (gc, gd))
                    pure (some (gc, gd))
                  | some gc, none =>
                    repoGitDirsRef.set (some (gc, gc))
                    pure (some (gc, gc))
                  | none, _ => pure none
              if let some (gitCommon, gitDir) := dirs? then
                let tmpIdxPath := (tmpDir / s!"sub_{slot}.index").toString
                if let .error e := ← populateSubmodulesRec 8 gitCommon gitDir repoRoot wtPath sha tmpIdxPath then
                  return .error e
            if shareCaches then
              if let some relLink ← linkLakePackagesIfCompatible wtPath repoRoot wtPath "" then
                createdLinksRef.modify (·.push (wtPath, relLink))
              if let some relVenv ← linkPythonVenvIfCompatible wtPath repoRoot wtPath "" then
                createdLinksRef.modify (·.push (wtPath, relVenv))
              for sp in sharePaths do
                if let some spLink ← shareExtraPathIfPresent wtPath repoRoot wtPath "" sp then
                  createdLinksRef.modify (·.push (wtPath, spLink))
              let wtSub := joinSubdir wtPath relPrefix
              if wtSub != wtPath && (← verifyContainedDir wtPath relPrefix) then
                if let some subLink ← linkLakePackagesIfCompatible wtPath liveCwd wtSub relPrefix then
                  createdLinksRef.modify (·.push (wtPath, subLink))
                if let some subVenv ← linkPythonVenvIfCompatible wtPath liveCwd wtSub relPrefix then
                  createdLinksRef.modify (·.push (wtPath, subVenv))
                for sp in sharePaths do
                  if let some spSubLink ← shareExtraPathIfPresent wtPath liveCwd wtSub relPrefix sp then
                    createdLinksRef.modify (·.push (wtPath, spSubLink))
            return .ok wtPath
          let baseRoot ← match baseSha? with
            | none => pure repoRoot
            | some sha =>
              match ← addDetached "base" sha with
              | .ok wt   => pure wt
              | .error e => return .error e
          let candRoot ← match candSha? with
            | none => pure repoRoot
            | some sha =>
              match ← addDetached "cand" sha with
              | .ok wt   => pure wt
              | .error e => return .error e
          let baseCwd := joinSubdir baseRoot relPrefix
          let candCwd := joinSubdir candRoot relPrefix
          let baseOk ←
            if baseSha?.isSome then verifyContainedDir baseRoot relPrefix
            else (System.FilePath.mk baseCwd).isDir
          if !baseOk then
            return .error s!"directory '{relPrefix}' does not exist (or escapes worktree via symlink) in baseline ref '{baseRef}'"
          let candOk ←
            if candSha?.isSome then verifyContainedDir candRoot relPrefix
            else (System.FilePath.mk candCwd).isDir
          if !candOk then
            return .error s!"directory '{relPrefix}' does not exist (or escapes worktree via symlink) in candidate ref '{candRef}'"
          let res ← action { baseRef, candRef, baseSha?, candSha?, baseRoot, candRoot, baseCwd, candCwd, liveRoot := repoRoot }
          actionResRef.set (some res)
          return res
        finally
          -- Unlink shared package symlinks via kernel-enforced `O_DIRECTORY | O_NOFOLLOW`;
          -- never run recursive chmod if a symlink could not be verified and removed.
          let mut unsafeChmodWts : Array String := #[]
          for (wtPath, relLink) in ← createdLinksRef.get do
            if !(← unlinkSymlinkSafeInDir wtPath relLink) then
              unsafeChmodWts := unsafeChmodWts.push wtPath
              needPruneRef.set true
          for wt in ← createdWtsRef.get do
            let allowChmod := !unsafeChmodWts.contains wt
            if !(← removeWorktreeForce repoRoot wt allowChmod) then
              needPruneRef.set true
    catch e =>
      -- Preserve a completed `action` result if only temp-dir cleanup threw; rethrow `action` errors directly.
      match ← actionResRef.get with
      | some doneRes =>
        needPruneRef.set true
        IO.eprintln s!"warning: failed to clean temporary worktree directory: {e}"
        pure doneRes
      | none =>
        throw e
    return outerRes
  finally
    if ← needPruneRef.get then
      let _ ← runGit #["worktree", "prune"] repoRoot 15000

end Melpomene.Git
