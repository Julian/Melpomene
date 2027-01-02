module

import Melpomene.Exec

namespace Melpomene.Git

open Melpomene.Exec

/-!
# Isolated Git Worktree Orchestration for Ref-vs-Ref Benchmarking

Materializes non-`WORKTREE` git refs in detached temporary worktrees under `IO.FS.withTempDir`
and unconditionally removes them via `git worktree remove --force --force` in a `finally` block
so the caller's working tree is never modified and `.git/worktrees` never accumulates stale entries.
-/

public def worktreeRef : String := "WORKTREE"

/-- Metadata enabling build-stamp caching on a persistent warm worktree slot (`base` or `cand`).
    Populated only for locked persistent warm worktrees checked out to a committed SHA whose
    shared-path fingerprint succeeded without error. -/
public structure WarmSlotBuildInfo where
  wtDir            : String
  slotName         : String
  sha              : String
  shareFingerprint : String
  submoduleStamps  : Array (String × String) := #[]
  deriving Repr, BEq, Inhabited

public structure GitRefPair where
  baseRef             : String
  candRef             : String
  baseSha?            : Option String
  candSha?            : Option String
  baseRoot            : String
  candRoot            : String
  baseCwd             : String
  candCwd             : String
  liveRoot            : String := ""
  baseWarmSlot?       : Option WarmSlotBuildInfo := none
  candWarmSlot?       : Option WarmSlotBuildInfo := none
  baseSubmoduleStamps : Array (String × String) := #[]
  candSubmoduleStamps : Array (String × String) := #[]
  deriving Repr, BEq

def formatRefLabel (ref : String) (sha? : Option String) : String :=
  match sha? with
  | some sha => if sha.startsWith ref then ref else s!"{ref} ({sha.take 7})"
  | none     => ref

public def GitRefPair.baseLabel (p : GitRefPair) : String := formatRefLabel p.baseRef p.baseSha?
public def GitRefPair.candLabel (p : GitRefPair) : String := formatRefLabel p.candRef p.candSha?

def stripTrailingNewlines (s : String) : String :=
  (s.dropEndWhile fun c => c == '\n' || c == '\r').copy

def joinSubdir (root relPrefix : String) : String :=
  let cleanRel := relPrefix.dropEndWhile (· == '/')
  if cleanRel.isEmpty then root
  else (System.FilePath.mk root / cleanRel.copy).toString

/-- Repo-local Git environment variables (`git rev-parse --local-env-vars`) cleared on every
    internal git invocation so running inside `git rebase -x`, `git bisect`, hooks, or submodule
    shells cannot hijack repository discovery, index paths, or object lookup. -/
public def gitLocalEnvVars : Array String := #[
  "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
  "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
  "GIT_PREFIX", "GIT_SHALLOW_FILE", "GIT_GRAFT_FILE",
  "GIT_IMPLICIT_WORK_TREE", "GIT_NAMESPACE", "GIT_SUPER_PREFIX",
  "GIT_CONFIG", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT",
  "GIT_NO_REPLACE_OBJECTS", "GIT_REPLACE_REF_BASE"
]

public def gitHardenedEnv : Array (String × String) := #[
  ("GIT_OPTIONAL_LOCKS", "0"),
  ("GIT_NO_LAZY_FETCH", "1"),
  ("GIT_TERMINAL_PROMPT", "0"),
  ("GIT_LFS_SKIP_SMUDGE", "1")
]

/-- Run `git` hermetically: repo-local `GIT_*` env vars cleared, lazy network fetches / protocols /
    fsmonitor / hooks / split-index / sparse-checkout disabled. Caller `env` applies last so
    explicit overrides (e.g. `GIT_INDEX_FILE`) still take effect. -/
def runGit (args : Array String) (cwd : String) (timeoutMs : Nat := 15000)
    (env : Array (String × String) := #[]) : IO ExecResult :=
  execTimed (#["git", "-c", "core.fsmonitor=false", "-c", "submodule.recurse=false",
               "-c", "core.hooksPath=/dev/null", "-c", "core.splitIndex=false",
               "-c", "core.sparseCheckout=false", "-c", "protocol.allow=never"] ++ args)
    cwd timeoutMs (gitHardenedEnv ++ env) gitLocalEnvVars

/-- Resolve `(repoRoot, relPrefix)` for `dir` using `git rev-parse`. -/
public def resolveRepo (dir : String := ".") : IO (Except String (String × String)) := do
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
public def resolveCommitSha (repoRoot ref : String) : IO (Except String String) := do
  if ref.isEmpty || ref.startsWith "-" then
    return .error s!"invalid git ref '{ref}'"
  let res ← runGit #["rev-parse", "--verify", "--quiet", s!"{ref}^\{commit}"] repoRoot 10000
  if !res.succeeded then
    return .error s!"git ref '{ref}' could not be resolved to a commit"
  let sha := stripTrailingNewlines res.stdout
  if sha.isEmpty then
    return .error s!"git ref '{ref}' resolved to empty SHA"
  return .ok sha

def optFilesEqual (a b : System.FilePath) : IO Bool := do
  let ea ← a.pathExists
  let eb ← b.pathExists
  if !ea && !eb then return true
  if !ea || !eb then return false
  try return (← IO.FS.readBinFile a) == (← IO.FS.readBinFile b)
  catch _ => return false

def isPathContained (rootReal candReal : System.FilePath) : Bool :=
  let r := rootReal.toString
  let c := candReal.toString
  c == r || (if r == "/" then c.startsWith "/" else c.startsWith (r ++ "/"))

def splitRelComponents (rel : String) : Option (List String) :=
  if rel.startsWith "/" then none
  else
    let clean := rel.dropEndWhile (· == '/')
    if clean.isEmpty then some []
    else
      let parts := clean.copy.splitOn "/"
      if parts.any (fun p => p.isEmpty || p == "." || p == "..") then none
      else some parts

def joinRel (relPrefix leaf : String) : String :=
  let clean := relPrefix.dropEndWhile (· == '/')
  if clean.isEmpty then leaf else s!"{clean.copy}/{leaf}"

/-- Verify that `relPath` under `wtRoot` traverses strictly non-symlink directories and resolves
    inside `IO.FS.realPath wtRoot` (prevents git-tracked symlink escapes from nested subdirs). -/
def verifyContainedDir (wtRoot relPath : String) : IO Bool := do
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
def tryCowCloneDir (src dst : System.FilePath) : IO Bool := do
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

/-- Validate that `wtProject` resolves inside `wtRoot` and that `src` is neither `/` nor an
    ancestor of `wtProject` (preventing symlink/copy cycles), returning `IO.FS.realPath src`. -/
def checkShareContainment (wtRoot wtProject : String) (src : System.FilePath) :
    IO (Option System.FilePath) := do
  let srcReal ← try IO.FS.realPath src catch _ => return none
  let wtRootReal ← try IO.FS.realPath ⟨wtRoot⟩ catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if !isPathContained wtRootReal wtReal then return none
  if srcReal.toString == "/" || isPathContained srcReal wtReal then return none
  return some srcReal

/-- Create a fallback symlink `dst -> srcReal` when CoW cloning was unavailable, guarding against
    leftover directories at `dst` and returning `relLink` for safe `finally` unlinking. -/
def createFallbackSymlink (wtRoot : String) (srcReal dst : System.FilePath)
    (relLink : String) : IO (Option String) := do
  if (← lstatType? dst).isSome then return none
  let r ← execTimed #["ln", "-s", "--", srcReal.toString, dst.toString] "" 5000
  if r.succeeded then return some relLink
  if (← lstatType? dst) == some .symlink then
    let _ ← unlinkSymlinkSafeInDir wtRoot relLink
  return none

/-- Share `<liveProject>/.lake/packages` into `<wtProject>/.lake/packages` when `lake-manifest.json`,
    `lean-toolchain`, and `lakefile.{lean,toml}` match identically. Prefers a Copy-on-Write clone
    for full write isolation; falls back to a symlink only when the filesystem does not support
    CoW cloning. Calls `preRecord?` before creating `dst` so warm slots record shared paths before
    mutation. Returns `some (wtRelPath, isSymlink)` whenever an entry was placed. -/
def linkLakePackagesIfCompatible (wtRoot liveProject wtProject relPrefix : String)
    (preRecord? : Option (String → IO (Except String Unit)) := none) :
    IO (Except String (Option (String × Bool))) := do
  let repoPkgs := System.FilePath.mk liveProject / ".lake" / "packages"
  let wtLake := System.FilePath.mk wtProject / ".lake"
  let wtPkgs := wtLake / "packages"
  if !(← repoPkgs.isDir) then return .ok none
  let some repoPkgsReal ← checkShareContainment wtRoot wtProject repoPkgs | return .ok none
  -- Never follow a tracked `.lake` symlink or overwrite an existing/dangling `packages` entry.
  match ← lstatType? wtLake with
  | none | some .dir => pure ()
  | some _           => return .ok none
  if (← lstatType? wtPkgs).isSome then return .ok none
  let mfA := System.FilePath.mk liveProject / "lake-manifest.json"
  let mfB := System.FilePath.mk wtProject / "lake-manifest.json"
  if !(← mfA.pathExists) || !(← optFilesEqual mfA mfB) then return .ok none
  for fn in ["lean-toolchain", "lakefile.lean", "lakefile.toml"] do
    if !(← optFilesEqual (System.FilePath.mk liveProject / fn) (System.FilePath.mk wtProject / fn)) then
      return .ok none
  let relTarget := joinRel relPrefix ".lake/packages"
  if let some pre := preRecord? then
    if let .error e := ← pre relTarget then return .error e
  try
    if (← lstatType? wtLake).isNone then
      IO.FS.createDir wtLake
    if ← tryCowCloneDir repoPkgsReal wtPkgs then
      return .ok (some (relTarget, false))
    return .ok ((← createFallbackSymlink wtRoot repoPkgsReal wtPkgs relTarget).map (·, true))
  catch _ =>
    return .ok none

public def pythonManifestNames : List String := [
  "pyproject.toml", "uv.lock", "uv.toml", "requirements.txt", "setup.py", "setup.cfg",
  "poetry.lock", "pdm.lock", "Pipfile.lock", ".python-version"
]

/-- True when all standard Python manifests and lockfiles in `dirA` and `dirB` match identically
    (and at least one manifest exists when `requireAny = true`). -/
public def pythonManifestsMatch (dirA dirB : String) (requireAny : Bool := false) : IO Bool := do
  let mut hasAny := false
  for mf in pythonManifestNames do
    let a := System.FilePath.mk dirA / mf
    let b := System.FilePath.mk dirB / mf
    if ← a.pathExists then hasAny := true
    if !(← optFilesEqual a b) then return false
  return !requireAny || hasAny

/-- Rewrite `#!` shebangs (including multi-line `#!/bin/sh` + `'''exec'` `uv`/`pip` trampolines)
    in regular script wrappers under a cloned/relocated `<wtVenv>/bin/` so console entrypoints
    (e.g. `pytest`, `virtue`) invoke the target venv instead of `liveVenv`.
    Refuses to follow a symlinked `wtVenv` or `bin/` directory outside `wtVenvReal`. -/
public def rewriteClonedVenvShebangs (liveVenv liveVenvReal wtVenv : System.FilePath) : IO Unit := do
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
    for k in 2...<scanLim do
      if raw.get! k == 0x0a then nl1 := k; break
    let firstBytes := raw.extract 0 nl1
    let some firstLine := String.fromUTF8? firstBytes | continue
    let firstTrim := firstLine.trimAsciiEnd
    if (firstTrim == "#!/bin/sh".toSlice || firstTrim == "#!/usr/bin/env sh".toSlice) && nl1 + 1 < scanLim then
      -- Multi-line `uv`/`pip`/`distlib` trampoline: rewrite the quoted path on line 2 (`'''exec' ...`).
      let mut nl2 := scanLim
      for k in (nl1 + 1)...<scanLim do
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
      let bodyNoCr := (firstLine.drop 2).trimAscii.copy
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
def tryCloneOrCopyFile (srcReal dst : System.FilePath) : IO Bool := do
  let attempts :=
    if System.Platform.isOSX then
      [#["/bin/cp", "-c", "-p", "--", srcReal.toString, dst.toString],
       #["/bin/cp", "-p", "--", srcReal.toString, dst.toString]]
    else
      [#["cp", "--reflink=auto", "-p", "--", srcReal.toString, dst.toString],
       #["cp", "-p", "--", srcReal.toString, dst.toString]]
  for argv in attempts do
    if (← execTimed argv "" 15000).succeeded then return true
    if (← lstatType? dst).isSome then try IO.FS.removeFile dst catch _ => pure ()
  return false

/-- Share `<liveProject>/.venv` into `<wtProject>/.venv` when Python manifests/lockfiles match
    identically. Prefers an APFS/reflink Copy-on-Write clone (rewriting `bin/*` shebangs to point
    at the cloned worktree venv); falls back to a symlink when CoW cloning is unsupported.
    Calls `preRecord?` before mutating `dst`. Returns `some (wtRelPath, isSymlink)` when placed. -/
def linkPythonVenvIfCompatible (wtRoot liveProject wtProject relPrefix : String)
    (preRecord? : Option (String → IO (Except String Unit)) := none) :
    IO (Except String (Option (String × Bool))) := do
  let repoVenv := System.FilePath.mk liveProject / ".venv"
  let wtVenv := System.FilePath.mk wtProject / ".venv"
  if !(← repoVenv.isDir) then return .ok none
  let some repoVenvReal ← checkShareContainment wtRoot wtProject repoVenv | return .ok none
  if (← lstatType? wtVenv).isSome then return .ok none
  if !(← pythonManifestsMatch liveProject wtProject (requireAny := true)) then return .ok none
  let relTarget := joinRel relPrefix ".venv"
  if let some pre := preRecord? then
    if let .error e := ← pre relTarget then return .error e
  try
    if ← tryCowCloneDir repoVenvReal wtVenv then
      rewriteClonedVenvShebangs repoVenv repoVenvReal wtVenv
      return .ok (some (relTarget, false))
    return .ok ((← createFallbackSymlink wtRoot repoVenvReal wtVenv relTarget).map (·, true))
  catch _ =>
    return .ok none

/-- Share an explicit relative path from `liveProject` into `wtProject` (from `share_paths` in
    `melpomene.toml`). Validates `srcReal` type and every intermediate directory component before
    creating missing parents, calls `preRecord?` before mutating `dst`, prefers Copy-on-Write
    clones for directories and CoW/isolated copies for regular files, and returns
    `some (wtRelPath, isSymlink)` whenever an entry was placed. -/
def shareExtraPathIfPresent (wtRoot liveProject wtProject relPrefix relPath : String)
    (preRecord? : Option (String → IO (Except String Unit)) := none) :
    IO (Except String (Option (String × Bool))) := do
  if relPath.contains '\x00' || relPath.contains '\n' || relPath.contains '\r' then return .ok none
  let normSlice := relPath.dropEndWhile (· == '/')
  if normSlice.isEmpty || normSlice.startsWith "/" || normSlice.startsWith "\\" then return .ok none
  let norm := normSlice.copy
  let segs := norm.splitOn "/"
  if segs.any (fun s => s.isEmpty || s == "." || s == ".." || s == ".git" || s.contains '\\') then return .ok none
  let src := System.FilePath.mk liveProject / norm
  if (← lstatType? src).isNone then return .ok none
  let some srcReal ← checkShareContainment wtRoot wtProject src | return .ok none
  let srcType ← lstatType? srcReal
  -- Never copy, symlink, or create parent dirs for FIFOs, sockets, or device nodes.
  if srcType != some .dir && srcType != some .file then return .ok none
  -- Walk intermediate parent segments without following symlinks and verify `dst` does not exist
  -- before creating any missing parent directories.
  let parentSegs := segs.dropLast
  let mut checkCur : System.FilePath := ⟨wtProject⟩
  let mut missingParent := false
  for seg in parentSegs do
    checkCur := checkCur / seg
    match ← lstatType? checkCur with
    | none      => missingParent := true; break
    | some .dir => pure ()
    | some _    => return .ok none
  let dst := System.FilePath.mk wtProject / norm
  if !missingParent && (← lstatType? dst).isSome then return .ok none
  let relTarget := joinRel relPrefix norm
  if let some pre := preRecord? then
    if let .error e := ← pre relTarget then return .error e
  let mut cur : System.FilePath := ⟨wtProject⟩
  for seg in parentSegs do
    cur := cur / seg
    match ← lstatType? cur with
    | none =>
      try IO.FS.createDir cur catch _ => return .ok none
    | some .dir => pure ()
    | some _    => return .ok none
  if (← lstatType? dst).isSome then return .ok none
  try
    match srcType with
    | some .dir =>
      if ← tryCowCloneDir srcReal dst then return .ok (some (relTarget, false))
    | some .file =>
      if ← tryCloneOrCopyFile srcReal dst then return .ok (some (relTarget, false))
    | _ => return .ok none
    return .ok ((← createFallbackSymlink wtRoot srcReal dst relTarget).map (·, true))
  catch _ =>
    return .ok none

/-- Build a `PYTHONPATH` override prepending `wtCwd` (and a PEP-517 `src/` directory without
    `__init__.py` when present, plus `wtRoot` when nested) ahead of site-packages so editable
    `.pth` files inside a shared `.venv` resolve imports from the target worktree. -/
public def pythonWorktreeEnv (wtRoot wtCwd : String) (basePyPath? : Option String := none) :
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

def isValidCommitHex (sha : String) : Bool :=
  (sha.length == 40 || sha.length == 64) &&
  sha.all fun c => c.isDigit || ('a' <= c && c <= 'f')

def resolveGitRevDir (gitDirOrCwd flag : String) (isGitDir : Bool := false) : IO (Option String) := do
  let args := if isGitDir then #["--git-dir", gitDirOrCwd, "--work-tree", gitDirOrCwd, "rev-parse", flag]
              else #["rev-parse", flag]
  let res ← runGit args gitDirOrCwd 5000
  if !res.succeeded then return none
  let raw := stripTrailingNewlines res.stdout
  if raw.isEmpty then return none
  let p : System.FilePath := if raw.startsWith "/" then ⟨raw⟩ else System.FilePath.mk gitDirOrCwd / raw
  try return some (← IO.FS.realPath p).toString
  catch _ => return none

def resolveGitCommonDir (gitDirOrCwd : String) (isGitDir : Bool := false) : IO (Option String) :=
  resolveGitRevDir gitDirOrCwd "--git-common-dir" isGitDir

def resolveGitDir (cwd : String) : IO (Option String) :=
  resolveGitRevDir cwd "--git-dir" false

/-- Normalize a relative `.gitmodules` path (handling benign `./suite` and `a//b`), rejecting
    leading `/`, NUL bytes, `..` traversal components, and empty results. -/
def normalizeSubPath (raw : String) : Option String :=
  if raw.isEmpty || raw.startsWith "/" || raw.contains '\x00' then none
  else
    let parts := raw.splitOn "/"
    if parts.contains ".." then none
    else
      let clean := parts.filter fun p => !p.isEmpty && p != "."
      if clean.isEmpty then none else some (String.intercalate "/" clean)

/-- Parse `(submoduleName, normalizedSubPath)` pairs from `<wtRoot>/.gitmodules` using
    `git config --no-includes --null` (last-writer-wins per submodule name), requiring `.gitmodules`
    to be a regular file (never following symlinks). -/
def readGitmodulesEntries (wtRoot : String) : IO (Array (String × String)) := do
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
        let name := ((key.drop pfx.length).dropEnd sfx.length).copy
        if !name.isEmpty then
          if let some normVal := normalizeSubPath rawVal then
            -- Last-writer-wins per submodule name, matching git config semantics.
            if let some idx := out.findIdx? (·.1 == name) then
              out := out.set! idx (name, normVal)
            else
              out := out.push (name, normVal)
    | [] => pure ()
  return out

/-- Discover configured `filter.<driver>.{smudge,clean,process}` drivers on `gitDirOrCwd` (including
    global/system gitconfig) and return `-c` / `GIT_CONFIG_COUNT` overrides disabling them without
    failing `required` filters. Fails closed on unexpected config errors or truncated output. -/
def disableFilterOverrides (gitDirOrCwd : String) (isGitDir : Bool := false) :
    IO (Except String (Array String × Array (String × String))) := do
  let cfgArgs :=
    if isGitDir then
      #["--git-dir", gitDirOrCwd, "--work-tree", gitDirOrCwd,
        "config", "--null", "--name-only", "--get-regexp", "^filter\\..*\\.(smudge|clean|process)$"]
    else
      #["config", "--null", "--name-only", "--get-regexp", "^filter\\..*\\.(smudge|clean|process)$"]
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
        some ((key.drop pfx.length).dropEnd 7).copy
      else if key.startsWith pfx && key.endsWith ".clean" && key.length > pfx.length + 6 then
        some ((key.drop pfx.length).dropEnd 6).copy
      else if key.startsWith pfx && key.endsWith ".process" && key.length > pfx.length + 8 then
        some ((key.drop pfx.length).dropEnd 8).copy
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
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.clean="
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.process="
      cliArgs := cliArgs.push "-c" |>.push s!"filter.{drv}.required=false"
    else
      -- Subsection names containing `=` cannot be passed via `-c`; use `GIT_CONFIG_KEY_<i>`.
      for (sfx, val) in [("smudge", ""), ("clean", ""), ("process", ""), ("required", "false")] do
        envKvs := envKvs.push (s!"GIT_CONFIG_KEY_{envIdx}", s!"filter.{drv}.{sfx}")
        envKvs := envKvs.push (s!"GIT_CONFIG_VALUE_{envIdx}", val)
        envIdx := envIdx + 1
  if envIdx > 0 then
    envKvs := envKvs.push ("GIT_CONFIG_COUNT", toString envIdx)
  return .ok (cliArgs, envKvs)

/-- Query the exact `160000` gitlink commit SHA for `subPath` inside `treeSha` via `--literal-pathspecs`
    and `--full-tree` (O(1) per submodule, avoiding full-tree `ls-tree -r` output caps). -/
def lookupGitlinkSha (superGitDir treeSha subPath : String) : IO (Option String) := do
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

def gitHasCommit (gitDir sha : String) : IO Bool := do
  if !isValidCommitHex sha then return false
  let res ← runGit #["--git-dir", gitDir, "--work-tree", gitDir, "cat-file", "-e", s!"{sha}^\{commit}"] gitDir 5000
  return res.succeeded

/-- Locate a verified local git directory containing `subSha` for submodule `(subName, subPath)`:
    1. Live checked-out submodule at `<liveRoot>/<subPath>` (non-symlink `.git`, matching toplevel,
       git dir strictly inside `superGitCommonDir` or `liveSubDir`).
    2. Local module store at `<superGitCommonDir>/modules/<subName>` (and `<superGitDir>/modules/<subName>`
       for linked worktrees), verified via non-symlink containment.
    Never accesses the network or escapes `liveRoot`/`superGitCommonDir`. -/
def findLocalSubmoduleGitDir (superGitCommonDir superGitDir liveRoot subName subPath subSha : String) :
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

def dirIsEmpty (p : System.FilePath) : IO Bool := do
  try return (← p.readDir).isEmpty
  catch _ => return false

/-- Safely clear all entries inside a verified non-symlink subdirectory `relSubDir` under `wtRoot`
    without following symlinks or deleting `wtSubDir` itself (unlocking `0555`/`0000` dirs via
    `chmodTreeNoFollow` after verifying containment). -/
def clearDirContentsSafe (wtRoot relSubDir : String) : IO Bool := do
  if !(← verifyContainedDir wtRoot relSubDir) then return false
  let subDir := System.FilePath.mk wtRoot / relSubDir
  let _ ← chmodTreeNoFollow subDir.toString
  let entries ← try subDir.readDir catch _ => return false
  for e in entries do
    match ← lstatType? e.path with
    | some .dir =>
      let _ ← chmodTreeNoFollow e.path.toString
      try IO.FS.removeDirAll e.path catch _ => return false
    | some .symlink =>
      if !(← unlinkSymlinkSafeInDir wtRoot (joinRel relSubDir e.fileName)) then
        return false
    | some _ =>
      try IO.FS.removeFile e.path catch _ => return false
    | none => pure ()
  return ← dirIsEmpty subDir

/-- Verify that an already-populated warm submodule directory matches `subSha` cleanly (zero
    tracked modifications/deletions, filters disabled, nested gitlinks ignored for recursive
    verification) and remove any stray untracked files without disturbing tracked file mtimes.
    Returns `true` iff the submodule is verified clean at `subSha`. -/
def verifyWarmSubmoduleClean (subGitDir wtSubDir subSha tmpIdxPath : String) : IO (Bool × Bool) := do
  let (filterArgs, filterEnv) ← match ← disableFilterOverrides subGitDir (isGitDir := true) with
    | .ok x    => pure x
    | .error _ => return (false, false)
  try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
  let idxEnv := filterEnv ++ #[("GIT_INDEX_FILE", tmpIdxPath)]
  let rtRes ← runGit (filterArgs ++ #["--git-dir", subGitDir, "--work-tree", wtSubDir,
                                      "read-tree", "--no-sparse-checkout", subSha])
                wtSubDir 30000 idxEnv
  if !rtRes.succeeded then
    try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
    return (false, false)
  -- Refresh the fresh index's stat cache so `diff-index` compares real file contents instead of
  -- treating zeroed stat fields from `read-tree` as dirty.
  let refRes ← runGit (filterArgs ++ #["--git-dir", subGitDir, "--work-tree", wtSubDir,
                                       "update-index", "-q", "--ignore-submodules", "--refresh"])
                 wtSubDir 30000 idxEnv
  if !refRes.succeeded then
    try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
    return (false, false)
  let diRes ← runGit (filterArgs ++ #["--git-dir", subGitDir, "--work-tree", wtSubDir,
                                      "diff-index", "--quiet", "--ignore-submodules=all", subSha])
                wtSubDir 30000 idxEnv
  if !diRes.succeeded then
    try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
    return (false, false)
  let clRes ← runGit (filterArgs ++ #["--git-dir", subGitDir, "--work-tree", wtSubDir,
                                      "clean", "-ffd"])
                wtSubDir 30000 idxEnv
  try IO.FS.removeFile ⟨tmpIdxPath⟩ catch _ => pure ()
  return (clRes.succeeded, !clRes.stdout.trimAscii.isEmpty)

/-- Populate locally available tracked git submodules into a detached worktree at their exact
    committed `160000` SHAs using a temporary `GIT_INDEX_FILE` (`read-tree` + `checkout-index`)
    with smudge/process filters, split-index, and sparse-checkout disabled, leaving the caller's
    live submodule working trees, indexes, and `.git/modules` untouched.
    When `newStampsRef?` is provided (warm reusable worktrees), unchanged stamped submodules are
    verified clean without touching mtimes (`diff-index --quiet` + `clean -ffd`), while mutated or
    SHA-changed submodules are cleared and repopulated cleanly (setting `mutatedRef?` to `true`). -/
def populateSubmodulesRec :
    Nat → String → String → String → String → String → String →
    String → Array (String × String) → Option (IO.Ref (Array (String × String))) →
    Option (IO.Ref Bool) →
    IO (Except String Unit)
  | 0, _, _, _, _, _, _, _, _, _, _ => return .ok ()
  | fuel + 1, superGitCommonDir, superGitDir, liveRoot, wtRoot, treeSha, tmpIdxPath,
    relPrefix, prevStamps, newStampsRef?, mutatedRef? => do
    let entries ← readGitmodulesEntries wtRoot
    if entries.isEmpty then return .ok ()
    for (subName, subPath) in entries do
      if !(← verifyContainedDir wtRoot subPath) then continue
      let wtSubDir := (System.FilePath.mk wtRoot / subPath).toString
      let fullSubRel := joinRel relPrefix subPath
      let some subSha ← lookupGitlinkSha superGitCommonDir treeSha subPath | continue
      let isEmpty ← dirIsEmpty ⟨wtSubDir⟩
      let some subGitDir ← findLocalSubmoduleGitDir superGitCommonDir superGitDir liveRoot subName subPath subSha | do
        -- If a warm slot previously populated this submodule and the new SHA is not locally
        -- available, clear the stale contents (failing closed on error instead of serving old code).
        if !isEmpty && newStampsRef?.isSome && prevStamps.any (·.1 == fullSubRel) then
          if let some mr := mutatedRef? then mr.set true
          if !(← clearDirContentsSafe wtRoot subPath) then
            return .error s!"failed to clear stale submodule '{subPath}' in warm worktree"
        continue
      let stampMatches :=
        newStampsRef?.isSome && !isEmpty &&
        prevStamps.any (fun (p, s) => p == fullSubRel && s == subSha)
      if stampMatches then
        let (cleanOk, cleanedAny) ← verifyWarmSubmoduleClean subGitDir wtSubDir subSha tmpIdxPath
        if cleanOk then
          if cleanedAny then
            if let some mr := mutatedRef? then mr.set true
          if let some ref := newStampsRef? then
            ref.modify (·.push (fullSubRel, subSha))
          if fuel > 0 && (← lstatType? (System.FilePath.mk wtSubDir / ".gitmodules")) == some .file then
            let nextLive :=
              if !liveRoot.isEmpty && (← verifyContainedDir liveRoot subPath) then
                (System.FilePath.mk liveRoot / subPath).toString
              else ""
            let nextGitCommon := (← resolveGitCommonDir subGitDir (isGitDir := true)).getD subGitDir
            if let .error e := ← populateSubmodulesRec fuel nextGitCommon subGitDir nextLive wtSubDir subSha tmpIdxPath fullSubRel prevStamps newStampsRef? mutatedRef? then
              return .error e
          continue
      if let some mr := mutatedRef? then mr.set true
      if !isEmpty then
        match newStampsRef? with
        | none => continue
        | some _ =>
          if !(← clearDirContentsSafe wtRoot subPath) then
            return .error s!"failed to clear stale submodule '{subPath}' in warm worktree"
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
      if let some ref := newStampsRef? then
        ref.modify (·.push (fullSubRel, subSha))
      if fuel > 0 && (← lstatType? (System.FilePath.mk wtSubDir / ".gitmodules")) == some .file then
        let nextLive :=
          if !liveRoot.isEmpty && (← verifyContainedDir liveRoot subPath) then
            (System.FilePath.mk liveRoot / subPath).toString
          else ""
        let nextGitCommon := (← resolveGitCommonDir subGitDir (isGitDir := true)).getD subGitDir
        if let .error e := ← populateSubmodulesRec fuel nextGitCommon subGitDir nextLive wtSubDir subSha tmpIdxPath fullSubRel prevStamps newStampsRef? mutatedRef? then
          return .error e
    return .ok ()

def removeWorktreeForce (repoRoot wtPath : String) (allowChmod : Bool := true) : IO Bool := do
  let r1 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  if r1.succeeded then return true
  if !allowChmod then return false
  -- Restore owner r/w/x on real directories/files without following any symlinks.
  let _ ← chmodTreeNoFollow wtPath
  let r2 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  return r2.succeeded

/-- Remove a directory safely only if `lstat` confirms it is a real directory (never following a
    symlink at `p`). -/
def removeRealDirSafe (p : System.FilePath) : IO (Except String Unit) := do
  if (← lstatType? p) != some .dir then return .ok ()
  let _ ← chmodTreeNoFollow p.toString
  if (← lstatType? p) != some .dir then return .ok ()
  try
    IO.FS.removeDirAll p
    return .ok ()
  catch e =>
    return .error s!"failed to remove directory '{p}': {e}"

/-- Metadata for a persistent warm worktree slot under `<repoRoot>/.melpomene/worktrees/`. -/
public structure CachedWorktree where
  name      : String
  path      : String
  headSha?  : Option String := none
  ready     : Bool
  sizeBytes : Nat := 0
  deriving Repr, BEq, Inhabited

public def worktreesDir (repoRoot : String) : System.FilePath :=
  System.FilePath.mk repoRoot / ".melpomene" / "worktrees"

def warmSlotNames : Array String := #["base", "cand"]

def resolveWarmWorktreesDirSafe (dir : String) :
    IO (Except String (Option (String × System.FilePath))) := do
  let rootStr ← match ← resolveRepo dir with
    | .ok (repoRoot, _) => pure repoRoot
    | .error _ =>
      let base : System.FilePath := if dir.isEmpty then ⟨"."⟩ else ⟨dir⟩
      try pure (← IO.FS.realPath base).toString catch _ => pure base.toString
  let rootReal ← try IO.FS.realPath ⟨rootStr⟩ catch _ => pure ⟨rootStr⟩
  let melDir := rootReal / ".melpomene"
  match ← lstatType? melDir with
  | none      => return .ok none
  | some .dir => pure ()
  | some _    => return .error s!"refusing to inspect '{melDir}': not a real directory"
  let wtDir := melDir / "worktrees"
  match ← lstatType? wtDir with
  | none      => return .ok none
  | some .dir =>
    let wtReal ← try IO.FS.realPath wtDir catch _ => pure wtDir
    return .ok (some (rootReal.toString, wtReal))
  | some _    => return .error s!"refusing to inspect '{wtDir}': not a real directory"

/-- Verify that `slotDir` is a live linked git worktree owned bidirectionally by `repoGitCommonDir`
    (its `git-dir` lives under `<repoGitCommonDir>/worktrees/` and `<slotGitDir>/gitdir` points
    back to `slotDir/.git`). Returns `some (headSha, slotGitDir, isDetached)`. -/
def isValidWarmWorktree (repoGitCommonDir : String) (slotDir : System.FilePath) :
    IO (Option (String × String × Bool)) := do
  if (← lstatType? slotDir) != some .dir then return none
  let slotDotGit := slotDir / ".git"
  if (← lstatType? slotDotGit) != some .file then return none
  let slotReal ← try IO.FS.realPath slotDir catch _ => return none
  let topRes ← runGit #["rev-parse", "--show-toplevel"] slotDir.toString 5000
  if !topRes.succeeded then return none
  let topStr := stripTrailingNewlines topRes.stdout
  let topReal ← try IO.FS.realPath ⟨topStr⟩ catch _ => return none
  if topReal != slotReal then return none
  let some slotCommon ← resolveGitCommonDir slotDir.toString | return none
  if slotCommon != repoGitCommonDir then return none
  let some slotGitDir ← resolveGitDir slotDir.toString | return none
  if slotGitDir == repoGitCommonDir then return none
  let wtAdminRoot := System.FilePath.mk repoGitCommonDir / "worktrees"
  if (← lstatType? wtAdminRoot) != some .dir then return none
  if (← lstatType? ⟨slotGitDir⟩) != some .dir then return none
  let wtAdminReal ← try IO.FS.realPath wtAdminRoot catch _ => return none
  let slotGitReal ← try IO.FS.realPath ⟨slotGitDir⟩ catch _ => return none
  if slotGitReal == wtAdminReal || !isPathContained wtAdminReal slotGitReal then return none
  let gitdirFile := slotGitReal / "gitdir"
  if (← lstatType? gitdirFile) != some .file then return none
  let rawBackPtr ← try IO.FS.readFile gitdirFile catch _ => return none
  let backPtrStr := stripTrailingNewlines rawBackPtr
  if backPtrStr.isEmpty then return none
  let backPath : System.FilePath :=
    if backPtrStr.startsWith "/" then ⟨backPtrStr⟩ else slotGitReal / backPtrStr
  let backReal ← try IO.FS.realPath backPath catch _ => return none
  let dotGitReal ← try IO.FS.realPath slotDotGit catch _ => return none
  if backReal != dotGitReal then return none
  let headRes ← runGit #["rev-parse", "--verify", "--quiet", "HEAD^{commit}"] slotDir.toString 5000
  if !headRes.succeeded then return none
  let sha := stripTrailingNewlines headRes.stdout
  if !isValidCommitHex sha then return none
  let symRes ← runGit #["symbolic-ref", "-q", "HEAD"] slotDir.toString 5000
  let isDetached := symRes.spawnErrno == 0 && !symRes.timedOut && symRes.exitCode == 1
  return some (sha, slotGitReal.toString, isDetached)

/-- List persistent warm worktree slots under `<repoRoot>/.melpomene/worktrees/`. -/
public def listWarmWorktreeCache (dir : String) : IO (Except String (Array CachedWorktree)) := do
  let found? ← match ← resolveWarmWorktreesDirSafe dir with
    | .ok x    => pure x
    | .error e => return .error e
  let some (rootStr, wtDir) := found? | return .ok #[]
  let repoCommon? ← resolveGitCommonDir rootStr
  let mut out : Array CachedWorktree := #[]
  for slotName in warmSlotNames do
    let slotPath := wtDir / slotName
    match ← lstatType? slotPath with
    | none => pure ()
    | some .dir =>
      let valid? ← match repoCommon? with
        | some gc => isValidWarmWorktree gc slotPath
        | none    => pure none
      let headSha? := valid?.map (·.1)
      let sz ← dirSizeBytesNoFollow slotPath
      out := out.push {
        name := slotName, path := slotPath.toString,
        headSha?, ready := headSha?.isSome, sizeBytes := sz
      }
    | some _ =>
      -- Surface stray non-directory slot entries (e.g. broken file/symlink) so users can see & clean them.
      out := out.push {
        name := slotName, path := slotPath.toString,
        headSha? := none, ready := false, sizeBytes := 0
      }
  return .ok (out.qsort (·.name < ·.name))

/-- Acquire non-blocking exclusive locks on `.base.lock` and `.cand.lock`, run `beforeClean`
    (e.g. `cleanUvVenvCache`) before mutating warm worktree slots so neither cache is partially
    cleaned on lock contention, then remove all managed warm worktree slots (`base`, `cand`) and
    their metadata files. Returns `(beforeResult, removedCount, freedBytes)`. -/
public def cleanWarmWorktreeCacheAfter (dir : String) (beforeClean : IO (Except String β)) :
    IO (Except String (β × Nat × Nat)) := do
  let found? ← match ← resolveWarmWorktreesDirSafe dir with
    | .ok x    => pure x
    | .error e => return .error e
  let some (rootStr, wtDir) := found? | do
    match ← beforeClean with
    | .ok b    => return .ok (b, 0, 0)
    | .error e => return .error e
  let baseLock := (wtDir / ".base.lock").toString
  let candLock := (wtDir / ".cand.lock").toString
  let res ← tryWithFileLock baseLock do
    tryWithFileLock candLock do
      let beforeVal ← match ← beforeClean with
        | .ok b    => pure b
        | .error e => return .error e
      let repoCommon? ← resolveGitCommonDir rootStr
      let mut removed : Nat := 0
      let mut freedBytes : Nat := 0
      for slotName in warmSlotNames do
        let slotPath := wtDir / slotName
        match ← lstatType? slotPath with
        | some .dir =>
          let sz ← dirSizeBytesNoFollow slotPath
          if repoCommon?.isSome then
            let _ ← removeWorktreeForce rootStr slotPath.toString (allowChmod := true)
          if (← lstatType? slotPath) == some .dir then
            if let .error e := ← removeRealDirSafe slotPath then
              return .error s!"failed to remove warm worktree '{slotPath}': {e}"
          removed := removed + 1
          freedBytes := freedBytes + sz
        | some .symlink =>
          if !(← unlinkSymlinkSafeInDir wtDir.toString slotName) then
            return .error s!"failed to remove stray symlink '{slotPath}'"
          removed := removed + 1
        | some _ =>
          try IO.FS.removeFile slotPath
          catch e => return .error s!"failed to remove stray entry '{slotPath}': {e}"
          removed := removed + 1
        | none => pure ()
        for sfx in [".shared", ".submodules", ".builds"] do
          let metaName := s!".{slotName}{sfx}"
          let mp := wtDir / metaName
          match ← lstatType? mp with
          | some .file =>
            try IO.FS.removeFile mp catch _ => pure ()
          | some .symlink =>
            let _ ← unlinkSymlinkSafeInDir wtDir.toString metaName
          | some .dir =>
            let _ ← removeRealDirSafe mp
          | _ => pure ()
      if repoCommon?.isSome then
        let _ ← runGit #["worktree", "prune"] rootStr 15000
      return .ok (beforeVal, removed, freedBytes)
  match res with
  | .error lockErr => return .error s!"failed to lock warm worktree cache: {lockErr}"
  | .ok none =>
    return .error "cannot clean warm worktree cache while another mel process is using warm worktrees (retry after it finishes)"
  | .ok (some (.error lockErr)) => return .error s!"failed to lock warm worktree cache: {lockErr}"
  | .ok (some (.ok none)) =>
    return .error "cannot clean warm worktree cache while another mel process is using warm worktrees (retry after it finishes)"
  | .ok (some (.ok (some inner))) => return inner

/-- Remove all persistent warm worktree slots under `<repoRoot>/.melpomene/worktrees/`, acquiring
    non-blocking exclusive locks on `.base.lock` and `.cand.lock` so active `mel` runs are never
    interrupted. Returns `(removedCount, freedBytes)`. -/
public def cleanWarmWorktreeCache (dir : String) : IO (Except String (Nat × Nat)) := do
  match ← cleanWarmWorktreeCacheAfter dir (pure (.ok ())) with
  | .ok (_, removed, freedBytes) => return .ok (removed, freedBytes)
  | .error e                     => return .error e

/-- Read NUL-delimited UTF-8 records from a regular file (lossless for any non-NUL path). -/
def readNulRecords (p : System.FilePath) : IO (Array String) := do
  if (← lstatType? p) != some .file then return #[]
  let raw ← try IO.FS.readBinFile p catch _ => return #[]
  let mut out : Array String := #[]
  let mut start : Nat := 0
  for i in 0...<raw.size do
    if raw.get! i == 0 then
      if i > start then
        if let some s := String.fromUTF8? (raw.extract start i) then
          if !s.isEmpty then out := out.push s
      start := i + 1
  if start < raw.size then
    if let some s := String.fromUTF8? (raw.extract start raw.size) then
      if !s.isEmpty then out := out.push s
  return out

/-- Atomically write NUL-delimited UTF-8 records to `dir/fileName` (or remove it when empty). -/
def writeNulRecords (dir : System.FilePath) (fileName : String) (recs : Array String) :
    IO (Except String Unit) := do
  let p := dir / fileName
  if recs.isEmpty then
    if (← lstatType? p).isSome then
      try IO.FS.removeFile p catch e => return .error s!"failed to remove '{p}': {e}"
    return .ok ()
  let mut buf := ByteArray.empty
  for r in recs do
    buf := buf ++ r.toUTF8
    buf := buf.push 0
  match ← writeFileAtomicLocked dir.toString fileName buf (overwrite := true) with
  | .ok => return .ok ()
  | .nonRegularTarget => return .error s!"refusing to write '{p}': target is not a regular file"
  | .alreadyExists => return .error s!"failed to write '{p}': already exists"
  | .ioError msg => return .error s!"failed to write '{p}': {msg}"

def readSubmoduleStamps (p : System.FilePath) : IO (Array (String × String)) := do
  let recs ← readNulRecords p
  let mut out : Array (String × String) := #[]
  for recStr in recs do
    -- Format: `<sha> <subRel>` (SHA has fixed hex chars and no spaces).
    match recStr.splitOn " " with
    | sha :: rest =>
      let subRel := String.intercalate " " rest
      if isValidCommitHex sha && !subRel.isEmpty then
        out := out.push (subRel, sha)
    | [] => pure ()
  return out

def writeSubmoduleStamps (dir : System.FilePath) (fileName : String)
    (stamps : Array (String × String)) : IO (Except String Unit) :=
  writeNulRecords dir fileName (stamps.map fun (p, s) => s!"{s} {p}")

public def warmBuildStampsFile (slotName : String) : String :=
  s!".{slotName}.builds"

/-- Read recorded build-stamp keys for a locked persistent warm worktree slot. -/
public def readWarmBuildStamps (info : WarmSlotBuildInfo) : IO (Array String) :=
  readNulRecords (System.FilePath.mk info.wtDir / warmBuildStampsFile info.slotName)

/-- Atomically write recorded build-stamp keys for a locked persistent warm worktree slot
    (refuses symlinks / non-regular targets; removes the file when `stamps` is empty). -/
public def writeWarmBuildStamps (info : WarmSlotBuildInfo) (stamps : Array String) :
    IO (Except String Unit) :=
  writeNulRecords (System.FilePath.mk info.wtDir) (warmBuildStampsFile info.slotName) stamps

def clearWarmBuildStampsFile (wtDir : System.FilePath) (slotName : String) : IO Unit := do
  let fn := warmBuildStampsFile slotName
  let p := wtDir / fn
  match ← lstatType? p with
  | some .file    => try IO.FS.removeFile p catch _ => pure ()
  | some .symlink => let _ ← unlinkSymlinkSafeInDir wtDir.toString fn
  | some .dir     => let _ ← removeRealDirSafe p
  | _             => pure ()

private def gitFnv1a64Update (h : UInt64) (bs : ByteArray) : UInt64 := Id.run do
  let mut acc := h
  for b in bs.data do
    acc := (acc ^^^ UInt64.ofNat b.toNat) * 0x100000001b3
  return acc

private def gitHashStr (h : UInt64) (s : String) : UInt64 :=
  gitFnv1a64Update (gitFnv1a64Update h s.toUTF8) "\x00".toUTF8

private def gitHexDigits : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

private def gitU64ToHex16 (v : UInt64) : String := Id.run do
  let mut out : List Char := []
  let mut cur := v
  for _ in 0...<16 do
    out := gitHexDigits[(cur &&& 0xf).toNat]! :: out
    cur := cur >>> 4
  return String.ofList out

private def hashFileForBuildStamp (fp : System.FilePath) (h : UInt64) (budgetRef : IO.Ref Nat) :
    IO (Option UInt64) := do
  let md ← try fp.symlinkMetadata catch _ => return none
  let sz := md.byteSize.toNat
  let rem ← budgetRef.get
  if sz <= 4 * 1024 * 1024 && sz <= rem then
    let bs ← try IO.FS.readBinFile fp catch _ => return none
    budgetRef.set (rem - sz)
    let h1 := gitHashStr h "F"
    return some (gitFnv1a64Update (gitFnv1a64Update h1 bs) "\x00".toUTF8)
  else
    let h1 := gitHashStr h "FM"
    let h2 := gitHashStr h1 (toString md.byteSize)
    let h3 := gitHashStr h2 (toString md.modified.sec)
    return some (gitHashStr h3 (toString md.modified.nsec))

private def hashEntryStatMeta (fp : System.FilePath) (h : UInt64) : IO (Option UInt64) := do
  let md ← try fp.symlinkMetadata catch _ => return none
  let tTag := match md.type with
    | .file    => "F"
    | .dir     => "D"
    | .symlink => "L"
    | .other   => "O"
  let h1 := gitHashStr h tTag
  let h2 := gitHashStr h1 (toString md.byteSize)
  let h3 := gitHashStr h2 (toString md.modified.sec)
  return some (gitHashStr h3 (toString md.modified.nsec))

private def hashDirEntriesMeta (dir : System.FilePath) (h0 : UInt64) (entriesRef : IO.Ref Nat) :
    IO (Option UInt64) := do
  let targetDir ← match ← lstatType? dir with
    | none          => return some (gitHashStr h0 "NONE")
    | some .dir     => pure dir
    | some .symlink =>
      let t ← try IO.FS.realPath dir catch _ => return none
      if (← lstatType? t) != some .dir then
        return some (gitHashStr (gitHashStr h0 "SL") t.toString)
      pure t
    | some _        => return some (gitHashStr h0 "NONDIR")
  let entries ← try targetDir.readDir catch _ => return none
  let sorted := entries.qsort (·.fileName < ·.fileName)
  let mut h := gitHashStr (gitHashStr h0 "DM") (toString sorted.size)
  for e in sorted do
    let rem ← entriesRef.get
    if rem == 0 then return none
    entriesRef.set (rem - 1)
    h := gitHashStr h e.fileName
    match ← hashEntryStatMeta e.path h with
    | some next => h := next
    | none      => return none
  return some h

private def hashTreeForBuildStamp : Nat → System.FilePath → UInt64 → IO.Ref Nat → IO.Ref Nat → IO (Option UInt64)
  | 0, _, _, _, _ => return none
  | d + 1, cur, acc0, entriesRef, budgetRef => do
    let remEntries ← entriesRef.get
    if remEntries == 0 then return none
    entriesRef.set (remEntries - 1)
    match ← lstatType? cur with
    | some .file => hashFileForBuildStamp cur acc0 budgetRef
    | some .symlink =>
      let target ← try IO.FS.realPath cur catch _ => return none
      let acc1 := gitHashStr (gitHashStr acc0 "L") target.toString
      match ← lstatType? target with
      | some .file => hashFileForBuildStamp target acc1 budgetRef
      | _          => return some acc1
    | some .dir =>
      let entries ← try cur.readDir catch _ => return none
      let sorted := entries.qsort (·.fileName < ·.fileName)
      let mut acc := gitHashStr (gitHashStr acc0 "D") (toString sorted.size)
      for e in sorted do
        acc := gitHashStr acc e.fileName
        match ← hashTreeForBuildStamp d e.path acc entriesRef budgetRef with
        | some next => acc := next
        | none      => return none
      return some acc
    | _ => return none

/-- Deterministic fingerprint of `shareCaches` and all paths materialized into a warm worktree
    slot (`share_paths`, `.lake/packages`, `.venv`). Returns `none` (failing closed so `build_cmd`
    re-runs) if any shared entry hits a stat/read error or exceeds the traversal budget. -/
def fingerprintWarmSlotShares (slotDir : System.FilePath) (shareCaches : Bool)
    (sharedPaths : Array String) : IO (Option String) := do
  let mut h : UInt64 := 0xcbf29ce484222325
  h := gitHashStr h "mel-warm-share-v2"
  h := gitHashStr h (if shareCaches then "1" else "0")
  let sorted := sharedPaths.qsort (· < ·)
  let mut dedup : Array String := Array.emptyWithCapacity sorted.size
  for rel in sorted do
    if !dedup.contains rel then dedup := dedup.push rel
  h := gitHashStr h (toString dedup.size)
  let entriesRef ← IO.mkRef (4096 : Nat)
  let budgetRef ← IO.mkRef (16 * 1024 * 1024 : Nat)
  for rel in dedup do
    h := gitHashStr h rel
    let p := slotDir / rel
    if rel == ".lake/packages" || rel.endsWith "/.lake/packages" then
      h := gitHashStr h "LAKE"
      let pkgDir ← match ← lstatType? p with
        | some .dir =>
          h := gitHashStr h "D"
          pure p
        | some .symlink =>
          let target ← try IO.FS.realPath p catch _ => return none
          h := gitHashStr (gitHashStr h "L") target.toString
          pure target
        | _ => return none
      let projDir := (p.parent.bind (·.parent)).getD slotDir
      let mf := projDir / "lake-manifest.json"
      if (← lstatType? mf) == some .file then
        match ← hashFileForBuildStamp mf h budgetRef with
        | some next => h := next
        | none      => return none
      else
        h := gitHashStr h "NOMF"
      -- Include shallow package directory metadata so in-place path-dep edits invalidate stamps.
      match ← hashDirEntriesMeta pkgDir h entriesRef with
      | some next => h := next
      | none      => return none
      if (← lstatType? pkgDir) == some .dir then
        let pkgEntries ← try pkgDir.readDir catch _ => return none
        for pe in pkgEntries.qsort (·.fileName < ·.fileName) do
          if (← lstatType? pe.path) == some .dir then
            for marker in ["lakefile.toml", "lakefile.lean", "lean-toolchain", ".lake/build"] do
              let mp := pe.path / marker
              if (← lstatType? mp).isSome then
                h := gitHashStr (gitHashStr h pe.fileName) marker
                match ← hashEntryStatMeta mp h with
                | some next => h := next
                | none      => return none
    else if rel == ".venv" || rel.endsWith "/.venv" then
      h := gitHashStr h "VENV"
      let venvDir ← match ← lstatType? p with
        | some .dir =>
          h := gitHashStr h "D"
          pure p
        | some .symlink =>
          let target ← try IO.FS.realPath p catch _ => return none
          h := gitHashStr (gitHashStr h "L") target.toString
          pure target
        | _ => return none
      let cfg := venvDir / "pyvenv.cfg"
      if (← lstatType? cfg) == some .file then
        match ← hashFileForBuildStamp cfg h budgetRef with
        | some next => h := next
        | none      => return none
      else
        h := gitHashStr h "NOCFG"
      -- Include shallow bin/ and site-packages/ entry metadata so in-place installs invalidate stamps.
      match ← hashDirEntriesMeta (venvDir / "bin") h entriesRef with
      | some next => h := next
      | none      => return none
      let libDir := venvDir / "lib"
      if (← lstatType? libDir) == some .dir then
        let libEntries ← try libDir.readDir catch _ => return none
        for le in libEntries.qsort (·.fileName < ·.fileName) do
          if le.fileName.startsWith "python" || le.fileName.startsWith "pypy" then
            h := gitHashStr h le.fileName
            match ← hashDirEntriesMeta (le.path / "site-packages") h entriesRef with
            | some next => h := next
            | none      => return none
    else
      -- Explicit `share_paths` entry: follow a top-level fallback symlink once so edits to the
      -- live target invalidate the stamp, then walk boundedly (hashing inner file symlinks' targets).
      match ← lstatType? p with
      | some .symlink =>
        let target ← try IO.FS.realPath p catch _ => return none
        h := gitHashStr (gitHashStr h "TL") target.toString
        match ← hashTreeForBuildStamp 16 target h entriesRef budgetRef with
        | some next => h := next
        | none      => return none
      | some .file | some .dir =>
        match ← hashTreeForBuildStamp 16 p h entriesRef budgetRef with
        | some next => h := next
        | none      => return none
      | _ => return none
  return some (gitU64ToHex16 h)

def unlockDirOwnerRwx (d : System.FilePath) : IO Unit := do
  if (← lstatType? d) != some .dir then return
  try
    IO.setAccessRights d {
      user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }
      other := { read := true, execution := true }
    }
  catch _ => pure ()

/-- Best-effort `rmdir` upward along verified non-symlink `parentSegs` inside `slotDir`
    (only removes completely empty directories; leaves non-empty dirs like `.lake` with `.lake/build` intact). -/
def pruneEmptyParentsInside (slotDir : System.FilePath) (slotReal : System.FilePath)
    (parentSegs : List String) : IO Unit := do
  let mut depth := parentSegs.length
  while depth > 0 do
    let subSegs := parentSegs.take depth
    let mut cur := slotDir
    let mut ok := true
    for seg in subSegs do
      cur := cur / seg
      if (← lstatType? cur) != some .dir then ok := false; break
    if !ok then break
    let curReal ← try IO.FS.realPath cur catch _ => break
    if curReal == slotReal || !isPathContained slotReal curReal then break
    let removed ← try
      IO.FS.removeDir cur
      pure true
    catch _ =>
      pure false
    if !removed then break
    depth := depth - 1

/-- `lstat` that distinguishes genuine absence (`ENOENT` -> `.ok none`) from permission or I/O
    errors (`.error err`), so `0000` unsearchable parent dirs are never mistaken for absent files. -/
def lstatTypeChecked (p : System.FilePath) : IO (Except IO.Error (Option IO.FS.FileType)) := do
  match ← p.symlinkMetadata.toBaseIO with
  | .ok md                         => return .ok (some md.type)
  | .error (.noFileOrDirectory ..) => return .ok none
  | .error err                     => return .error err

/-- Remove previously materialized shared paths recorded in `metaPath` inside `slotDir` without
    touching git-tracked files, following symlinks, or removing build caches.
    Returns `(allClean, unsafeSymlink)`: fails closed on `git ls-files` errors/timeouts and
    `EACCES` (never conflating `EACCES` with `ENOENT`), unlocks verified `0000`/`0555` parent dirs
    inside `slotDir`, prunes empty parent dirs, and only removes `metaPath` when every non-tracked
    shared path is confirmed absent (`ENOENT`). -/
def cleanRecordedSharedPaths (wtDir : System.FilePath) (metaFile : String)
    (slotDir : System.FilePath) : IO (Bool × Bool) := do
  let metaPath := wtDir / metaFile
  let paths ← readNulRecords metaPath
  if paths.isEmpty then
    if (← lstatType? metaPath) == some .file then
      try IO.FS.removeFile metaPath catch _ => pure ()
    return (true, false)
  let slotReal ← try IO.FS.realPath slotDir catch _ => return (false, false)
  let mut remaining : Array String := #[]
  let mut allOk := true
  let mut unsafeSymlink := false
  for rel in paths do
    let some segs := splitRelComponents rel | continue
    if segs.isEmpty || segs.contains ".git" then continue
    -- Fail closed: use `--literal-pathspecs`; only treat clean exit code 1 as untracked.
    let lsRes ← runGit #["--literal-pathspecs", "ls-files", "--error-unmatch", "--", rel] slotDir.toString 10000
    if lsRes.succeeded then
      continue
    if !(lsRes.spawnErrno == 0 && !lsRes.timedOut && lsRes.exitCode == 1) then
      allOk := false
      remaining := remaining.push rel
      continue
    let parentSegs := segs.dropLast
    let mut cur := slotDir
    let mut curReal := slotReal
    let mut parentsOk := true
    for seg in parentSegs do
      let next := cur / seg
      let st1 ← lstatTypeChecked next
      let st ← match st1 with
        | .error (.permissionDenied ..) =>
          if curReal != slotReal && isPathContained slotReal curReal then
            unlockDirOwnerRwx cur
            lstatTypeChecked next
          else pure st1
        | other => pure other
      match st with
      | .ok (some .dir) =>
        let nextReal? ← try pure (some (← IO.FS.realPath next)) catch _ => pure none
        match nextReal? with
        | some nr =>
          if !isPathContained slotReal nr then
            parentsOk := false; allOk := false; remaining := remaining.push rel; break
          cur := next
          curReal := nr
        | none =>
          parentsOk := false; allOk := false; unsafeSymlink := true; remaining := remaining.push rel; break
      | .ok none =>
        parentsOk := false; break
      | .ok (some _) =>
        parentsOk := false; allOk := false; remaining := remaining.push rel; break
      | .error _ =>
        parentsOk := false; allOk := false; unsafeSymlink := true; remaining := remaining.push rel; break
    if !parentsOk then continue
    let target := slotDir / rel
    let tSt1 ← lstatTypeChecked target
    let tSt ← match tSt1 with
      | .error (.permissionDenied ..) =>
        if curReal != slotReal && isPathContained slotReal curReal then
          unlockDirOwnerRwx cur
          lstatTypeChecked target
        else pure tSt1
      | other => pure other
    match tSt with
    | .ok none =>
      pruneEmptyParentsInside slotDir slotReal parentSegs
      continue
    | .error _ =>
      allOk := false
      unsafeSymlink := true
      remaining := remaining.push rel
      continue
    | .ok (some .symlink) =>
      if !(← unlinkSymlinkSafeInDir slotDir.toString rel) then
        unsafeSymlink := true
    | .ok (some .file) =>
      try IO.FS.removeFile target
      catch _ =>
        if curReal != slotReal then unlockDirOwnerRwx cur
        try IO.FS.removeFile target catch _ => pure ()
    | .ok (some .dir) =>
      if curReal != slotReal then unlockDirOwnerRwx cur
      let _ ← removeRealDirSafe target
    | .ok (some _) => pure ()
    match ← lstatTypeChecked target with
    | .ok none =>
      pruneEmptyParentsInside slotDir slotReal parentSegs
    | .ok (some .symlink) =>
      allOk := false
      unsafeSymlink := true
      remaining := remaining.push rel
    | .ok (some _) =>
      allOk := false
      remaining := remaining.push rel
    | .error _ =>
      allOk := false
      unsafeSymlink := true
      remaining := remaining.push rel
  if allOk then
    try IO.FS.removeFile metaPath catch _ => pure ()
  else
    let _ ← writeNulRecords wtDir metaFile remaining
  return (allOk, unsafeSymlink)

def ensureWarmWorktreesDir (repoRoot : String) : IO (Except String System.FilePath) := do
  let melDir := System.FilePath.mk repoRoot / ".melpomene"
  if let .error e := ← ensureDirRaceSafe melDir then return .error e
  let giPath := melDir / ".gitignore"
  if (← lstatType? giPath).isNone then
    let _ ← writeFileAtomicLocked melDir.toString ".gitignore" "*\n".toUTF8 (overwrite := false)
  let wtDir := melDir / "worktrees"
  if let .error e := ← ensureDirRaceSafe wtDir then return .error e
  let wtReal ← try IO.FS.realPath wtDir catch _ => pure wtDir
  return .ok wtReal

/-- Try acquiring a non-blocking exclusive lock on `lockPath` when `want = true`. If `want = false`
    or another process already holds the slot lock, runs `k false` so the caller transparently falls
    back to an isolated ephemeral worktree. -/
def withOptSlotLock (lockPath : String) (want : Bool) (k : Bool → IO α) : IO α := do
  if !want then return ← k false
  match ← tryWithFileLock lockPath (k true) with
  | .ok (some r) => return r
  | .ok none     => return ← k false
  | .error err   =>
    IO.eprintln s!"warning: failed to lock warm worktree slot '{lockPath}' ({err}); falling back to ephemeral worktree"
    return ← k false

/-- Clear stale git lockfiles (`index.lock`, `HEAD.lock`) inside a verified worktree admin dir
    when holding the exclusive slot lock. -/
def clearStaleWorktreeLocks (slotGitDir : String) : IO Unit := do
  for nm in ["index.lock", "HEAD.lock"] do
    let lp := System.FilePath.mk slotGitDir / nm
    if (← lstatType? lp) == some .file then
      try IO.FS.removeFile lp catch _ => pure ()

/-- Run `action` with working directories prepared for `baseRef` and `candRef`.
    `"WORKTREE"` points directly at the live working tree; any other ref is checked out in a
    detached git worktree. When `warmWorktrees = false` (default), temporary worktrees are created
    under `IO.FS.withTempDir` and unconditionally removed in `finally`. When `warmWorktrees = true`,
    per-slot worktrees under `<repoRoot>/.melpomene/worktrees/{base,cand}` are locked with
    non-blocking `flock` and reused across runs so gitignored incremental build artifacts (`target/`,
    `build/`, `.lake/build/`) persist (falling back to ephemeral worktrees if a slot is busy). -/
public def withGitRefPair (baseRef candRef : String) (dir : String := ".")
    (action : GitRefPair → IO (Except String α)) (shareCaches : Bool := true)
    (sharePaths : List String := []) (warmWorktrees : Bool := false) : IO (Except String α) := do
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
  let warmDir? ←
    if warmWorktrees then
      match ← ensureWarmWorktreesDir repoRoot with
      | .ok d    => pure (some d)
      | .error e => return .error e
    else pure none
  let baseLockPath := match warmDir? with | some d => (d / ".base.lock").toString | none => ""
  let candLockPath := match warmDir? with | some d => (d / ".cand.lock").toString | none => ""
  withOptSlotLock baseLockPath (warmDir?.isSome && baseSha?.isSome) fun baseWarm =>
  withOptSlotLock candLockPath (warmDir?.isSome && candSha?.isSome) fun candWarm => do
  let needPruneRef ← IO.mkRef false
  let actionResRef ← IO.mkRef (none : Option (Except String α))
  try
    let outerRes ← try
      IO.FS.withTempDir fun rawTmpDir => do
        -- Canonicalize temp dir path so macOS `/var -> /private/var` symlinks match git's worktree record.
        let tmpDir ← IO.FS.realPath rawTmpDir
        let createdEphemeralWtsRef ← IO.mkRef (#[] : Array String)
        let createdLinksRef ← IO.mkRef (#[] : Array (String × String))
        let repoGitDirsRef ← IO.mkRef (none : Option (String × String))
        let getRepoGitDirs : IO (Option (String × String)) := do
          match ← repoGitDirsRef.get with
          | some cached => return some cached
          | none =>
            match ← resolveGitCommonDir repoRoot, ← resolveGitDir repoRoot with
            | some gc, some gd =>
              repoGitDirsRef.set (some (gc, gd))
              return some (gc, gd)
            | some gc, none =>
              repoGitDirsRef.set (some (gc, gc))
              return some (gc, gc)
            | none, _ => return none
        let (wtFilterArgs, wtFilterEnv) ← match ← disableFilterOverrides repoRoot (isGitDir := false) with
          | .ok x    => pure x
          | .error e => return .error e
        try
          let shareIntoWorktree (wtPath : String)
              (preRecord? : Option (String → IO (Except String Unit))) : IO (Except String Unit) := do
            if !shareCaches then return .ok ()
            let handlePlaced (res : Except String (Option (String × Bool))) : IO (Except String Unit) := do
              match res with
              | .error e => return .error e
              | .ok (some (relPath, true)) =>
                createdLinksRef.modify (·.push (wtPath, relPath))
                return .ok ()
              | .ok _ => return .ok ()
            let shareInto (liveDir wtDir pfx : String) : IO (Except String Unit) := do
              if let .error e := ← handlePlaced (← linkLakePackagesIfCompatible wtPath liveDir wtDir pfx preRecord?) then
                return .error e
              if let .error e := ← handlePlaced (← linkPythonVenvIfCompatible wtPath liveDir wtDir pfx preRecord?) then
                return .error e
              for sp in sharePaths do
                if let .error e := ← handlePlaced (← shareExtraPathIfPresent wtPath liveDir wtDir pfx sp preRecord?) then
                  return .error e
              return .ok ()
            if let .error e := ← shareInto repoRoot wtPath "" then return .error e
            let wtSub := joinSubdir wtPath relPrefix
            if wtSub != wtPath && (← verifyContainedDir wtPath relPrefix) then
              if let .error e := ← shareInto liveCwd wtSub relPrefix then return .error e
            return .ok ()

          let prepareSlot (slot refLabel sha : String) (useWarm : Bool) :
              IO (Except String (String × Option WarmSlotBuildInfo × Array (String × String))) := do
            if !useWarm then
              let wtPath := (tmpDir / slot).toString
              -- Register before `worktree add` so partial checkout/timeout failures still get removed and pruned.
              createdEphemeralWtsRef.modify (·.push wtPath)
              let addRes ← runGit (wtFilterArgs ++ #["worktree", "add", "--detach", "--", wtPath, sha])
                             repoRoot 60000 wtFilterEnv
              if !addRes.succeeded then
                needPruneRef.set true
                return .error s!"failed to create git worktree for '{sha.take 7}': {addRes.errSummary}"
              let mut curSubStamps : Array (String × String) := #[]
              if (← lstatType? (System.FilePath.mk wtPath / ".gitmodules")) == some .file then
                if let some (gitCommon, gitDir) ← getRepoGitDirs then
                  let newStampsRef ← IO.mkRef (#[] : Array (String × String))
                  let tmpIdxPath := (tmpDir / s!"sub_{slot}.index").toString
                  if let .error e := ← populateSubmodulesRec 8 gitCommon gitDir repoRoot wtPath sha tmpIdxPath "" #[] (some newStampsRef) none then
                    return .error e
                  curSubStamps ← newStampsRef.get
              if !(← verifyContainedDir wtPath relPrefix) then
                return .error s!"directory '{relPrefix}' does not exist (or escapes worktree via symlink) in {slot} ref '{refLabel}'"
              if let .error e := ← shareIntoWorktree wtPath none then
                return .error e
              return .ok (wtPath, none, curSubStamps)
            else
              let some wtDir := warmDir? | return .error "internal error: missing warm worktrees directory"
              let slotDir := wtDir / slot
              -- Refuse symlinks / regular files at `slotDir` before any directory operation.
              match ← lstatType? slotDir with
              | none | some .dir => pure ()
              | some _ =>
                return .error s!"refusing to use warm worktree slot '{slotDir}': not a real directory"
              let sharedFile := s!".{slot}.shared"
              let subFile := s!".{slot}.submodules"
              let sharedMeta := wtDir / sharedFile
              let subMeta := wtDir / subFile
              let repoCommon? := (← getRepoGitDirs).map Prod.fst
              let mut reused := false
              let mut prevSubStamps : Array (String × String) := #[]
              let mut invalidateBuilds := false
              let valid? ← match repoCommon? with
                | some gc => isValidWarmWorktree gc slotDir
                | none    => pure none
              if let some (curHead, slotGitDir, isDetached) := valid? then
                let (sharedCleanOk, unsafeSym) ← cleanRecordedSharedPaths wtDir sharedFile slotDir
                if unsafeSym then
                  return .error s!"refusing to reuse warm worktree '{slotDir}': failed to safely unlink shared symlink"
                prevSubStamps ← readSubmoduleStamps subMeta
                -- Invalidate submodule stamp before mutating the slot so SIGKILL never leaves stale stamps.
                try IO.FS.removeFile subMeta catch _ => pure ()
                if sharedCleanOk then
                  let cleanedUntrackedRef ← IO.mkRef false
                  let didCheckoutRef ← IO.mkRef false
                  let runCleanCheckout (needCheckout : Bool) : IO Bool := do
                    if needCheckout then
                      didCheckoutRef.set true
                      clearWarmBuildStampsFile wtDir slot
                      -- Clear any previously populated top-level submodule that is no longer a 160000
                      -- gitlink in `sha` so replacing a submodule with a file/dir does not evict
                      -- build caches. Skip entries nested under another stamped submodule (those
                      -- belong to the outer submodule's tree, not the superproject tree `sha`).
                      if let some gc := repoCommon? then
                        for (subRel, _) in prevSubStamps do
                          if prevSubStamps.any (fun (p, _) => p != subRel && subRel.startsWith (p ++ "/")) then
                            continue
                          if (← lookupGitlinkSha gc sha subRel).isNone then
                            if ← clearDirContentsSafe slotDir.toString subRel then
                              let p := slotDir / subRel
                              try IO.FS.removeDir p catch _ => pure ()
                      let clPre ← runGit #["clean", "-ffd"] slotDir.toString 30000
                      if !clPre.succeeded then return false
                      let coRes ← runGit (wtFilterArgs ++ #["checkout", "--detach", "--force", sha])
                                    slotDir.toString 60000 wtFilterEnv
                      if !coRes.succeeded then return false
                      let clPost ← runGit #["clean", "-ffd"] slotDir.toString 30000
                      return clPost.succeeded
                    else
                      let clRes ← runGit #["clean", "-ffd"] slotDir.toString 30000
                      if !clRes.succeeded then return false
                      if !clRes.stdout.trimAscii.isEmpty then
                        cleanedUntrackedRef.set true
                      return true
                  let stRes ← if curHead == sha && isDetached then
                      runGit (wtFilterArgs ++ #["status", "--porcelain", "--untracked-files=no"])
                        slotDir.toString 10000 wtFilterEnv
                    else pure { status := .exited 1, timedOut := false, wallNs := 0,
                                stdoutTruncated := false, stderrTruncated := false,
                                stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty }
                  let needCheckout := !(curHead == sha && isDetached && stRes.succeeded && stRes.stdout.isEmpty)
                  if ← runCleanCheckout needCheckout then
                    reused := true
                    if (← didCheckoutRef.get) || (← cleanedUntrackedRef.get) then
                      invalidateBuilds := true
                  else
                    -- Recover from read-only build artifacts (`0555`) or stale SIGKILL `index.lock`
                    -- without evicting incremental build caches (safe: `sharedCleanOk` verified no symlinks).
                    clearStaleWorktreeLocks slotGitDir
                    let _ ← chmodTreeNoFollow slotDir.toString
                    if ← runCleanCheckout true then
                      reused := true
                      invalidateBuilds := true
              if !reused then
                invalidateBuilds := true
                prevSubStamps := #[]
                clearWarmBuildStampsFile wtDir slot
                if (← lstatType? slotDir) == some .dir then
                  let _ ← removeWorktreeForce repoRoot slotDir.toString (allowChmod := true)
                  if (← lstatType? slotDir) == some .dir then
                    if let .error e := ← removeRealDirSafe slotDir then
                      return .error s!"failed to clear stale warm worktree '{slotDir}': {e}"
                  let _ ← runGit #["worktree", "prune"] repoRoot 15000
                try IO.FS.removeFile sharedMeta catch _ => pure ()
                try IO.FS.removeFile subMeta catch _ => pure ()
                let addRes ← runGit (wtFilterArgs ++ #["worktree", "add", "--detach", "--", slotDir.toString, sha])
                               repoRoot 60000 wtFilterEnv
                if !addRes.succeeded then
                  if (← lstatType? slotDir) == some .dir then
                    let _ ← removeWorktreeForce repoRoot slotDir.toString (allowChmod := true)
                    let _ ← removeRealDirSafe slotDir
                  needPruneRef.set true
                  return .error s!"failed to create warm git worktree for '{sha.take 7}': {addRes.errSummary}"
              let wtPath := slotDir.toString
              let mut curSubStamps : Array (String × String) := #[]
              let subMutatedRef ← IO.mkRef false
              if (← lstatType? (slotDir / ".gitmodules")) == some .file then
                if let some (gitCommon, gitDir) ← getRepoGitDirs then
                  let newStampsRef ← IO.mkRef (#[] : Array (String × String))
                  let tmpIdxPath := (tmpDir / s!"sub_{slot}.index").toString
                  if let .error e := ← populateSubmodulesRec 8 gitCommon gitDir repoRoot wtPath sha tmpIdxPath "" prevSubStamps (some newStampsRef) (some subMutatedRef) then
                    return .error e
                  curSubStamps ← newStampsRef.get
                  if let .error e := ← writeSubmoduleStamps wtDir subFile curSubStamps then
                    return .error e
              else
                try IO.FS.removeFile subMeta catch _ => pure ()
              if (← subMutatedRef.get) || curSubStamps != prevSubStamps then
                invalidateBuilds := true
              if invalidateBuilds then
                clearWarmBuildStampsFile wtDir slot
              -- Validate `relPrefix` containment BEFORE `shareIntoWorktree` so `share_paths`
              -- can never fabricate a missing subdirectory in `baseRef`/`candRef`.
              if !(← verifyContainedDir wtPath relPrefix) then
                return .error s!"directory '{relPrefix}' does not exist (or escapes worktree via symlink) in {slot} ref '{refLabel}'"
              let warmSharedRef ← IO.mkRef (#[] : Array String)
              let preRecord (relTarget : String) : IO (Except String Unit) := do
                let cur ← warmSharedRef.get
                if cur.contains relTarget then return .ok ()
                let next := cur.push relTarget
                if let .error e := ← writeNulRecords wtDir sharedFile next then
                  return .error e
                warmSharedRef.set next
                return .ok ()
              if let .error e := ← shareIntoWorktree wtPath (some preRecord) then
                return .error e
              let warmInfo? : Option WarmSlotBuildInfo ←
                match ← fingerprintWarmSlotShares slotDir shareCaches (← warmSharedRef.get) with
                | some shareFp =>
                  pure (some {
                    wtDir := wtDir.toString, slotName := slot, sha,
                    shareFingerprint := shareFp, submoduleStamps := curSubStamps
                  })
                | none =>
                  clearWarmBuildStampsFile wtDir slot
                  pure none
              return .ok (wtPath, warmInfo?, curSubStamps)

          let (baseRoot, baseWarmSlot?, baseSubmoduleStamps) ← match baseSha? with
            | none => pure (repoRoot, none, #[])
            | some sha =>
              match ← prepareSlot "base" baseRef sha baseWarm with
              | .ok wt   => pure wt
              | .error e => return .error e
          let (candRoot, candWarmSlot?, candSubmoduleStamps) ← match candSha? with
            | none => pure (repoRoot, none, #[])
            | some sha =>
              match ← prepareSlot "cand" candRef sha candWarm with
              | .ok wt   => pure wt
              | .error e => return .error e
          let baseCwd := joinSubdir baseRoot relPrefix
          let candCwd := joinSubdir candRoot relPrefix
          if baseSha?.isNone && !(← (System.FilePath.mk baseCwd).isDir) then
            return .error s!"directory '{relPrefix}' does not exist in baseline ref '{baseRef}'"
          if candSha?.isNone && !(← (System.FilePath.mk candCwd).isDir) then
            return .error s!"directory '{relPrefix}' does not exist in candidate ref '{candRef}'"
          let res ← action {
            baseRef, candRef, baseSha?, candSha?, baseRoot, candRoot, baseCwd, candCwd,
            liveRoot := repoRoot, baseWarmSlot?, candWarmSlot?, baseSubmoduleStamps, candSubmoduleStamps
          }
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
          for wt in ← createdEphemeralWtsRef.get do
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
