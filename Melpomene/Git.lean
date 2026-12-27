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

/-- Run `git` with `fsmonitor` and recursive submodules disabled so ephemeral worktrees never
    spawn background monitor daemons or pull submodules during benchmarking. -/
private def runGit (args : Array String) (cwd : String) (timeoutMs : Nat := 15000) : IO ExecResult :=
  execTimed (#["git", "-c", "core.fsmonitor=false", "-c", "submodule.recurse=false"] ++ args) cwd timeoutMs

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

/-- Symlink `<wtProject>/.lake/packages` to `<liveProject>/.lake/packages` when `lake-manifest.json`,
    `lean-toolchain`, and `lakefile.{lean,toml}` match identically, sharing precompiled package
    builds read-write so `lake build` works offline without re-fetching dependencies. -/
private def linkLakePackagesIfCompatible (liveProject wtProject : String) : IO (Option String) := do
  let repoPkgs := System.FilePath.mk liveProject / ".lake" / "packages"
  let wtLake := System.FilePath.mk wtProject / ".lake"
  let wtPkgs := wtLake / "packages"
  if !(← repoPkgs.isDir) then return none
  -- Reject if `wtProject` is inside `repoPkgs` (e.g. `TMPDIR` inside `.lake/packages`), avoiding cycles.
  let repoPkgsReal ← try IO.FS.realPath repoPkgs catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if wtReal == repoPkgsReal || wtReal.toString.startsWith (repoPkgsReal.toString ++ "/") then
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
    IO.FS.createDirAll wtLake
    let r ← execTimed #["ln", "-s", "--", repoPkgsReal.toString, wtPkgs.toString] "" 5000
    if r.succeeded then
      return some wtPkgs.toString
    if (← lstatType? wtPkgs) == some .symlink then
      try IO.FS.removeFile wtPkgs catch _ => pure ()
    return none
  catch _ =>
    return none

/-- Symlink `<wtProject>/.venv` to `<liveProject>/.venv` when at least one Python manifest exists
    and all standard manifests/lockfiles match identically, so `.venv/bin/python` works offline
    inside detached worktrees without reinstalling dependencies. -/
private def linkPythonVenvIfCompatible (liveProject wtProject : String) : IO (Option String) := do
  let repoVenv := System.FilePath.mk liveProject / ".venv"
  let wtVenv := System.FilePath.mk wtProject / ".venv"
  if !(← repoVenv.isDir) then return none
  let repoVenvReal ← try IO.FS.realPath repoVenv catch _ => return none
  let wtReal ← try IO.FS.realPath ⟨wtProject⟩ catch _ => return none
  if repoVenvReal.toString == "/" || wtReal == repoVenvReal ||
     wtReal.toString.startsWith (repoVenvReal.toString ++ "/") then
    return none
  if (← lstatType? wtVenv).isSome then return none
  let manifests := [
    "pyproject.toml", "uv.lock", "requirements.txt", "setup.py", "setup.cfg",
    "poetry.lock", "pdm.lock", "Pipfile.lock", ".python-version"
  ]
  let mut hasAnyManifest := false
  for mf in manifests do
    let a := System.FilePath.mk liveProject / mf
    let b := System.FilePath.mk wtProject / mf
    if ← a.pathExists then hasAnyManifest := true
    if !(← optFilesEqual a b) then return none
  if !hasAnyManifest then return none
  try
    let r ← execTimed #["ln", "-s", "--", repoVenvReal.toString, wtVenv.toString] "" 5000
    if r.succeeded then
      return some wtVenv.toString
    if (← lstatType? wtVenv) == some .symlink then
      try IO.FS.removeFile wtVenv catch _ => pure ()
    return none
  catch _ =>
    return none

/-- Build a `PYTHONPATH` override prepending `wtCwd` (and a PEP-517 `src/` directory without
    `__init__.py` when present, plus `wtRoot` when nested) ahead of site-packages so editable
    `.pth` files inside a shared `.venv` resolve imports from the target worktree. -/
def pythonWorktreeEnv (wtRoot wtCwd : String) : IO (Array (String × String)) := do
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
  let existing := (← IO.getEnv "PYTHONPATH").getD ""
  let parts := dirs.toList ++ (if existing.isEmpty then [] else [existing])
  return #[("PYTHONPATH", String.intercalate ":" parts)]

private def unlinkSymlinkSafe (wtRoot linkPath : String) : IO Bool := do
  let lp : System.FilePath := ⟨linkPath⟩
  -- Ensure parent dirs are owner-writable/traversable (non-recursively) before unlinking.
  let _ ← execTimed #["chmod", "u+rwx", "--", wtRoot] "" 5000
  if let some parent := lp.parent then
    let _ ← execTimed #["chmod", "u+rwx", "--", parent.toString] "" 5000
  match ← lstatType? lp with
  | none => return true
  | some .symlink =>
    try
      IO.FS.removeFile lp
      return (← lstatType? lp).isNone
    catch _ =>
      return false
  | some _ => return false

private def removeWorktreeForce (repoRoot wtPath : String) (allowChmod : Bool := true) : IO Bool := do
  let r1 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  if r1.succeeded then return true
  if !allowChmod then return false
  -- Restore owner r/w/x on directories (`u+rwX`) so read-only build artifacts (`0444`/`0000`) can be removed.
  let _ ← execTimed #["chmod", "-R", "u+rwX", "--", wtPath] "" 30000
  let r2 ← runGit #["worktree", "remove", "--force", "--force", "--", wtPath] repoRoot 30000
  return r2.succeeded

/-- Run `action` with working directories prepared for `baseRef` and `candRef`.
    `"WORKTREE"` points directly at the live working tree; any other ref is checked out in a
    temporary detached git worktree and removed before returning. -/
def withGitRefPair (baseRef candRef : String) (dir : String := ".")
    (action : GitRefPair → IO (Except String α)) : IO (Except String α) := do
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
                      baseRoot := repoRoot, candRoot := repoRoot, baseCwd := liveCwd, candCwd := liveCwd }
  let needPruneRef ← IO.mkRef false
  let actionResRef ← IO.mkRef (none : Option (Except String α))
  try
    let outerRes ← try
      IO.FS.withTempDir fun rawTmpDir => do
        -- Canonicalize temp dir path so macOS `/var -> /private/var` symlinks match git's worktree record.
        let tmpDir ← IO.FS.realPath rawTmpDir
        let createdWtsRef ← IO.mkRef (#[] : Array String)
        let createdLinksRef ← IO.mkRef (#[] : Array (String × String))
        try
          let addDetached (slot sha : String) : IO (Except String String) := do
            let wtPath := (tmpDir / slot).toString
            -- Register before `worktree add` so partial checkout/timeout failures still get removed and pruned.
            createdWtsRef.modify (·.push wtPath)
            let addRes ← runGit #["worktree", "add", "--detach", "--", wtPath, sha] repoRoot 60000
            if !addRes.succeeded then
              needPruneRef.set true
              return .error s!"failed to create git worktree for '{sha.take 7}': {addRes.errSummary}"
            if let some linkPath ← linkLakePackagesIfCompatible repoRoot wtPath then
              createdLinksRef.modify (·.push (wtPath, linkPath))
            if let some venvLink ← linkPythonVenvIfCompatible repoRoot wtPath then
              createdLinksRef.modify (·.push (wtPath, venvLink))
            let wtSub := joinSubdir wtPath relPrefix
            if wtSub != wtPath && (← lstatType? ⟨wtSub⟩) == some .dir then
              if let some subLink ← linkLakePackagesIfCompatible liveCwd wtSub then
                createdLinksRef.modify (·.push (wtPath, subLink))
              if let some subVenv ← linkPythonVenvIfCompatible liveCwd wtSub then
                createdLinksRef.modify (·.push (wtPath, subVenv))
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
          if !(← (System.FilePath.mk baseCwd).isDir) then
            return .error s!"directory '{relPrefix}' does not exist in baseline ref '{baseRef}'"
          if !(← (System.FilePath.mk candCwd).isDir) then
            return .error s!"directory '{relPrefix}' does not exist in candidate ref '{candRef}'"
          let res ← action { baseRef, candRef, baseSha?, candSha?, baseRoot, candRoot, baseCwd, candCwd }
          actionResRef.set (some res)
          return res
        finally
          -- Unlink shared package symlinks first; never run recursive `chmod -R` if a symlink could not be removed.
          let mut unsafeChmodWts : Array String := #[]
          for (wtPath, linkPath) in ← createdLinksRef.get do
            if !(← unlinkSymlinkSafe wtPath linkPath) then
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
