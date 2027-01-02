module

public import Lean.Data.Json
public import Melpomene.Exec
public import Melpomene.Config
public import Melpomene.Stats
public import Melpomene.Git
import Lake.Toml
import Melpomene.ProfileCore
import Melpomene.Suite
import Melpomene.Format

namespace Melpomene.Runtime

open Lean Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Git Melpomene.Suite Melpomene.Format

public def hasValidExe (argv : Array String) : Bool :=
  !argv.isEmpty && !argv[0]!.isEmpty

public def findBenchmark (cfg : Config) (cfgLabel bid : String) : Except String BenchmarkSpec :=
  match cfg.benchmarks.find? (·.id == bid) with
  | some b => .ok b
  | none =>
    let avail := String.intercalate ", " (cfg.benchmarks.map (·.id))
    .error s!"benchmark '{bid}' not found in {cfgLabel} (available: {if avail.isEmpty then "none" else avail})"

/-- Resolve a PEP 405 virtualenv entrypoint path (`<venv>/bin/python`) under `anchorDir` to an
    absolute path while preserving the symlink leaf so Python still discovers `pyvenv.cfg`. -/
public def resolveLocalVenvPath? (relExe anchorDir : String) : IO (Option String) := do
  let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
  let cand := base / relExe
  if !(← isExecutable cand.toString) then return none
  let some binDir := cand.parent | return none
  let some leaf := cand.fileName | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvRoot := binReal.parent | return none
  if !(← (venvRoot / "pyvenv.cfg").pathExists) then return none
  return some (binReal / leaf).toString

def sanitizeVenvTag (s : String) : String :=
  let cleaned := String.ofList <| s.toList.map fun c =>
    if c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-' || c == '.') then c else '_'
  let trimmed := (cleaned.dropWhile (· == '.')).take 32
  if trimmed.isEmpty then "rt" else trimmed.copy

def uvManifestFiles : List String := [
  "pyproject.toml", "uv.lock", "uv.toml", "requirements.txt", "setup.py", "setup.cfg", ".python-version"
]

def uvProjectManifestFiles : List String := [
  "pyproject.toml", "uv.lock", "requirements.txt", "setup.py", "setup.cfg"
]

def uvScrubEnvBase : Array String := #[
  "UV_PROJECT_ENVIRONMENT", "UV_PYTHON", "UV_NO_SYNC",
  "UV_SYSTEM_PYTHON", "UV_PYTHON_PREFERENCE", "UV_MANAGED_PYTHON", "UV_NO_MANAGED_PYTHON",
  "UV_PYTHON_DOWNLOADS", "UV_OFFLINE", "UV_PROJECT", "UV_CONFIG_FILE", "UV_NO_CONFIG",
  "UV_DEV", "UV_NO_DEV", "UV_ONLY_DEV", "UV_DEFAULT_GROUPS", "UV_NO_DEFAULT_GROUPS", "UV_ONLY_GROUP",
  "UV_NO_EDITABLE", "UV_NO_INSTALL_PROJECT", "UV_NO_INSTALL_WORKSPACE", "UV_NO_INSTALL_LOCAL",
  "UV_NO_INSTALL_PACKAGE", "UV_ALL_PACKAGES", "UV_INEXACT",
  "UV_EXTRAS", "UV_NO_EXTRA", "UV_ALL_EXTRAS", "UV_GROUP", "UV_NO_GROUP", "UV_ALL_GROUPS",
  "UV_FROZEN", "UV_LOCKED", "UV_NO_SOURCES", "UV_NO_SOURCES_PACKAGE", "UV_WORKING_DIR", "UV_DIRECTORY",
  "PIP_REQUIRE_VIRTUALENV", "CONDA_PREFIX", "PYTHONPATH", "PYTHONHOME"
]

def uvScrubEnvAll : Array String := uvScrubEnvBase.push "VIRTUAL_ENV"

def uvPrefArgs (spec : UvRuntimeSpec) : Array String :=
  let a1 := match spec.pythonPreference with
    | some pref => #["--python-preference", pref]
    | none      => #[]
  if spec.offline then a1.push "--offline" else a1

def dirHasUvProjectManifest (dir : String) : IO Bool := do
  let p : System.FilePath := if dir.isEmpty then ⟨"."⟩ else ⟨dir⟩
  for mf in uvProjectManifestFiles do
    if ← (p / mf).pathExists then return true
  return false

def queryUvVersion (uvBin : String) : IO String := do
  let res ← execTimed #[uvBin, "--version"] "" 10000 #[] uvScrubEnvAll
  if res.succeeded then
    return res.stdout.trimAscii.copy
  return ""

def queryUvResolvedPython (uvBin : String) (spec : UvRuntimeSpec) (projCwd : String) :
    IO (Option String) := do
  let args := #[uvBin, "python", "find", "--no-python-downloads", "--resolve-links"] ++
              uvPrefArgs spec ++ #[spec.python]
  let res ← execTimed args projCwd 15000 #[] uvScrubEnvAll
  if !res.succeeded then return none
  let p := res.stdout.trimAscii
  if p.isEmpty then return none
  return some p.copy

def hashListField (h : UInt64) (xs : List String) : UInt64 := Id.run do
  let sorted := xs.toArray.qsort (· < ·)
  let mut acc := fnv1a64HashStr h (toString sorted.size)
  for x in sorted do
    acc := fnv1a64HashStr acc x
  return acc

def isIgnoredFingerprintSeg (nm : String) : Bool :=
  nm == ".git" || nm == ".melpomene" || nm == ".venv" || nm == "venv" || nm == "__pycache__" ||
  nm == "build" || nm == "target" || nm == "dist" || nm == ".mypy_cache" || nm == ".pytest_cache" ||
  nm == "node_modules" || nm == ".cache" || nm == ".nox" || nm == ".tox" ||
  nm == ".ruff_cache" || nm == ".hypothesis" || nm == ".lake" || nm == ".direnv" ||
  nm == ".eggs" || nm == ".zig-cache" || nm == "zig-out" || nm.endsWith ".egg-info"

def isIgnoredFingerprintPath (rel : String) : Bool :=
  (rel.splitOn "/").any isIgnoredFingerprintSeg

def isIgnoredTrackedSeg (nm : String) : Bool :=
  nm == ".git" || nm == ".melpomene" || nm == ".venv" || nm == "venv"

def isIgnoredTrackedPath (rel : String) : Bool :=
  (rel.splitOn "/").any isIgnoredTrackedSeg

/-- Hash a single file's bytes (or size+mtime metadata for files > 8 MiB so giant fixtures/caches
    never get slurped into RAM). -/
def hashFileBounded (h : UInt64) (fp : System.FilePath) : IO UInt64 := do
  let szMeta? ← try pure (some (← fp.symlinkMetadata)) catch _ => pure none
  match szMeta? with
  | some m =>
    if m.byteSize > 8 * 1024 * 1024 then
      let h1 := fnv1a64HashStr h "BIG"
      let h2 := fnv1a64HashStr h1 (toString m.byteSize)
      let h3 := fnv1a64HashStr h2 (toString m.modified.sec)
      return fnv1a64HashStr h3 (toString m.modified.nsec)
    else
      let bs ← try IO.FS.readBinFile fp catch _ => pure ByteArray.empty
      return fnv1a64Update (fnv1a64Update h bs) "\x00".toUTF8
  | none =>
    return fnv1a64HashStr h "ERR"

def fingerprintWalkDir : Nat → System.FilePath → System.FilePath → UInt64 → IO UInt64
  | 0, _, _, acc0 => pure acc0
  | d + 1, root, relDir, acc0 => do
    let cur := if relDir.toString.isEmpty then root else root / relDir
    let entries ← try cur.readDir catch _ => return acc0
    let sorted := entries.qsort (·.fileName < ·.fileName)
    let mut acc := acc0
    for e in sorted do
      let nm := e.fileName
      if isIgnoredFingerprintSeg nm then
        continue
      let nextRel := if relDir.toString.isEmpty then ⟨nm⟩ else relDir / nm
      match ← lstatType? e.path with
      | some .dir => acc ← fingerprintWalkDir d root nextRel acc
      | some .file =>
        acc := fnv1a64HashStr acc nextRel.toString
        acc ← hashFileBounded acc e.path
      | _ => pure ()
    return acc

def projectSourceFingerprintBody (projDir : String) (requireGitRoot : Bool)
    (hashSubdir : System.FilePath → UInt64 → IO UInt64) : IO String := do
  let dir := if projDir.isEmpty then "." else projDir
  let mut h : UInt64 := fnv1a64OffsetBasis
  let canUseGit ←
    if !requireGitRoot then pure true
    else (System.FilePath.mk dir / ".git").pathExists
  let (useGit, headSha, topDir) ←
    if canUseGit then
      let headRes ← runGitHardened #["rev-parse", "HEAD"] dir 5000
      let topRes ← runGitHardened #["rev-parse", "--show-toplevel"] dir 5000
      if headRes.succeeded && topRes.succeeded then
        let tDir := topRes.stdout.trimAscii.copy
        if requireGitRoot then
          let dirReal ← try pure (← IO.FS.realPath ⟨dir⟩).toString catch _ => pure dir
          let topReal ← try pure (← IO.FS.realPath ⟨tDir⟩).toString catch _ => pure tDir
          if dirReal == topReal then
            pure (true, headRes.stdout.trimAscii.copy, tDir)
          else
            pure (false, "", "")
        else
          pure (true, headRes.stdout.trimAscii.copy, tDir)
      else
        pure (false, "", "")
    else
      pure (false, "", "")
  if useGit then
    let topRoot : System.FilePath := ⟨topDir⟩
    h := fnv1a64HashStr h "git"
    h := fnv1a64HashStr h headSha
    let mut dirtyPaths : Array String := #[]
    let mut dirtySeen : Std.HashSet String := {}
    let diffRes ← runGitHardened #["diff", "--ignore-submodules=none", "--name-only", "--no-renames", "-z", "HEAD"] topDir 15000
    let untrackedRes ← runGitHardened #["ls-files", "--others", "--exclude-standard", "--full-name", "-z"] topDir 10000
    if !diffRes.succeeded || !untrackedRes.succeeded || diffRes.stdoutTruncated || untrackedRes.stdoutTruncated then
      h := fnv1a64HashStr h "fs-fallback"
      h ← fingerprintWalkDir 12 topRoot ⟨""⟩ h
      return u64ToHex16 h
    for rel in diffRes.stdout.splitOn "\x00" do
      if !rel.isEmpty && !isIgnoredTrackedPath rel && !dirtySeen.contains rel then
        dirtySeen := dirtySeen.insert rel
        dirtyPaths := dirtyPaths.push rel
    for rel in untrackedRes.stdout.splitOn "\x00" do
      if !rel.isEmpty && !isIgnoredFingerprintPath rel && !dirtySeen.contains rel then
        dirtySeen := dirtySeen.insert rel
        dirtyPaths := dirtyPaths.push rel
    for rel in dirtyPaths.qsort (· < ·) do
      h := fnv1a64HashStr h rel
      let fp := topRoot / rel
      match ← lstatType? fp with
      | some .file =>
        h := fnv1a64HashStr h "F"
        h ← hashFileBounded h fp
      | some .symlink =>
        h := fnv1a64HashStr h "L"
        let target ← try pure (← IO.FS.realPath fp).toString catch _ => pure ""
        h := fnv1a64HashStr h target
      | some .dir =>
        h := fnv1a64HashStr h "M"
        h ← hashSubdir fp h
      | _ =>
        h := fnv1a64HashStr h "D"
    return u64ToHex16 h
  -- Non-git directory fallback: hash sorted relative paths + contents of source files.
  h := fnv1a64HashStr h "fs"
  h ← fingerprintWalkDir 12 ⟨dir⟩ ⟨""⟩ h
  return u64ToHex16 h

def projectSourceFingerprintRec : Nat → String → Bool → IO String
  | 0, projDir, requireGitRoot =>
    projectSourceFingerprintBody projDir requireGitRoot fun fp h => do
      if ← (fp / ".git").pathExists then
        let subHead ← runGitHardened #["rev-parse", "HEAD"] fp.toString 5000
        let h1 := fnv1a64HashStr h (if subHead.succeeded then subHead.stdout.trimAscii.copy else "")
        let subStat ← runGitHardened #["status", "--porcelain", "-z"] fp.toString 5000
        return fnv1a64HashStr h1 (if subStat.succeeded then subStat.stdout else "")
      else
        fingerprintWalkDir 12 fp ⟨""⟩ h
  | d + 1, projDir, requireGitRoot =>
    projectSourceFingerprintBody projDir requireGitRoot fun fp h => do
      let subFp ← projectSourceFingerprintRec d fp.toString true
      return fnv1a64HashStr h subFp

/-- Fast content fingerprint of source files in `projDir`, used to key `WORKTREE` (and non-git)
    `uv`-provisioned virtualenvs so local edits never share stale wheels while unchanged working
    trees hit cache in O(1). Uses hermetic git flags/scrubbing (safe under `git bisect`/`rebase -x`),
    hashes changed/untracked file bytes directly, and excludes `.melpomene/`, `.venv/`, and caches. -/
public def projectSourceFingerprint (projDir : String) (depth : Nat := 4)
    (requireGitRoot : Bool := false) : IO String :=
  projectSourceFingerprintRec depth projDir requireGitRoot

/-- Return the verified `uv`-managed virtualenv root when `exe` is an absolute `<venv>/bin/<exe>`
    path whose `<venv>` contains regular `pyvenv.cfg` and `marker` files (never following symlinks,
    preventing arbitrary non-venv path tokens from triggering isolation or ownership). -/
def uvVenvRootWithMarker? (exe : String) (marker : String) : IO (Option System.FilePath) := do
  if exe.isEmpty || exe.contains '\x00' || !exe.startsWith "/" then return none
  let p : System.FilePath := ⟨exe⟩
  let some binDir := p.parent | return none
  if binDir.fileName != some "bin" then return none
  let some venvRoot := binDir.parent | return none
  if (← lstatType? (venvRoot / "pyvenv.cfg")) != some .file then return none
  if (← lstatType? (venvRoot / marker)) != some .file then return none
  return some venvRoot

def uvVenvRootIfInstalledProject? (exe : String) : IO (Option System.FilePath) :=
  uvVenvRootWithMarker? exe ".mel_uv_project_installed"

def uvVenvRootForOwnership? (exe : String) : IO (Option System.FilePath) := do
  if let some r ← uvVenvRootWithMarker? exe ".mel_uv_local_owned" then return some r
  uvVenvRootWithMarker? exe ".mel_uv_project_installed"

/-- True when `exe` points to a `uv`-managed virtualenv into which Melpomene installed the root
    project (`.mel_uv_project_installed`), so `site-packages/` is authoritative and should not be
    shadowed by CWD or ambient `PYTHONPATH`. -/
public def uvVenvHasInstalledProject (exe : String) : IO Bool :=
  return (← uvVenvRootIfInstalledProject? exe).isSome

/-- Collect all verified `uv` virtualenv roots with local installed packages (`.mel_uv_local_owned`
    or `.mel_uv_project_installed`) referenced by `rtExe?`, `argv`, or `env` values (handling direct
    `{runtime}`, wrapped `env FOO=1 {runtime}`, and embedded `sh -c '{runtime} ...'` invocations). -/
def collectOwnedUvVenvRoots (argv : Array String) (rtExe? : Option String := none)
    (env : Array (String × String) := #[]) : IO (Array System.FilePath) := do
  let mut roots : Array System.FilePath := #[]
  let addRoot (r : System.FilePath) (acc : Array System.FilePath) : IO (Array System.FilePath) := do
    let canon ← try IO.FS.realPath r catch _ => pure r
    return if acc.contains canon then acc else acc.push canon
  if let some e := rtExe? then
    if let some r ← uvVenvRootForOwnership? e then
      roots ← addRoot r roots
  for tok in argv do
    if let some r ← uvVenvRootForOwnership? tok then
      roots ← addRoot r roots
  for (_, v) in env do
    if let some r ← uvVenvRootForOwnership? v then
      roots ← addRoot r roots
  return roots

/-- True when `rtExe?`, any argument token in `argv`, or any `env` value invokes a `uv`-managed
    virtualenv with an installed project. -/
public def argvHasInstalledUvProject (argv : Array String) (rtExe? : Option String := none)
    (env : Array (String × String) := #[]) : IO Bool := do
  if let some e := rtExe? then
    if ← uvVenvHasInstalledProject e then return true
  if ← argv.anyM uvVenvHasInstalledProject then return true
  env.anyM fun (_, v) => uvVenvHasInstalledProject v

/-- Discover canonical `site-packages` directories under a PEP 405 virtualenv root (CPython
    `lib/pythonX.Y/site-packages`, `lib64/...`, and PyPy `lib/pypyX.Y/site-packages` or top-level
    `site-packages`), skipping symlinked directory aliases so paths are not duplicated. -/
def discoverVenvSitePackagesDirs (venvRoot : System.FilePath) : IO (List System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  let addDir (d : System.FilePath) (acc : Array System.FilePath) : IO (Array System.FilePath) := do
    if (← lstatType? d) != some .dir then return acc
    let real ← try IO.FS.realPath d catch _ => pure d
    return if acc.contains real then acc else acc.push real
  out ← addDir (venvRoot / "site-packages") out
  for libNm in ["lib", "lib64"] do
    let libDir := venvRoot / libNm
    if (← lstatType? libDir) != some .dir then continue
    out ← addDir (libDir / "site-packages") out
    let entries ← try libDir.readDir catch _ => continue
    for e in entries do
      if (← lstatType? e.path) != some .dir then continue
      out ← addDir (e.path / "site-packages") out
  return out.toList

/-- Return `(sitePackagesDirs, installedOwnedPrefixes)` for any `uv` virtualenv with local
    installed packages (project or virtual workspace/path members) invoked by `rtExe?`, `argv`,
    or `env`. Used by profiling ownership (`makeOwnershipFn`) and McKenney diffs
    (`diffOwnedProfiles`) so `site-packages/` local modules match `owned_prefixes`, default
    ownership, and base-vs-cand file normalization while third-party deps stay external. -/
public def uvVenvOwnershipInfo (argv : Array String) (rtExe? : Option String := none)
    (env : Array (String × String) := #[]) : IO (List String × List String) := do
  let roots ← collectOwnedUvVenvRoots argv rtExe? env
  if roots.isEmpty then return ([], [])
  let mut siteDirs : Array String := #[]
  let mut ownedPfxs : Array String := #[]
  for r in roots do
    for sp in ← discoverVenvSitePackagesDirs r do
      let s := sp.toString
      if !siteDirs.contains s then siteDirs := siteDirs.push s
    let ownedMarker := r / ".mel_uv_local_owned"
    let projMarker := r / ".mel_uv_project_installed"
    let raw ←
      if (← lstatType? ownedMarker) == some .file then
        try IO.FS.readFile ownedMarker catch _ => pure ""
      else if (← lstatType? projMarker) == some .file then
        try IO.FS.readFile projMarker catch _ => pure ""
      else pure ""
    for line in (raw.splitOn "\n").drop 1 do
      let t := line.trimAscii.copy
      if !t.isEmpty && !ownedPfxs.contains t then
        ownedPfxs := ownedPfxs.push t
  return (siteDirs.toList, ownedPfxs.toList)

/-- Content-addressed cache key for a `uv`-provisioned virtualenv, hashing NUL-delimited raw
    fields (`uv --version`, every field of `UvRuntimeSpec`, optional commit/source fingerprint,
    and all manifest files including `uv.toml` and any ancestor workspace `uv.lock`). Uses a
    canonical tag derived from `spec.python` so equivalent specs deduplicate to a single cached
    virtualenv on disk. -/
public def computeUvVenvKey (spec : UvRuntimeSpec) (projectDir : String)
    (uvVersion : String := "") (sourceFingerprint : String := "")
    (extraLockPath? : Option System.FilePath := none) : IO String := do
  let mut h : UInt64 := fnv1a64OffsetBasis
  h := fnv1a64HashStr h "mel-uv-v4"
  h := fnv1a64HashStr h uvVersion
  h := fnv1a64HashStr h spec.python
  h := fnv1a64HashStr h (spec.pythonPreference.getD "")
  h := hashListField h spec.extras
  h := fnv1a64HashStr h (if spec.allExtras then "1" else "0")
  h := hashListField h spec.groups
  h := hashListField h spec.packages
  h := fnv1a64HashStr h (if spec.noDev then "1" else "0")
  h := fnv1a64HashStr h (if spec.noDefaultGroups then "1" else "0")
  h := fnv1a64HashStr h (if spec.noProject then "1" else "0")
  h := fnv1a64HashStr h (if spec.noInstallProject then "1" else "0")
  h := fnv1a64HashStr h (if spec.offline then "1" else "0")
  h := fnv1a64HashStr h sourceFingerprint
  if !spec.noProject then
    let mut acc := fnv1a64HashStr h "proj"
    let base : System.FilePath := if projectDir.isEmpty then ⟨"."⟩ else ⟨projectDir⟩
    for mf in uvManifestFiles do
      let p := base / mf
      acc := fnv1a64HashStr acc mf
      if ← p.pathExists then
        let bytes ← try IO.FS.readBinFile p catch _ => pure ByteArray.empty
        acc := fnv1a64HashStr acc "1"
        acc := fnv1a64Update acc bytes
        acc := fnv1a64Update acc "\x00".toUTF8
      else
        acc := fnv1a64HashStr acc "0"
    if let some lp := extraLockPath? then
      acc := fnv1a64HashStr acc "ws-uv.lock"
      if ← lp.pathExists then
        let bytes ← try IO.FS.readBinFile lp catch _ => pure ByteArray.empty
        acc := fnv1a64HashStr acc "1"
        acc := fnv1a64Update acc bytes
        acc := fnv1a64Update acc "\x00".toUTF8
      else
        acc := fnv1a64HashStr acc "0"
    h := acc
  let pyTag := sanitizeVenvTag ((System.FilePath.mk spec.python).fileName.getD spec.python)
  return s!"{pyTag}_{u64ToHex16 h}"

def pyprojectHasSection (pyprojectPath : System.FilePath) (sec : String) : IO Bool := do
  if !(← pyprojectPath.pathExists) then return false
  let text ← try IO.FS.readFile pyprojectPath catch _ => return false
  let hdr := s!"[{sec}]"
  let hdrSlice := hdr.toSlice
  let hdrSp := hdr ++ " "
  let hdrHash := hdr ++ "#"
  return text.splitOn "\n" |>.any fun line =>
    let t := line.trimAscii
    t == hdrSlice || t.startsWith hdrSp || t.startsWith hdrHash

def pyprojectHasBuildSystem (pyprojectPath : System.FilePath) : IO Bool :=
  pyprojectHasSection pyprojectPath "build-system"

def pyprojectHasProjectSection (pyprojectPath : System.FilePath) : IO Bool :=
  pyprojectHasSection pyprojectPath "project"

def isValidPep508PkgName (s : String) : Bool :=
  let cs := s.toList
  match cs with
  | [] => false
  | c0 :: _ =>
    c0.isAlphanum &&
    cs.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') &&
    cs.getLast?.any Char.isAlphanum

/-- PEP 503 canonical distribution name (lowercase, runs of `[-_.]` collapsed to `-`). -/
def normalizePep503Name (s : String) : String := Id.run do
  let mut out : List Char := []
  let mut prevDash := false
  for c in s.toLower.toList do
    if c == '-' || c == '_' || c == '.' then
      if !prevDash then
        out := '-' :: out
        prevDash := true
    else
      out := c :: out
      prevDash := false
  return String.ofList out.reverse

def stripTrailingSlashesNorm (s : String) : String :=
  let t := s.dropEndWhile (· == '/')
  if t.isEmpty && s.startsWith "/" then "/" else t.copy

def relProjSubdir (repoRoot projCwd : String) : IO String := do
  if repoRoot.isEmpty then return ""
  let rootReal ← try pure (← IO.FS.realPath ⟨repoRoot⟩).toString catch _ => pure (stripTrailingSlashesNorm repoRoot)
  let projReal ← try pure (← IO.FS.realPath ⟨projCwd⟩).toString catch _ => pure (stripTrailingSlashesNorm projCwd)
  let rootNorm := stripTrailingSlashesNorm rootReal
  let projNorm := stripTrailingSlashesNorm projReal
  if projNorm == rootNorm then return ""
  let pfx := if rootNorm == "/" then "/" else rootNorm ++ "/"
  if projNorm.startsWith pfx then
    return (projNorm.drop pfx.length).copy
  return projNorm

/-- Inspect `setup.cfg` for setuptools packaging sections (`[metadata]` / `[options]`) and
    optional `[metadata] name = ...`, ignoring linter-only `setup.cfg` files (`[flake8]`, etc.). -/
def inspectSetupCfg (setupCfgPath : System.FilePath) : IO (Bool × Option String) := do
  if !(← setupCfgPath.pathExists) then return (false, none)
  let raw ← try IO.FS.readFile setupCfgPath catch _ => return (false, none)
  let mut hasPkgSec := false
  let mut inMetadata := false
  let mut name? : Option String := none
  for line in raw.splitOn "\n" do
    let t := line.trimAscii.copy
    if t.isEmpty || t.startsWith "#" || t.startsWith ";" then continue
    if t.startsWith "[" then
      let hdr := ((t.splitOn "]").headD "").drop 1 |>.trimAscii.copy.toLower
      inMetadata := hdr == "metadata"
      if hdr == "metadata" || hdr == "options" || hdr.startsWith "options." then
        hasPkgSec := true
    else if inMetadata && name?.isNone then
      let sepVal? : Option String :=
        match t.splitOn "=" with
        | k :: v :: vRest =>
          if k.trimAscii.copy.toLower == "name" then some (String.intercalate "=" (v :: vRest)).trimAscii.copy
          else none
        | _ =>
          match t.splitOn ":" with
          | k :: v :: vRest =>
            if k.trimAscii.copy.toLower == "name" then some (String.intercalate ":" (v :: vRest)).trimAscii.copy
            else none
          | _ => none
      if let some nm := sepVal? then
        if isValidPep508PkgName nm then name? := some nm
  return (hasPkgSec, name?)

/-- Locate `uv.lock` in `projCwd` or an ancestor directory up to `repoRoot` (for `uv` workspace
    member subdirectories whose lockfile lives at the workspace root). -/
def findWorkspaceUvLock? (projCwd repoRoot : String) : IO (Option System.FilePath) := do
  let projReal ← try IO.FS.realPath ⟨projCwd⟩ catch _ => pure ⟨projCwd⟩
  let stopReal? ←
    if repoRoot.isEmpty then pure none
    else try pure (some (← IO.FS.realPath ⟨repoRoot⟩)) catch _ => pure (some ⟨repoRoot⟩)
  let mut cur := projReal
  for _ in 0...<16 do
    let cand := cur / "uv.lock"
    if ← cand.pathExists then return some cand
    if stopReal? == some cur then break
    match cur.parent with
    | none => break
    | some par =>
      if par == cur then break
      if let some stopR := stopReal? then
        let stopStr := stripTrailingSlashesNorm stopR.toString
        let parStr := stripTrailingSlashesNorm par.toString
        let stopPfx := if stopStr == "/" then "/" else stopStr ++ "/"
        if parStr != stopStr && !parStr.startsWith stopPfx then break
      cur := par
  return none

def normLockRelPath (s : String) : String :=
  let s1 := stripTrailingSlashesNorm s
  let rec stripDot : Nat → String → String
    | 0, x => x
    | n + 1, x => if x.startsWith "./" then stripDot n (x.drop 2).copy else x
  let s2 := stripDot 8 s1
  if s2.isEmpty then "." else s2

/-- Parse `uv.lock` via `Lake.Toml` to collect local (`editable` / `directory`) package names and
    detect whether the target checkout (`relFromLock`, e.g. `"."` or `"packages/foo"`) is virtual. -/
def parseUvLockLocalInfo (lockPath : System.FilePath) (relFromLock : String) :
    IO (Option String × List String × Bool) := do
  let raw ← try IO.FS.readFile lockPath catch _ => return (none, [], false)
  let ictx := Lean.Parser.mkInputContext raw lockPath.toString
  let tbl ← match ← (Lake.Toml.loadToml ictx).toBaseIO with
    | .ok t    => pure t
    | .error _ => return (none, [], false)
  let targetSrc := normLockRelPath relFromLock
  let mut rootPkg? : Option String := none
  let mut depPkgs : Array String := #[]
  let mut seenNorm : Array String := #[]
  let mut rootVirtual := false
  if let some (.array _ pkgVals) := tbl.find? (Name.mkSimple "package") then
    for pv in pkgVals do
      let .table _ pkgTbl := pv | continue
      let some (.table _ srcTbl) := pkgTbl.find? (Name.mkSimple "source") | continue
      if let some (.string _ vSrc) := srcTbl.find? (Name.mkSimple "virtual") then
        if normLockRelPath vSrc == targetSrc then
          rootVirtual := true
      let localPath? : Option String :=
        match srcTbl.find? (Name.mkSimple "editable") with
        | some (.string _ s) => some (normLockRelPath s)
        | _ =>
          match srcTbl.find? (Name.mkSimple "directory") with
          | some (.string _ s) => some (normLockRelPath s)
          | _ => none
      if let some lp := localPath? then
        if let some (.string _ rawNm) := pkgTbl.find? (Name.mkSimple "name") then
          let nm := rawNm.trimAscii.copy
          if isValidPep508PkgName nm then
            if lp == targetSrc then
              if rootPkg?.isNone then rootPkg? := some nm
            else
              let norm := normalizePep503Name nm
              if !seenNorm.contains norm then
                seenNorm := seenNorm.push norm
                depPkgs := depPkgs.push nm
  return (rootPkg?, depPkgs.toList, rootVirtual)

structure UvProjectInfo where
  hasPyproj         : Bool := false
  hasUvLock         : Bool := false
  uvLockPath?       : Option System.FilePath := none
  uvLockRootVirtual : Bool := false
  hasSetup          : Bool := false
  hasReqs           : Bool := false
  hasBuildSystem    : Bool := false
  hasProjectSection : Bool := false
  hasDepGroups      : Bool := false
  uvPackage?        : Option Bool := none
  rootPkg?          : Option String := none
  depSourcePkgs     : List String := []
  hasLocalSources   : Bool := false
  deriving Repr, BEq, Inhabited

def UvProjectInfo.isToolOnlyPyproj (info : UvProjectInfo) : Bool :=
  info.hasPyproj && !info.hasUvLock && !info.hasSetup && !info.hasBuildSystem &&
  !info.hasProjectSection && !info.hasDepGroups

/-- True when `uv` will install the root project itself into `site-packages/` (matching the exact
    `uv sync` vs `uv pip install` branch executed by `buildIntoVenv`, so virtual projects,
    workspace roots lacking `[project]`, tool-only `pyproject.toml`, and linter-only `setup.cfg`
    are never misclassified as installed projects). -/
def UvProjectInfo.installsProject (info : UvProjectInfo) (spec : UvRuntimeSpec) : Bool :=
  if spec.noProject || spec.noInstallProject then false
  else if info.hasUvLock && info.hasPyproj then
    if info.uvLockRootVirtual then false
    else info.hasProjectSection && (info.uvPackage?.getD info.hasBuildSystem)
  else if (info.hasPyproj && !info.isToolOnlyPyproj) || info.hasSetup then
    match info.uvPackage? with
    | some false => false
    | some true  => true
    | none       => info.hasSetup || info.hasBuildSystem
  else
    false

/-- True when the provisioned venv will contain built/installed code from this checkout
    (either the root project or local `[tool.uv.sources]`/`uv.lock` path/workspace packages),
    and therefore must be keyed by commit SHA / worktree source fingerprint. -/
def UvProjectInfo.needsSourceKey (info : UvProjectInfo) (spec : UvRuntimeSpec) : Bool :=
  !spec.noProject && (info.installsProject spec || info.hasLocalSources)

/-- Local package names to pass to `--reinstall-package` for `spec`: includes `rootPkg?` only
    when `installsProject spec` is true, plus all local path/workspace dependency packages. -/
def UvProjectInfo.reinstallPkgsFor (info : UvProjectInfo) (spec : UvRuntimeSpec) : List String := Id.run do
  let mut pkgs : Array String := #[]
  let mut seen : Array String := #[]
  let pushUnique (nm : String) (ps sn : Array String) : Array String × Array String :=
    let norm := normalizePep503Name nm
    if !sn.contains norm then (ps.push nm, sn.push norm) else (ps, sn)
  if info.installsProject spec then
    if let some rp := info.rootPkg? then
      let (ps, sn) := pushUnique rp pkgs seen
      pkgs := ps; seen := sn
  for dp in info.depSourcePkgs do
    let (ps, sn) := pushUnique dp pkgs seen
    pkgs := ps; seen := sn
  return pkgs.toList

def inspectUvProject (projCwd : String) (repoRoot : String := "") : IO UvProjectInfo := do
  let projPath : System.FilePath := ⟨projCwd⟩
  let pp := projPath / "pyproject.toml"
  let hasPyproj ← pp.pathExists
  let rawUvLockPath? ← findWorkspaceUvLock? projCwd repoRoot
  let hasSetupPy ← (projPath / "setup.py").pathExists
  let (hasSetupCfgPkg, setupCfgName?) ← inspectSetupCfg (projPath / "setup.cfg")
  let hasSetup := hasSetupPy || hasSetupCfgPkg
  let hasReqs ← (projPath / "requirements.txt").pathExists
  let (uvLockPath?, lockRootPkg?, lockDepPkgs, uvLockRootVirtual) ← match rawUvLockPath? with
    | none => pure (none, none, [], false)
    | some lp =>
      let lockDir := (lp.parent.map (·.toString)).getD projCwd
      let relFromLock ← relProjSubdir lockDir projCwd
      let (lRoot?, lDeps, lVirt) ← parseUvLockLocalInfo lp relFromLock
      -- Only adopt an ancestor workspace `uv.lock` when `projCwd` is actually listed as a member
      -- (`editable`, `directory`, or `virtual` matching `relFromLock`); standalone subprojects
      -- inside a repo with an unrelated root `uv.lock` must not run `uv sync --frozen`.
      if !relFromLock.isEmpty && lRoot?.isNone && !lVirt then
        pure (none, none, [], false)
      else
        pure (some lp, lRoot?, lDeps, lVirt)
  let hasUvLock := uvLockPath?.isSome
  let mut hasBuildSystem := false
  let mut hasProjectSection := false
  let mut hasDepGroups := false
  let mut uvPackage? : Option Bool := none
  let mut rootPkg? : Option String := none
  let mut depPkgs : Array String := #[]
  let mut seenDepNorm : Array String := #[]
  let mut hasLocalSources := !lockDepPkgs.isEmpty
  let addDep (name : String) (ps sn : Array String) : Array String × Array String :=
    let t := name.trimAscii.copy
    if isValidPep508PkgName t then
      let norm := normalizePep503Name t
      if !sn.contains norm then (ps.push t, sn.push norm) else (ps, sn)
    else (ps, sn)
  if hasPyproj then
    let raw? ← try pure (some (← IO.FS.readFile pp)) catch _ => pure none
    if let some raw := raw? then
      let ictx := Lean.Parser.mkInputContext raw pp.toString
      match ← (Lake.Toml.loadToml ictx).toBaseIO with
      | .error _ =>
        hasBuildSystem ← pyprojectHasBuildSystem pp
        hasProjectSection ← pyprojectHasProjectSection pp
        hasDepGroups ← pyprojectHasSection pp "dependency-groups"
      | .ok tbl =>
        hasBuildSystem := (tbl.find? (Name.mkSimple "build-system")).isSome
        hasProjectSection := (tbl.find? (Name.mkSimple "project")).isSome
        hasDepGroups := (tbl.find? (Name.mkSimple "dependency-groups")).isSome
        if let some (.table _ projTbl) := tbl.find? (Name.mkSimple "project") then
          if let some (.string _ name) := projTbl.find? (Name.mkSimple "name") then
            let t := name.trimAscii.copy
            if isValidPep508PkgName t then rootPkg? := some t
        let isLocalSourceTable (st : Lake.Toml.Table) : Bool :=
          (st.find? (Name.mkSimple "path")).isSome ||
          match st.find? (Name.mkSimple "workspace") with
          | some (.boolean _ true) => true
          | _ => false
        let isLocalSourceVal : Lake.Toml.Value → Bool
          | .table _ st => isLocalSourceTable st
          | .array _ arr =>
            arr.any fun
              | .table _ st => isLocalSourceTable st
              | _ => false
          | _ => false
        if let some (.table _ toolTbl) := tbl.find? (Name.mkSimple "tool") then
          if rootPkg?.isNone then
            if let some (.table _ poetryTbl) := toolTbl.find? (Name.mkSimple "poetry") then
              if let some (.string _ name) := poetryTbl.find? (Name.mkSimple "name") then
                let t := name.trimAscii.copy
                if isValidPep508PkgName t then rootPkg? := some t
          if let some (.table _ uvTbl) := toolTbl.find? (Name.mkSimple "uv") then
            if let some (.boolean _ pkgBool) := uvTbl.find? (Name.mkSimple "package") then
              uvPackage? := some pkgBool
            if (uvTbl.find? (Name.mkSimple "workspace")).isSome then
              hasLocalSources := true
            if let some (.table _ srcTbl) := uvTbl.find? (Name.mkSimple "sources") then
              for (k, v) in srcTbl.items do
                if isLocalSourceVal v then
                  hasLocalSources := true
                  if let .str .anonymous rawName := k then
                    let (ps, sn) := addDep rawName depPkgs seenDepNorm
                    depPkgs := ps; seenDepNorm := sn
  if rootPkg?.isNone then rootPkg? := setupCfgName? <|> lockRootPkg?
  let rootNorm? := rootPkg?.map normalizePep503Name
  for lp in lockDepPkgs do
    if some (normalizePep503Name lp) != rootNorm? then
      let (ps, sn) := addDep lp depPkgs seenDepNorm
      depPkgs := ps; seenDepNorm := sn
  -- Exclude rootPkg from depSourcePkgs if listed in both places.
  let cleanDeps := match rootNorm? with
    | none    => depPkgs.toList
    | some rn => (depPkgs.filter fun d => normalizePep503Name d != rn).toList
  return {
    hasPyproj, hasUvLock, uvLockPath?, uvLockRootVirtual, hasSetup, hasReqs,
    hasBuildSystem, hasProjectSection, hasDepGroups,
    uvPackage?, rootPkg?, depSourcePkgs := cleanDeps, hasLocalSources
  }

/-- Discover local project and `[tool.uv.sources]` / `uv.lock` path/workspace package names from
    `projCwd` so `uv` builds pass `--reinstall-package <name>` for local packages (bypassing
    stale `~/.cache/uv` wheels while keeping third-party wheels cached). -/
public def discoverLocalReinstallPackages (projCwd : String) (repoRoot : String := "") : IO (List String) := do
  let info ← inspectUvProject projCwd repoRoot
  let mut out : Array String := #[]
  let mut seen : Array String := #[]
  if let some rp := info.rootPkg? then
    out := out.push rp; seen := seen.push (normalizePep503Name rp)
  for dp in info.depSourcePkgs do
    let norm := normalizePep503Name dp
    if !seen.contains norm then
      out := out.push dp; seen := seen.push norm
  return out.toList

def hexCharVal? (c : Char) : Option UInt8 :=
  if '0' <= c && c <= '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' <= c && c <= 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' <= c && c <= 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

/-- Decode a `file://` URL path (including `%XX` escapes) into a local filesystem path. -/
def decodeFileUrlPath? (url : String) : Option String :=
  if !url.startsWith "file://" then none
  else
    let afterScheme := (url.drop 7).copy
    let rawPath :=
      if afterScheme.startsWith "localhost/" then (afterScheme.drop 9).copy
      else if afterScheme.startsWith "/" then afterScheme
      else ""
    if rawPath.isEmpty then none
    else
      let rec go : List Char → ByteArray → ByteArray
        | [], acc => acc
        | '%' :: h1 :: h2 :: rest, acc =>
          match hexCharVal? h1, hexCharVal? h2 with
          | some b1, some b2 => go rest (acc.push (b1 * 16 + b2))
          | _, _             => go (h1 :: h2 :: rest) (acc.push '%'.toNat.toUInt8)
        | c :: rest, acc => go rest (acc ++ c.toString.toUTF8)
      let bytes := go rawPath.toList ByteArray.empty
      String.fromUTF8? bytes

/-- Extract the first CSV field from a PEP 376 `RECORD` line (handling quoted paths). -/
def parseRecordFirstCol (line : String) : String :=
  let s := (line.dropEndWhile (· == '\r')).copy
  if s.startsWith "\"" then
    let rec go : List Char → List Char → String
      | [], acc => String.ofList acc.reverse
      | '"' :: '"' :: rest, acc => go rest ('"' :: acc)
      | '"' :: _, acc => String.ofList acc.reverse
      | c :: rest, acc => go rest (c :: acc)
    (go (s.drop 1).copy.toList []).trimAscii.copy
  else
    match s.splitOn "," with
    | first :: _ => first.trimAscii.copy
    | []         => ""

def readDistMetadataName? (di : System.FilePath) : IO (Option String) := do
  let metaPath := di / "METADATA"
  if (← lstatType? metaPath) != some .file then return none
  let raw ← try IO.FS.readFile metaPath catch _ => return none
  for line in raw.splitOn "\n" do
    let trimmed := (line.dropEndWhile (· == '\r')).copy
    if trimmed.trimAscii.isEmpty then break
    if trimmed.toLower.startsWith "name:" then
      let nm := (trimmed.drop 5).trimAscii.copy
      if !nm.isEmpty then return some nm
  return none

/-- Inspect `*.dist-info` in `vDir`'s `site-packages` (pure Lean) to collect top-level relative
    owned prefixes (e.g. `"mypkg/"`, `"mymod.py"`) for distributions installed from
    `projCwd` / `repoRoot`. Written into `.mel_uv_local_owned` so default profiler ownership
    owns installed project code inside `site-packages/` while keeping third-party deps external. -/
def extractInstalledLocalOwnedPrefixes (vDir : System.FilePath) (projCwd repoRoot : String)
    (localPkgNames : List String) : IO (List String) := do
  let projReal ← try pure (stripTrailingSlashesNorm (← IO.FS.realPath ⟨projCwd⟩).toString)
    catch _ => pure (stripTrailingSlashesNorm projCwd)
  let rootReal ←
    if repoRoot.isEmpty then pure projReal
    else try pure (stripTrailingSlashesNorm (← IO.FS.realPath ⟨repoRoot⟩).toString)
      catch _ => pure (stripTrailingSlashesNorm repoRoot)
  let projPfx := if projReal == "/" then "/" else projReal ++ "/"
  let rootPfx := if rootReal == "/" then "/" else rootReal ++ "/"
  let localNorms := localPkgNames.map normalizePep503Name
  let mut owned : Array String := #[]
  for sp in ← discoverVenvSitePackagesDirs vDir do
    let entries ← try sp.readDir catch _ => continue
    for e in entries do
      if !e.fileName.endsWith ".dist-info" then continue
      if (← lstatType? e.path) != some .dir then continue
      let mut isLocal := false
      let duPath := e.path / "direct_url.json"
      if (← lstatType? duPath) == some .file then
        let duRaw ← try IO.FS.readFile duPath catch _ => pure ""
        if let .ok j := Lean.Json.parse duRaw then
          if let .ok url := j.getObjValAs? String "url" then
            if let some fp := decodeFileUrlPath? url then
              let uReal ← try pure (stripTrailingSlashesNorm (← IO.FS.realPath ⟨fp⟩).toString)
                catch _ => pure (stripTrailingSlashesNorm fp)
              if uReal == projReal || uReal.startsWith projPfx || uReal == rootReal || uReal.startsWith rootPfx then
                isLocal := true
      if !isLocal && !localNorms.isEmpty then
        if let some nm ← readDistMetadataName? e.path then
          if localNorms.contains (normalizePep503Name nm) then
            isLocal := true
      if !isLocal then continue
      let recPath := e.path / "RECORD"
      if (← lstatType? recPath) != some .file then continue
      let recRaw ← try IO.FS.readFile recPath catch _ => continue
      let diPfx := e.fileName ++ "/"
      let rec stripRelDot : Nat → String → String
        | 0, x => x
        | n + 1, x => if x.startsWith "./" then stripRelDot n (x.drop 2).copy else x
      for line in recRaw.splitOn "\n" do
        let rel := stripRelDot 8 (parseRecordFirstCol line)
        if rel.isEmpty || rel == e.fileName || rel.startsWith diPfx ||
           rel.startsWith ".." || rel.startsWith "/" || rel.endsWith ".pth" then
          continue
        let pfx := match rel.splitOn "/" with
          | seg :: _ :: _ =>
            if seg == "__pycache__" || seg.endsWith ".dist-info" || seg.endsWith ".data" then ""
            else seg ++ "/"
          | _ =>
            if rel == "__pycache__" || rel.endsWith ".dist-info" || rel.endsWith ".data" then ""
            else rel
        if !pfx.isEmpty && !owned.contains pfx then
          owned := owned.push pfx
  return (owned.qsort (· < ·)).toList

def warnIfFreeThreadedUnexpected (rtLabel : String) (spec : UvRuntimeSpec)
    (venvPy projCwd : String) (quiet : Bool) : IO Unit := do
  if quiet then return
  let pyLow := spec.python.toLower
  if pyLow.endsWith "t" || pyLow.contains "freethread" || pyLow.contains "+gil" then
    return
  let checkCode := "import sys; print('FT:' + sys.version.split()[0] if not getattr(sys, '_is_gil_enabled', lambda: True)() else 'GIL')"
  let res ← execTimed #[venvPy, "-c", checkCode] projCwd 10000 #[] uvScrubEnvBase
  if res.succeeded then
    let out := res.stdout.trimAscii
    if out.startsWith "FT:" then
      let ver := (out.drop 3).copy
      IO.eprintln s!"[mel] Note: runtime '{rtLabel}' (python='{spec.python}') resolved to free-threaded Python {ver}t (GIL disabled); use python = \"{spec.python}+gil\" (or python_preference = \"system\") for standard GIL CPython."

/-- Process-scoped shared `flock(LOCK_SH)` guards on `<anchor>/.melpomene/.venvs.use.lock`,
    held from first `uv` venv provisioning until `runCli` exits so `mel store cache --clean` (which takes
    non-blocking `LOCK_EX | LOCK_NB` on both `.venvs.lock` and `.venvs.use.lock`) never blocks or
    deletes a cached venv out from under a running benchmark. -/
initialize activeUvUseLocksRef : IO.Ref (Array (String × FileLockGuard)) ← IO.mkRef #[]

def ensureUvUseLockHeld (useLockPath : String) : IO (Except String Unit) := do
  let cur ← activeUvUseLocksRef.get
  if cur.any (·.1 == useLockPath) then return .ok ()
  match ← acquireSharedFileLock useLockPath with
  | .error e => return .error e
  | .ok g =>
    activeUvUseLocksRef.modify (·.push (useLockPath, g))
    return .ok ()

public def releaseUvUseLocks : IO Unit := do
  let cur ← activeUvUseLocksRef.modifyGet fun arr => (arr, #[])
  for (_, g) in cur do
    g.release

def touchUvUsedStamp (vDir : System.FilePath) : IO Unit := do
  let _ ← writeFileAtomicLocked vDir.toString ".mel_uv_used" "1\n".toUTF8 (overwrite := true)

def venvLastUsedKey (vDir : System.FilePath) : IO (Int × UInt32) := do
  for nm in [".mel_uv_used", ".mel_uv_ready"] do
    let p := vDir / nm
    if let some m ← (try pure (some (← p.symlinkMetadata)) catch _ => pure none) then
      return (m.modified.sec, m.modified.nsec)
  return (0, 0)

/-- Maximum number of cached `uv` virtualenvs retained under `.melpomene/venvs/` before LRU
    eviction runs when no other `mel` process holds `.venvs.use.lock`. -/
public def maxCachedUvVenvs : Nat := 24

def evictOldUvVenvs (venvsDir : System.FilePath) (keepKey : String)
    (cap : Nat := maxCachedUvVenvs) : IO Unit := do
  let entries ← try venvsDir.readDir catch _ => return ()
  let mut venvs : Array (Int × UInt32 × String × System.FilePath) := #[]
  for entry in entries do
    if entry.fileName.startsWith "." then continue
    if cap > 0 && entry.fileName == keepKey then continue
    if (← lstatType? entry.path) != some .dir then continue
    let (sec, nsec) ← venvLastUsedKey entry.path
    venvs := venvs.push (sec, nsec, entry.fileName, entry.path)
  let keepOthers := if cap == 0 then 0 else cap - 1
  if venvs.size <= keepOthers then return ()
  let sorted := venvs.qsort fun a b =>
    if a.1 != b.1 then a.1 > b.1
    else if a.2.1 != b.2.1 then a.2.1 > b.2.1
    else a.2.2.1 > b.2.2.1
  for i in keepOthers...<sorted.size do
    let p := sorted[i]!.2.2.2
    let _ ← chmodTreeNoFollow p.toString
    try IO.FS.removeDirAll p catch _ => pure ()

def resolveUvProjectDir (noProject : Bool) (dir fallbackRoot : String) : IO String := do
  let raw := if dir.isEmpty then "." else dir
  if noProject then return raw
  if ← dirHasUvProjectManifest raw then return raw
  if !fallbackRoot.isEmpty && fallbackRoot != raw && (← dirHasUvProjectManifest fallbackRoot) then
    return fallbackRoot
  return raw

/-- Provision (or reuse a content-addressed cache of) a `uv`-managed virtual environment under
    `<anchorDir>/.melpomene/venvs/<key>/`, serialized via `flock(LOCK_EX)`.
    - Committed git refs (`commitSha? = some sha`) are keyed on `(sha, relProjDir, submoduleStamps)`
      for 0 ms cache hits on repeat comparisons without walking the checkout.
    - `WORKTREE` / non-git checkouts with local packages are keyed on `projectSourceFingerprint`.
    - Deps-only / `no_project` runtimes are keyed on manifests/spec alone.
    - Uses standard non-editable installs (`uv sync --active --frozen --no-editable` or
      `uv pip install`) without modifying `site-packages/`. -/
public def provisionUvRuntime (rtLabel : String) (spec : UvRuntimeSpec) (projectDir anchorDir : String)
    (quiet : Bool := false) (repoRootDir : String := "")
    (commitSha? : Option String := none)
    (submoduleStamps : Array (String × String) := #[]) : IO (Except String String) := do
  let some uvBin ← findInPath "uv"
    | return .error s!"runtime '{rtLabel}' ({spec.summary}) requires 'uv' for auto-provisioning, but 'uv' was not found in PATH"
  let anchorBase : System.FilePath := if anchorDir.isEmpty then ⟨"."⟩ else ⟨anchorDir⟩
  let anchorReal ← try IO.FS.realPath anchorBase catch _ => pure anchorBase
  let melDir := anchorReal / ".melpomene"
  let venvsDir := melDir / "venvs"
  if let .error e := ← ensureDirRaceSafe melDir then return .error e
  let giPath := melDir / ".gitignore"
  if (← lstatType? giPath).isNone then
    let _ ← writeFileAtomicLocked melDir.toString ".gitignore" "*\n".toUTF8 (overwrite := false)
  if let .error e := ← ensureDirRaceSafe venvsDir then return .error e
  let effRepoRoot ←
    if commitSha?.isSome then pure repoRootDir
    else
      let probeDir := if projectDir.isEmpty then "." else projectDir
      match ← resolveRepo probeDir with
      | .ok (gitTop, _) => pure gitTop
      | .error _        => pure repoRootDir
  let projCwd ← resolveUvProjectDir spec.noProject projectDir effRepoRoot
  let uvVer ← queryUvVersion uvBin
  let info ← if spec.noProject then pure ({} : UvProjectInfo) else inspectUvProject projCwd effRepoRoot
  let installsProj := info.installsProject spec
  let needsSrcKey := info.needsSourceKey spec
  let extraLockPath? : Option System.FilePath ←
    match info.uvLockPath? with
    | none => pure none
    | some lp =>
      let localLock := System.FilePath.mk projCwd / "uv.lock"
      let lpReal ← try IO.FS.realPath lp catch _ => pure lp
      let locReal ← try IO.FS.realPath localLock catch _ => pure localLock
      pure (if lpReal == locReal then none else some lp)
  let lockPath := (melDir / ".venvs.lock").toString
  let useLockPath := (melDir / ".venvs.use.lock").toString
  let writeReadyStamp (vKey : String) (vDir : System.FilePath) (vPy : String) : IO (Except String Unit) := do
    let stampPath := vDir / ".mel_uv_ready"
    let postFindPy := (← queryUvResolvedPython uvBin spec projCwd).getD ""
    let postVenvReal ← try pure (← IO.FS.realPath ⟨vPy⟩).toString catch _ => pure ""
    let stampBody := s!"{vKey}\n{postFindPy}\n{postVenvReal}\n"
    match ← writeFileAtomicLocked vDir.toString ".mel_uv_ready" stampBody.toUTF8 (overwrite := true) with
    | .ok => return .ok ()
    | .nonRegularTarget => return .error s!"refusing to write uv venv stamp '{stampPath}': target is not a regular file"
    | .alreadyExists => return .error s!"failed to write uv venv stamp '{stampPath}': already exists"
    | .ioError msg => return .error s!"failed to write uv venv stamp '{stampPath}': {msg}"
  let finalizeVenv (vKey : String) (vDir : System.FilePath) (vPy : String) :
      IO (Except String String) := do
    touchUvUsedStamp vDir
    let curLocks ← activeUvUseLocksRef.get
    let alreadyHoldingUse := curLocks.any (·.1 == useLockPath)
    if !alreadyHoldingUse then
      let _ ← tryWithFileLock useLockPath (evictOldUvVenvs venvsDir vKey)
    if let .error e := ← ensureUvUseLockHeld useLockPath then
      return .error s!"failed to acquire shared uv venv use lock: {e}"
    return .ok vPy
  let checkCacheHit (vKey : String) (vDir : System.FilePath) (vPy : String) : IO Bool := do
    let stampPath := vDir / ".mel_uv_ready"
    if (← lstatType? stampPath) != some .file || !(← isExecutable vPy) then return false
    let hasProjMarker := (← lstatType? (vDir / ".mel_uv_project_installed")) == some .file
    if hasProjMarker != installsProj then return false
    let hasOwnedMarker := (← lstatType? (vDir / ".mel_uv_local_owned")) == some .file
    if hasOwnedMarker != needsSrcKey then return false
    let curVenvReal ← try pure (← IO.FS.realPath ⟨vPy⟩).toString catch _ => return false
    if !(← isExecutable curVenvReal) then return false
    let stampedRaw ← try IO.FS.readFile stampPath catch _ => return false
    let lines := stampedRaw.splitOn "\n"
    let stampedKey := (lines[0]?.getD "").trimAscii
    if stampedKey != vKey.toSlice then return false
    let stampedFind := (lines[1]?.getD "").trimAscii
    let stampedReal := (lines[2]?.getD "").trimAscii
    if !stampedReal.isEmpty && stampedReal != curVenvReal.toSlice then return false
    if !stampedFind.isEmpty then
      if let some curFind ← queryUvResolvedPython uvBin spec projCwd then
        if curFind.toSlice != stampedFind && curFind != curVenvReal then
          return false
    return true
  let buildIntoVenv (vKey : String) (vDir : System.FilePath)
      (reinstallPkgs : List String := []) : IO (Except String String) := do
    let vPy := (vDir / "bin" / "python").toString
    let stampPath := vDir / ".mel_uv_ready"
    match ← lstatType? vDir with
    | none => pure ()
    | some .dir =>
      let _ ← chmodTreeNoFollow vDir.toString
    | some _ => return .error s!"refusing to provision into non-directory '{vDir}'"
    match ← lstatType? stampPath with
    | none => pure ()
    | some .file =>
      try IO.FS.removeFile stampPath
      catch e => return .error s!"failed to clear stale uv venv stamp '{stampPath}': {e}"
    | some _ => return .error s!"refusing to provision into '{vDir}': '{stampPath}' is not a regular file"
    if !quiet then
      IO.eprintln s!"[mel] Provisioning {spec.summary} for runtime '{rtLabel}'..."
    let venvArgs := #[uvBin, "venv", "--python", spec.python] ++ uvPrefArgs spec ++ #["--clear", vDir.toString]
    let venvRes ← execTimed venvArgs projCwd 300000 #[] uvScrubEnvAll
    if !venvRes.succeeded then
      return .error s!"uv venv failed for runtime '{rtLabel}' (python='{spec.python}') {venvRes.errSummary}"
    if !(← isExecutable vPy) then
      return .error s!"uv venv succeeded for runtime '{rtLabel}' but '{vPy}' is not executable"
    warnIfFreeThreadedUnexpected rtLabel spec vPy projCwd quiet
    let offlineArgs : Array String := if spec.offline then #["--offline"] else #[]
    let mut reinstallArgs : Array String := #[]
    for pkg in reinstallPkgs do
      reinstallArgs := reinstallArgs.push "--reinstall-package" |>.push pkg
    if !spec.noProject then
      if info.hasUvLock && info.hasPyproj then
        let mut syncArgs : Array String :=
          #[uvBin, "sync", "--active", "--frozen", "--no-editable", "--python", vPy] ++ offlineArgs ++ reinstallArgs
        if spec.allExtras then syncArgs := syncArgs.push "--all-extras"
        else
          for ex in spec.extras do syncArgs := syncArgs.push "--extra" |>.push ex
        if spec.noDefaultGroups || !spec.groups.isEmpty then
          syncArgs := syncArgs.push "--no-default-groups"
          for g in spec.groups do syncArgs := syncArgs.push "--group" |>.push g
        else if spec.noDev then
          syncArgs := syncArgs.push "--no-dev"
        if spec.noInstallProject then
          syncArgs := syncArgs.push "--no-install-project"
        if !spec.packages.isEmpty then
          syncArgs := syncArgs.push "--inexact"
        let syncRes ← execTimed syncArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
        if !syncRes.succeeded then
          return .error s!"uv sync failed for runtime '{rtLabel}' {syncRes.errSummary}"
        if !spec.packages.isEmpty then
          let pipArgs := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ spec.packages.toArray
          let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
          if !pipRes.succeeded then
            return .error s!"uv pip install (packages) failed for runtime '{rtLabel}' {pipRes.errSummary}"
      else if (info.hasPyproj && !info.isToolOnlyPyproj) || info.hasSetup then
        if spec.allExtras && !info.hasPyproj then
          return .error s!"runtime '{rtLabel}': 'all_extras = true' requires pyproject.toml (cannot enumerate extras from setup.py/setup.cfg alone)"
        -- When installing `.` without a discoverable package name (e.g. `setup.py`-only or dynamic
        -- name), fall back to `--reinstall` so `~/.cache/uv` cannot serve a stale local wheel.
        let pipReinstallArgs :=
          if installsProj && reinstallPkgs.isEmpty then #["--reinstall"] else reinstallArgs
        let mut pipArgs : Array String := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ pipReinstallArgs
        let mut hasTarget := false
        if installsProj then
          if spec.allExtras then
            pipArgs := pipArgs ++ #["-r", "pyproject.toml", "--all-extras", "."]
            hasTarget := true
          else if !spec.extras.isEmpty then
            pipArgs := pipArgs ++ #[s!".[{String.intercalate "," spec.extras}]"]
            hasTarget := true
          else
            pipArgs := pipArgs ++ #["."]
            hasTarget := true
        else if info.hasPyproj then
          pipArgs := pipArgs ++ #["-r", "pyproject.toml"]
          if spec.allExtras then
            pipArgs := pipArgs.push "--all-extras"
          else
            for ex in spec.extras do pipArgs := pipArgs.push "--extra" |>.push ex
          hasTarget := true
        for g in spec.groups do
          pipArgs := pipArgs.push "--group" |>.push g
          hasTarget := true
        for pkg in spec.packages do
          pipArgs := pipArgs.push pkg
          hasTarget := true
        if hasTarget then
          let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
          if !pipRes.succeeded then
            return .error s!"uv pip install failed for runtime '{rtLabel}' {pipRes.errSummary}"
      else if info.hasReqs then
        let pipArgs := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++
                       #["-r", "requirements.txt"] ++ spec.packages.toArray
        let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
        if !pipRes.succeeded then
          return .error s!"uv pip install failed for runtime '{rtLabel}' {pipRes.errSummary}"
      else if !spec.packages.isEmpty then
        let pipArgs := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ spec.packages.toArray
        let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
        if !pipRes.succeeded then
          return .error s!"uv pip install failed for runtime '{rtLabel}' {pipRes.errSummary}"
    else if !spec.packages.isEmpty then
      let pipArgs := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ spec.packages.toArray
      let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
      if !pipRes.succeeded then
        return .error s!"uv pip install failed for runtime '{rtLabel}' {pipRes.errSummary}"
    let projFlag := vDir / ".mel_uv_project_installed"
    if installsProj then
      match ← writeFileAtomicLocked vDir.toString ".mel_uv_project_installed" "1\n".toUTF8 (overwrite := true) with
      | .ok => pure ()
      | .nonRegularTarget => return .error s!"refusing to write uv project marker '{projFlag}': target is not a regular file"
      | .alreadyExists => return .error s!"failed to write uv project marker '{projFlag}': already exists"
      | .ioError msg => return .error s!"failed to write uv project marker '{projFlag}': {msg}"
    else
      match ← lstatType? projFlag with
      | none => pure ()
      | some .file =>
        try IO.FS.removeFile projFlag
        catch e => return .error s!"failed to remove stale uv project marker '{projFlag}': {e}"
      | some _ => return .error s!"refusing to use '{vDir}': '{projFlag}' is not a regular file"
    let ownedFlag := vDir / ".mel_uv_local_owned"
    if needsSrcKey then
      let ownedPfxs ← extractInstalledLocalOwnedPrefixes vDir projCwd effRepoRoot reinstallPkgs
      let body :=
        if ownedPfxs.isEmpty then "1\n"
        else "1\n" ++ String.intercalate "\n" ownedPfxs ++ "\n"
      match ← writeFileAtomicLocked vDir.toString ".mel_uv_local_owned" body.toUTF8 (overwrite := true) with
      | .ok => pure ()
      | .nonRegularTarget => return .error s!"refusing to write uv ownership marker '{ownedFlag}': target is not a regular file"
      | .alreadyExists => return .error s!"failed to write uv ownership marker '{ownedFlag}': already exists"
      | .ioError msg => return .error s!"failed to write uv ownership marker '{ownedFlag}': {msg}"
    else
      match ← lstatType? ownedFlag with
      | none => pure ()
      | some .file =>
        try IO.FS.removeFile ownedFlag
        catch e => return .error s!"failed to remove stale uv ownership marker '{ownedFlag}': {e}"
      | some _ => return .error s!"refusing to use '{vDir}': '{ownedFlag}' is not a regular file"
    match ← writeReadyStamp vKey vDir vPy with
    | .ok ()   => return .ok vPy
    | .error e => return .error e
  let res ← withFileLock lockPath do
    let sourceFp ←
      if !needsSrcKey then pure ""
      else
        let relSub ← relProjSubdir effRepoRoot projCwd
        match commitSha? with
        | some sha =>
          let hasGitmodules ←
            if effRepoRoot.isEmpty then pure false
            else pure ((← lstatType? (System.FilePath.mk effRepoRoot / ".gitmodules")) == some .file)
          if submoduleStamps.isEmpty && !hasGitmodules then
            pure s!"git:{sha}:{relSub}"
          else
            let sortedSubs := submoduleStamps.qsort fun a b =>
              if a.1 != b.1 then a.1 < b.1 else a.2 < b.2
            let mut sh : UInt64 := fnv1a64OffsetBasis
            sh := fnv1a64HashStr sh (toString sortedSubs.size)
            for (subRel, subSha) in sortedSubs do
              sh := fnv1a64HashStr sh subRel
              sh := fnv1a64HashStr sh subSha
            pure s!"git:{sha}:{relSub}:sub={u64ToHex16 sh}"
        | none =>
          let fp ← projectSourceFingerprint projCwd
          pure s!"wt:{fp}:{relSub}"
    let venvKey ← computeUvVenvKey spec projCwd uvVer sourceFp extraLockPath?
    let venvDir := venvsDir / venvKey
    let venvPy := (venvDir / "bin" / "python").toString
    if ← checkCacheHit venvKey venvDir venvPy then
      return ← finalizeVenv venvKey venvDir venvPy
    let reinstallPkgs := if needsSrcKey then info.reinstallPkgsFor spec else []
    match ← buildIntoVenv venvKey venvDir reinstallPkgs with
    | .error e     => return .error e
    | .ok builtPy  => return ← finalizeVenv venvKey venvDir builtPy
  match res with
  | .error lockErr => return .error s!"failed to lock uv venv cache: {lockErr}"
  | .ok inner      => return inner

/-- Canonical effective extras for a resolved `uv` runtime (normalizing `extras? = none` with
    empty defaults and explicit `extras? = some []` to the same key, while keeping differing
    defaults distinct and returning `none` for non-uv runtimes). -/
public def uvEffectiveExtras? (uvSpec? : Option UvRuntimeSpec) : Option MatrixExtrasOpt :=
  uvSpec?.map fun sp =>
    ({ extras := sp.extras, allExtras := sp.allExtras } : MatrixExtrasOpt).canonical

/-- Resolve the `{input}` value substituted by `resolveTemplateArgvSpecWithUvIO` (explicit override,
    falling back to `scales.getLast?` when `allowLastScale = true` and `cmdTemplate` uses `{input}`). -/
public def resolvedBenchInput? (cmdTemplate : String) (scales : List String)
    (inputOverride? : Option String) (allowLastScale : Bool := true) : Option String :=
  if containsPlaceholder cmdTemplate "input" then
    inputOverride? <|> (if allowLastScale then scales.getLast? else none)
  else
    inputOverride?

/-- Fully resolved runtime metadata (executable path plus optional `uv` or structured command
    runtime `args`, `env`, and explicit `jit` setting). When `uv` provisioning is deferred for a
    git-ref comparison, `uvSpec?` is `some spec` and `exe?` is `none` until materialized per worktree. -/
public structure ResolvedRuntime where
  label?   : Option String := none
  exe?     : Option String := none
  uvSpec?  : Option UvRuntimeSpec := none
  cmdSpec? : Option CommandRuntimeSpec := none
  args     : Array String := #[]
  env      : Array (String × String) := #[]
  jit?     : Option Bool := none
  deriving Repr, BEq, Inhabited

/-- True when this runtime represents a `uv`-managed environment whose provisioning is deferred
    until per-worktree materialization. -/
public def ResolvedRuntime.isDeferredUv (r : ResolvedRuntime) : Bool :=
  r.uvSpec?.isSome && r.exe?.isNone

/-- Resolve a runtime identifier, `[runtimes]` alias, `[runtimes.<name>]` `uv` or command runtime
    table, or inline `uv:<python>` spec to a `ResolvedRuntime`. -/
public def resolveRuntimeSpecWithUv (rt : String) (aliases : List (String × String) := [])
    (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (cmdRuntimes : List (String × CommandRuntimeSpec) := [])
    (projectDir : String := ".") (anchorDir : String := ".") (quiet : Bool := false)
    (deferUvProvision : Bool := false) (repoRootDir : String := "")
    (uvDefaults : UvDefaults := {}) (extrasOverride? : Option MatrixExtrasOpt := none) :
    IO (Except String ResolvedRuntime) := do
  let trimmed := rt.trimAscii.copy
  if trimmed.isEmpty then return .error "runtime cannot be empty"
  let resolvePlainExe (target : String) : IO (Except String String) := do
    if let some ex := extrasOverride? then
      if !ex.isEmpty then
        return .error s!"runtime '{trimmed}': {ex.display} (--extra/--all-extras) requires a uv-managed runtime (e.g. 'uv:3.15' or [runtimes.<name>])"
    if target.contains '/' then
      if target.startsWith "/" then
        if !(← isExecutable target) then
          if target == trimmed then
            return .error s!"runtime '{trimmed}' is not an executable file"
          else
            return .error s!"runtime '{trimmed}' ('{target}') is not an executable file"
      return .ok target
    if let some bin ← findInPath target then return .ok bin
    if target.startsWith "cpython" then
      let suffix := target.drop 7
      let candidates := if suffix.isEmpty then ["python3", "python"] else ["python" ++ suffix.copy]
      for cand in candidates do
        if let some bin ← findInPath cand then return .ok bin
      let tried := String.intercalate "' or '" candidates
      return .error s!"runtime '{trimmed}' (resolved as '{tried}') not found in PATH"
    if target == trimmed then return .error s!"runtime '{trimmed}' not found in PATH"
    return .error s!"runtime '{trimmed}' (aliased to '{target}') not found in PATH"
  let resolveUvSpec (baseSpec : UvRuntimeSpec) : IO (Except String ResolvedRuntime) := do
    let spec ← match extrasOverride? with
      | none    => pure baseSpec
      | some ex =>
        match baseSpec.applyExtrasOverride ex with
        | .ok s    => pure s
        | .error e => return .error s!"runtime '{trimmed}': {e}"
    if deferUvProvision then
      if (← findInPath "uv").isNone then
        return .error s!"runtime '{trimmed}' ({spec.summary}) requires 'uv' for auto-provisioning, but 'uv' was not found in PATH"
      return .ok {
        label? := some trimmed,
        exe? := none,
        uvSpec? := some spec, jit? := spec.jit
      }
    match ← provisionUvRuntime trimmed spec projectDir anchorDir quiet repoRootDir with
    | .ok exe  => return .ok { label? := some trimmed, exe? := some exe, uvSpec? := some spec, jit? := spec.jit }
    | .error e => return .error e
  if let some spec := uvRuntimes.find? (·.1 == trimmed) |>.map Prod.snd then
    return ← resolveUvSpec spec
  if let some spec := cmdRuntimes.find? (·.1 == trimmed) |>.map Prod.snd then
    match ← resolvePlainExe spec.exe with
    | .error e => return .error e
    | .ok exe  =>
      return .ok {
        label? := some trimmed, exe? := some exe, cmdSpec? := some spec,
        args := spec.args.toArray, env := spec.env.toArray, jit? := spec.jit
      }
  let target := (aliases.find? (·.1 == trimmed) |>.map Prod.snd).getD trimmed
  match parseInlineUvRuntimeSpec target with
  | .error e => return .error e
  | .ok (some rawSpec) =>
    match rawSpec.applyDefaults uvDefaults with
    | .error e => return .error s!"runtime '{trimmed}': {e}"
    | .ok spec => return ← resolveUvSpec spec
  | .ok none =>
    if !trimmed.contains '/' && (trimmed.contains '[' || trimmed.contains ']') then
      let basePart := ((trimmed.splitOn "[").headD "").trimAscii.copy
      let hint :=
        if !basePart.isEmpty && (uvRuntimes.any (·.1 == basePart) || aliases.any (·.1 == basePart) || cmdRuntimes.any (·.1 == basePart)) then
          s!" (pass '--runtime {basePart}' with '--extra <name>' / '--all-extras' / '--no-extras')"
        else
          " (pass '--extra <name>' / '--all-extras' / '--no-extras' separately from '--runtime')"
      return .error s!"runtime '{trimmed}': bracketed '[extras]' syntax is not supported{hint}"
    match ← resolvePlainExe target with
    | .error e => return .error e
    | .ok exe  => return .ok { label? := some trimmed, exe? := some exe }

/-- Resolve a runtime identifier, `[runtimes]` alias, `[runtimes.<name>]` `uv` spec, or inline
    `uv:<python>` spec (inheriting `[uv]` defaults and applying any orthogonal `extrasOverride?`)
    to `(executable, uvSpec?)`. For deferred per-worktree `uv` resolution, use
    `resolveRuntimeSpecWithUv` directly. -/
public def resolveRuntimeExeWithUv (rt : String) (aliases : List (String × String) := [])
    (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (projectDir : String := ".") (anchorDir : String := ".") (quiet : Bool := false)
    (repoRootDir : String := "")
    (uvDefaults : UvDefaults := {}) (extrasOverride? : Option MatrixExtrasOpt := none)
    (cmdRuntimes : List (String × CommandRuntimeSpec) := []) :
    IO (Except String (String × Option UvRuntimeSpec)) := do
  match ← resolveRuntimeSpecWithUv rt aliases uvRuntimes cmdRuntimes projectDir anchorDir quiet
      (deferUvProvision := false) repoRootDir uvDefaults extrasOverride? with
  | .error e => return .error e
  | .ok r    =>
    match r.exe? with
    | some exe => return .ok (exe, r.uvSpec?)
    | none     => return .error s!"runtime '{rt}' resolved without an executable path"

/-- Return the canonical PEP 405 virtualenv root directory for `exePath` when
    `<venv>/bin/<exe>` has a sibling `<venv>/pyvenv.cfg`, without dereferencing the final
    executable symlink (so distinct virtualenvs sharing a base interpreter return distinct roots). -/
public def venvRootOfExe? (exePath : System.FilePath) : IO (Option System.FilePath) := do
  let some binDir := exePath.parent | return none
  let binReal ← try IO.FS.realPath binDir catch _ => return none
  let some venvDir := binReal.parent | return none
  if ← (venvDir / "pyvenv.cfg").pathExists then
    try return some (← IO.FS.realPath venvDir)
    catch _ => return some venvDir
  return none

def readUpTo (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let first ← h.read n.toUSize
  if first.size == 0 || first.size >= n then return first
  let mut buf := first
  while buf.size < n do
    let chunk ← h.read (n - buf.size).toUSize
    if chunk.size == 0 then break
    buf := buf ++ chunk
  return buf

def filesHaveIdenticalBytes (pathA pathB : System.FilePath) : IO Bool := do
  try
    IO.FS.withFile pathA .read fun hA =>
      IO.FS.withFile pathB .read fun hB => do
        let chunkBytes : Nat := 65536
        let mut done := false
        let mut equal := true
        while !done do
          let chunkA ← readUpTo hA chunkBytes
          let chunkB ← readUpTo hB chunkBytes
          if chunkA != chunkB then
            equal := false
            done := true
          else if chunkA.size == 0 then
            done := true
        return equal
  catch _ => return false

/-- Detect when two executable references in a local runtime-pair A/B comparison resolve to the
    same file or have byte-for-byte identical contents (via O(1)-memory streaming comparison).
    Distinct PEP 405 virtualenvs sharing a base interpreter are not treated as identical.
    Returns an explanatory warning message, or `none` if they differ or cannot be compared. -/
public def warnIdenticalExecutables (exeA exeB : String) (cwd : String := ".") : IO (Option String) := do
  let resolveOne (exe : String) : IO (Option System.FilePath) := do
    if exe.isEmpty then return none
    if exe.contains '/' then
      if exe.startsWith "/" then return some ⟨exe⟩
      else
        let base : System.FilePath := if cwd.isEmpty then ⟨"."⟩ else ⟨cwd⟩
        return some (base / exe)
    else
      try return (← findInPath exe).map System.FilePath.mk
      catch _ => return none
  let some pathA ← resolveOne exeA | return none
  let some pathB ← resolveOne exeB | return none
  let venvA? ← venvRootOfExe? pathA
  let venvB? ← venvRootOfExe? pathB
  if (venvA?.isSome || venvB?.isSome) && venvA? != venvB? then
    return none
  let realA ← try IO.FS.realPath pathA catch _ => return none
  let realB ← try IO.FS.realPath pathB catch _ => return none
  if realA == realB then
    return some s!"baseline and candidate resolve to the same executable ({realA})"
  let metaA ← try realA.metadata catch _ => return none
  let metaB ← try realB.metadata catch _ => return none
  if metaA.type == .file && metaB.type == .file && metaA.byteSize == metaB.byteSize then
    if ← filesHaveIdenticalBytes realA realB then
      return some s!"baseline and candidate executables have identical contents ({exeA} and {exeB})"
  return none

/-- Inspect a PEP 405 `pyvenv.cfg` file for JIT vs non-JIT implementation.
    `implementation` is authoritative (e.g. `CPython` -> `some false`, `PyPy` -> `some true`),
    preventing false positives from unrelated user/directory names in `home`. -/
def pyvenvCfgJit? (cfgPath : System.FilePath) : IO (Option Bool) := do
  if !(← cfgPath.pathExists) then return none
  let text ← try IO.FS.readFile cfgPath catch _ => return none
  let mut impl? : Option String := none
  let mut baseExe? : Option String := none
  let mut home? : Option String := none
  for line in text.splitOn "\n" do
    match line.splitOn "=" with
    | k :: v :: vRest =>
      let key := k.trimAscii.copy.toLower
      let val := (String.intercalate "=" (v :: vRest)).trimAscii.copy
      if key == "implementation" then impl? := some val
      else if key == "base-executable" || key == "executable" then
        if baseExe?.isNone then baseExe? := some val
      else if key == "home" then home? := some val
    | _ => pure ()
  if let some impl := impl? then
    return some (runtimeLooksLikeJit impl)
  if let some be := baseExe? then
    if runtimeLooksLikeJit be then return some true
  if let some h := home? then
    -- Check only the trailing path components of `home` (e.g. `.../pypy-3.12/bin`), not ancestor user dirs.
    let hp : System.FilePath := ⟨h⟩
    let segs : List (Option String) := [
      hp.fileName,
      hp.parent.bind (·.fileName),
      (hp.parent.bind (·.parent)).bind (·.fileName)
    ]
    if segs.any (·.any runtimeLooksLikeJit) then
      return some true
  return none

def exePyvenvJit? (exePath : System.FilePath) : IO (Option Bool) := do
  match ← venvRootOfExe? exePath with
  | some venvRoot => pyvenvCfgJit? (venvRoot / "pyvenv.cfg")
  | none          => return none

/-- Classify whether a runtime target is a JIT runtime, honoring explicit `jit = true/false`,
    then inspecting the resolved executable (resolving bare names via `PATH`, canonical parent
    `pyvenv.cfg`, and symlink target `realPath`), falling back to `rtLabel?` for opaque wrappers. -/
public def detectRuntimeIsJit (explicitJit? : Option Bool) (rtLabel? rtExe? : Option String)
    (anchorDir : String := ".") : IO Bool := do
  if let some j := explicitJit? then return j
  if let some exe := rtExe? then
    if runtimeLooksLikeJit exe then return true
    let exePath? : Option System.FilePath ←
      if exe.startsWith "/" then pure (some ⟨exe⟩)
      else if exe.contains '/' then
        let base := if anchorDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk anchorDir
        pure (some (base / exe))
      else
        pure ((← findInPath exe).map System.FilePath.mk)
    if let some exePath := exePath? then
      if let some v := ← exePyvenvJit? exePath then return v
      let realExe? ← try pure (some (← IO.FS.realPath exePath)) catch _ => pure none
      if let some realExe := realExe? then
        if runtimeLooksLikeJit realExe.toString then return true
        if let some v := ← exePyvenvJit? realExe then return v
  if let some lbl := rtLabel? then
    if runtimeLooksLikeJit lbl then return true
  return false

/-- Classify whether a runtime (including optional `uv` spec) is a JIT, returning
    `(explicitJit?, detectedIsJit)` with precedence: explicit `jit` override > `uv` python
    name > resolved executable/pyvenv inspection > runtime label. -/
public def detectUvRuntimeIsJit (benchJit? : Option Bool) (uvSpec? : Option UvRuntimeSpec)
    (rtLabel? resolvedExe? : Option String) (argv : Array String)
    (anchorDir : String := ".") (rtJit? : Option Bool := none) : IO (Option Bool × Bool) := do
  let explicitJit? := benchJit? <|> uvSpec?.bind (·.jit) <|> rtJit?
  let jitOv := explicitJit? <|>
    (uvSpec?.bind fun s => if runtimeLooksLikeJit s.python then some true else none)
  let exeForJit := match resolvedExe? with
    | some e => some e
    | none   => if uvSpec?.isSome then none else argv[0]?.filter (!containsPlaceholder · "runtime")
  let isJit ← detectRuntimeIsJit jitOv (rtLabel? <|> uvSpec?.map (·.python))
    exeForJit anchorDir
  return (explicitJit?, isJit)

/-- Expand `{repo_root}` and `[vars]` placeholders across already-tokenized argv in a single
    simultaneous pass (never re-scanning substituted values and leaving shell `${...}` and
    unknown `{...}` untouched). -/
public def expandCommandTokens (toks : Array String) (repoRoot : String)
    (vars : List (String × String) := []) : Array String :=
  let bindings := (if repoRoot.isEmpty then [] else [("repo_root", repoRoot)]) ++ vars
  if bindings.isEmpty then toks else toks.map (expandBracedPlaceholders · bindings)

/-- Expand tokenized command `rawTokens` with `bindings`, splicing `rtArgs` right after `rtExe?`
    whenever a standalone `"{runtime}"` token appears, and failing closed if `rtArgs` is non-empty
    while `{runtime}` is embedded inside a larger token (e.g. `--bin={runtime}`). -/
public def expandTokensWithRuntime (rawTokens : Array String) (bindings : List (String × String))
    (rtExe? : Option String) (rtArgs : Array String) (rtLabel : String) :
    Except String (Array String) := do
  let mut out : Array String := Array.emptyWithCapacity (rawTokens.size + rtArgs.size)
  for tok in rawTokens do
    if tok == "{runtime}" then
      match rtExe? with
      | some exe =>
        out := out.push exe
        for a in rtArgs do out := out.push a
      | none =>
        out := out.push (expandBracedPlaceholders tok bindings)
    else if containsPlaceholder tok "runtime" && !rtArgs.isEmpty then
      throw s!"runtime '{rtLabel}' defines 'args' and requires a standalone '\{runtime}' token (cannot embed inside '{tok}')"
    else
      out := out.push (expandBracedPlaceholders tok bindings)
  return out

/-- Resolve `{runtime}` (including `uv`-managed and structured command runtimes) for a command
    template's unexpanded tokens. -/
public def resolveTemplateRuntimeSpecWithUvIO (rawTokens : Array String)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (cmdRuntimes : List (String × CommandRuntimeSpec) := [])
    (repoRoot : String := "") (projectDir : String := ".") (anchorDir : String := ".")
    (quiet : Bool := false) (deferUvProvision : Bool := false)
    (uvDefaults : UvDefaults := {}) (extrasOverride? : Option MatrixExtrasOpt := none)
    (cmdLabel : String := "benchmark command")
    (runtimeFlagsHint : String := "--runtime/--base-runtime/--cand-runtime") :
    IO (Except String ResolvedRuntime) := do
  let hasRuntime := rawTokens.any (containsPlaceholder · "runtime")
  if hasRuntime then
    match runtimeName? with
    | none =>
      return .error s!"{cmdLabel} contains '\{runtime}' but neither --runtime nor runtimes is set"
    | some rt =>
      let trimmed := rt.trimAscii.copy
      resolveRuntimeSpecWithUv trimmed aliases uvRuntimes cmdRuntimes projectDir anchorDir quiet deferUvProvision repoRoot uvDefaults extrasOverride?
  else
    if explicitRuntime then
      return .error s!"a runtime flag ({runtimeFlagsHint}) was specified but {cmdLabel} does not contain '\{runtime}'"
    if extrasOverride?.isSome then
      return .error s!"an extras flag (--extra/--all-extras/--no-extras) was specified but {cmdLabel} does not contain '\{runtime}'"
    return .ok {}

/-- Unexpanded command template plus already-resolved non-runtime bindings, enabling single-pass
    materialization once a deferred or per-worktree `uv` runtime executable is provisioned
    (never re-scanning substituted values and never using sentinel strings or blind `String.replace`). -/
public structure RuntimeArgvTemplate where
  rawTokens   : Array String
  bindings    : List (String × String) := []
  extraArgs   : Array String := #[]
  runtimeArgs : Array String := #[]
  runtimeName : String := ""
  deriving Repr, BEq, Inhabited

/-- Materialize `tpl` for concrete runtime executable `exe` in a single simultaneous pass. -/
public def RuntimeArgvTemplate.materialize (tpl : RuntimeArgvTemplate) (exe : String) :
    Except String (Array String) := do
  let allBindings := tpl.bindings ++ [("runtime", exe)]
  let argv0 ← expandTokensWithRuntime tpl.rawTokens allBindings (some exe) tpl.runtimeArgs tpl.runtimeName
  let argv := if tpl.extraArgs.isEmpty then argv0 else argv0 ++ tpl.extraArgs
  if !hasValidExe argv then
    throw "benchmark command must be non-empty"
  return argv

/-- Full template expansion returning `(argv, ResolvedRuntime, argvTemplate?)`, preserving a
    structured `RuntimeArgvTemplate` for `uv`-managed runtimes so per-worktree materialization
    expands cleanly in a single pass without sentinel strings or substring replacement. -/
public def resolveTemplateTargetWithUvIO (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (cmdRuntimes : List (String × CommandRuntimeSpec) := [])
    (repoRoot : String := "") (projectDir : String := ".") (anchorDir : String := ".")
    (quiet : Bool := false) (deferUvProvision : Bool := false)
    (uvDefaults : UvDefaults := {}) (varSubsts : List (String × String) := [])
    (extraArgs : String := "") (extrasOverride? : Option MatrixExtrasOpt := none)
    (vars : List (String × String) := []) :
    IO (Except String (Array String × ResolvedRuntime × Option RuntimeArgvTemplate)) := do
  let rawTokens := splitArgv cmdTemplate
  if !hasValidExe rawTokens then
    return .error "benchmark command must be non-empty"
  let rt ← match ← resolveTemplateRuntimeSpecWithUvIO rawTokens runtimeName? explicitRuntime
      aliases uvRuntimes cmdRuntimes repoRoot projectDir anchorDir quiet deferUvProvision uvDefaults
      extrasOverride? with
    | .error e => return .error e
    | .ok res  => pure res
  let hasInput := rawTokens.any (containsPlaceholder · "input")
  let resolvedInputVal? ←
    if hasInput then
      let val? := inputFlag? <|> (if allowLastScale then scales.getLast? else none)
      match val? with
      | some v => pure (some v)
      | none =>
        if allowLastScale then
          return .error "benchmark command contains '{input}' but neither --input nor scales is set"
        else
          return .error "--cmd contains '{input}' but --input was not set"
    else
      if inputFlag?.isSome then
        return .error "--input was specified but benchmark command does not contain '{input}'"
      pure none
  let nonRtBindings : List (String × String) :=
    (if repoRoot.isEmpty then [] else [("repo_root", repoRoot)]) ++
    vars ++
    varSubsts ++
    (match resolvedInputVal? with | some v => [("input", v)] | none => [])
  let trimmedExtra := extraArgs.trimAscii
  let extraArgToks := if trimmedExtra.isEmpty then #[] else splitArgv trimmedExtra.copy
  let bindings := nonRtBindings ++ (match rt.exe? with | some exe => [("runtime", exe)] | none => [])
  let argv0 ← match expandTokensWithRuntime rawTokens bindings rt.exe? rt.args (rt.label?.getD "") with
    | .ok a    => pure a
    | .error e => return .error e
  let argv := if extraArgToks.isEmpty then argv0 else argv0 ++ extraArgToks
  if !hasValidExe argv then
    return .error "benchmark command must be non-empty"
  let tpl? : Option RuntimeArgvTemplate :=
    if rt.uvSpec?.isSome then
      some {
        rawTokens,
        bindings := nonRtBindings,
        extraArgs := extraArgToks,
        runtimeArgs := rt.args,
        runtimeName := rt.label?.getD ""
      }
    else none
  return .ok (argv, rt, tpl?)

/-- Full template expansion returning `(argv, ResolvedRuntime)`, supporting structured
    `CommandRuntimeSpec` `args`, `env`, and `jit` alongside `uv` and string aliases. -/
public def resolveTemplateArgvSpecWithUvIO (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (cmdRuntimes : List (String × CommandRuntimeSpec) := [])
    (repoRoot : String := "") (projectDir : String := ".") (anchorDir : String := ".")
    (quiet : Bool := false) (deferUvProvision : Bool := false)
    (uvDefaults : UvDefaults := {}) (varSubsts : List (String × String) := [])
    (extraArgs : String := "") (extrasOverride? : Option MatrixExtrasOpt := none)
    (vars : List (String × String) := []) :
    IO (Except String (Array String × ResolvedRuntime)) := do
  match ← resolveTemplateTargetWithUvIO cmdTemplate scales inputFlag? allowLastScale
      runtimeName? explicitRuntime aliases uvRuntimes cmdRuntimes repoRoot projectDir anchorDir
      quiet deferUvProvision uvDefaults varSubsts extraArgs extrasOverride? vars with
  | .error e          => return .error e
  | .ok (argv, rt, _) => return .ok (argv, rt)

public def resolveTemplateArgvWithUvIO (cmdTemplate : String) (scales : List String)
    (inputFlag? : Option String) (allowLastScale : Bool)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (repoRoot : String := "") (projectDir : String := ".") (anchorDir : String := ".")
    (quiet : Bool := false) (deferUvProvision : Bool := false)
    (uvDefaults : UvDefaults := {}) (varSubsts : List (String × String) := [])
    (extraArgs : String := "") (extrasOverride? : Option MatrixExtrasOpt := none)
    (vars : List (String × String) := [])
    (cmdRuntimes : List (String × CommandRuntimeSpec) := []) :
    IO (Except String (Array String × Option String × Option String × Option UvRuntimeSpec)) := do
  match ← resolveTemplateArgvSpecWithUvIO cmdTemplate scales inputFlag? allowLastScale
      runtimeName? explicitRuntime aliases uvRuntimes cmdRuntimes repoRoot projectDir anchorDir
      quiet deferUvProvision uvDefaults varSubsts extraArgs extrasOverride? vars with
  | .error e      => return .error e
  | .ok (argv, r) => return .ok (argv, r.label?, r.exe?, r.uvSpec?)

def dirHasProjectMarkers (dir : String) : IO Bool := do
  let (lang, _, _) ← detectLanguage dir
  if lang != "unknown" then return true
  let p : System.FilePath := ⟨dir⟩
  for mf in ["uv.lock", "uv.toml", "setup.cfg", "requirements.txt"] do
    if ← (p / mf).pathExists then return true
  return false

/-- Resolve `(projectAnchorDir, effectiveConfigPath?, fallbackRepoRoot?)` consistently across all
    CLI subcommands:
    - With `--config <cp>`: when `requireGitAnchor = true` (git-ref `compare`/`probe`), anchor to
      `<cp>`'s parent dir only when inside a git repo, else `"."`; when `requireGitAnchor = false`
      (`diagnose`, `store`, local runtime-pair A/B), also accept project markers or non-git CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo and
      `<repoRoot>/melpomene.toml` exists, anchor to `repoRoot`; otherwise return `(".", none, some repoRoot)`. -/
public def resolveConfigAnchorAndPath (cfgOpt? : Option String) (requireGitAnchor : Bool := false) :
    IO (String × Option String × Option String) := do
  match cfgOpt? with
  | some cp =>
    let parentDir := (System.FilePath.mk cp).parent.map (·.toString) |>.getD "."
    let anchor ← match ← resolveRepo parentDir with
      | .ok _ => pure parentDir
      | .error _ =>
        if requireGitAnchor then pure "."
        else if ← dirHasProjectMarkers parentDir then pure parentDir
        else match ← resolveRepo "." with
          | .ok _    => pure "."
          | .error _ => pure parentDir
    return (anchor, some cp, none)
  | none =>
    if ← System.FilePath.pathExists ⟨"melpomene.toml"⟩ then
      return (".", none, none)
    match ← resolveRepo "." with
    | .ok (repoRoot, _) =>
      let rootCfg := System.FilePath.mk repoRoot / "melpomene.toml"
      if ← rootCfg.pathExists then
        return (repoRoot, some rootCfg.toString, none)
      return (".", none, some repoRoot)
    | .error _ => return (".", none, none)

/-- Resolve `(config, projectAnchorDir, configLabel, buildAtRepoRoot)` for git-ref comparison:
    - With `--config <p>`: anchor to `<p>`'s parent dir when inside a git repo, else CWD.
    - Without `--config`: prefer `./melpomene.toml`; if absent inside a git repo, fall back to
      `<repoRoot>/melpomene.toml` anchored to `repoRoot`, or detect language/build at `repoRoot`
      while keeping command execution in CWD (`buildAtRepoRoot = true`). -/
public def loadCompareConfig (cfgOpt : Option String) : IO (Except String (Config × String × String × Bool)) := do
  let wrap (anchor label : String) (atRoot : Bool) (res : Except String Config) :=
    res.map fun cfg => (cfg, anchor, label, atRoot)
  let (anchor, cfgPath?, fallbackRepoRoot?) ← resolveConfigAnchorAndPath cfgOpt (requireGitAnchor := true)
  match cfgPath? with
  | some cp => return wrap anchor cp false (← loadConfig (some cp) anchor)
  | none =>
    match ← loadConfig none anchor with
    | .error e => return .error e
    | .ok localCfg =>
      match fallbackRepoRoot? with
      | some repoRoot =>
        if localCfg.language != "unknown" then return .ok (localCfg, ".", "melpomene.toml", false)
        else return wrap "." "melpomene.toml" true (← loadConfig none repoRoot)
      | none => return .ok (localCfg, anchor, "melpomene.toml", false)

public def checkStdoutParity (resB resC : ExecResult) : Except String Unit :=
  if !resB.stdoutTruncated && !resC.stdoutTruncated && resB.stdoutBytes == resC.stdoutBytes then
    .ok ()
  else if resB.stdoutTruncated || resC.stdoutTruncated then
    .error "stdout truncated (>4 MiB)"
  else
    .error "stdout differs between baseline and candidate"

public def checkTimingModeParity (expected? : Option Bool) (resB resC : ExecResult) :
    Except String Bool :=
  let bSteady := resB.phaseTiming.isSome
  let cSteady := resC.phaseTiming.isSome
  if bSteady != cSteady then
    .error "timing protocol mismatch: baseline and candidate must both emit READY or neither"
  else match expected? with
    | some exp =>
      if bSteady != exp then
        .error "timing protocol mismatch: READY signal was inconsistent across runs"
      else .ok bSteady
    | none => .ok bSteady

/-- Run baseline and candidate in randomized order, short-circuiting on failure. -/
public def runRandomizedPair (argvB : Array String) (cwdB : String) (argvC : Array String) (cwdC : String)
    (baseTag candTag : String) (phase : String := "")
    (envB : Array (String × String) := #[]) (envC : Array (String × String) := #[])
    (timeoutMs : Nat := 120000) (minStackBytes : Nat := 0)
    (unsetB : Array String := #[]) (unsetC : Array String := #[]) :
    IO (Except String (ExecResult × ExecResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let c ← execTimed argvC cwdC timeoutMs envC unsetC (timingPipe := true) (minStackBytes := minStackBytes)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    let b ← execTimed argvB cwdB timeoutMs envB unsetB (timingPipe := true) (minStackBytes := minStackBytes)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    return .ok (b, c)
  else
    let b ← execTimed argvB cwdB timeoutMs envB unsetB (timingPipe := true) (minStackBytes := minStackBytes)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    let c ← execTimed argvC cwdC timeoutMs envC unsetC (timingPipe := true) (minStackBytes := minStackBytes)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    return .ok (b, c)

private inductive ShortEnvFlagAction where
  | skip
  | dropNext
  | splitInline (s : String)
  | splitNext

private def classifyShortEnvFlag : List Char → ShortEnvFlagAction
  | [] => .skip
  | c :: cs =>
    if c == 'i' || c == 'v' || c == '0' then classifyShortEnvFlag cs
    else if c == 'S' then
      if cs.isEmpty then .splitNext else .splitInline (String.ofList cs)
    else if c == 'u' || c == 'C' || c == 'P' || c == 'a' then
      if cs.isEmpty then .dropNext else .skip
    else .skip

private def isEnvTargetExe (s : String) : Bool :=
  isPythonInterpreterExe s || ((System.FilePath.mk s).fileName.getD s).toLower == "sh"

private def expandEnvSplitNext (s : String) (more : List String) : List String :=
  if more.isEmpty && !isEnvTargetExe s then (splitArgv s).toList else s :: more

private def expandEnvSplitInline (s : String) (more : List String) : List String :=
  if isEnvTargetExe s then s :: more else (splitArgv s).toList ++ more

private def parseEnvCommand? : Nat → List String → Bool → Option String
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, tok :: rest, true =>
    if tok.contains '=' && !tok.startsWith "=" then parseEnvCommand? fuel rest true
    else some tok
  | fuel + 1, tok :: rest, false =>
    if tok == "--" then
      parseEnvCommand? fuel rest true
    else if tok == "-" then
      parseEnvCommand? fuel rest false
    else if tok == "-S" || tok == "--split-string" then
      match rest with
      | s :: more => parseEnvCommand? fuel (expandEnvSplitNext s more) false
      | []        => none
    else if tok.startsWith "--split-string=" then
      let s := (tok.drop 15).copy
      parseEnvCommand? fuel (expandEnvSplitInline s rest) false
    else if tok == "--unset" || tok == "--chdir" || tok == "--argv0" then
      match rest with
      | _ :: more => parseEnvCommand? fuel more false
      | []        => none
    else if tok.startsWith "--" then
      parseEnvCommand? fuel rest false
    else if tok.startsWith "-" then
      match classifyShortEnvFlag (tok.drop 1).copy.toList with
      | .skip          => parseEnvCommand? fuel rest false
      | .dropNext      =>
        match rest with
        | _ :: more => parseEnvCommand? fuel more false
        | []        => none
      | .splitInline s => parseEnvCommand? fuel (expandEnvSplitInline s rest) false
      | .splitNext     =>
        match rest with
        | s :: more => parseEnvCommand? fuel (expandEnvSplitNext s more) false
        | []        => none
    else if tok.contains '=' && !tok.startsWith "=" then
      parseEnvCommand? fuel rest false
    else
      some tok

/-- Inspect the leading `#!` header (bounded to the first 4 KiB) of the target executable
    in `cwdDir` or `PATH` to generically detect Python/PyPy/GraalPy/Jython console scripts
    (including `#!/usr/bin/env [-S|-u|...] python*` and `#!/bin/sh` + `'''exec'` trampolines). -/
public def hasPythonShebang (argv : Array String) (cwdDir : String := ".") : IO Bool := do
  let some exe := argv[0]? | return false
  if exe.isEmpty || exe.contains '\x00' then return false
  let target? : Option System.FilePath ←
    if exe.startsWith "/" then pure (some ⟨exe⟩)
    else if exe.contains '/' then
      let base := if cwdDir.isEmpty then System.FilePath.mk "." else System.FilePath.mk cwdDir
      pure (some (base / exe))
    else
      pure ((← findInPath exe).map System.FilePath.mk)
  let some target := target? | return false
  let md ← match ← target.metadata.toBaseIO with
    | .ok m    => pure m
    | .error _ => return false
  if md.type != .file then return false
  let raw ← try
    IO.FS.withFile target .read fun h => readUpTo h 4096
  catch _ => return false
  if raw.size < 3 || raw.get! 0 != 0x23 || raw.get! 1 != 0x21 then return false
  let mut nl1 := raw.size
  for k in 2...<raw.size do
    if raw.get! k == 0x0a then nl1 := k; break
  let some line1Raw := String.fromUTF8? (raw.extract 2 nl1) | return false
  if line1Raw.contains '\x00' then return false
  let line1 := (line1Raw.dropEndWhile (· == '\r')).trimAscii.copy
  if line1.isEmpty then return false
  let checkExecLine (rawLine : String) : Bool :=
    if rawLine.contains '\x00' then false
    else
      let line := (rawLine.dropEndWhile (· == '\r')).copy
      if !line.startsWith "'''exec' " then false
      else
        let execToks := splitArgv (line.drop 9).copy
        execToks[0]?.any isPythonInterpreterExe
  let checkTrampoline : IO Bool := do
    if nl1 + 1 >= raw.size then return false
    let mut nl2 := raw.size
    for k in (nl1 + 1)...<raw.size do
      if raw.get! k == 0x0a then nl2 := k; break
    let some line2Raw := String.fromUTF8? (raw.extract (nl1 + 1) nl2) | return false
    if line2Raw.contains '\x00' then return false
    if checkExecLine line2Raw then return true
    if line2Raw.trimAsciiStart.startsWith "#" && nl2 + 1 < raw.size then
      let mut nl3 := raw.size
      for k in (nl2 + 1)...<raw.size do
        if raw.get! k == 0x0a then nl3 := k; break
      if let some line3Raw := String.fromUTF8? (raw.extract (nl2 + 1) nl3) then
        return checkExecLine line3Raw
    return false
  let l1Chars := line1.toList
  let interp := String.ofList (l1Chars.takeWhile fun c => c != ' ' && c != '\t')
  let restRaw := (String.ofList (l1Chars.dropWhile fun c => c != ' ' && c != '\t')).trimAscii.copy
  if isPythonInterpreterExe interp then return true
  let interpBase := ((System.FilePath.mk interp).fileName.getD interp).toLower
  if interpBase == "env" then
    match parseEnvCommand? 64 (splitArgv restRaw).toList false with
    | none     => return false
    | some cmd =>
      if isPythonInterpreterExe cmd then return true
      if ((System.FilePath.mk cmd).fileName.getD cmd).toLower == "sh" then
        return ← checkTrampoline
      return false
  if interpBase == "sh" then
    return ← checkTrampoline
  return false

def isVenvEntrypointIn (argv : Array String) (cwdDir : String) : IO Bool := do
  match argv[0]? with
  | none => return false
  | some exe =>
    if exe.startsWith ".venv/bin/" || exe.contains "/.venv/bin/" ||
       exe.startsWith "venv/bin/" || exe.contains "/venv/bin/" then
      return true
    if exe.contains '/' then
      let exePath : System.FilePath :=
        if exe.startsWith "/" then ⟨exe⟩ else System.FilePath.mk cwdDir / exe
      if let some venvRoot := exePath.parent.bind (·.parent) then
        if ← (venvRoot / "pyvenv.cfg").pathExists then return true
    return false

def dirHasPythonManifest (dir : String) : IO Bool := do
  let p : System.FilePath := ⟨dir⟩
  for mf in pythonManifestNames do
    if ← (p / mf).pathExists then return true
  return false

/-- True when `argv` or the repo worktree needs `PYTHONPATH` worktree isolation to prevent
    editable installs in a shared `.venv` from importing the live working tree instead of `rootDir`. -/
def needsPythonWorktreeEnv (cfg : Config) (argv : Array String)
    (rootDir cwdDir : String) : IO Bool := do
  if cfg.language == "python" || isPythonCommand argv then return true
  if ← isVenvEntrypointIn argv cwdDir then return true
  if ← hasPythonShebang argv cwdDir then return true
  if ← dirHasPythonManifest rootDir then return true
  if cwdDir != rootDir then return ← dirHasPythonManifest cwdDir
  return false

def lastEnvVal? (env : Array (String × String)) (key : String) : Option String :=
  env.foldl (fun acc (k, v) => if k == key then some v else acc) none

def mergeWorktreePyEnv (userEnv : Array (String × String)) (wtRoot wtCwd : String) :
    IO (Array (String × String)) := do
  let pyEnv ← pythonWorktreeEnv wtRoot wtCwd (lastEnvVal? userEnv "PYTHONPATH")
  return userEnv ++ pyEnv

def addInstalledUvEnv (env : Array (String × String)) : Array (String × String) × Array String :=
  let e1 := if (lastEnvVal? env "PYTHONSAFEPATH").isNone then env.push ("PYTHONSAFEPATH", "1") else env
  -- `buildMelEnvPolicy` applies `unsetEnv` before `env`, so unsetting `PYTHONPATH` truly clears
  -- ambient shell `PYTHONPATH` while still preserving any explicit `PYTHONPATH` entry in `env`.
  (e1, #["PYTHONPATH"])

def applyPythonIsolationEnv (userEnv : Array (String × String))
    (isInstalledUv needPyPath : Bool) (rootDir cwdDir : String) :
    IO (Array (String × String) × Array String) := do
  if isInstalledUv then return addInstalledUvEnv userEnv
  if needPyPath then return (← mergeWorktreePyEnv userEnv rootDir cwdDir, #[])
  return (userEnv, #[])

/-- Isolate `site-packages/` for project-installed `uv` runtimes by defaulting `PYTHONSAFEPATH=1`
    and returning `unsetEnv = #["PYTHONPATH"]` (applied before `env` by `buildMelEnvPolicy`, so
    explicit `PYTHONPATH`/`PYTHONSAFEPATH` entries in `env` still win). -/
public def applyUvProjectEnv (env : Array (String × String)) (argv : Array String)
    (rtExe? : Option String := none) : IO (Array (String × String) × Array String) := do
  if ← argvHasInstalledUvProject argv rtExe? env then
    return addInstalledUvEnv env
  return (env, #[])

public structure PairEnvs where
  envB   : Array (String × String)
  unsetB : Array String := #[]
  envC   : Array (String × String)
  unsetC : Array String := #[]
  deriving Repr, BEq, Inhabited

public def resolvePairEnvs (cfg : Config) (argvB argvC : Array String)
    (gitMeta? : Option (GitRefPair × Option String))
    (extraEnvB : Array (String × String) := #[])
    (extraEnvC? : Option (Array (String × String)) := none)
    (rtExeB? : Option String := none) (rtExeC? : Option String := none) :
    IO PairEnvs := do
  let userEnvB := cfg.env.toArray ++ extraEnvB
  let userEnvC := cfg.env.toArray ++ extraEnvC?.getD extraEnvB
  match gitMeta? with
  | none =>
    let (envB, unsetB) ← applyUvProjectEnv userEnvB argvB rtExeB?
    let (envC, unsetC) ← applyUvProjectEnv userEnvC argvC rtExeC?
    return { envB, unsetB, envC, unsetC }
  | some (pair, _) =>
    let applySide (userEnv : Array (String × String)) (argv : Array String)
        (rtExe? : Option String) (rootDir cwdDir : String) :
        IO (Array (String × String) × Array String) := do
      let isInstalledUv ← argvHasInstalledUvProject argv rtExe? userEnv
      let needPy ← if isInstalledUv then pure false else needsPythonWorktreeEnv cfg argv rootDir cwdDir
      applyPythonIsolationEnv userEnv isInstalledUv needPy rootDir cwdDir
    let (envB, unsetB) ← applySide userEnvB argvB rtExeB? pair.baseRoot pair.baseCwd
    let (envC, unsetC) ← applySide userEnvC argvC rtExeC? pair.candRoot pair.candCwd
    return { envB, unsetB, envC, unsetC }

/-- Per-worktree PEP 405 virtualenv fallback for relative paths like `.nox/.../bin/python` or
    `.nox/.../bin/pytest`. Only runs when `shareCaches` is enabled, Python manifests/lockfiles match
    between both `(wtCwd, anchorDir)` and `(wtRoot, liveRoot)` (preventing silently benchmarking an
    older commit with upgraded dependencies even when invoked from a repo subdirectory), and the
    worktree does not already contain the executable. Leaves `.venv/...` alone when a Python manifest
    exists so `linkPythonVenvIfCompatible` remains authoritative. -/
public def resolveWorktreeVenvArgv (argv : Array String) (wtCwd anchorDir : String)
    (shareCaches : Bool) (wtRoot : String := "") (liveRoot : String := "") : IO (Array String) := do
  if !shareCaches || !hasValidExe argv then return argv
  let exe := argv[0]!
  if !exe.contains '/' || exe.startsWith "/" then return argv
  let wtExe := (System.FilePath.mk wtCwd / exe).toString
  if ← isExecutable wtExe then return argv
  let stripped := if exe.startsWith "./" then exe.drop 2 else exe.toSlice
  let hasRootPair := !wtRoot.isEmpty && !liveRoot.isEmpty
  if stripped.startsWith ".venv/" || stripped.contains "/.venv/" then
    if (← dirHasPythonManifest anchorDir) || (hasRootPair && (← dirHasPythonManifest liveRoot)) then
      return argv
  if wtCwd != anchorDir && !(← pythonManifestsMatch wtCwd anchorDir) then
    return argv
  if hasRootPair && wtRoot != liveRoot && (wtRoot != wtCwd || liveRoot != anchorDir) then
    if !(← pythonManifestsMatch wtRoot liveRoot) then
      return argv
  match ← resolveLocalVenvPath? exe anchorDir with
  | some absExe => return argv.set! 0 absExe
  | none        => return argv

/-- True when `argv` or `env` contains the late-bound `{harness_root}` placeholder (leaving
    POSIX shell `${harness_root}` untouched). -/
public def usesHarnessRoot (argv : Array String) (env : Array (String × String) := #[]) : Bool :=
  argv.any (containsPlaceholder · "harness_root") ||
  env.any fun (_, v) => containsPlaceholder v "harness_root"

/-- Expand the late-bound `{harness_root}` placeholder across `argv` and `env` without disturbing
    POSIX shell `${harness_root}` references. -/
public def expandHarnessRootArgvEnv (argv : Array String) (env : Array (String × String))
    (harnessRoot : String) : Array String × Array (String × String) :=
  let root := if harnessRoot.isEmpty then "." else harnessRoot
  let bindings := [("harness_root", root)]
  (argv.map (expandBracedPlaceholders · bindings),
   env.map fun (k, v) => (k, expandBracedPlaceholders v bindings))

/-- Universal compiler/linker/toolchain ambient environment variables included in warm-worktree
    build-stamp epochs whenever not scrubbed by Melpomene. -/
def warmBuildAmbientEnvKeys : Array String := #[
  "PATH", "CC", "CXX", "AR", "LD",
  "CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS",
  "CMAKE_BUILD_TYPE", "PKG_CONFIG_PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET",
  "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET", "RUSTUP_TOOLCHAIN",
  "GOFLAGS", "CGO_ENABLED", "CGO_CFLAGS", "CGO_LDFLAGS", "GOOS", "GOARCH",
  "JAVA_HOME",
  "LEAN_PATH", "ELAN_TOOLCHAIN",
  "PYTHONPATH", "VIRTUAL_ENV"
]

/-- Canonicalize an environment array by keeping the last value per key and sorting by key,
    so build-task deduplication and build-stamp keys are invariant to key ordering and overrides. -/
def canonicalizeEnv (env : Array (String × String)) : Array (String × String) := Id.run do
  let mut dedup : Array (String × String) := Array.emptyWithCapacity env.size
  for (k, v) in env do
    match dedup.findIdx? (·.1 == k) with
    | some idx => dedup := dedup.set! idx (k, v)
    | none     => dedup := dedup.push (k, v)
  return dedup.qsort fun a b => a.1 < b.1

/-- Slot-wide build-stamp epoch keyed on `(sha, shareFingerprint, submoduleStamps, ambientToolchainEnv)`.
    Any change to commit SHA, shared caches/`share_paths`, submodules, or ambient toolchain env
    changes the epoch and evicts all prior stamps in that slot, preventing A -> B -> A poisoning. -/
public def computeWarmSlotEpochKey (info : WarmSlotBuildInfo) : IO String := do
  let mut h : UInt64 := fnv1a64OffsetBasis
  h := fnv1a64HashStr h "mel-build-epoch-v3"
  h := fnv1a64HashStr h info.sha
  h := fnv1a64HashStr h info.shareFingerprint
  let sortedSubs := info.submoduleStamps.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2 < b.2
  h := fnv1a64HashStr h (toString sortedSubs.size)
  for (subRel, subSha) in sortedSubs do
    h := fnv1a64HashStr h subRel
    h := fnv1a64HashStr h subSha
  for ak in warmBuildAmbientEnvKeys do
    if scrubBuildAndVerifySuiteEnvKeys.contains ak then
      continue
    h := fnv1a64HashStr h ak
    match ← IO.getEnv ak with
    | some av =>
      h := fnv1a64HashStr h "1"
      h := fnv1a64HashStr h av
    | none =>
      h := fnv1a64HashStr h "0"
  return s!"v3:{info.sha}:{u64ToHex16 h}"

/-- Pure content-addressed key for a single build task inside a locked warm worktree slot,
    covering `(buildCwd, execCwd, expandedArgv, canonicalEnv)`. -/
public def computeWarmBuildTaskKey (bArgv : Array String) (buildCwd : String)
    (env : Array (String × String)) (execCwd : String := buildCwd) : String := Id.run do
  let canonEnv := canonicalizeEnv env
  let mut h : UInt64 := fnv1a64OffsetBasis
  h := fnv1a64HashStr h "mel-build-task-v3"
  h := fnv1a64HashStr h buildCwd
  h := fnv1a64HashStr h execCwd
  h := fnv1a64HashStr h (toString bArgv.size)
  for tok in bArgv do
    h := fnv1a64HashStr h tok
  h := fnv1a64HashStr h (toString canonEnv.size)
  for (k, v) in canonEnv do
    h := fnv1a64HashStr h k
    h := fnv1a64HashStr h v
  return u64ToHex16 h

private def normWarmExeRel (rel : String) : String :=
  let rec stripDotSlash : Nat → String → String
    | 0, s     => s
    | n + 1, s => if s.startsWith "./" then stripDotSlash n (s.drop 2).copy else s
  stripDotSlash 16 rel

private def warmBuildEntryValid (execCwd : String) (entry : WarmBuildEntry)
    (curExpectedExes : Array String) : IO Bool := do
  for rel in entry.expectedExes do
    if !(← isExecutable (System.FilePath.mk execCwd / rel).toString) then
      return false
  for rel in curExpectedExes do
    let nr := normWarmExeRel rel
    if !entry.expectedExes.contains nr && !entry.absentExes.contains nr then
      if !(← isExecutable (System.FilePath.mk execCwd / rel).toString) then
        return false
  return true

private def makeWarmBuildEntry (taskKey execCwd : String)
    (expectedExes : Array String) : IO WarmBuildEntry := do
  let mut present : Array String := #[]
  let mut absent : Array String := #[]
  for rel in expectedExes do
    let nr := normWarmExeRel rel
    if ← isExecutable (System.FilePath.mk execCwd / rel).toString then
      if !present.contains nr then present := present.push nr
    else
      if !absent.contains nr then absent := absent.push nr
  return { taskKey, expectedExes := present, absentExes := absent }

private def runGitBuildSide (sideLabel : String) (bArgv : Array String)
    (cleanEnv : Array (String × String)) (buildCwd execCwd : String)
    (warmSlot? : Option WarmSlotBuildInfo) (minStackBytes timeoutMs : Nat)
    (forceBuild : Bool) (expectedExes : Array String) :
    IO (Except String Unit) := do
  let (bArgvS, envS) := expandHarnessRootArgvEnv bArgv cleanEnv buildCwd
  match warmSlot? with
  | some info =>
    let epochKey ← computeWarmSlotEpochKey info
    let taskKey := computeWarmBuildTaskKey bArgvS buildCwd envS execCwd
    let (storedEpoch, storedBuilds) ← readWarmBuildState info
    let validBuilds := if storedEpoch == epochKey then storedBuilds else #[]
    if !forceBuild then
      if let some matched := validBuilds.find? (·.taskKey == taskKey) then
        if ← warmBuildEntryValid execCwd matched expectedExes then
          let mut mergedExes := matched.expectedExes
          for rel in expectedExes do
            let nr := normWarmExeRel rel
            if !mergedExes.contains nr && !matched.absentExes.contains nr then
              mergedExes := mergedExes.push nr
          if mergedExes != matched.expectedExes then
            let updated := validBuilds.map fun e =>
              if e.taskKey == taskKey then { e with expectedExes := mergedExes } else e
            let _ ← writeWarmBuildState info epochKey updated
          return .ok ()
    -- Before rebuilding, evict stale epochs, this task's prior entry, opaque entries
    -- (zero concrete executable outputs), and any entry whose expected executables overlap.
    let curNormExes := expectedExes.map normWarmExeRel
    let keptBeforeBuild :=
      if curNormExes.isEmpty then #[]
      else
        validBuilds.filter fun e =>
          e.taskKey != taskKey && !e.expectedExes.isEmpty &&
          !e.expectedExes.any (curNormExes.contains ·)
    if storedEpoch != epochKey || keptBeforeBuild != storedBuilds then
      if let .error e := ← writeWarmBuildState info epochKey keptBeforeBuild then
        return .error s!"{sideLabel} failed to invalidate warm build stamp before rebuild: {e}"
    let res ← execTimed bArgvS buildCwd timeoutMs envS scrubBuildAndVerifySuiteEnvKeys (minStackBytes := minStackBytes)
    if !res.succeeded then
      return .error s!"{sideLabel} build failed {res.errSummary}"
    let newEntry ← makeWarmBuildEntry taskKey execCwd expectedExes
    let finalBuilds :=
      if newEntry.expectedExes.isEmpty then #[newEntry]
      else keptBeforeBuild.push newEntry
    if let .error e := ← writeWarmBuildState info epochKey finalBuilds then
      return .error s!"{sideLabel} failed to record warm build stamp: {e}"
    return .ok ()
  | none =>
    let res ← execTimed bArgvS buildCwd timeoutMs envS scrubBuildAndVerifySuiteEnvKeys (minStackBytes := minStackBytes)
    if !res.succeeded then
      return .error s!"{sideLabel} build failed {res.errSummary}"
    return .ok ()

public def buildGitPair (buildArgv? : Option (Array String)) (pair : GitRefPair) (buildAtRoot : Bool)
    (env : Array (String × String) := #[]) (minStackBytes : Nat := 0) (timeoutMs : Nat := 300000)
    (forceBuild : Bool := false) (expectedExes : Array String := #[]) :
    IO (Except String Unit) := do
  if let some bArgv := buildArgv? then
    let cleanEnv := stripBuildAndVerifySuiteEnv env
    let baseBuildCwd := if buildAtRoot then pair.baseRoot else pair.baseCwd
    let candBuildCwd := if buildAtRoot then pair.candRoot else pair.candCwd
    if let .error e := ← runGitBuildSide s!"baseline ({pair.baseLabel})" bArgv cleanEnv
        baseBuildCwd pair.baseCwd pair.baseWarmSlot? minStackBytes timeoutMs forceBuild
        expectedExes then
      return .error e
    if candBuildCwd != baseBuildCwd then
      if let .error e := ← runGitBuildSide s!"candidate ({pair.candLabel})" bArgv cleanEnv
          candBuildCwd pair.candCwd pair.candWarmSlot? minStackBytes timeoutMs forceBuild
          expectedExes then
        return .error e
  return .ok ()

public def resolveBuildArgv (cfg : Config) (noBuild : Bool) : Except String (Option (Array String)) := do
  if noBuild then return none
  match cfg.buildCmd with
  | none => return none
  | some bCmd =>
    let bArgv := expandCommandTokens (splitArgv bCmd) cfg.repoRoot cfg.vars
    if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
    return some bArgv

/-- A resolved, deduplicated build invocation for git-ref pairs or `diagnose --build`. -/
public structure BuildTask where
  argv          : Array String
  env           : Array (String × String) := #[]
  timeoutMs     : Nat := 300000
  minStackBytes : Nat := 0
  buildAtRoot   : Bool := false
  expectedExes  : Array String := #[]
  deriving Repr, BEq, Inhabited

public structure CompareCell where
  benchId?        : Option String
  benchGroup?     : Option String := none
  runtime?        : Option String
  extras?         : Option MatrixExtrasOpt := none
  input?          : Option String := none
  runtimeExe?     : Option String
  runtimeArgs     : Array String := #[]
  runtimeEnv      : Array (String × String) := #[]
  uvSpec?         : Option UvRuntimeSpec := none
  argvTemplate?   : Option RuntimeArgvTemplate := none
  argv            : Array String
  isJit           : Bool
  explicitJit?    : Option Bool := none
  suite           : Bool := false
  seedEnv?        : Option (Array String) := none
  filter?         : Option String := none
  timeoutSeconds  : Option Nat := none
  minStackBytes   : Nat := 0
  blocks?         : Option Nat := none
  metric          : CompareMetric := .wall
  buildCmd?       : Option String := none
  buildTimeoutMs  : Nat := 300000
  buildEnv        : Array (String × String) := #[]
  sharePaths      : List String := []
  ownedPrefixes?  : Option (List String) := none
  objectives      : CellObjectives := {}
  env             : Array (String × String) := #[]

public def CompareCell.isSuite (c : CompareCell) : Bool :=
  c.suite

/-- Append extra positional arguments (e.g. suite pass-through args after `--`) to both `argv`
    and `argvTemplate?` so subsequent deferred `uv` materialization preserves them. -/
public def CompareCell.appendArgs (c : CompareCell) (args : Array String) : CompareCell :=
  if args.isEmpty then c
  else {
    c with
    argv := c.argv ++ args,
    argvTemplate? := c.argvTemplate?.map fun tpl => { tpl with extraArgs := tpl.extraArgs ++ args }
  }

private def extractExpectedBuildExe? (argv : Array String) : Option String :=
  match argv[0]? with
  | some exe =>
    if !exe.isEmpty && exe.contains '/' && !exe.startsWith "/" && !exe.contains '{' then
      some exe
    else none
  | none => none

private def mergeUniqueStrings (a b : Array String) : Array String :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

/-- Resolve a single local or per-benchmark `BuildTask` (used by `diagnose --build`).
    Per-benchmark `env` is merged only when the benchmark declares its own `build_cmd`;
    inherited top-level `build_cmd` receives only top-level `[env]`. -/
public def resolveBuildTaskFor (cfg : Config) (bench? : Option BenchmarkSpec)
    (noBuild buildAtRoot : Bool) (cliStackMb? : Option Nat := none) :
    Except String (Option BuildTask) := do
  if noBuild then return none
  match cfg.effectiveBuildCmd bench? with
  | none => return none
  | some bCmd =>
    let bArgv := expandCommandTokens (splitArgv bCmd) cfg.repoRoot cfg.vars
    if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
    let rawEnv := match bench? with
      | some b => if b.buildCmd?.isSome then (cfg.env ++ b.env).toArray else cfg.env.toArray
      | none   => cfg.env.toArray
    return some {
      argv := bArgv,
      env := canonicalizeEnv rawEnv,
      timeoutMs := cfg.effectiveBuildTimeoutMs bench?,
      minStackBytes := cfg.effectiveMinStackBytes bench? cliStackMb?,
      buildAtRoot
    }

/-- Resolve and deduplicate build tasks across `cells` so identical `(argv, canonicalEnv, buildAtRoot)`
    builds run only once per worktree even across multi-cell matrices or `--all`. -/
public def resolveBuildTasks (cfg : Config) (cells : Array CompareCell)
    (noBuild buildAtRoot : Bool) (cliStackMb? : Option Nat := none) :
    Except String (Array BuildTask) := do
  if noBuild then return #[]
  let mut tasks : Array BuildTask := #[]
  let baseStack := cfg.effectiveMinStackBytes none cliStackMb?
  for cell in cells do
    match cell.buildCmd? with
    | none => pure ()
    | some bCmd =>
      let bArgv := expandCommandTokens (splitArgv bCmd) cfg.repoRoot cfg.vars
      if !hasValidExe bArgv then throw s!"invalid empty build_cmd '{bCmd}'"
      let bEnv := canonicalizeEnv (if cell.buildEnv.isEmpty then cfg.env.toArray else cell.buildEnv)
      let bStack := if cell.minStackBytes == 0 then baseStack else cell.minStackBytes
      let bTimeout := cell.buildTimeoutMs
      let cellExes : Array String := match extractExpectedBuildExe? cell.argv with
        | some exe => #[exe]
        | none     => #[]
      match tasks.findIdx? (fun t => t.argv == bArgv && t.env == bEnv && t.buildAtRoot == buildAtRoot) with
      | some idx =>
        let prev := tasks[idx]!
        tasks := tasks.set! idx {
          prev with
          timeoutMs := max prev.timeoutMs bTimeout,
          minStackBytes := max prev.minStackBytes bStack,
          expectedExes := mergeUniqueStrings prev.expectedExes cellExes
        }
      | none =>
        tasks := tasks.push {
          argv := bArgv, env := bEnv, timeoutMs := bTimeout,
          minStackBytes := bStack, buildAtRoot,
          expectedExes := cellExes
        }
  return tasks

/-- Execute deduplicated build tasks sequentially across baseline and candidate worktrees,
    skipping cached builds on unchanged clean warm worktree slots unless `forceBuild = true`. -/
public def buildGitPairTasks (tasks : Array BuildTask) (pair : GitRefPair)
    (forceBuild : Bool := false) : IO (Except String Unit) := do
  for t in tasks do
    if let .error e := ← buildGitPair (some t.argv) pair t.buildAtRoot t.env t.minStackBytes t.timeoutMs forceBuild t.expectedExes then
      return .error e
  return .ok ()

/-- Execute a single local build task in `cwd` (used by `diagnose --build`), expanding
    `{harness_root}` to `harnessRoot` (defaulting to canonical `cwd` when empty). -/
public def runLocalBuildTask (task : BuildTask) (cwd : String) (harnessRoot : String := "") :
    IO (Except String Unit) := do
  let cleanEnv := stripBuildAndVerifySuiteEnv task.env
  let rawHarness := if !harnessRoot.isEmpty then harnessRoot else if cwd.isEmpty then "." else cwd
  let effHarness ← try pure (← IO.FS.realPath ⟨rawHarness⟩).toString catch _ => pure rawHarness
  let (bArgv, env) := expandHarnessRootArgvEnv task.argv cleanEnv effHarness
  let res ← execTimed bArgv cwd task.timeoutMs env scrubBuildAndVerifySuiteEnvKeys (minStackBytes := task.minStackBytes)
  if !res.succeeded then
    return .error s!"build failed {res.errSummary}"
  return .ok ()

/-- Provision (if deferred) or re-provision a `uv`-managed runtime executable for a target git
    worktree (keyed by `(commitSha?, submoduleStamps)` for committed refs or
    `projectSourceFingerprint` for `WORKTREE`). Returns `anchorExe?` unchanged for non-`uv` runtimes. -/
public def resolveWorktreeUvExe (rtLabel? anchorExe? : Option String)
    (uvSpec? : Option UvRuntimeSpec) (wtCwd anchorDir : String) (quiet : Bool := false)
    (wtRoot : String := "") (liveRoot : String := "") (commitSha? : Option String := none)
    (submoduleStamps : Array (String × String) := #[]) :
    IO (Except String (Option String)) := do
  match uvSpec? with
  | none => return .ok anchorExe?
  | some spec =>
    let effWtProj ← resolveUvProjectDir spec.noProject wtCwd wtRoot
    let lbl := rtLabel?.getD spec.python
    match anchorExe? with
    | none =>
      match ← provisionUvRuntime lbl spec effWtProj anchorDir quiet wtRoot commitSha? submoduleStamps with
      | .error e   => return .error e
      | .ok newExe => return .ok (some newExe)
    | some oldExe =>
      if spec.noProject then
        return .ok (some oldExe)
      let effAnchorProj ← resolveUvProjectDir false anchorDir liveRoot
      if commitSha?.isNone then
        let wtReal ← try pure (← IO.FS.realPath ⟨effWtProj⟩).toString catch _ => pure effWtProj
        let ancReal ← try pure (← IO.FS.realPath ⟨effAnchorProj⟩).toString catch _ => pure effAnchorProj
        if wtReal == ancReal then
          return .ok (some oldExe)
      match ← provisionUvRuntime lbl spec effWtProj anchorDir quiet wtRoot commitSha? submoduleStamps with
      | .error e   => return .error e
      | .ok newExe => return .ok (some newExe)

/-- Provision (if deferred) or re-provision a `CompareCell`'s `uv`-managed runtime for a git
    worktree and materialize `argv` directly from `cell.argvTemplate?` in a single simultaneous
    pass (zero sentinel strings, zero blind `String.replace`). -/
public def materializeWorktreeUvCell (cell : CompareCell) (wtCwd anchorDir : String)
    (quiet : Bool := false) (wtRoot : String := "") (liveRoot : String := "")
    (commitSha? : Option String := none) (submoduleStamps : Array (String × String) := #[]) :
    IO (Except String (Array String × Option String)) := do
  if cell.uvSpec?.isNone then
    return .ok (cell.argv, cell.runtimeExe?)
  let newExe? ← match ← resolveWorktreeUvExe cell.runtime? cell.runtimeExe? cell.uvSpec?
      wtCwd anchorDir quiet wtRoot liveRoot commitSha? submoduleStamps with
    | .error e => return .error e
    | .ok x    => pure x
  match newExe? with
  | none => return .ok (cell.argv, none)
  | some newExe =>
    if cell.runtimeExe? == some newExe then
      return .ok (cell.argv, some newExe)
    match cell.argvTemplate? with
    | some tpl =>
      match tpl.materialize newExe with
      | .ok argv => return .ok (argv, some newExe)
      | .error e => return .error e
    | none =>
      return .error s!"internal error: cannot materialize uv cell '{cell.benchId?.getD ""}' without argvTemplate"

/-- Unexpanded `[[verify]]` command and env template for clean single-pass runtime materialization
    (used for deferred/worktree `uv` runtimes and relative worktree executables). -/
public structure VerifyGateTemplate where
  rawTokens    : Array String
  baseBindings : List (String × String) := []
  baseGateEnv  : Array (String × String) := #[]
  rawGateEnv   : Array (String × String) := #[]
  runtimeArgs  : Array String := #[]
  runtimeName  : String := ""
  deriving Repr, BEq, Inhabited

/-- Materialize `(argv, env)` for a verify gate given concrete runtime executable `exe` in a single
    simultaneous pass (zero sentinel strings, zero blind `String.replace`). -/
public def VerifyGateTemplate.materialize (tpl : VerifyGateTemplate) (exe : String) :
    Except String (Array String × Array (String × String)) := do
  let allBindings := tpl.baseBindings ++ [("runtime", exe), ("runtime_exe", exe)]
  let argv ← expandTokensWithRuntime tpl.rawTokens allBindings (some exe) tpl.runtimeArgs tpl.runtimeName
  if !hasValidExe argv then
    throw "verify command must be non-empty"
  let env := tpl.baseGateEnv ++ tpl.rawGateEnv.map fun (k, val) =>
    (k, expandBracedPlaceholders val allBindings)
  return (argv, env)

public structure ResolvedVerifyGate where
  name          : String
  benchmarks    : List String := []
  runtime?      : Option String
  runtimeExe?   : Option String := none
  uvSpec?       : Option UvRuntimeSpec := none
  extras?       : Option MatrixExtrasOpt := none
  effExtras?    : Option MatrixExtrasOpt := none
  command       : String
  argv          : Array String
  timeoutMs     : Nat
  minStackBytes : Nat := 0
  env           : Array (String × String) := #[]
  template?     : Option VerifyGateTemplate := none

/-- Materialize a `ResolvedVerifyGate`'s `argv`, `env`, and `runtimeExe?` for a concrete runtime
    executable `newExe` via its structured `VerifyGateTemplate`. Fails closed if `template?` is
    absent while `uvSpec?` is set or `{runtime}`/`{runtime_exe}` placeholders remain unexpanded. -/
public def ResolvedVerifyGate.materializeWithExe (g : ResolvedVerifyGate) (newExe : String) :
    Except String ResolvedVerifyGate := do
  if g.runtimeExe? == some newExe then
    return g
  match g.template? with
  | some tpl =>
    let (argv, env) ← tpl.materialize newExe
    return { g with runtimeExe? := some newExe, argv, env }
  | none =>
    if g.uvSpec?.isSome ||
       g.argv.any (fun t => containsPlaceholder t "runtime" || containsPlaceholder t "runtime_exe") ||
       g.env.any (fun (_, v) => containsPlaceholder v "runtime" || containsPlaceholder v "runtime_exe") then
      throw s!"internal error: cannot materialize verify gate '{g.name}' without template"
    return { g with runtimeExe? := some newExe }

/-- Provision (if deferred) or re-provision a `ResolvedVerifyGate`'s `uv` runtime for a target
    worktree (reusing an already-provisioned `knownExe?` when available) and materialize
    `argv`/`env` cleanly via `VerifyGateTemplate`. -/
public def materializeWorktreeUvVerifyGate (g : ResolvedVerifyGate)
    (knownExe? : Option String) (wtCwd anchorDir : String) (quiet : Bool := false)
    (wtRoot : String := "") (liveRoot : String := "")
    (commitSha? : Option String := none) (submoduleStamps : Array (String × String) := #[]) :
    IO (Except String (ResolvedVerifyGate × Option String)) := do
  if g.uvSpec?.isNone then
    return .ok (g, g.runtimeExe?)
  let exe? ← match knownExe? with
    | some exe => pure (some exe)
    | none =>
      match ← resolveWorktreeUvExe g.runtime? g.runtimeExe? g.uvSpec?
          wtCwd anchorDir quiet wtRoot liveRoot commitSha? submoduleStamps with
      | .error e => return .error e
      | .ok x    => pure x
  match exe? with
  | none => return .ok (g, none)
  | some newExe =>
    match g.materializeWithExe newExe with
    | .error e => return .error s!"verify gate '{g.name}': {e}"
    | .ok g'   => return .ok (g', some newExe)

public structure VerifyOutcome where
  name     : String
  runtime? : Option String
  extras?  : Option MatrixExtrasOpt := none
  command  : String
  passed   : Bool
  wallNs   : Nat
  error?   : Option String

public def verifyOutcomeToJson (v : VerifyOutcome) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str v.name), ("command", Json.str v.command),
    ("passed", Json.bool v.passed), ("wall_ns", toJson v.wallNs)
  ]
  Json.mkObj (base ++
    (match v.runtime? with | some rt => [("runtime", Json.str rt)] | none => []) ++
    extrasJsonFields "" v.extras? ++
    (match v.error? with | some e => [("error", Json.str e)] | none => []))

/-- Preflight-validate that `argv[0]` is resolvable (`PATH` lookup for bare names, executable
    file check for absolute paths, and optional `anchorDir`-relative check for local runs). -/
public def checkExePreflight (label : String) (argv : Array String)
    (anchorDir : String := ".") (checkLocalRelative : Bool := false) : IO (Except String Unit) := do
  if !hasValidExe argv then
    return .error s!"{label}: command must be non-empty"
  let exe := argv[0]!
  if !exe.contains '/' then
    if (← findInPath exe).isNone then
      return .error s!"{label}: executable '{exe}' not found in PATH"
  else if exe.startsWith "/" then
    if !(← isExecutable exe) then
      return .error s!"{label}: executable '{exe}' is not an executable file"
  else if checkLocalRelative then
    let relPath := (System.FilePath.mk anchorDir / exe).toString
    if !(← isExecutable relPath) then
      return .error s!"{label}: relative executable '{exe}' not found under '{anchorDir}'"
  return .ok ()

/-- Expand and pre-validate `[[verify]]` gates before creating git worktrees. Gates with
    non-empty `benchmarks` only apply when at least one active cell belongs to one of those
    benchmark IDs. Gates containing `{runtime}` or `{runtime_exe}` (in `command` or `env`) expand
    once per distinct active `(runtime, extras)` pair across matching cells: `{runtime}` splices
    `exe + args` (and runtime `env`) and fails closed inside `env` or embedded tokens when `args`
    is non-empty, whereas `{runtime_exe}` expands strictly to the executable path. Deferred `uv`
    runtimes retain their structured `VerifyGateTemplate` and `uvSpec?` with `runtimeExe? := none`
    for clean per-worktree materialization. -/
public def expandVerifyGates (cfg : Config) (cells : Array CompareCell)
    (anchorDir : String := ".") (checkLocalRelative : Bool := false)
    (cliMinStackMb? : Option Nat := none) :
    IO (Except String (Array ResolvedVerifyGate)) := do
  let cellMatchesVerify (v : VerifySpec) (c : CompareCell) : Bool :=
    v.benchmarks.isEmpty || c.benchGroup?.any (v.benchmarks.contains ·)
  let collectActiveRts (matchingCells : Array CompareCell) :
      Array (String × Option MatrixExtrasOpt × Option String × Option UvRuntimeSpec × Array String × Array (String × String)) := Id.run do
    -- Deduplicate active `(runtime, effectiveExtras)` pairs canonically so a cell with `extras? = none`
    -- and a cell with `extras? = some []` that resolve to the exact same effective `uvSpec` extras run
    -- each `[[verify]]` gate only once, with order-independent names and JSON metadata.
    let mut out : Array (String × Option MatrixExtrasOpt × Option String × Option UvRuntimeSpec × Array String × Array (String × String)) := #[]
    for cell in matchingCells do
      if let some rt := cell.runtime? then
        if cell.runtimeExe?.isSome || cell.uvSpec?.isSome then
          let effEx? := uvEffectiveExtras? cell.uvSpec?
          if !out.any (fun (r, e?, _, _, _, _) => r == rt && e? == effEx?) then
            out := out.push (rt, effEx?, cell.runtimeExe?, cell.uvSpec?, cell.runtimeArgs, cell.runtimeEnv)
    return out
  let baseBindings : List (String × String) :=
    (if cfg.repoRoot.isEmpty then [] else [("repo_root", cfg.repoRoot)]) ++ cfg.vars
  let mut gates : Array ResolvedVerifyGate := Array.emptyWithCapacity cfg.verify.length
  for v in cfg.verify do
    let matchingCells := cells.filter (cellMatchesVerify v)
    if !v.benchmarks.isEmpty && matchingCells.isEmpty then
      continue
    let vName := v.name.getD v.command
    let timeoutMs := (v.timeoutSeconds.getD 300) * 1000
    let vStackBytes := cfg.effectiveVerifyMinStackBytes v cliMinStackMb?
    let vEnv := v.env.toArray
    let rawToks := splitArgv v.command
    let cmdHasRt := rawToks.any (containsPlaceholder · "runtime")
    let cmdHasRtExe := rawToks.any (containsPlaceholder · "runtime_exe")
    let envHasRt := v.env.any (fun (_, val) => containsPlaceholder val "runtime")
    let envHasRtExe := v.env.any (fun (_, val) => containsPlaceholder val "runtime_exe")
    let hasRtPlaceholder := cmdHasRt || cmdHasRtExe || envHasRt || envHasRtExe
    if hasRtPlaceholder then
      let activeRts := collectActiveRts matchingCells
      if activeRts.isEmpty then
        let phName := if cmdHasRt || envHasRt then "{runtime}" else "{runtime_exe}"
        return .error s!"[[verify]] entry '{vName}' contains '{phName}' but no active runtime is configured for this comparison"
      for (rt, effEx?, exe?, uvSpec?, rtArgs, rtEnv) in activeRts do
        let expandedCmd := expandBracedPlaceholders v.command (baseBindings ++ [("runtime", rt), ("runtime_exe", rt)])
        let multiEx := activeRts.countP (·.1 == rt) > 1
        let showEx? : Option MatrixExtrasOpt := match effEx? with
          | some ex => if !ex.isEmpty || multiEx then some ex else none
          | none    => none
        let exSuffix := match showEx? with
          | some ex => s!"[extras={ex.tag}]"
          | none    => ""
        let gName := match v.name with
          | some n => s!"{n}{exSuffix}@{rt}"
          | none   =>
            if cmdHasRt || cmdHasRtExe then
              if exSuffix.isEmpty then expandedCmd else s!"{expandedCmd} {exSuffix}"
            else
              s!"{expandedCmd}{exSuffix}@{rt}"
        if !rtArgs.isEmpty && envHasRt then
          return .error s!"verify gate '{gName}': runtime '{rt}' defines 'args' and cannot expand '\{runtime}' inside verify env (use '\{runtime_exe}' for the executable path only)"
        let baseGateEnv := if cmdHasRt || envHasRt then rtEnv else #[]
        let gateTpl : VerifyGateTemplate := {
          rawTokens := rawToks,
          baseBindings,
          baseGateEnv,
          rawGateEnv := vEnv,
          runtimeArgs := rtArgs,
          runtimeName := rt
        }
        match exe? with
        | some exe =>
          let (argv, gEnv) ← match gateTpl.materialize exe with
            | .ok res  => pure res
            | .error e => return .error s!"verify gate '{gName}': {e}"
          let preflightHarnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
          let preflightArgv :=
            if checkLocalRelative then argv.map (expandBracedPlaceholders · [("harness_root", preflightHarnessRoot)])
            else argv
          if let .error e := ← checkExePreflight s!"verify gate '{gName}'" preflightArgv anchorDir checkLocalRelative then return .error e
          gates := gates.push {
            name := gName, benchmarks := v.benchmarks, runtime? := some rt, runtimeExe? := some exe,
            uvSpec?, extras? := showEx?, effExtras? := effEx?,
            command := expandedCmd, argv, timeoutMs, minStackBytes := vStackBytes, env := gEnv,
            template? := some gateTpl
          }
        | none =>
          if !hasValidExe rawToks then
            return .error s!"verify gate '{gName}': command must be non-empty"
          if !rtArgs.isEmpty && rawToks.any (fun tok => tok != "{runtime}" && containsPlaceholder tok "runtime") then
            return .error s!"verify gate '{gName}': runtime '{rt}' defines 'args' and requires a standalone '\{runtime}' token"
          let previewArgv := rawToks.map (expandBracedPlaceholders · baseBindings)
          let firstTok := rawToks[0]!
          if !containsPlaceholder firstTok "runtime" && !containsPlaceholder firstTok "runtime_exe" then
            let preflightHarnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
            let preflightArgv :=
              if checkLocalRelative then previewArgv.map (expandBracedPlaceholders · [("harness_root", preflightHarnessRoot)])
              else previewArgv
            if let .error e := ← checkExePreflight s!"verify gate '{gName}'" preflightArgv anchorDir checkLocalRelative then return .error e
          gates := gates.push {
            name := gName, benchmarks := v.benchmarks, runtime? := some rt, runtimeExe? := none,
            uvSpec?, extras? := showEx?, effExtras? := effEx?,
            command := expandedCmd, argv := previewArgv, timeoutMs, minStackBytes := vStackBytes,
            env := baseGateEnv ++ vEnv.map (fun (k, val) => (k, expandBracedPlaceholders val baseBindings)),
            template? := some gateTpl
          }
    else
      let argv := rawToks.map (expandBracedPlaceholders · baseBindings)
      let expandedCmd := expandBracedPlaceholders v.command baseBindings
      let expandedEnv := vEnv.map fun (k, val) => (k, expandBracedPlaceholders val baseBindings)
      let preflightHarnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
      let preflightArgv :=
        if checkLocalRelative then argv.map (expandBracedPlaceholders · [("harness_root", preflightHarnessRoot)])
        else argv
      if let .error e := ← checkExePreflight s!"verify gate '{vName}'" preflightArgv anchorDir checkLocalRelative then return .error e
      gates := gates.push {
        name := vName, benchmarks := v.benchmarks, runtime? := none, runtimeExe? := none,
        uvSpec? := none, extras? := none, effExtras? := none,
        command := expandedCmd, argv, timeoutMs, minStackBytes := vStackBytes, env := expandedEnv,
        template? := none
      }
  return .ok gates

/-- Resolve a relative executable path under `base` to an absolute path while preserving the final
    symlink leaf (so PEP 405 `pyvenv.cfg` lookup still finds the venv root), preventing double
    prefixing when callers spawn children with `cwd := anchorDir`. -/
public def resolveRelativeExeAbs? (relExe base : String) : IO (Option String) := do
  let cand := System.FilePath.mk base / relExe
  if !(← isExecutable cand.toString) then return none
  let some parent := cand.parent | return none
  let some leaf := cand.fileName | return none
  let parentReal ← try IO.FS.realPath parent catch _ => return none
  return some (parentReal / leaf).toString

def runVerifyGatesCore (cfg : Config) (gates : Array ResolvedVerifyGate)
    (execCwd pyRoot pyCwd : String)
    (resolveArgv : Array String → IO (Array String))
    (needsPyFor : ResolvedVerifyGate → Array String → IO Bool) :
    IO (Array VerifyOutcome × Option String) := do
  let mut outcomes : Array VerifyOutcome := Array.emptyWithCapacity gates.size
  let mut firstFailed? : Option String := none
  for g in gates do
    if g.runtimeExe?.isNone && g.uvSpec?.isSome then
      let err? := some s!"verify gate '{g.name}': deferred uv runtime was not materialized"
      outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, extras? := g.extras?, command := g.command,
                                  passed := false, wallNs := 0, error? := err? }
      if firstFailed?.isNone then firstFailed? := some g.name
      continue
    let mut effRtExe? : Option String := none
    let mut argv0 : Array String := g.argv
    let mut gateEnv : Array (String × String) := g.env
    if let some rtExe := g.runtimeExe? then
      let rw ← resolveArgv #[rtExe]
      let newRtExe0 := rw[0]?.getD rtExe
      let newRtExe ←
        if newRtExe0.contains '/' && !newRtExe0.startsWith "/" then
          let base := if execCwd.isEmpty then "." else execCwd
          pure ((← resolveRelativeExeAbs? newRtExe0 base).getD newRtExe0)
        else
          pure newRtExe0
      if newRtExe != rtExe then
        match g.materializeWithExe newRtExe with
        | .ok g' =>
          effRtExe? := some newRtExe
          argv0 := g'.argv
          gateEnv := g'.env
        | .error e =>
          let err? := some s!"verify gate '{g.name}': {e}"
          outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, extras? := g.extras?, command := g.command,
                                      passed := false, wallNs := 0, error? := err? }
          if firstFailed?.isNone then firstFailed? := some g.name
          continue
      else
        effRtExe? := some rtExe
    let (argvH, allEnvH) := expandHarnessRootArgvEnv argv0 (cfg.env.toArray ++ gateEnv) pyCwd
    let argv ← resolveArgv argvH
    let userEnv := stripBuildAndVerifySuiteEnv allEnvH
    let isInstalledUv ← argvHasInstalledUvProject argv effRtExe? allEnvH
    let needPy ← if isInstalledUv then pure false else needsPyFor g argv
    let (env, uvUnset) ← applyPythonIsolationEnv userEnv isInstalledUv needPy pyRoot pyCwd
    let unset := scrubBuildAndVerifySuiteEnvKeys ++ uvUnset
    let res ← execTimed argv execCwd g.timeoutMs env unset (minStackBytes := g.minStackBytes)
    let err? := if res.succeeded then none else some res.errSummary
    outcomes := outcomes.push { name := g.name, runtime? := g.runtime?, extras? := g.extras?, command := g.command,
                                passed := res.succeeded, wallNs := res.wallNs, error? := err? }
    if !res.succeeded && firstFailed?.isNone then
      firstFailed? := some g.name
  return (outcomes, firstFailed?)

/-- Execute pre-expanded `[[verify]]` gates against the candidate working directory, preserving
    Python worktree isolation (`PYTHONPATH`) when needed. Returns all gate outcomes and the name
    of the first failing gate (if any). -/
public def runVerifyGates (cfg : Config) (gates : Array ResolvedVerifyGate) (pair : GitRefPair)
    (anchorDir : String) (shareCaches : Bool) :
    IO (Array VerifyOutcome × Option String) :=
  runVerifyGatesCore cfg gates pair.candCwd pair.candRoot pair.candCwd
    (resolveWorktreeVenvArgv · pair.candCwd anchorDir shareCaches pair.candRoot pair.liveRoot)
    (fun _ argv => needsPythonWorktreeEnv cfg argv pair.candRoot pair.candCwd)

public def resolveAnchorVenvArgv (argv : Array String) (anchorDir : String) (useAnchor : Bool) :
    IO (Array String) := do
  if !hasValidExe argv || !argv[0]!.contains '/' || argv[0]!.startsWith "/" then return argv
  let candidates := if useAnchor && anchorDir != "." then [anchorDir, "."] else ["."]
  for base in candidates do
    if let some absExe ← resolveRelativeExeAbs? argv[0]! base then
      return argv.set! 0 absExe
    if let some absExe ← resolveLocalVenvPath? argv[0]! base then
      return argv.set! 0 absExe
  return argv

/-- Run resolved `[[verify]]` gates locally in `cwd` (used for non-git `--base-runtime`/`--cand-runtime`
    comparisons without worktree creation). -/
public def runVerifyGatesLocal (cfg : Config) (gates : Array ResolvedVerifyGate)
    (cwd anchorDir : String) :
    IO (Array VerifyOutcome × Option String) :=
  let effCwd := if cwd.isEmpty then "." else cwd
  let effRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
  runVerifyGatesCore cfg gates cwd effRoot effCwd
    (resolveAnchorVenvArgv · anchorDir true)
    (fun _ _ => pure false)

public def printVerifyOutcomes (outcomes : Array VerifyOutcome) : IO Unit := do
  for v in outcomes do
    if v.passed then
      IO.println s!"  Verify [{v.name}]: PASS ({fmtDurationNs v.wallNs})"
    else
      let eStr := v.error?.getD "failed"
      IO.println s!"  Verify [{v.name}]: FAIL ({fmtDurationNs v.wallNs}) {eStr}"

public def expandBenchmarkCells (cfg : Config) (b : BenchmarkSpec)
    (inputFlag? runtimeFlag? : Option String) (anchorDir : String := ".") (quiet : Bool := false)
    (deferUvProvision : Bool := false) (extrasFlag? : Option MatrixExtrasOpt := none)
    (cliMinStackMb? : Option Nat := none) (cliMetric? : Option CompareMetric := none)
    (pointFilter? : Option (ExpandedBenchPoint → Bool) := none) :
    IO (Except String (Array CompareCell)) := do
  let pts ← match expandBenchmarkMatrix cfg b inputFlag? runtimeFlag? extrasFlag? with
    | .ok xs   => pure xs
    | .error e => return .error e
  let keptPts := match pointFilter? with
    | some pred => pts.filter pred
    | none      => pts
  let mut cells : Array CompareCell := Array.emptyWithCapacity keptPts.size
  for pt in keptPts do
    match ← resolveTemplateTargetWithUvIO b.command b.scales pt.inputOverride? true pt.runtime?
        runtimeFlag?.isSome cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir
        quiet deferUvProvision cfg.uvDefaults pt.varSubsts pt.extraArgs pt.extras? cfg.vars with
    | .ok (argv, rt, argvTemplate?) =>
      let (explicitJit?, isJit) ← detectUvRuntimeIsJit b.jit rt.uvSpec? rt.label? rt.exe? argv anchorDir rt.jit?
      let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
      let cellEnv := (pt.mergeRuntimeEnv b rt.env.toList).toArray
      cells := cells.push {
        benchId? := some pt.displayId, benchGroup? := some b.id, runtime? := rt.label?, extras? := pt.extras?,
        input? := resolvedInput?, runtimeExe? := rt.exe?, runtimeArgs := rt.args, runtimeEnv := rt.env,
        uvSpec? := rt.uvSpec?, argvTemplate?, argv, isJit, explicitJit?,
        suite := b.suite, seedEnv? := b.seedEnv?.map List.toArray, timeoutSeconds := b.timeoutSeconds,
        minStackBytes := cfg.effectiveMinStackBytes (some b) cliMinStackMb?,
        blocks? := b.blocks,
        metric := cfg.effectiveMetric (some b) cliMetric? (isSuite := b.suite),
        buildCmd? := cfg.effectiveBuildCmd (some b),
        buildTimeoutMs := cfg.effectiveBuildTimeoutMs (some b),
        buildEnv := if b.buildCmd?.isSome then (cfg.env ++ b.env).toArray else cfg.env.toArray,
        sharePaths := b.sharePaths,
        ownedPrefixes? := b.ownedPrefixes?,
        objectives := b.cellObjectives,
        env := cellEnv
      }
    | .error e =>
      let label := (formatCellLabel (some pt.displayId) pt.runtime? pt.extras?).getD pt.displayId
      return .error s!"benchmark '{label}': {e}"
  return .ok cells

public structure CachedUvVenv where
  name      : String
  path      : String
  ready     : Bool
  sizeBytes : Nat := 0
  deriving Repr, BEq

def resolveUvVenvsDirSafe (anchorDir : String) : IO (Except String (Option System.FilePath)) := do
  let anchorBase : System.FilePath := if anchorDir.isEmpty then ⟨"."⟩ else ⟨anchorDir⟩
  let anchorReal ← try IO.FS.realPath anchorBase catch _ => pure anchorBase
  let melDir := anchorReal / ".melpomene"
  match ← lstatType? melDir with
  | none      => return .ok none
  | some .dir => pure ()
  | some _    => return .error s!"refusing to inspect '{melDir}': not a real directory"
  let venvsDir := melDir / "venvs"
  match ← lstatType? venvsDir with
  | none      => return .ok none
  | some .dir => return .ok (some venvsDir)
  | some _    => return .error s!"refusing to inspect '{venvsDir}': not a real directory"

/-- List cached `uv` virtualenvs under `<anchorDir>/.melpomene/venvs/`. -/
public def listUvVenvCache (anchorDir : String) : IO (Except String (Array CachedUvVenv)) := do
  let venvsDir? ← match ← resolveUvVenvsDirSafe anchorDir with
    | .ok d    => pure d
    | .error e => return .error e
  let some venvsDir := venvsDir? | return .ok #[]
  let entries ← try venvsDir.readDir catch e => return .error s!"failed to read '{venvsDir}': {e}"
  let mut out : Array CachedUvVenv := #[]
  for entry in entries do
    if entry.fileName.startsWith "." then continue
    if (← lstatType? entry.path) != some .dir then continue
    let ready ← (entry.path / ".mel_uv_ready").pathExists
    let sz ← dirSizeBytesNoFollow entry.path
    out := out.push { name := entry.fileName, path := entry.path.toString, ready, sizeBytes := sz }
  return .ok (out.qsort (·.name < ·.name))

/-- Remove all cached `uv` virtualenvs (and legacy `.lock`/`.native` files inside `venvs/`) under
    `<anchorDir>/.melpomene/venvs/`, taking non-blocking `LOCK_EX | LOCK_NB` on both
    `.venvs.lock` and `.venvs.use.lock` so concurrent provisioning or running benchmarks are never
    blocked or deleted mid-run. Returns `(removedVenvCount, freedBytes)`. -/
public def cleanUvVenvCache (anchorDir : String) : IO (Except String (Nat × Nat)) := do
  let venvsDir? ← match ← resolveUvVenvsDirSafe anchorDir with
    | .ok d    => pure d
    | .error e => return .error e
  let some venvsDir := venvsDir? | return .ok (0, 0)
  let melDir := venvsDir.parent.getD venvsDir
  let lockPath := (melDir / ".venvs.lock").toString
  let useLockPath := (melDir / ".venvs.use.lock").toString
  let res ← tryWithFileLock lockPath do
    tryWithFileLock useLockPath do
      let entries ← try venvsDir.readDir catch e => return .error s!"failed to read '{venvsDir}': {e}"
      let mut removed : Nat := 0
      let mut freedBytes : Nat := 0
      for entry in entries do
        match ← lstatType? entry.path with
        | some .dir =>
          let sz ← dirSizeBytesNoFollow entry.path
          let _ ← chmodTreeNoFollow entry.path.toString
          try
            IO.FS.removeDirAll entry.path
            removed := removed + 1
            freedBytes := freedBytes + sz
          catch e =>
            return .error s!"failed to remove cached venv '{entry.path}': {e}"
        | some .file =>
          if entry.fileName.startsWith "." && (entry.fileName.endsWith ".lock" || entry.fileName.endsWith ".native") then
            try IO.FS.removeFile entry.path catch _ => pure ()
        | _ => pure ()
      return .ok (removed, freedBytes)
  match res with
  | .error lockErr => return .error s!"failed to lock uv venv cache: {lockErr}"
  | .ok none =>
    return .error "cannot clean uv venv cache while another mel process is provisioning virtualenvs (retry after it finishes)"
  | .ok (some (.error lockErr)) => return .error s!"failed to lock uv venv use-lock: {lockErr}"
  | .ok (some (.ok none)) =>
    return .error "cannot clean uv venv cache while another mel process is running benchmarks (retry after it finishes)"
  | .ok (some (.ok (some inner))) => return inner

end Melpomene.Runtime
