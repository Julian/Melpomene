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

def fnv1a64Update (h : UInt64) (bs : ByteArray) : UInt64 := Id.run do
  let mut acc := h
  for b in bs.data do
    acc := (acc ^^^ UInt64.ofNat b.toNat) * 0x100000001b3
  return acc

def hexDigits : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def u64ToHex16 (v : UInt64) : String := Id.run do
  let mut out : List Char := []
  let mut cur := v
  for _ in 0...<16 do
    out := hexDigits[(cur &&& 0xf).toNat]! :: out
    cur := cur >>> 4
  return String.ofList out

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
  "UV_DEV", "UV_NO_DEV", "UV_NO_DEFAULT_GROUPS", "UV_ONLY_GROUP",
  "UV_NO_EDITABLE", "UV_NO_INSTALL_PROJECT", "UV_NO_INSTALL_WORKSPACE", "UV_INEXACT",
  "UV_EXTRAS", "UV_ALL_EXTRAS", "UV_GROUP", "UV_NO_GROUP", "UV_ALL_GROUPS",
  "UV_FROZEN", "UV_LOCKED", "UV_NO_SOURCES", "UV_WORKING_DIR", "UV_DIRECTORY",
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

def hashStrField (h : UInt64) (s : String) : UInt64 :=
  fnv1a64Update (fnv1a64Update h s.toUTF8) "\x00".toUTF8

def hashListField (h : UInt64) (xs : List String) : UInt64 := Id.run do
  let sorted := xs.toArray.qsort (· < ·)
  let mut acc := hashStrField h (toString sorted.size)
  for x in sorted do
    acc := hashStrField acc x
  return acc

def isIgnoredFingerprintSeg (nm : String) : Bool :=
  nm == ".git" || nm == ".melpomene" || nm == ".venv" || nm == "venv" || nm == "__pycache__" ||
  nm == "build" || nm == "target" || nm == "dist" || nm == ".mypy_cache" || nm == ".pytest_cache" ||
  nm == "node_modules" || nm == ".cache" || nm == ".nox" || nm == ".tox" ||
  nm == ".ruff_cache" || nm == ".hypothesis" || nm == ".lake" || nm == ".direnv" ||
  nm == ".eggs" || nm == ".zig-cache" || nm == "zig-out" || nm.endsWith ".egg-info"

def isIgnoredFingerprintPath (rel : String) : Bool :=
  (rel.splitOn "/").any isIgnoredFingerprintSeg

/-- Hash a single file's bytes (or size+mtime metadata for files > 8 MiB so giant fixtures/caches
    never get slurped into RAM). -/
def hashFileBounded (h : UInt64) (fp : System.FilePath) : IO UInt64 := do
  let szMeta? ← try pure (some (← fp.symlinkMetadata)) catch _ => pure none
  match szMeta? with
  | some m =>
    if m.byteSize > 8 * 1024 * 1024 then
      let h1 := hashStrField h "BIG"
      let h2 := hashStrField h1 (toString m.byteSize)
      let h3 := hashStrField h2 (toString m.modified.sec)
      return hashStrField h3 (toString m.modified.nsec)
    else
      let bs ← try IO.FS.readBinFile fp catch _ => pure ByteArray.empty
      return fnv1a64Update (fnv1a64Update h bs) "\x00".toUTF8
  | none =>
    return hashStrField h "ERR"

def runGitFPAt (cwd : String) (args : Array String) (timeoutMs : Nat := 10000) : IO ExecResult :=
  execTimed (#["git", "-c", "core.fsmonitor=false", "-c", "submodule.recurse=false",
               "-c", "core.hooksPath=/dev/null", "-c", "core.splitIndex=false",
               "-c", "core.sparseCheckout=false"] ++ args)
    cwd timeoutMs gitHardenedEnv gitLocalEnvVars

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
        acc := hashStrField acc nextRel.toString
        acc ← hashFileBounded acc e.path
      | _ => pure ()
    return acc

def nativeSourceFingerprintBody (projDir : String) (requireGitRoot : Bool)
    (hashSubdir : System.FilePath → UInt64 → IO UInt64) : IO String := do
  let dir := if projDir.isEmpty then "." else projDir
  let mut h : UInt64 := 0xcbf29ce484222325
  let canUseGit ←
    if !requireGitRoot then pure true
    else (System.FilePath.mk dir / ".git").pathExists
  let (useGit, headSha, topDir) ←
    if canUseGit then
      let headRes ← runGitFPAt dir #["rev-parse", "HEAD"] 5000
      let topRes ← runGitFPAt dir #["rev-parse", "--show-toplevel"] 5000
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
    h := hashStrField h "git"
    h := hashStrField h headSha
    let mut dirtyPaths : Array String := #[]
    let diffRes ← runGitFPAt topDir #["diff", "--ignore-submodules=none", "--name-only", "--no-renames", "-z", "HEAD"] 15000
    let untrackedRes ← runGitFPAt topDir #["ls-files", "--others", "--exclude-standard", "--full-name", "-z"] 10000
    if !diffRes.succeeded || !untrackedRes.succeeded || diffRes.stdoutTruncated || untrackedRes.stdoutTruncated then
      h := hashStrField h "fs-fallback"
      h ← fingerprintWalkDir 12 topRoot ⟨""⟩ h
      return u64ToHex16 h
    for rel in diffRes.stdout.splitOn "\x00" do
      if !rel.isEmpty && !isIgnoredFingerprintPath rel && !dirtyPaths.contains rel then
        dirtyPaths := dirtyPaths.push rel
    for rel in untrackedRes.stdout.splitOn "\x00" do
      if !rel.isEmpty && !isIgnoredFingerprintPath rel && !dirtyPaths.contains rel then
        dirtyPaths := dirtyPaths.push rel
    for rel in dirtyPaths.qsort (· < ·) do
      h := hashStrField h rel
      let fp := topRoot / rel
      match ← lstatType? fp with
      | some .file =>
        h := hashStrField h "F"
        h ← hashFileBounded h fp
      | some .symlink =>
        h := hashStrField h "L"
        let target ← try pure (← IO.FS.realPath fp).toString catch _ => pure ""
        h := hashStrField h target
      | some .dir =>
        h := hashStrField h "M"
        h ← hashSubdir fp h
      | _ =>
        h := hashStrField h "D"
    return u64ToHex16 h
  -- Non-git directory fallback: hash sorted relative paths + contents of source files.
  h := hashStrField h "fs"
  h ← fingerprintWalkDir 12 ⟨dir⟩ ⟨""⟩ h
  return u64ToHex16 h

def nativeSourceFingerprintRec : Nat → String → Bool → IO String
  | 0, projDir, requireGitRoot =>
    nativeSourceFingerprintBody projDir requireGitRoot fun fp h => do
      if ← (fp / ".git").pathExists then
        let subHead ← runGitFPAt fp.toString #["rev-parse", "HEAD"] 5000
        let h1 := hashStrField h (if subHead.succeeded then subHead.stdout.trimAscii.copy else "")
        let subStat ← runGitFPAt fp.toString #["status", "--porcelain", "-z"] 5000
        return hashStrField h1 (if subStat.succeeded then subStat.stdout else "")
      else
        fingerprintWalkDir 12 fp ⟨""⟩ h
  | d + 1, projDir, requireGitRoot =>
    nativeSourceFingerprintBody projDir requireGitRoot fun fp h => do
      let subFp ← nativeSourceFingerprintRec d fp.toString true
      return hashStrField h subFp

/-- Fast content fingerprint of source files in `projDir` used ONLY when a `uv`-provisioned
    project installs compiled native extensions (`.so`/`.pyd`/`.dylib`/`.dll`) or nested
    workspace/path dependencies, ensuring different git refs and local edits never silently share
    stale wheels across `v1` vs `WORKTREE` or local rebuilds. Uses hermetic git flags/scrubbing
    (safe under `git bisect`/`rebase -x`), hashes changed/untracked file bytes directly (handling
    binary edits and >4 MiB diffs), and always excludes `.melpomene/`, `.venv/`, and caches. -/
public def nativeSourceFingerprint (projDir : String) (depth : Nat := 4)
    (requireGitRoot : Bool := false) : IO String :=
  nativeSourceFingerprintRec depth projDir requireGitRoot

/-- True when `exe` points to a `uv`-managed virtualenv whose root project installed compiled
    native extensions (`.mel_uv_has_native`), so `PYTHONPATH` must not shadow `site-packages/`. -/
public def uvVenvHasNative (exe : String) : IO Bool := do
  let p : System.FilePath := ⟨exe⟩
  match p.parent.bind (·.parent) with
  | some venvRoot => (venvRoot / ".mel_uv_has_native").pathExists
  | none          => return false

/-- True when any argument token in `argv` invokes a `uv`-managed native-extension virtualenv
    (covers wrapped commands like `env FOO=1 {runtime} ...` as well as direct `{runtime}`). -/
public def argvHasNativeUv (argv : Array String) : IO Bool :=
  argv.anyM uvVenvHasNative

/-- True when `exe` points to a `uv`-managed virtualenv that requires source-fingerprinted caching
    (either native extensions or unstripped nested workspace/path dependencies under `projCwd`). -/
public def uvVenvNeedsSourceKey (exe : String) : IO Bool := do
  let p : System.FilePath := ⟨exe⟩
  match p.parent.bind (·.parent) with
  | some venvRoot =>
    return (← (venvRoot / ".mel_uv_source_keyed").pathExists) || (← (venvRoot / ".mel_uv_has_native").pathExists)
  | none => return false

/-- Content-addressed cache key for a `uv`-provisioned virtualenv, hashing NUL-delimited raw
    fields (`uv --version`, every field of `UvRuntimeSpec`, optional native source fingerprint,
    and all manifest files including `uv.toml` from canonical `projectDir`). Uses a canonical
    tag derived from `spec.python` so equivalent specs (different aliases or reordered extras)
    deduplicate to a single cached virtualenv on disk. -/
public def computeUvVenvKey (spec : UvRuntimeSpec) (projectDir : String)
    (uvVersion : String := "") (sourceFingerprint : String := "") : IO String := do
  let mut h : UInt64 := 0xcbf29ce484222325
  h := hashStrField h "mel-uv-v3"
  h := hashStrField h uvVersion
  h := hashStrField h spec.python
  h := hashStrField h (spec.pythonPreference.getD "")
  h := hashListField h spec.extras
  h := hashStrField h (if spec.allExtras then "1" else "0")
  h := hashListField h spec.groups
  h := hashListField h spec.packages
  h := hashStrField h (if spec.noDev then "1" else "0")
  h := hashStrField h (if spec.noDefaultGroups then "1" else "0")
  h := hashStrField h (if spec.noProject then "1" else "0")
  h := hashStrField h (if spec.noInstallProject then "1" else "0")
  h := hashStrField h (if spec.offline then "1" else "0")
  h := hashStrField h sourceFingerprint
  if !spec.noProject then
    let mut acc := hashStrField h "proj"
    let base : System.FilePath := if projectDir.isEmpty then ⟨"."⟩ else ⟨projectDir⟩
    for mf in uvManifestFiles do
      let p := base / mf
      acc := hashStrField acc mf
      if ← p.pathExists then
        let bytes ← try IO.FS.readBinFile p catch _ => pure ByteArray.empty
        acc := hashStrField acc "1"
        acc := fnv1a64Update acc bytes
        acc := fnv1a64Update acc "\x00".toUTF8
      else
        acc := hashStrField acc "0"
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

/-- Discover local project and `[tool.uv.sources]` path/workspace package names from
    `projCwd/pyproject.toml` so cold `uv` builds pass `--reinstall-package <name>` for local
    packages (bypassing stale `~/.cache/uv` wheels while keeping third-party wheels cached, and
    making first-time native extension discovery safe to relocate atomically in a single compile). -/
public def discoverLocalReinstallPackages (projCwd : String) : IO (List String) := do
  let pp := System.FilePath.mk projCwd / "pyproject.toml"
  if !(← pp.pathExists) then return []
  let raw ← try IO.FS.readFile pp catch _ => return []
  let ictx := Lean.Parser.mkInputContext raw pp.toString
  let tbl ← match ← (Lake.Toml.loadToml ictx).toBaseIO with
    | .ok t    => pure t
    | .error _ => return []
  let mut pkgs : Array String := #[]
  let mut seenNorm : Array String := #[]
  let addPkg (name : String) (ps sn : Array String) : Array String × Array String :=
    let t := name.trimAscii.copy
    if isValidPep508PkgName t then
      let norm := normalizePep503Name t
      if !sn.contains norm then (ps.push t, sn.push norm) else (ps, sn)
    else (ps, sn)
  if let some (.table _ projTbl) := tbl.find? (Name.mkSimple "project") then
    if let some (.string _ name) := projTbl.find? (Name.mkSimple "name") then
      let (ps, sn) := addPkg name pkgs seenNorm
      pkgs := ps; seenNorm := sn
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
    if let some (.table _ uvTbl) := toolTbl.find? (Name.mkSimple "uv") then
      if let some (.table _ srcTbl) := uvTbl.find? (Name.mkSimple "sources") then
        for (k, v) in srcTbl.items do
          if isLocalSourceVal v then
            if let .str .anonymous rawName := k then
              let (ps, sn) := addPkg rawName pkgs seenNorm
              pkgs := ps; seenNorm := sn
  return pkgs.toList

/-- Update `VIRTUAL_ENV` paths inside `bin/activate*` scripts after atomically relocating a venv
    from `oldDir` to `newDir` (complementing `rewriteClonedVenvShebangs`). -/
def rewriteRelocatedVenvActivateScripts (oldDir oldDirReal newDir : System.FilePath) : IO Unit := do
  let newReal ← try IO.FS.realPath newDir catch _ => pure newDir
  let oldRealStr := oldDirReal.toString
  let oldRawStr := oldDir.toString
  let newRootStr := newReal.toString
  if oldRealStr == newRootStr then return
  let binDir := newDir / "bin"
  if (← lstatType? binDir) != some .dir then return
  let entries ← try binDir.readDir catch _ => return
  for entry in entries do
    let fn := entry.fileName
    if fn != "activate" && fn != "activate_this.py" && !fn.startsWith "activate." then continue
    if (← lstatType? entry.path) != some .file then continue
    let raw ← try IO.FS.readFile entry.path catch _ => continue
    let u1 := raw.replace oldRealStr newRootStr
    let u2 := if oldRawStr != oldRealStr then u1.replace oldRawStr newRootStr else u1
    if u2 != raw then
      try IO.FS.writeFile entry.path u2 catch _ => pure ()

/-- Post-install cleanup inside a cached `uv` venv: removes any editable `.pth` / `_editable_*` /
    `__editable__*` shims referencing `projCwd` (so temp worktree paths can never poison
    `.melpomene/venvs/`), strips pure-Python project and workspace-member source files (including
    subpackages named `bin/`, while preserving venv entrypoint scripts starting with `..` and
    `*.dist-info/` so `importlib.metadata.version(...)` keeps working), and records
    `.mel_uv_has_native` whenever any local project/workspace package contains compiled native
    extensions (`.so`/`.pyd`/`.dylib`/`.dll`). -/
def stripInstalledProjectCodeScript : String :=
  "import csv, json, os, sys, sysconfig\n" ++
  "from pathlib import Path\n" ++
  "from urllib.parse import unquote, urlparse\n" ++
  "proj_real = os.path.realpath(sys.argv[1])\n" ++
  "venv_dir = Path(sys.argv[2])\n" ++
  "roots = []\n" ++
  "for k in ('purelib', 'platlib'):\n" ++
  "    p = sysconfig.get_path(k)\n" ++
  "    if p:\n" ++
  "        rp = os.path.realpath(p)\n" ++
  "        if rp not in roots and os.path.isdir(rp):\n" ++
  "            roots.append(rp)\n" ++
  "native_exts = ('.so', '.pyd', '.dylib', '.dll')\n" ++
  "found_root_native = False\n" ++
  "needs_source_key = False\n" ++
  "source_key_pkgs = set()\n" ++
  "def _dist_name(di):\n" ++
  "    meta = di / 'METADATA'\n" ++
  "    if meta.is_file():\n" ++
  "        try:\n" ++
  "            for line in meta.read_text(encoding='utf-8', errors='replace').splitlines():\n" ++
  "                if line.startswith('Name:'):\n" ++
  "                    nm = line.split(':', 1)[1].strip()\n" ++
  "                    if nm:\n" ++
  "                        return nm\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "    stem = di.name[:-len('.dist-info')] if di.name.endswith('.dist-info') else di.name\n" ++
  "    return stem.rsplit('-', 1)[0]\n" ++
  "for root in roots:\n" ++
  "    root_p = Path(root)\n" ++
  "    to_prune = set()\n" ++
  "    for di in root_p.glob('*.dist-info'):\n" ++
  "        du = di / 'direct_url.json'\n" ++
  "        if not du.is_file():\n" ++
  "            continue\n" ++
  "        try:\n" ++
  "            info = json.loads(du.read_text(encoding='utf-8'))\n" ++
  "        except Exception:\n" ++
  "            continue\n" ++
  "        url = info.get('url', '')\n" ++
  "        if not url.startswith('file://'):\n" ++
  "            continue\n" ++
  "        u_real = os.path.realpath(unquote(urlparse(url).path))\n" ++
  "        is_exact = (u_real == proj_real)\n" ++
  "        is_nested = u_real.startswith(proj_real + os.sep)\n" ++
  "        if not (is_exact or is_nested):\n" ++
  "            continue\n" ++
  "        rec = di / 'RECORD'\n" ++
  "        if not rec.is_file():\n" ++
  "            continue\n" ++
  "        entries = []\n" ++
  "        with rec.open('r', encoding='utf-8', errors='replace', newline='') as rf:\n" ++
  "            for row in csv.reader(rf):\n" ++
  "                if row:\n" ++
  "                    rel = row[0].strip()\n" ++
  "                    if rel:\n" ++
  "                        entries.append(rel)\n" ++
  "        di_prefix = di.name + '/'\n" ++
  "        has_native = any(rel.lower().endswith(native_exts) for rel in entries)\n" ++
  "        if is_exact and has_native:\n" ++
  "            found_root_native = True\n" ++
  "            needs_source_key = True\n" ++
  "            source_key_pkgs.add(_dist_name(di))\n" ++
  "        if is_nested:\n" ++
  "            needs_source_key = True\n" ++
  "            source_key_pkgs.add(_dist_name(di))\n" ++
  "        for rel in entries:\n" ++
  "            if rel == di.name or rel.startswith(di_prefix):\n" ++
  "                continue\n" ++
  "            if rel.startswith('..') or rel.startswith('/'):\n" ++
  "                continue\n" ++
  "            base = os.path.basename(rel)\n" ++
  "            is_shim = rel.endswith('.pth') or base.startswith('_editable_') or base.startswith('__editable__')\n" ++
  "            if is_shim or (is_exact and not has_native):\n" ++
  "                target = (root_p / rel).resolve()\n" ++
  "                try:\n" ++
  "                    target.relative_to(root_p)\n" ++
  "                except ValueError:\n" ++
  "                    continue\n" ++
  "                if target.is_file() or target.is_symlink():\n" ++
  "                    try:\n" ++
  "                        target.unlink()\n" ++
  "                        to_prune.add(target.parent)\n" ++
  "                    except OSError:\n" ++
  "                        pass\n" ++
  "    for pth in root_p.glob('*.pth'):\n" ++
  "        try:\n" ++
  "            txt = pth.read_text(encoding='utf-8', errors='replace')\n" ++
  "        except OSError:\n" ++
  "            continue\n" ++
  "        if proj_real in txt:\n" ++
  "            try:\n" ++
  "                pth.unlink()\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "    for d in sorted(to_prune, key=lambda x: len(x.parts), reverse=True):\n" ++
  "        cur = d\n" ++
  "        while cur != root_p and root_p in cur.parents:\n" ++
  "            pc = cur / '__pycache__'\n" ++
  "            if pc.is_dir():\n" ++
  "                for f in pc.iterdir():\n" ++
  "                    try:\n" ++
  "                        f.unlink()\n" ++
  "                    except OSError:\n" ++
  "                        pass\n" ++
  "                try:\n" ++
  "                    pc.rmdir()\n" ++
  "                except OSError:\n" ++
  "                    pass\n" ++
  "            try:\n" ++
  "                cur.rmdir()\n" ++
  "            except OSError:\n" ++
  "                break\n" ++
  "            cur = cur.parent\n" ++
  "native_flag = venv_dir / '.mel_uv_has_native'\n" ++
  "if found_root_native:\n" ++
  "    native_flag.write_text('1\\n', encoding='utf-8')\n" ++
  "else:\n" ++
  "    try:\n" ++
  "        native_flag.unlink()\n" ++
  "    except OSError:\n" ++
  "        pass\n" ++
  "src_flag = venv_dir / '.mel_uv_source_keyed'\n" ++
  "if needs_source_key:\n" ++
  "    body = '\\n'.join(sorted(p for p in source_key_pkgs if p and not p.startswith('-'))) + '\\n'\n" ++
  "    src_flag.write_text(body if body.strip() else '1\\n', encoding='utf-8')\n" ++
  "else:\n" ++
  "    try:\n" ++
  "        src_flag.unlink()\n" ++
  "    except OSError:\n" ++
  "        pass\n"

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

/-- Maximum number of source-fingerprinted (native/nested-dep) venvs retained under
    `.melpomene/venvs/` before LRU eviction runs when no other `mel` process holds `.venvs.use.lock`. -/
public def maxSourceKeyedUvVenvs : Nat := 8

def evictOldSourceKeyedVenvs (venvsDir : System.FilePath) (keepKey : String)
    (cap : Nat := maxSourceKeyedUvVenvs) : IO Unit := do
  let entries ← try venvsDir.readDir catch _ => return ()
  let mut srcVenvs : Array (Int × UInt32 × String × System.FilePath) := #[]
  for entry in entries do
    if entry.fileName.startsWith "." || entry.fileName == keepKey then continue
    if (← lstatType? entry.path) != some .dir then continue
    let isSrc := (← (entry.path / ".mel_uv_source_keyed").pathExists) ||
                 (← (entry.path / ".mel_uv_has_native").pathExists)
    if isSrc then
      let (sec, nsec) ← venvLastUsedKey entry.path
      srcVenvs := srcVenvs.push (sec, nsec, entry.fileName, entry.path)
  let keepOthers := cap - 1
  if srcVenvs.size <= keepOthers then return ()
  let sorted := srcVenvs.qsort fun a b =>
    if a.1 != b.1 then a.1 > b.1
    else if a.2.1 != b.2.1 then a.2.1 > b.2.1
    else a.2.2.1 > b.2.2.1
  for i in keepOthers...<sorted.size do
    let p := sorted[i]!.2.2.2
    let _ ← chmodTreeNoFollow p.toString
    try IO.FS.removeDirAll p catch _ => pure ()

/-- Provision (or reuse a content-addressed cache of) a `uv`-managed virtual environment under
    `<anchorDir>/.melpomene/venvs/<key>/`, serialized via `flock(LOCK_EX)`.
    - Uses `uv sync --active --frozen --no-editable` when `uv.lock` + `pyproject.toml` are present.
    - Uses non-editable `uv pip install` when no `uv.lock` exists.
    - Strips any editable `.pth` shims and copied pure-Python project code (preserving `*.dist-info`)
      so cached venvs never contain dangling temp-worktree paths or shadow `PYTHONPATH` isolation. -/
def resolveUvProjectDir (noProject : Bool) (dir fallbackRoot : String) : IO String := do
  let raw := if dir.isEmpty then "." else dir
  if noProject then return raw
  if ← dirHasUvProjectManifest raw then return raw
  if !fallbackRoot.isEmpty && fallbackRoot != raw && (← dirHasUvProjectManifest fallbackRoot) then
    return fallbackRoot
  return raw

public def provisionUvRuntime (rtLabel : String) (spec : UvRuntimeSpec) (projectDir anchorDir : String)
    (quiet : Bool := false) (repoRootDir : String := "") : IO (Except String String) := do
  let some uvBin ← findInPath "uv"
    | return .error s!"runtime '{rtLabel}' ({spec.summary}) requires 'uv' for auto-provisioning, but 'uv' was not found in PATH"
  let anchorBase : System.FilePath := if anchorDir.isEmpty then ⟨"."⟩ else ⟨anchorDir⟩
  let anchorReal ← try IO.FS.realPath anchorBase catch _ => pure anchorBase
  let melDir := anchorReal / ".melpomene"
  let venvsDir := melDir / "venvs"
  if let .error e := ← ensureDirRaceSafe melDir then return .error e
  if let .error e := ← ensureDirRaceSafe venvsDir then return .error e
  let projCwd ← resolveUvProjectDir spec.noProject projectDir repoRootDir
  let uvVer ← queryUvVersion uvBin
  let baseKey ← computeUvVenvKey spec projCwd uvVer
  let nativeMarkerPath := venvsDir / s!".{baseKey}.native"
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
  let finalizeVenv (vKey : String) (vDir : System.FilePath) (vPy : String) (mayEvict : Bool) :
      IO (Except String String) := do
    touchUvUsedStamp vDir
    let curLocks ← activeUvUseLocksRef.get
    let alreadyHoldingUse := curLocks.any (·.1 == useLockPath)
    if mayEvict && !alreadyHoldingUse then
      let _ ← tryWithFileLock useLockPath (evictOldSourceKeyedVenvs venvsDir vKey)
    if let .error e := ← ensureUvUseLockHeld useLockPath then
      return .error s!"failed to acquire shared uv venv use lock: {e}"
    return .ok vPy
  let checkCacheHit (vKey : String) (vDir : System.FilePath) (vPy : String) : IO Bool := do
    let stampPath := vDir / ".mel_uv_ready"
    if !(← stampPath.pathExists) || !(← isExecutable vPy) then return false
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
  let parseSourceKeyPkgs (marker : System.FilePath) : IO (List String) := do
    if !(← marker.pathExists) then return []
    let raw ← try IO.FS.readFile marker catch _ => return []
    let mut pkgs : Array String := #[]
    for line in raw.splitOn "\n" do
      let t := line.trimAscii
      if !t.isEmpty && t != "1".toSlice && !t.startsWith "-" then
        let s := t.copy
        if !pkgs.contains s then
          pkgs := pkgs.push s
    return pkgs.toList
  let buildIntoVenv (vKey : String) (vDir : System.FilePath) (announce : Bool)
      (reinstallPkgs : List String := []) : IO (Except String (String × Bool × List String)) := do
    let vPy := (vDir / "bin" / "python").toString
    let stampPath := vDir / ".mel_uv_ready"
    match ← lstatType? vDir with
    | none | some .dir => pure ()
    | some _ => return .error s!"refusing to provision into non-directory '{vDir}'"
    if ← stampPath.pathExists then
      try IO.FS.removeFile stampPath catch _ => pure ()
    if announce && !quiet then
      IO.eprintln s!"[mel] Provisioning {spec.summary} for runtime '{rtLabel}'..."
    let venvArgs := #[uvBin, "venv", "--python", spec.python] ++ uvPrefArgs spec ++ #["--clear", vDir.toString]
    let venvRes ← execTimed venvArgs projCwd 300000 #[] uvScrubEnvAll
    if !venvRes.succeeded then
      return .error s!"uv venv failed for runtime '{rtLabel}' (python='{spec.python}') {venvRes.errSummary}"
    if !(← isExecutable vPy) then
      return .error s!"uv venv succeeded for runtime '{rtLabel}' but '{vPy}' is not executable"
    if announce then
      warnIfFreeThreadedUnexpected rtLabel spec vPy projCwd quiet
    let projPath : System.FilePath := ⟨projCwd⟩
    let hasPyproj ← (projPath / "pyproject.toml").pathExists
    let hasUvLock ← (projPath / "uv.lock").pathExists
    let hasSetup := (← (projPath / "setup.py").pathExists) || (← (projPath / "setup.cfg").pathExists)
    let hasReqs ← (projPath / "requirements.txt").pathExists
    let hasBuildSys ← pyprojectHasBuildSystem (projPath / "pyproject.toml")
    let hasProjSec ← pyprojectHasProjectSection (projPath / "pyproject.toml")
    let hasDepGroups ← pyprojectHasSection (projPath / "pyproject.toml") "dependency-groups"
    let isToolOnlyPyproj := hasPyproj && !hasUvLock && !hasSetup && !hasBuildSys && !hasProjSec && !hasDepGroups
    let offlineArgs : Array String := if spec.offline then #["--offline"] else #[]
    let mut reinstallArgs : Array String := #[]
    for pkg in reinstallPkgs do
      reinstallArgs := reinstallArgs.push "--reinstall-package" |>.push pkg
    let mut detectedSourceKey := false
    let mut discoveredPkgs : List String := []
    if !spec.noProject then
      if hasUvLock && hasPyproj then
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
      else if (hasPyproj && !isToolOnlyPyproj) || hasSetup then
        let installProject := !spec.noInstallProject && (hasSetup || hasBuildSys)
        if spec.allExtras && !hasPyproj then
          return .error s!"runtime '{rtLabel}': 'all_extras = true' requires pyproject.toml (cannot enumerate extras from setup.py/setup.cfg alone)"
        let mut pipArgs : Array String := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ reinstallArgs
        let mut hasTarget := false
        if installProject then
          if spec.allExtras then
            pipArgs := pipArgs ++ #["-r", "pyproject.toml", "--all-extras", "."]
            hasTarget := true
          else if !spec.extras.isEmpty then
            pipArgs := pipArgs ++ #[s!".[{String.intercalate "," spec.extras}]"]
            hasTarget := true
          else
            pipArgs := pipArgs ++ #["."]
            hasTarget := true
        else if hasPyproj then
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
      else if hasReqs then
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
      if !spec.noInstallProject then
        let stripRes ← execTimed #[vPy, "-c", stripInstalledProjectCodeScript, projCwd, vDir.toString]
          projCwd 30000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
        if !stripRes.succeeded then
          return .error s!"failed to sanitize cached uv venv for runtime '{rtLabel}' {stripRes.errSummary}"
        let srcFlag := vDir / ".mel_uv_source_keyed"
        detectedSourceKey ← srcFlag.pathExists
        if detectedSourceKey then
          discoveredPkgs ← parseSourceKeyPkgs srcFlag
    else if !spec.packages.isEmpty then
      let pipArgs := #[uvBin, "pip", "install", "--python", vPy] ++ offlineArgs ++ spec.packages.toArray
      let pipRes ← execTimed pipArgs projCwd 300000 #[("VIRTUAL_ENV", vDir.toString)] uvScrubEnvBase
      if !pipRes.succeeded then
        return .error s!"uv pip install failed for runtime '{rtLabel}' {pipRes.errSummary}"
    match ← writeReadyStamp vKey vDir vPy with
    | .ok ()   => return .ok (vPy, detectedSourceKey, discoveredPkgs)
    | .error e => return .error e
  let res ← withFileLock lockPath do
    let knownNative ← nativeMarkerPath.pathExists
    let knownReinstallPkgs ← if knownNative then parseSourceKeyPkgs nativeMarkerPath else pure []
    let preReinstallPkgs ←
      if knownNative then pure knownReinstallPkgs
      else if !spec.noProject && !spec.noInstallProject then discoverLocalReinstallPackages projCwd
      else pure []
    let venvKey ←
      if knownNative && !spec.noProject && !spec.noInstallProject then
        let fp ← nativeSourceFingerprint projCwd
        computeUvVenvKey spec projCwd uvVer fp
      else pure baseKey
    let venvDir := venvsDir / venvKey
    let venvPy := (venvDir / "bin" / "python").toString
    if ← checkCacheHit venvKey venvDir venvPy then
      return ← finalizeVenv venvKey venvDir venvPy knownNative
    match ← buildIntoVenv venvKey venvDir true preReinstallPkgs with
    | .error e => return .error e
    | .ok (builtPy, hasSourceKey, discoveredPkgs) =>
      if hasSourceKey && !knownNative && !spec.noProject && !spec.noInstallProject then
        -- First-time discovery of compiled native extensions or nested workspace/path deps:
        -- record local distribution names into `.{baseKey}.native` (so future edits pass
        -- `--reinstall-package` to bypass uv's global wheel cache). When every discovered local
        -- distribution was already passed via `--reinstall-package` during the cold build, the
        -- wheel is guaranteed freshly built from current source (never stale `~/.cache/uv`), so we
        -- relocate `venvDir` atomically into `natDir` (rewriting shebangs + `bin/activate*`) to
        -- compile native extensions ONCE instead of twice. Otherwise (e.g. `setup.py`-only or
        -- unlisted workspace members), rebuild cleanly into `natDir` with `discoveredPkgs`.
        let markerBody :=
          if discoveredPkgs.isEmpty then "1\n"
          else String.intercalate "\n" discoveredPkgs ++ "\n"
        let _ ← writeFileAtomicLocked venvsDir.toString s!".{baseKey}.native" markerBody.toUTF8 (overwrite := true)
        let fp ← nativeSourceFingerprint projCwd
        let natKey ← computeUvVenvKey spec projCwd uvVer fp
        let natDir := venvsDir / natKey
        let natPy := (natDir / "bin" / "python").toString
        if ← checkCacheHit natKey natDir natPy then
          let _ ← chmodTreeNoFollow venvDir.toString
          try IO.FS.removeDirAll venvDir catch _ => pure ()
          return ← finalizeVenv natKey natDir natPy true
        let preNorm := preReinstallPkgs.map normalizePep503Name
        let allFreshlyBuilt :=
          !discoveredPkgs.isEmpty &&
          discoveredPkgs.all (fun p => preNorm.contains (normalizePep503Name p))
        if allFreshlyBuilt then
          let venvDirReal ← try IO.FS.realPath venvDir catch _ => pure venvDir
          try IO.FS.removeFile (venvDir / ".mel_uv_ready") catch _ => pure ()
          if (← lstatType? natDir).isSome then
            let _ ← chmodTreeNoFollow natDir.toString
            try IO.FS.removeDirAll natDir catch _ => pure ()
          let relocated ← try
            IO.FS.rename venvDir natDir
            pure true
          catch _ => pure false
          if relocated && (← isExecutable natPy) then
            rewriteClonedVenvShebangs venvDir venvDirReal natDir
            rewriteRelocatedVenvActivateScripts venvDir venvDirReal natDir
            match ← writeReadyStamp natKey natDir natPy with
            | .ok ()   => return ← finalizeVenv natKey natDir natPy true
            | .error e => return .error e
        -- Fallback when `!allFreshlyBuilt` or atomic rename failed: clean and build directly into `natDir`.
        let _ ← chmodTreeNoFollow venvDir.toString
        try IO.FS.removeDirAll venvDir catch _ => pure ()
        match ← buildIntoVenv natKey natDir false discoveredPkgs with
        | .error e            => return .error e
        | .ok (finalPy, _, _) => return ← finalizeVenv natKey natDir finalPy true
      return ← finalizeVenv venvKey venvDir builtPy (knownNative || hasSourceKey)
  match res with
  | .error lockErr => return .error s!"failed to lock uv venv cache: {lockErr}"
  | .ok inner      => return inner

/-- Sentinel prefix for deferred `uv` runtime executables that will be provisioned per target
    git worktree inside `withGitRefPair` (avoiding eagerly provisioning an unused `WORKTREE` venv
    when comparing `--base v1 --cand v2`). -/
public def uvDeferredPrefix : String := "__MEL_UV_DEFERRED__:"

public def isDeferredUvExe (exe : String) : Bool :=
  exe.startsWith uvDeferredPrefix

/-- Canonical effective extras for a resolved `uv` runtime (normalizing `extras? = none` with
    empty defaults and explicit `extras? = some []` to the same key, while keeping differing
    defaults distinct and returning `none` for non-uv runtimes). -/
public def uvEffectiveExtras? (uvSpec? : Option UvRuntimeSpec) : Option MatrixExtrasOpt :=
  uvSpec?.map fun sp =>
    ({ extras := sp.extras, allExtras := sp.allExtras } : MatrixExtrasOpt).canonical

def uvDeferredExe (rt : String) (effExtras? : Option MatrixExtrasOpt) : String :=
  match effExtras? with
  | none    => s!"{uvDeferredPrefix}{rt}"
  | some ex => s!"{uvDeferredPrefix}{rt}::extras={ex.tag}"

/-- Resolve the `{input}` value substituted by `resolveTemplateArgvWithUvIO` (explicit override,
    falling back to `scales.getLast?` when `allowLastScale = true` and `cmdTemplate` uses `{input}`). -/
public def resolvedBenchInput? (cmdTemplate : String) (scales : List String)
    (inputOverride? : Option String) (allowLastScale : Bool := true) : Option String :=
  if containsPlaceholder cmdTemplate "input" then
    inputOverride? <|> (if allowLastScale then scales.getLast? else none)
  else
    inputOverride?

/-- Fully resolved runtime metadata (executable path plus optional `uv` or structured command
    runtime `args`, `env`, and explicit `jit` setting). -/
public structure ResolvedRuntime where
  label?   : Option String := none
  exe?     : Option String := none
  uvSpec?  : Option UvRuntimeSpec := none
  cmdSpec? : Option CommandRuntimeSpec := none
  args     : Array String := #[]
  env      : Array (String × String) := #[]
  jit?     : Option Bool := none
  deriving Repr, BEq, Inhabited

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
        exe? := some (uvDeferredExe trimmed (uvEffectiveExtras? (some spec))),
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
    `uv:<python>` spec (inheriting `[uv]` defaults and applying any orthogonal `extrasOverride?`
    from `[benchmarks.matrix]` or CLI `--extra`/`--all-extras`/`--no-extras`) to
    `(executable, uvSpec?)`. When `deferUvProvision = true`, validates the `uv` spec and confirms
    `uv` is in `PATH` without creating a virtualenv yet. -/
public def resolveRuntimeExeWithUv (rt : String) (aliases : List (String × String) := [])
    (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (projectDir : String := ".") (anchorDir : String := ".") (quiet : Bool := false)
    (deferUvProvision : Bool := false) (repoRootDir : String := "")
    (uvDefaults : UvDefaults := {}) (extrasOverride? : Option MatrixExtrasOpt := none)
    (cmdRuntimes : List (String × CommandRuntimeSpec) := []) :
    IO (Except String (String × Option UvRuntimeSpec)) := do
  match ← resolveRuntimeSpecWithUv rt aliases uvRuntimes cmdRuntimes projectDir anchorDir quiet deferUvProvision repoRootDir uvDefaults extrasOverride? with
  | .error e => return .error e
  | .ok r    => return .ok (r.exe?.getD "", r.uvSpec?)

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

/-- Classify whether a runtime (including optional `uv` spec and deferred placeholder exe) is a JIT,
    returning `(explicitJit?, detectedIsJit)` with precedence: explicit `jit` override > `uv` python
    name > resolved executable/pyvenv inspection > runtime label. -/
public def detectUvRuntimeIsJit (benchJit? : Option Bool) (uvSpec? : Option UvRuntimeSpec)
    (rtLabel? resolvedExe? : Option String) (argv : Array String)
    (anchorDir : String := ".") (rtJit? : Option Bool := none) : IO (Option Bool × Bool) := do
  let explicitJit? := benchJit? <|> uvSpec?.bind (·.jit) <|> rtJit?
  let jitOv := explicitJit? <|>
    (uvSpec?.bind fun s => if runtimeLooksLikeJit s.python then some true else none)
  let exeForJit := match resolvedExe? with
    | some e => if isDeferredUvExe e then none else some e
    | none   => argv[0]?.filter (!isDeferredUvExe ·)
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

/-- Resolve `{runtime}` (including uv-managed runtimes and extras validation) for a command
    template's unexpanded tokens. Shared between `resolveTemplateArgvWithUvIO` and
    `diagnose --scale` so runtime/extras diagnostics stay consistent. -/
public def resolveTemplateRuntimeWithUvIO (rawTokens : Array String)
    (runtimeName? : Option String) (explicitRuntime : Bool)
    (aliases : List (String × String) := []) (uvRuntimes : List (String × UvRuntimeSpec) := [])
    (repoRoot : String := "") (projectDir : String := ".") (anchorDir : String := ".")
    (quiet : Bool := false) (deferUvProvision : Bool := false)
    (uvDefaults : UvDefaults := {}) (extrasOverride? : Option MatrixExtrasOpt := none)
    (cmdLabel : String := "benchmark command")
    (runtimeFlagsHint : String := "--runtime/--base-runtime/--cand-runtime")
    (cmdRuntimes : List (String × CommandRuntimeSpec) := []) :
    IO (Except String (Option String × Option String × Option UvRuntimeSpec)) := do
  match ← resolveTemplateRuntimeSpecWithUvIO rawTokens runtimeName? explicitRuntime aliases uvRuntimes cmdRuntimes repoRoot projectDir anchorDir quiet deferUvProvision uvDefaults extrasOverride? cmdLabel runtimeFlagsHint with
  | .error e => return .error e
  | .ok r    => return .ok (r.label?, r.exe?, r.uvSpec?)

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
  let bindings : List (String × String) :=
    (if repoRoot.isEmpty then [] else [("repo_root", repoRoot)]) ++
    vars ++
    varSubsts ++
    (match rt.exe? with | some exe => [("runtime", exe)] | none => []) ++
    (match resolvedInputVal? with | some v => [("input", v)] | none => [])
  let argv0 ← match expandTokensWithRuntime rawTokens bindings rt.exe? rt.args (rt.label?.getD "") with
    | .ok a    => pure a
    | .error e => return .error e
  let trimmedExtra := extraArgs.trimAscii
  let argv :=
    if trimmedExtra.isEmpty then argv0
    else argv0 ++ splitArgv trimmedExtra.copy
  if !hasValidExe argv then
    return .error "benchmark command must be non-empty"
  return .ok (argv, rt)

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
    (timeoutMs : Nat := 120000) (minStackBytes : Nat := 0) :
    IO (Except String (ExecResult × ExecResult)) := do
  let flip := (← IO.rand 0 1) == 1
  if flip then
    let c ← execTimed argvC cwdC timeoutMs envC #[] (timingPipe := true) (minStackBytes := minStackBytes)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    let b ← execTimed argvB cwdB timeoutMs envB #[] (timingPipe := true) (minStackBytes := minStackBytes)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    return .ok (b, c)
  else
    let b ← execTimed argvB cwdB timeoutMs envB #[] (timingPipe := true) (minStackBytes := minStackBytes)
    if !b.succeeded then return .error s!"{baseTag} command failed{phase} {b.errSummary}"
    let c ← execTimed argvC cwdC timeoutMs envC #[] (timingPipe := true) (minStackBytes := minStackBytes)
    if !c.succeeded then return .error s!"{candTag} command failed{phase} {c.errSummary}"
    return .ok (b, c)

def isKnownPythonTool (argv : Array String) : Bool :=
  match argv[0]? with
  | none => false
  | some exe =>
    let base := ((System.FilePath.mk exe).fileName.getD exe).toLower
    base == "pytest" || base == "pyright" || base == "mypy" || base == "virtue" ||
    base == "tox" || base == "nox" || base == "ruff" || base == "flake8" ||
    base == "coverage" || base == "trial" || base == "hypothesis"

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
  if cfg.language == "python" || isPythonCommand argv || isKnownPythonTool argv then return true
  if ← isVenvEntrypointIn argv cwdDir then return true
  if ← dirHasPythonManifest rootDir then return true
  if cwdDir != rootDir then return ← dirHasPythonManifest cwdDir
  return false

def lastEnvVal? (env : Array (String × String)) (key : String) : Option String :=
  env.foldl (fun acc (k, v) => if k == key then some v else acc) none

def mergeWorktreePyEnv (userEnv : Array (String × String)) (wtRoot wtCwd : String) :
    IO (Array (String × String)) := do
  let pyEnv ← pythonWorktreeEnv wtRoot wtCwd (lastEnvVal? userEnv "PYTHONPATH")
  return userEnv ++ pyEnv

def addNativeUvEnv (env : Array (String × String)) : Array (String × String) :=
  let e1 := env.push ("MEL_UV_NATIVE", "1")
  if (lastEnvVal? env "PYTHONSAFEPATH").isNone then e1.push ("PYTHONSAFEPATH", "1") else e1

def applyPythonIsolationEnv (userEnv : Array (String × String))
    (isNativeUv needPyPath : Bool) (rootDir cwdDir : String) :
    IO (Array (String × String)) := do
  if isNativeUv then return addNativeUvEnv userEnv
  if needPyPath then return ← mergeWorktreePyEnv userEnv rootDir cwdDir
  return userEnv

/-- Prepend `projectDir` (and `rootDir` + PEP-517 `src/`) to `PYTHONPATH` whenever a pure-Python
    `uv` project runtime (`no_project = false`, no compiled native extensions in site-packages)
    is active, ensuring non-editable stripped venvs always resolve the target project directory
    without shadowing compiled `.so`/`.pyd` extensions installed inside `site-packages/`. -/
public def ensureUvProjectPythonPath (uvSpec? : Option UvRuntimeSpec) (rootDir cwdDir : String)
    (env : Array (String × String)) (argv : Array String := #[]) : IO (Array (String × String)) := do
  match uvSpec? with
  | some spec =>
    if spec.noProject then return env
    let isNat ← argvHasNativeUv argv
    let effCwd := if cwdDir.isEmpty then "." else cwdDir
    let effRoot := if rootDir.isEmpty then effCwd else rootDir
    applyPythonIsolationEnv env isNat true effRoot effCwd
  | none => return env

public def resolvePairEnvs (cfg : Config) (argvB argvC : Array String)
    (gitMeta? : Option (GitRefPair × Option String))
    (extraEnvB : Array (String × String) := #[])
    (extraEnvC? : Option (Array (String × String)) := none) :
    IO (Array (String × String) × Array (String × String)) := do
  let userEnvB := cfg.env.toArray ++ extraEnvB
  let userEnvC := cfg.env.toArray ++ extraEnvC?.getD extraEnvB
  match gitMeta? with
  | none => return (userEnvB, userEnvC)
  | some (pair, _) =>
    let applySide (userEnv : Array (String × String)) (argv : Array String) (rootDir cwdDir : String) :
        IO (Array (String × String)) := do
      let isNat ← argvHasNativeUv argv
      let needPy ← if isNat then pure false else needsPythonWorktreeEnv cfg argv rootDir cwdDir
      applyPythonIsolationEnv userEnv isNat needPy rootDir cwdDir
    return (← applySide userEnvB argvB pair.baseRoot pair.baseCwd,
            ← applySide userEnvC argvC pair.candRoot pair.candCwd)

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

/-- Build-affecting ambient environment variables included in warm-worktree build-stamp epochs
    whenever not scrubbed by Melpomene. -/
def warmBuildAmbientEnvKeys : Array String := #[
  "PATH", "CC", "CXX", "AR", "LD",
  "CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS",
  "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET",
  "RUSTUP_TOOLCHAIN", "CARGO_PROFILE_RELEASE_DEBUG",
  "GOFLAGS", "CGO_ENABLED", "CGO_CFLAGS", "CGO_LDFLAGS", "GOOS", "GOARCH",
  "CMAKE_BUILD_TYPE", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "PKG_CONFIG_PATH",
  "JAVA_HOME", "ANDROID_HOME", "ANDROID_SDK_ROOT", "GRADLE_USER_HOME",
  "LEAN_PATH", "ELAN_TOOLCHAIN",
  "PYTHONPATH", "VIRTUAL_ENV", "PYPY_USESSION_DIR",
  "SQLX_OFFLINE"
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
  let mut h : UInt64 := 0xcbf29ce484222325
  h := hashStrField h "mel-build-epoch-v2"
  h := hashStrField h info.sha
  h := hashStrField h info.shareFingerprint
  let sortedSubs := info.submoduleStamps.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2 < b.2
  h := hashStrField h (toString sortedSubs.size)
  for (subRel, subSha) in sortedSubs do
    h := hashStrField h subRel
    h := hashStrField h subSha
  for ak in warmBuildAmbientEnvKeys do
    if scrubBuildAndVerifySuiteEnvKeys.contains ak then
      continue
    h := hashStrField h ak
    match ← IO.getEnv ak with
    | some av =>
      h := hashStrField h "1"
      h := hashStrField h av
    | none =>
      h := hashStrField h "0"
  return s!"v2:{info.sha}:{u64ToHex16 h}"

/-- Content-addressed build-stamp key for a single build task inside a locked warm worktree slot:
    `<slotEpoch>:<taskHash>`, where `taskHash` covers `(buildCwd, execCwd, expandedArgv, canonicalEnv)`. -/
public def computeWarmBuildStampKey (info : WarmSlotBuildInfo) (bArgv : Array String)
    (buildCwd : String) (env : Array (String × String)) (execCwd : String := buildCwd) : IO String := do
  let epochKey ← computeWarmSlotEpochKey info
  let canonEnv := canonicalizeEnv env
  let mut h : UInt64 := 0xcbf29ce484222325
  h := hashStrField h "mel-build-task-v2"
  h := hashStrField h buildCwd
  h := hashStrField h execCwd
  h := hashStrField h (toString bArgv.size)
  for tok in bArgv do
    h := hashStrField h tok
  h := hashStrField h (toString canonEnv.size)
  for (k, v) in canonEnv do
    h := hashStrField h k
    h := hashStrField h v
  return s!"{epochKey}:{u64ToHex16 h}"

private def warmBuildStampRecordKey (recStr : String) : String :=
  match recStr.splitOn "\t" with
  | k :: _ => k
  | []     => recStr

private def normWarmOutputRel (rel : String) : String :=
  let rec stripDotSlash : Nat → String → String
    | 0, s     => s
    | n + 1, s => if s.startsWith "./" then stripDotSlash n (s.drop 2).copy else s
  stripDotSlash 16 rel

private def warmBuildStampConcreteOutputs (recStr : String) : Array String := Id.run do
  let mut out : Array String := #[]
  match recStr.splitOn "\t" with
  | [] | [_] => return #[]
  | _ :: outs =>
    for entry in outs do
      if entry.startsWith "E:" || entry.startsWith "F:" then
        let nr := normWarmOutputRel (entry.drop 2).copy
        if !out.contains nr then out := out.push nr
    return out

private def warmBuildStampOutputsPresent (execCwd : String) (recStr : String)
    (curExpectedExes curExpectedFiles : Array String) : IO Bool := do
  let mut checkedExes : Array String := #[]
  let mut absentExes : Array String := #[]
  let mut checkedFiles : Array String := #[]
  let mut absentFiles : Array String := #[]
  match recStr.splitOn "\t" with
  | [] | [_] => pure ()
  | _ :: outs =>
    for entry in outs do
      if entry.startsWith "E:" then
        let rel := (entry.drop 2).copy
        if !(← isExecutable (System.FilePath.mk execCwd / rel).toString) then
          return false
        checkedExes := checkedExes.push (normWarmOutputRel rel)
      else if entry.startsWith "AE:" then
        absentExes := absentExes.push (normWarmOutputRel (entry.drop 3).copy)
      else if entry.startsWith "F:" then
        let rel := (entry.drop 2).copy
        if !(← (System.FilePath.mk execCwd / rel).pathExists) then
          return false
        checkedFiles := checkedFiles.push (normWarmOutputRel rel)
      else if entry.startsWith "AF:" then
        absentFiles := absentFiles.push (normWarmOutputRel (entry.drop 3).copy)
  -- Also verify the current invocation's expected outputs unless the recorded build explicitly
  -- observed them as absent in `execCwd` (e.g. a `.nox/.../bin/python` venv resolved from anchor).
  for rel in curExpectedExes do
    let nr := normWarmOutputRel rel
    if !checkedExes.contains nr && !absentExes.contains nr then
      if !(← isExecutable (System.FilePath.mk execCwd / rel).toString) then
        return false
  for rel in curExpectedFiles do
    let nr := normWarmOutputRel rel
    if !checkedFiles.contains nr && !absentFiles.contains nr then
      if !(← (System.FilePath.mk execCwd / rel).pathExists) then
        return false
  return true

private def encodeWarmBuildStampRecord (stampKey execCwd : String)
    (expectedExes expectedFiles : Array String) : IO String := do
  let mut parts : Array String := #[stampKey]
  for rel in expectedExes do
    if !rel.contains '\t' && !rel.contains '\n' && !rel.contains '\r' then
      if ← isExecutable (System.FilePath.mk execCwd / rel).toString then
        parts := parts.push s!"E:{rel}"
      else
        parts := parts.push s!"AE:{rel}"
  for rel in expectedFiles do
    if !rel.contains '\t' && !rel.contains '\n' && !rel.contains '\r' then
      if ← (System.FilePath.mk execCwd / rel).pathExists then
        parts := parts.push s!"F:{rel}"
      else
        parts := parts.push s!"AF:{rel}"
  return String.intercalate "\t" parts.toList

private def runGitBuildSide (sideLabel : String) (bArgv : Array String)
    (cleanEnv : Array (String × String)) (buildCwd execCwd : String)
    (warmSlot? : Option WarmSlotBuildInfo) (minStackBytes timeoutMs : Nat)
    (forceBuild : Bool) (expectedExes expectedFiles : Array String) :
    IO (Except String Unit) := do
  let (bArgvS, envS) := expandHarnessRootArgvEnv bArgv cleanEnv buildCwd
  match warmSlot? with
  | some info =>
    let epochPrefix := (← computeWarmSlotEpochKey info) ++ ":"
    let stampKey ← computeWarmBuildStampKey info bArgvS buildCwd envS execCwd
    let existing ← readWarmBuildStamps info
    let validStamps := existing.filter fun r => (warmBuildStampRecordKey r).startsWith epochPrefix
    if !forceBuild then
      if let some matched := validStamps.find? (fun r => warmBuildStampRecordKey r == stampKey) then
        if ← warmBuildStampOutputsPresent execCwd matched expectedExes expectedFiles then
          return .ok ()
    -- Before rebuilding, evict stale epochs, this task's prior stamp, any opaque prior stamp
    -- (zero concrete outputs), and any stamp whose concrete outputs overlap the current build's
    -- expected outputs (or all stamps if the current build itself has no concrete output targets).
    let curNormOuts := (expectedExes ++ expectedFiles).map normWarmOutputRel
    let keptBeforeBuild :=
      if curNormOuts.isEmpty then #[]
      else
        validStamps.filter fun r =>
          if warmBuildStampRecordKey r == stampKey then false
          else
            let rOuts := warmBuildStampConcreteOutputs r
            !rOuts.isEmpty && !rOuts.any (curNormOuts.contains ·)
    if keptBeforeBuild != existing then
      if let .error e := ← writeWarmBuildStamps info keptBeforeBuild then
        return .error s!"{sideLabel} failed to invalidate warm build stamp before rebuild: {e}"
    let res ← execTimed bArgvS buildCwd timeoutMs envS scrubBuildAndVerifySuiteEnvKeys (minStackBytes := minStackBytes)
    if !res.succeeded then
      return .error s!"{sideLabel} build failed {res.errSummary}"
    let recStr ← encodeWarmBuildStampRecord stampKey execCwd expectedExes expectedFiles
    let finalStamps :=
      if (warmBuildStampConcreteOutputs recStr).isEmpty then #[recStr]
      else keptBeforeBuild.push recStr
    if let .error e := ← writeWarmBuildStamps info finalStamps then
      return .error s!"{sideLabel} failed to record warm build stamp: {e}"
    return .ok ()
  | none =>
    let res ← execTimed bArgvS buildCwd timeoutMs envS scrubBuildAndVerifySuiteEnvKeys (minStackBytes := minStackBytes)
    if !res.succeeded then
      return .error s!"{sideLabel} build failed {res.errSummary}"
    return .ok ()

public def buildGitPair (buildArgv? : Option (Array String)) (pair : GitRefPair) (buildAtRoot : Bool)
    (env : Array (String × String) := #[]) (minStackBytes : Nat := 0) (timeoutMs : Nat := 300000)
    (forceBuild : Bool := false)
    (expectedExes : Array String := #[]) (expectedFiles : Array String := #[]) :
    IO (Except String Unit) := do
  if let some bArgv := buildArgv? then
    let cleanEnv := stripBuildAndVerifySuiteEnv env
    let baseBuildCwd := if buildAtRoot then pair.baseRoot else pair.baseCwd
    let candBuildCwd := if buildAtRoot then pair.candRoot else pair.candCwd
    if let .error e := ← runGitBuildSide s!"baseline ({pair.baseLabel})" bArgv cleanEnv
        baseBuildCwd pair.baseCwd pair.baseWarmSlot? minStackBytes timeoutMs forceBuild
        expectedExes expectedFiles then
      return .error e
    if candBuildCwd != baseBuildCwd then
      if let .error e := ← runGitBuildSide s!"candidate ({pair.candLabel})" bArgv cleanEnv
          candBuildCwd pair.candCwd pair.candWarmSlot? minStackBytes timeoutMs forceBuild
          expectedExes expectedFiles then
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
  expectedFiles : Array String := #[]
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

private def extractExpectedBuildOutputs (argv : Array String) : Array String × Array String := Id.run do
  let mut exes : Array String := #[]
  let mut files : Array String := #[]
  if let some exe := argv[0]? then
    if !exe.isEmpty && exe.contains '/' && !exe.startsWith "/" && !exe.contains '{' && !isDeferredUvExe exe then
      exes := exes.push exe
  for tok in argv do
    if tok.startsWith "@" then
      let rel := (tok.drop 1).copy
      if !rel.isEmpty && rel.contains '/' && !rel.startsWith "/" && !rel.contains '{' && !files.contains rel then
        files := files.push rel
  return (exes, files)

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
      let (cellExes, cellFiles) := extractExpectedBuildOutputs cell.argv
      match tasks.findIdx? (fun t => t.argv == bArgv && t.env == bEnv && t.buildAtRoot == buildAtRoot) with
      | some idx =>
        let prev := tasks[idx]!
        tasks := tasks.set! idx {
          prev with
          timeoutMs := max prev.timeoutMs bTimeout,
          minStackBytes := max prev.minStackBytes bStack,
          expectedExes := mergeUniqueStrings prev.expectedExes cellExes,
          expectedFiles := mergeUniqueStrings prev.expectedFiles cellFiles
        }
      | none =>
        tasks := tasks.push {
          argv := bArgv, env := bEnv, timeoutMs := bTimeout,
          minStackBytes := bStack, buildAtRoot,
          expectedExes := cellExes, expectedFiles := cellFiles
        }
  return tasks

/-- Execute deduplicated build tasks sequentially across baseline and candidate worktrees,
    skipping cached builds on unchanged clean warm worktree slots unless `forceBuild = true`. -/
public def buildGitPairTasks (tasks : Array BuildTask) (pair : GitRefPair)
    (forceBuild : Bool := false) : IO (Except String Unit) := do
  for t in tasks do
    if let .error e := ← buildGitPair (some t.argv) pair t.buildAtRoot t.env t.minStackBytes t.timeoutMs forceBuild t.expectedExes t.expectedFiles then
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

/-- Provision (if deferred) or re-provision a `uv`-managed runtime for a git worktree whenever
    that worktree's Python manifests differ from `anchorDir` (checking `wtRoot`/`liveRoot` when
    invoked from a subdirectory without its own `pyproject.toml`), replacing `anchorExe?` in `argv`. -/
public def resolveWorktreeUvArgv (argv : Array String) (rtLabel? anchorExe? : Option String)
    (uvSpec? : Option UvRuntimeSpec) (wtCwd anchorDir : String) (quiet : Bool := false)
    (wtRoot : String := "") (liveRoot : String := "") :
    IO (Except String (Array String × Option String)) := do
  match uvSpec?, anchorExe? with
  | some spec, some oldExe =>
    let effWtProj ← resolveUvProjectDir spec.noProject wtCwd wtRoot
    let lbl := rtLabel?.getD spec.python
    if isDeferredUvExe oldExe then
      match ← provisionUvRuntime lbl spec effWtProj anchorDir quiet wtRoot with
      | .error e   => return .error e
      | .ok newExe => return .ok (argv.map (·.replace oldExe newExe), some newExe)
    if spec.noProject then
      return .ok (argv, some oldExe)
    let effAnchorProj ← resolveUvProjectDir false anchorDir liveRoot
    let needsSourceKey ← uvVenvNeedsSourceKey oldExe
    if effWtProj == effAnchorProj && !needsSourceKey then
      return .ok (argv, some oldExe)
    if !needsSourceKey && (← pythonManifestsMatch effWtProj effAnchorProj) then
      return .ok (argv, some oldExe)
    match ← provisionUvRuntime lbl spec effWtProj anchorDir quiet wtRoot with
    | .error e   => return .error e
    | .ok newExe => return .ok (argv.map (·.replace oldExe newExe), some newExe)
  | _, _ => return .ok (argv, anchorExe?)

public structure ResolvedVerifyGate where
  name          : String
  benchmarks    : List String := []
  runtime?      : Option String
  runtimeExe?   : Option String := none
  extras?       : Option MatrixExtrasOpt := none
  effExtras?    : Option MatrixExtrasOpt := none
  command       : String
  argv          : Array String
  timeoutMs     : Nat
  minStackBytes : Nat := 0
  env           : Array (String × String) := #[]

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
  if isDeferredUvExe exe then
    return .ok ()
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
    benchmark IDs. Gates containing `{runtime}` (in `command` or `env`) expand once per distinct
    active `(runtime, extras)` pair across matching cells. -/
public def expandVerifyGates (cfg : Config) (cells : Array CompareCell)
    (anchorDir : String := ".") (checkLocalRelative : Bool := false)
    (cliMinStackMb? : Option Nat := none) :
    IO (Except String (Array ResolvedVerifyGate)) := do
  let cellMatchesVerify (v : VerifySpec) (c : CompareCell) : Bool :=
    v.benchmarks.isEmpty || c.benchGroup?.any (v.benchmarks.contains ·)
  let collectActiveRts (matchingCells : Array CompareCell) :
      Array (String × Option MatrixExtrasOpt × String × Array String × Array (String × String)) := Id.run do
    -- Deduplicate active `(runtime, effectiveExtras)` pairs canonically so a cell with `extras? = none`
    -- and a cell with `extras? = some []` that resolve to the exact same effective `uvSpec` extras run
    -- each `[[verify]]` gate only once, with order-independent names, JSON metadata, and deferred keys.
    let mut out : Array (String × Option MatrixExtrasOpt × String × Array String × Array (String × String)) := #[]
    for cell in matchingCells do
      if let (some rt, some exe) := (cell.runtime?, cell.runtimeExe?) then
        let effEx? := uvEffectiveExtras? cell.uvSpec?
        if !out.any (fun (r, e?, _, _, _) => r == rt && e? == effEx?) then
          out := out.push (rt, effEx?, exe, cell.runtimeArgs, cell.runtimeEnv)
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
    let hasRtPlaceholder := cmdHasRt || v.env.any (fun (_, val) => containsPlaceholder val "runtime")
    if hasRtPlaceholder then
      let activeRts := collectActiveRts matchingCells
      if activeRts.isEmpty then
        return .error s!"[[verify]] entry '{vName}' contains '\{runtime}' but no active runtime is configured for this comparison"
      for (rt, effEx?, exe, rtArgs, rtEnv) in activeRts do
        let expandedCmd := expandBracedPlaceholders v.command (baseBindings ++ [("runtime", rt)])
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
            if cmdHasRt then
              if exSuffix.isEmpty then expandedCmd else s!"{expandedCmd} {exSuffix}"
            else
              s!"{expandedCmd}{exSuffix}@{rt}"
        let argv ← match expandTokensWithRuntime rawToks (baseBindings ++ [("runtime", exe)]) (some exe) rtArgs rt with
          | .ok a    => pure a
          | .error e => return .error s!"verify gate '{gName}': {e}"
        if !rtArgs.isEmpty && v.env.any (fun (_, val) => containsPlaceholder val "runtime") then
          return .error s!"verify gate '{gName}': runtime '{rt}' defines 'args' and cannot expand '\{runtime}' inside verify env"
        let gEnv := rtEnv ++ vEnv.map fun (k, val) => (k, expandBracedPlaceholders val [("runtime", exe)])
        let preflightHarnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
        let preflightArgv :=
          if checkLocalRelative then argv.map (expandBracedPlaceholders · [("harness_root", preflightHarnessRoot)])
          else argv
        if let .error e := ← checkExePreflight s!"verify gate '{gName}'" preflightArgv anchorDir checkLocalRelative then return .error e
        gates := gates.push {
          name := gName, benchmarks := v.benchmarks, runtime? := some rt, runtimeExe? := some exe,
          extras? := showEx?, effExtras? := effEx?,
          command := expandedCmd, argv, timeoutMs, minStackBytes := vStackBytes, env := gEnv
        }
    else
      let argv := rawToks.map (expandBracedPlaceholders · baseBindings)
      let expandedCmd := expandBracedPlaceholders v.command baseBindings
      let preflightHarnessRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
      let preflightArgv :=
        if checkLocalRelative then argv.map (expandBracedPlaceholders · [("harness_root", preflightHarnessRoot)])
        else argv
      if let .error e := ← checkExePreflight s!"verify gate '{vName}'" preflightArgv anchorDir checkLocalRelative then return .error e
      gates := gates.push {
        name := vName, benchmarks := v.benchmarks, runtime? := none, runtimeExe? := none,
        extras? := none, effExtras? := none,
        command := expandedCmd, argv, timeoutMs, minStackBytes := vStackBytes, env := vEnv
      }
  return .ok gates

def runVerifyGatesCore (cfg : Config) (gates : Array ResolvedVerifyGate)
    (execCwd pyRoot pyCwd : String)
    (resolveArgv : Array String → IO (Array String))
    (needsPyFor : ResolvedVerifyGate → Array String → IO Bool) :
    IO (Array VerifyOutcome × Option String) := do
  let mut outcomes : Array VerifyOutcome := Array.emptyWithCapacity gates.size
  let mut firstFailed? : Option String := none
  for g in gates do
    let (effRtExe?, argv0, gateEnv) ← match g.runtimeExe? with
      | some rtExe =>
        let rw ← resolveArgv #[rtExe]
        let newRtExe := rw[0]?.getD rtExe
        if newRtExe != rtExe then
          pure (some newRtExe, g.argv.map (·.replace rtExe newRtExe),
                g.env.map fun (k, v) => (k, v.replace rtExe newRtExe))
        else
          pure (some rtExe, g.argv, g.env)
      | none => pure (none, g.argv, g.env)
    let (argvH, allEnvH) := expandHarnessRootArgvEnv argv0 (cfg.env.toArray ++ gateEnv) pyCwd
    let argv ← resolveArgv argvH
    let userEnv := stripBuildAndVerifySuiteEnv allEnvH
    let rtExeNative ← match effRtExe? with
      | some e => uvVenvHasNative e
      | none   => pure false
    let isNativeUv ←
      if (← argvHasNativeUv argv) || rtExeNative then pure true
      else allEnvH.anyM fun (_, v) => uvVenvHasNative v
    let needPy ← if isNativeUv then pure false else needsPyFor g argv
    let env ← applyPythonIsolationEnv userEnv isNativeUv needPy pyRoot pyCwd
    let res ← execTimed argv execCwd g.timeoutMs env scrubBuildAndVerifySuiteEnvKeys (minStackBytes := g.minStackBytes)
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
    comparisons without worktree creation), prepending project `PYTHONPATH` ONLY for gates whose
    resolved `(runtime, extras)` is in `uvPyPathRuntimes` (`uv` project runtimes with `no_project = false`). -/
public def runVerifyGatesLocal (cfg : Config) (gates : Array ResolvedVerifyGate)
    (cwd anchorDir : String)
    (uvPyPathRuntimes : Array (String × Option MatrixExtrasOpt) := #[]) :
    IO (Array VerifyOutcome × Option String) :=
  let effCwd := if cwd.isEmpty then "." else cwd
  let effRoot := if cfg.repoRoot.isEmpty then anchorDir else cfg.repoRoot
  runVerifyGatesCore cfg gates cwd effRoot effCwd
    (resolveAnchorVenvArgv · anchorDir true)
    (fun g _ =>
      let gateEffEx? := g.effExtras? <|> g.extras?.map MatrixExtrasOpt.canonical
      pure <| match g.runtime? with
        | some rt => uvPyPathRuntimes.any fun (r, e?) => r == rt && e?.map MatrixExtrasOpt.canonical == gateEffEx?
        | none    => false)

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
    match ← resolveTemplateArgvSpecWithUvIO b.command b.scales pt.inputOverride? true pt.runtime?
        runtimeFlag?.isSome cfg.runtimeAliases cfg.uvRuntimes cfg.cmdRuntimes cfg.repoRoot anchorDir anchorDir
        quiet deferUvProvision cfg.uvDefaults pt.varSubsts pt.extraArgs pt.extras? cfg.vars with
    | .ok (argv, rt) =>
      let (explicitJit?, isJit) ← detectUvRuntimeIsJit b.jit rt.uvSpec? rt.label? rt.exe? argv anchorDir rt.jit?
      let resolvedInput? := resolvedBenchInput? b.command b.scales pt.inputOverride? true
      let cellEnv := (pt.mergeRuntimeEnv b rt.env.toList).toArray
      cells := cells.push {
        benchId? := some pt.displayId, benchGroup? := some b.id, runtime? := rt.label?, extras? := pt.extras?,
        input? := resolvedInput?, runtimeExe? := rt.exe?, runtimeArgs := rt.args, runtimeEnv := rt.env,
        uvSpec? := rt.uvSpec?, argv, isJit, explicitJit?,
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
