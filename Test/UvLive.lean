import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.ProfileTiming
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime
import Melpomene.Doctor
import Melpomene.Cli
import Test.Common

namespace Test.UvLive

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

private def testCliUvLiveRound2 (pyBin melBin : String)
    (projDir uvRepo : System.FilePath) (uvCfgPath subCfgPath : String)
    (lockRepo natRepo : System.FilePath) (uvLockGenOk : Bool) : IO Bool := do
  -- (a) Live `diagnose --profiler python` (default & explicit `owned_prefixes`) +
  --     `probe --profiler python --base v1 --cand WORKTREE` McKenney alignment across distinct venvs.
  let uvProfOwnOk ←
    if ← isExecutable melBin then
      let hasSpinOwned (stdout : String) : Bool :=
        match Lean.Json.parse stdout with
        | .ok j =>
          (j.getObjValAs? String "profiler").toOption == some "python" &&
          match j.getObjVal? "owned_targets" with
          | .ok (Lean.Json.arr arr) =>
            arr.any fun e =>
              ((e.getObjValAs? String "symbol").toOption.getD "").contains "spin"
          | _ => false
        | .error _ => false
      let rDiagDef ← execTimed #[melBin, "diagnose", "--config", uvCfgPath, "--bench", "prof_def",
        "--runtime", "uv_rt", "--reps", "1", "--profiler", "python", "--json"] "" 60000
      let rDiagExp ← execTimed #[melBin, "diagnose", "--config", uvCfgPath, "--bench", "prof_exp",
        "--runtime", "uv_rt", "--reps", "1", "--profiler", "python", "--json"] "" 60000
      let rProbe ← execTimed #[melBin, "probe", "--config", uvCfgPath, "--base", "v1", "--cand", "WORKTREE",
        "--bench", "prof_def", "--reps", "1", "--profiler", "python", "--json"] "" 60000
      let probeAlignedOk := rProbe.succeeded && match Lean.Json.parse rProbe.stdout with
        | .ok j =>
          (j.getObjValAs? String "profiler").toOption == some "python" &&
          match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            let spins := arr.filter fun e =>
              ((e.getObjValAs? String "symbol").toOption.getD "").contains "spin"
            !spins.isEmpty &&
            spins.all (fun e => (e.getObjValAs? String "file").toOption == some "mypkg/__init__.py") &&
            spins.any fun e =>
              ((e.getObjValAs? Nat "cost_a_ns").toOption.getD 0) > 0 &&
              ((e.getObjValAs? Nat "cost_b_ns").toOption.getD 0) > 0
          | _ => false
        | .error _ => false
      let defOk := rDiagDef.succeeded && hasSpinOwned rDiagDef.stdout
      let expOk := rDiagExp.succeeded && hasSpinOwned rDiagExp.stdout
      if !defOk then IO.eprintln s!"  uvLive profDef fail: {rDiagDef.errSummary} out={rDiagDef.stdout.take 400}"
      if !expOk then IO.eprintln s!"  uvLive profExp fail: {rDiagExp.errSummary} out={rDiagExp.stdout.take 400}"
      if !probeAlignedOk then IO.eprintln s!"  uvLive profProbe fail: {rProbe.errSummary} out={rProbe.stdout.take 400}"
      pure (defOk && expOk && probeAlignedOk)
    else pure true
  -- (b) Truly-unset `PYTHONPATH` (`"PYTHONPATH" not in os.environ`), embedded `sh -c '{runtime} ...'`
  --     detection via `rtExe?`, and `[benchmarks.env] PYTHONSAFEPATH = ""` opt-out!
  let uvEnvOverrideOk ←
    if ← isExecutable melBin then
      IO.FS.writeFile (natRepo / "sibling_helper.py") "SIB = 42\n"
      let envOvCfg := (natRepo / "env_ov.toml").toString
      IO.FS.writeFile ⟨envOvCfg⟩ (
        "build_cmd = false\n" ++
        "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
        "[runtimes]\n" ++
        s!"py = \"uv:{pyBin}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nat_unset\"\n" ++
        "command = \"{runtime} -c \\\"import os, natpkg; assert os.environ.get('PYTHONSAFEPATH') == '1' and 'PYTHONPATH' not in os.environ and natpkg.NAT_VER == 'v3_native'\\\"\"\n" ++
        "runtimes = [\"py\"]\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nat_shwrap\"\n" ++
        "command = \"/bin/sh -c '{runtime} -c \\\"import os, natpkg; assert os.environ.get(\\\\\\\"PYTHONSAFEPATH\\\\\\\") == \\\\\\\"1\\\\\\\" and \\\\\\\"PYTHONPATH\\\\\\\" not in os.environ\\\"'\"\n" ++
        "runtimes = [\"py\"]\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nat_optout\"\n" ++
        "command = \"{runtime} -c \\\"import os, sibling_helper; assert os.environ.get('PYTHONSAFEPATH') == '' and 'PYTHONPATH' not in os.environ and sibling_helper.SIB == 42\\\"\"\n" ++
        "runtimes = [\"py\"]\n" ++
        "[benchmarks.env]\n" ++
        "PYTHONSAFEPATH = \"\"\n")
      let rUnset ← execTimed #[melBin, "diagnose", "--config", envOvCfg, "--bench", "nat_unset",
        "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
        #[("PYTHONPATH", natRepo.toString)]
      let rWrap ← execTimed #[melBin, "diagnose", "--config", envOvCfg, "--bench", "nat_shwrap",
        "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
        #[("PYTHONPATH", natRepo.toString)]
      let rOptOut ← execTimed #[melBin, "diagnose", "--config", envOvCfg, "--bench", "nat_optout",
        "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
        #[("PYTHONPATH", natRepo.toString)]
      if !rUnset.succeeded then IO.eprintln s!"  uvLive nat_unset fail: {rUnset.errSummary}"
      if !rWrap.succeeded then IO.eprintln s!"  uvLive nat_shwrap fail: {rWrap.errSummary}"
      if !rOptOut.succeeded then IO.eprintln s!"  uvLive nat_optout fail: {rOptOut.errSummary}"
      pure (rUnset.succeeded && rWrap.succeeded && rOptOut.succeeded)
    else pure true
  -- (c) Virtual `uv` project (`[tool.uv] package = false` + linter-only `setup.cfg`) MUST NOT
  --     write `.mel_uv_project_installed` or set `PYTHONSAFEPATH=1`!
  let uvVirtualOk ←
    if ← isExecutable melBin then
      let virtRepo := projDir / "uv_virt_repo"
      IO.FS.createDirAll virtRepo
      IO.FS.writeFile (virtRepo / "pyproject.toml") (
        "[project]\nname = \"vapp\"\nversion = \"0.1.0\"\nrequires-python = \">=3.9\"\n" ++
        "[tool.uv]\npackage = false\n")
      IO.FS.writeFile (virtRepo / "setup.cfg") "[flake8]\nmax-line-length = 100\n"
      IO.FS.writeFile (virtRepo / "local_mod.py") "V = 77\n"
      let _ ← execTimed #["uv", "lock", "--offline", "--python", pyBin, "--python-preference", "only-system"] virtRepo.toString 30000
      let virtCfg := (virtRepo / "melpomene.toml").toString
      IO.FS.writeFile ⟨virtCfg⟩ (
        "build_cmd = false\n" ++
        "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
        "[runtimes]\n" ++
        s!"py = \"uv:{pyBin}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"vb\"\n" ++
        "command = \"{runtime} -c \\\"import os, local_mod; assert 'PYTHONSAFEPATH' not in os.environ and local_mod.V == 77\\\"\"\n" ++
        "runtimes = [\"py\"]\n")
      let rVirt ← execTimed #[melBin, "diagnose", "--config", virtCfg, "--bench", "vb",
        "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
      let noFlag ← execTimed #[pyBin, "-c",
        "import pathlib, sys\n" ++
        "venvs = pathlib.Path(sys.argv[1]) / '.melpomene' / 'venvs'\n" ++
        "flags = list(venvs.rglob('.mel_uv_project_installed'))\n" ++
        "assert not flags, f'unexpected .mel_uv_project_installed on virtual project: {flags}'\n",
        virtRepo.toString] "" 10000
      if !rVirt.succeeded then IO.eprintln s!"  uvLive virt fail: {rVirt.errSummary}"
      if !noFlag.succeeded then IO.eprintln s!"  uvLive virt noFlag fail: {noFlag.errSummary}"
      pure (rVirt.succeeded && noFlag.succeeded)
    else pure true
  -- (d) `no_install_project = true` with `uv.lock` + `[tool.uv.sources]` does NOT pass root package
  --     to `--reinstall-package` AND still rebuilds edited local source deps!
  let uvNoInstallProjOk ←
    if uvLockGenOk && (← isExecutable melBin) then
      let noInstCfg := (lockRepo / "no_inst_proj.toml").toString
      IO.FS.writeFile ⟨noInstCfg⟩ (
        "build_cmd = false\n" ++
        "[runtimes.deps_only]\n" ++
        s!"python = \"{pyBin}\"\n" ++
        "python_preference = \"only-system\"\n" ++
        "offline = true\n" ++
        "groups = [\"test\"]\n" ++
        "no_install_project = true\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nip1\"\n" ++
        "command = \"{runtime} -c \\\"import grpdep; assert grpdep.GRP_VAL == 11\\\"\"\n" ++
        "runtimes = [\"deps_only\"]\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nip2\"\n" ++
        "command = \"{runtime} -c \\\"import grpdep; assert grpdep.GRP_VAL == 22\\\"\"\n" ++
        "runtimes = [\"deps_only\"]\n")
      let rNip1 ← execTimed #[melBin, "diagnose", "--config", noInstCfg, "--bench", "nip1",
        "--runtime", "deps_only", "--reps", "1", "--profiler", "none", "--json"] "" 60000
      IO.FS.writeFile (lockRepo / "vendor" / "grpdep" / "grpdep" / "__init__.py") "GRP_VAL = 22\n"
      let rNip2 ← execTimed #[melBin, "diagnose", "--config", noInstCfg, "--bench", "nip2",
        "--runtime", "deps_only", "--reps", "1", "--profiler", "none", "--json"] "" 60000
      IO.FS.writeFile (lockRepo / "vendor" / "grpdep" / "grpdep" / "__init__.py") "GRP_VAL = 11\n"
      if !rNip1.succeeded then IO.eprintln s!"  uvLive nip1 fail: {rNip1.errSummary}"
      if !rNip2.succeeded then IO.eprintln s!"  uvLive nip2 fail: {rNip2.errSummary}"
      pure (rNip1.succeeded && rNip2.succeeded)
    else pure true
  -- (e) Poetry `[tool.poetry]`, `setup.cfg` `[metadata]`, and ancestor workspace `uv.lock`
  --     transitive local package discovery!
  let uvMetaDiscOk ← do
    let poeDir := projDir / "poe_pkg"
    let cfgDir := projDir / "setupcfg_pkg"
    let wsRoot := projDir / "ws_root"
    let wsMem := wsRoot / "packages" / "mem"
    IO.FS.createDirAll poeDir
    IO.FS.createDirAll cfgDir
    IO.FS.createDirAll wsMem
    IO.FS.writeFile (poeDir / "pyproject.toml") "[tool.poetry]\nname = \"poe-app\"\nversion = \"0.1.0\"\n"
    IO.FS.writeFile (cfgDir / "setup.cfg") "[metadata]\nname = cfg-app\nversion = 0.1.0\n"
    IO.FS.writeFile (wsRoot / "pyproject.toml") "[tool.uv.workspace]\nmembers = [\"packages/*\"]\n"
    IO.FS.writeFile (wsRoot / "uv.lock") (
      "version = 1\n" ++
      "[[package]]\nname = \"mem-app\"\nversion = \"0.1.0\"\nsource = { editable = \"packages/mem\" }\n" ++
      "[[package]]\nname = \"trans-dep\"\nversion = \"0.1.0\"\nsource = { directory = \"crates/trans-dep\" }\n" ++
      "[[package]]\nname = \"pypi-dep\"\nversion = \"1.0.0\"\nsource = { registry = \"https://pypi.org/simple\" }\n")
    IO.FS.writeFile (wsMem / "pyproject.toml") "[project]\nname = \"mem-app\"\nversion = \"0.1.0\"\n"
    let dPoe ← discoverLocalReinstallPackages poeDir.toString
    let dCfg ← discoverLocalReinstallPackages cfgDir.toString
    let dWs ← discoverLocalReinstallPackages wsMem.toString wsRoot.toString
    pure (dPoe == ["poe-app"] && dCfg == ["cfg-app"] &&
      dWs.contains "mem-app" && dWs.contains "trans-dep" && !dWs.contains "pypi-dep")
  -- (f) Subdirectory `diagnose` finds root `pyproject.toml`, shares WORKTREE cache key with
  --     `compare --cand WORKTREE`, deleted `.mel_uv_project_installed` invalidates cache,
  --     and tracked `build/` file edits invalidate `projectSourceFingerprint`!
  let uvSubAndHardeningOk ← do
    let subAnchor := (uvRepo / "sub").toString
    let _ ← cleanUvVenvCache subAnchor
    let rcSubDiag ← Melpomene.Cli.runCli [
      "diagnose", "--config", subCfgPath, "--bench", "sub_b", "--runtime", "uv_rt",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let subCache1 ← listUvVenvCache subAnchor
    let rcSubCmpWt ← Melpomene.Cli.runCli [
      "compare", "--config", subCfgPath, "--base", "v1", "--cand", "WORKTREE",
      "--bench", "sub_b", "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let subCache2 ← listUvVenvCache subAnchor
    let subReuseOk := rcSubDiag == 0 && rcSubCmpWt == 0 &&
      subCache1.toOption.map Array.size == some 1 &&
      subCache2.toOption.map Array.size == some 2
    -- Delete `.mel_uv_project_installed` from all cached venvs; next `diagnose` MUST rebuild and restore it!
    let _ ← execTimed #[pyBin, "-c",
      "import pathlib, sys\n" ++
      "for f in (pathlib.Path(sys.argv[1]) / '.melpomene' / 'venvs').rglob('.mel_uv_project_installed'):\n" ++
      "    f.unlink()\n", subAnchor] "" 10000
    let rcAfterDelFlag ← Melpomene.Cli.runCli [
      "diagnose", "--config", subCfgPath, "--bench", "sub_b", "--runtime", "uv_rt",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let restoredFlag ← execTimed #[pyBin, "-c",
      "import pathlib, sys\n" ++
      "flags = list((pathlib.Path(sys.argv[1]) / '.melpomene' / 'venvs').rglob('.mel_uv_project_installed'))\n" ++
      "assert len(flags) >= 1, 'expected .mel_uv_project_installed to be restored after cache miss'\n",
      subAnchor] "" 10000
    -- Tracked file under `build/` MUST invalidate `projectSourceFingerprint`!
    IO.FS.createDirAll (natRepo / "build")
    IO.FS.writeFile (natRepo / "build" / "gen.py") "GEN = 1\n"
    let rAddBuild ← execTimed #["git", "add", "-f", "build/gen.py"] natRepo.toString 5000
    let rCommitBuild ← execTimed #["git", "-c", "core.hooksPath=/dev/null", "commit", "-q", "-m", "track build/gen.py"] natRepo.toString 5000
    let fpBuild1 ← projectSourceFingerprint natRepo.toString
    IO.FS.writeFile (natRepo / "build" / "gen.py") "GEN = 2\n"
    let fpBuild2 ← projectSourceFingerprint natRepo.toString
    let buildFpOk := rAddBuild.succeeded && rCommitBuild.succeeded && fpBuild1 != fpBuild2
    if !subReuseOk then IO.eprintln s!"  uvLive subReuse fail: d={rcSubDiag} c={rcSubCmpWt} c1={subCache1.toOption.map Array.size} c2={subCache2.toOption.map Array.size}"
    if rcAfterDelFlag != 0 || !restoredFlag.succeeded then IO.eprintln s!"  uvLive delFlag fail: rc={rcAfterDelFlag} {restoredFlag.errSummary}"
    if !buildFpOk then IO.eprintln s!"  uvLive buildFp fail: add={rAddBuild.errSummary} commit={rCommitBuild.errSummary} fp1={fpBuild1} fp2={fpBuild2}"
    pure (subReuseOk && rcAfterDelFlag == 0 && restoredFlag.succeeded && buildFpOk)
  -- (g) Standalone subproject inside a repo with an unrelated root `uv.lock` MUST NOT adopt the
  --     root `uv.lock` (must provision cleanly via `uv pip install .` instead of failing `uv sync --frozen`)!
  let uvStandaloneSubOk ←
    if uvLockGenOk && (← isExecutable melBin) then
      let subStand := lockRepo / "standalone_sub"
      IO.FS.createDirAll (subStand / "standpkg")
      IO.FS.writeFile (subStand / "stand_backend.py") (
        "import pathlib, zipfile\n" ++
        "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
        "    name = 'standpkg-0.1.0-py3-none-any.whl'\n" ++
        "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
        "        zf.writestr('standpkg/__init__.py', 'STAND_VAL = 91\\n')\n" ++
        "        zf.writestr('standpkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: standpkg\\nVersion: 0.1.0\\n')\n" ++
        "        zf.writestr('standpkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
        "        zf.writestr('standpkg-0.1.0.dist-info/RECORD', 'standpkg/__init__.py,,\\nstandpkg-0.1.0.dist-info/METADATA,,\\nstandpkg-0.1.0.dist-info/WHEEL,,\\nstandpkg-0.1.0.dist-info/RECORD,,\\n')\n" ++
        "    return name\n")
      IO.FS.writeFile (subStand / "pyproject.toml") (
        "[build-system]\nrequires = []\nbuild-backend = \"stand_backend\"\nbackend-path = [\".\"]\n" ++
        "[project]\nname = \"standpkg\"\nversion = \"0.1.0\"\n")
      IO.FS.writeFile (subStand / "standpkg" / "__init__.py") "STAND_VAL = 91\n"
      let standCfg := (subStand / "melpomene.toml").toString
      IO.FS.writeFile ⟨standCfg⟩ (
        "build_cmd = false\n" ++
        "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
        "[runtimes]\n" ++
        s!"py = \"uv:{pyBin}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"st\"\n" ++
        "command = \"{runtime} -c \\\"import standpkg; assert standpkg.STAND_VAL == 91\\\"\"\n" ++
        "runtimes = [\"py\"]\n")
      let rStand ← execTimed #[melBin, "diagnose", "--config", standCfg, "--bench", "st",
        "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
      let discStand ← discoverLocalReinstallPackages subStand.toString lockRepo.toString
      let standOk := rStand.succeeded && discStand == ["standpkg"]
      if !standOk then IO.eprintln s!"  uvLive standaloneSub fail: {rStand.errSummary} disc={repr discStand}"
      pure standOk
    else pure true
  -- (h) Virtual workspace (`[tool.uv] package = false` + local member `wslib` in `[tool.uv.sources]` + `uv.lock`)
  --     keeps `PYTHONSAFEPATH` unset (sibling CWD import works) while `.mel_uv_local_owned` enables
  --     default/explicit profiler ownership & `probe` McKenney diff alignment for `wslib`!
  let uvVirtWsProfOk ←
    if ← isExecutable melBin then
      let vwsRepo := projDir / "uv_virt_ws_repo"
      IO.FS.createDirAll (vwsRepo / "packages" / "wslib" / "wslib")
      let runVwsGit (args : Array String) : IO Unit := do
        let r ← execTimed (#["git", "-c", "core.hooksPath=/dev/null"] ++ args) vwsRepo.toString 10000
        if !r.succeeded then throw <| IO.userError s!"vws git {args} failed: {r.errSummary}"
      runVwsGit #["init", "-q", "--template="]
      runVwsGit #["config", "user.email", "t@t"]
      runVwsGit #["config", "user.name", "t"]
      runVwsGit #["config", "commit.gpgsign", "false"]
      runVwsGit #["config", "tag.gpgsign", "false"]
      IO.FS.writeFile (vwsRepo / "packages" / "wslib" / "ws_backend.py") (
        "import pathlib, zipfile\n" ++
        "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
        "    name = 'wslib-0.1.0-py3-none-any.whl'\n" ++
        "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
        "        zf.writestr('wslib/__init__.py', pathlib.Path('wslib/__init__.py').read_text())\n" ++
        "        zf.writestr('wslib-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: wslib\\nVersion: 0.1.0\\n')\n" ++
        "        zf.writestr('wslib-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
        "        zf.writestr('wslib-0.1.0.dist-info/RECORD', 'wslib/__init__.py,,\\nwslib-0.1.0.dist-info/METADATA,,\\nwslib-0.1.0.dist-info/WHEEL,,\\nwslib-0.1.0.dist-info/RECORD,,\\n')\n" ++
        "    return name\n")
      IO.FS.writeFile (vwsRepo / "packages" / "wslib" / "pyproject.toml") (
        "[build-system]\nrequires = []\nbuild-backend = \"ws_backend\"\nbackend-path = [\".\"]\n" ++
        "[project]\nname = \"wslib\"\nversion = \"0.1.0\"\nrequires-python = \">=3.9\"\n")
      IO.FS.writeFile (vwsRepo / "packages" / "wslib" / "wslib" / "__init__.py") (
        "V = 1\n" ++
        "def ws_spin(n=1500000):\n" ++
        "    acc = 0\n" ++
        "    for i in range(n):\n" ++
        "        acc += i * i\n" ++
        "    return acc\n")
      IO.FS.writeFile (vwsRepo / "pyproject.toml") (
        "[project]\nname = \"vws-root\"\nversion = \"0.1.0\"\nrequires-python = \">=3.9\"\ndependencies = [\"wslib\"]\n" ++
        "[tool.uv]\npackage = false\n" ++
        "[tool.uv.sources]\nwslib = { path = \"packages/wslib\" }\n")
      IO.FS.writeFile (vwsRepo / "cwd_helper.py") "H = 55\n"
      IO.FS.writeFile (vwsRepo / "bench_vws.py") (
        "import cwd_helper, os, wslib\n" ++
        "assert 'PYTHONSAFEPATH' not in os.environ and cwd_helper.H == 55\n" ++
        "print(wslib.ws_spin())\n")
      let vwsLock ← execTimed #["uv", "lock", "--offline", "--python", pyBin, "--python-preference", "only-system"] vwsRepo.toString 30000
      let vwsCfg := (vwsRepo / "melpomene.toml").toString
      IO.FS.writeFile ⟨vwsCfg⟩ (
        "build_cmd = false\n" ++
        "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
        "[runtimes]\n" ++
        s!"py = \"uv:{pyBin}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"vws_b\"\n" ++
        "command = \"{runtime} bench_vws.py\"\n" ++
        "runtimes = [\"py\"]\n")
      runVwsGit #["add", "-A"]
      runVwsGit #["commit", "-q", "-m", "v1"]
      runVwsGit #["tag", "v1"]
      IO.FS.writeFile (vwsRepo / "packages" / "wslib" / "wslib" / "__init__.py") (
        "V = 2\n" ++
        "def ws_spin(n=1500000):\n" ++
        "    acc = 0\n" ++
        "    for i in range(n):\n" ++
        "        acc += i * i\n" ++
        "    return acc\n")
      let rVwsDiag ← execTimed #[melBin, "diagnose", "--config", vwsCfg, "--bench", "vws_b",
        "--runtime", "py", "--reps", "1", "--profiler", "python", "--json"] "" 60000
      let rVwsProbe ← execTimed #[melBin, "probe", "--config", vwsCfg, "--base", "v1", "--cand", "WORKTREE",
        "--bench", "vws_b", "--reps", "1", "--profiler", "python", "--json"] "" 60000
      let diagOk := vwsLock.succeeded && rVwsDiag.succeeded && match Lean.Json.parse rVwsDiag.stdout with
        | .ok j =>
          (j.getObjValAs? String "profiler").toOption == some "python" &&
          match j.getObjVal? "owned_targets" with
          | .ok (Lean.Json.arr arr) =>
            arr.any fun e => ((e.getObjValAs? String "symbol").toOption.getD "").contains "ws_spin"
          | _ => false
        | .error _ => false
      let probeOk := rVwsProbe.succeeded && match Lean.Json.parse rVwsProbe.stdout with
        | .ok j =>
          (j.getObjValAs? String "profiler").toOption == some "python" &&
          match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            let spins := arr.filter fun e => ((e.getObjValAs? String "symbol").toOption.getD "").contains "ws_spin"
            !spins.isEmpty &&
            spins.all (fun e => (e.getObjValAs? String "file").toOption == some "wslib/__init__.py") &&
            spins.any fun e =>
              ((e.getObjValAs? Nat "cost_a_ns").toOption.getD 0) > 0 &&
              ((e.getObjValAs? Nat "cost_b_ns").toOption.getD 0) > 0
          | _ => false
        | .error _ => false
      if !diagOk then IO.eprintln s!"  uvLive vwsDiag fail: lock={vwsLock.errSummary} {rVwsDiag.errSummary} out={rVwsDiag.stdout.take 400}"
      if !probeOk then IO.eprintln s!"  uvLive vwsProbe fail: {rVwsProbe.errSummary} out={rVwsProbe.stdout.take 400}"
      pure (diagOk && probeOk)
    else pure true
  if !uvProfOwnOk then IO.eprintln "  uvLive fail: uvProfOwnOk"
  if !uvEnvOverrideOk then IO.eprintln "  uvLive fail: uvEnvOverrideOk"
  if !uvVirtualOk then IO.eprintln "  uvLive fail: uvVirtualOk"
  if !uvNoInstallProjOk then IO.eprintln "  uvLive fail: uvNoInstallProjOk"
  if !uvMetaDiscOk then IO.eprintln "  uvLive fail: uvMetaDiscOk"
  if !uvSubAndHardeningOk then IO.eprintln "  uvLive fail: uvSubAndHardeningOk"
  if !uvStandaloneSubOk then IO.eprintln "  uvLive fail: uvStandaloneSubOk"
  if !uvVirtWsProfOk then IO.eprintln "  uvLive fail: uvVirtWsProfOk"
  return [
    uvProfOwnOk, uvEnvOverrideOk, uvVirtualOk, uvNoInstallProjOk,
    uvMetaDiscOk, uvSubAndHardeningOk, uvStandaloneSubOk, uvVirtWsProfOk
  ].all id

private def testCliUvLive : IO Unit := do
  IO.println "\n=== CLI uv & Orthogonal Extras Live Tests ==="
  let pyBin := (← findInPath "python3").getD "python3"
  let pyAdapter ← adapterPath "python/mel_suite.py"
  let melBin := ".lake/build/bin/mel"
  if (← findInPath "uv").isNone then
    check "CLI Section 3f: offline uv tests (skipped: uv not installed)" true
    return
  IO.FS.withTempDir fun projDir => do
    let uvRepo := projDir / "uv_live_repo"
    IO.FS.createDirAll (uvRepo / "mypkg")
    IO.FS.createDirAll (uvRepo / "sub")
    let runUvGit (args : Array String) : IO Unit := do
      let r ← execTimed (#["git"] ++ args) uvRepo.toString 15000
      if !r.succeeded then throw <| IO.userError s!"uv test git {args} failed: {r.errSummary}"
    runUvGit #["init", "-q", "--template="]
    runUvGit #["config", "user.email", "t@example.com"]
    runUvGit #["config", "user.name", "Test"]
    runUvGit #["config", "commit.gpgsign", "false"]
    runUvGit #["config", "tag.gpgsign", "false"]
    runUvGit #["config", "core.hooksPath", "/dev/null"]
    IO.FS.writeFile (uvRepo / "build_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    whl = pathlib.Path(wheel_directory) / 'mypkg-0.1.0-py3-none-any.whl'\n" ++
      "    rec = []\n" ++
      "    with zipfile.ZipFile(whl, 'w') as zf:\n" ++
      "        for p in sorted(pathlib.Path('mypkg').glob('*.py')):\n" ++
      "            arc = f'mypkg/{p.name}'\n" ++
      "            zf.writestr(arc, p.read_text())\n" ++
      "            rec.append(f'{arc},,')\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: mypkg\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: local\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        rec += ['mypkg-0.1.0.dist-info/METADATA,,', 'mypkg-0.1.0.dist-info/WHEEL,,', 'mypkg-0.1.0.dist-info/RECORD,,']\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/RECORD', '\\n'.join(rec) + '\\n')\n" ++
      "    return whl.name\n")
    IO.FS.writeFile (uvRepo / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"build_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"mypkg\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (uvRepo / "uv.toml") "offline = true\n"
    IO.FS.writeFile (uvRepo / "mypkg" / "__init__.py") (
      "VAL = 1\n" ++
      "def spin(n=1500000):\n" ++
      "    acc = 0\n" ++
      "    for i in range(n):\n" ++
      "        acc += i * i\n" ++
      "    return acc\n")
    IO.FS.writeFile (uvRepo / "bench_prof_uv.py") (
      "import mypkg\n" ++
      "print(mypkg.spin())\n")
    IO.FS.writeFile (uvRepo / "bench_iso.py") (
      "import importlib.metadata, mypkg, os\n" ++
      "assert importlib.metadata.version('mypkg') == '0.1.0'\n" ++
      "try:\n" ++
      "    import mypkg.wt_only\n" ++
      "    has_extra = True\n" ++
      "except ImportError:\n" ++
      "    has_extra = False\n" ++
      "if mypkg.VAL == 1:\n" ++
      "    assert not has_extra, 'WORKTREE module leaked into v1!'\n" ++
      "elif mypkg.VAL == 2:\n" ++
      "    assert has_extra, 'WORKTREE module missing!'\n" ++
      "print('iso_ok')\n")
    IO.FS.writeFile (uvRepo / "bench_scale_uv.py") (
      "import importlib.metadata, mypkg, sys\n" ++
      "assert importlib.metadata.version('mypkg') == '0.1.0' and mypkg.VAL == 2\n" ++
      "print(sum(range(int(sys.argv[1]))))\n")
    IO.FS.writeFile (uvRepo / "sub" / "bench_sub.py") (
      "import importlib.metadata, mypkg\n" ++
      "assert importlib.metadata.version('mypkg') == '0.1.0' and mypkg.VAL in (1, 2, 3)\n" ++
      "print('sub_ok')\n")
    let uvCfgPath := (uvRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨uvCfgPath⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[runtimes.uv_rt]\n" ++
      s!"python = \"{pyBin}\"\n" ++
      "python_preference = \"only-system\"\n" ++
      "offline = true\n" ++
      "[[benchmarks]]\n" ++
      "id = \"iso\"\n" ++
      "command = \"{runtime} bench_iso.py\"\n" ++
      "runtimes = [\"uv_rt\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sc\"\n" ++
      "command = \"{runtime} bench_scale_uv.py {input}\"\n" ++
      "scales = [\"100\", \"200\", \"400\"]\n" ++
      "runtimes = [\"uv_rt\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"prof_def\"\n" ++
      "command = \"{runtime} bench_prof_uv.py\"\n" ++
      "runtimes = [\"uv_rt\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"prof_exp\"\n" ++
      "command = \"{runtime} bench_prof_uv.py\"\n" ++
      "owned_prefixes = [\"mypkg/\"]\n" ++
      "runtimes = [\"uv_rt\"]\n")
    let subCfgPath := (uvRepo / "sub" / "melpomene.toml").toString
    IO.FS.writeFile ⟨subCfgPath⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[runtimes.uv_rt]\n" ++
      s!"python = \"{pyBin}\"\n" ++
      "python_preference = \"only-system\"\n" ++
      "offline = true\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sub_b\"\n" ++
      "command = \"{runtime} bench_sub.py\"\n" ++
      "runtimes = [\"uv_rt\"]\n")
    runUvGit #["add", "-A"]
    runUvGit #["commit", "-q", "-m", "v1"]
    runUvGit #["tag", "v1"]
    IO.FS.writeFile (uvRepo / "mypkg" / "__init__.py") (
      "VAL = 3\n" ++
      "def spin(n=1500000):\n" ++
      "    acc = 0\n" ++
      "    for i in range(n):\n" ++
      "        acc += i * i\n" ++
      "    return acc\n")
    runUvGit #["add", "mypkg/__init__.py"]
    runUvGit #["commit", "-q", "-m", "v2"]
    runUvGit #["tag", "v2"]
    IO.FS.writeFile (uvRepo / "mypkg" / "__init__.py") (
      "VAL = 2\n" ++
      "def spin(n=1500000):\n" ++
      "    acc = 0\n" ++
      "    for i in range(n):\n" ++
      "        acc += i * i\n" ++
      "    return acc\n")
    IO.FS.writeFile (uvRepo / "mypkg" / "wt_only.py") "X = 99\n"
    let kA ← computeUvVenvKey { python := pyBin, extras := ["a,b"] } uvRepo.toString "uv 1"
    let kB ← computeUvVenvKey { python := pyBin, extras := ["a", "b"] } uvRepo.toString "uv 1"
    let kUv1 ← computeUvVenvKey { python := pyBin } uvRepo.toString "uv 1"
    IO.FS.writeFile (uvRepo / "uv.toml") "offline = true\n# changed\n"
    let kUv2 ← computeUvVenvKey { python := pyBin } uvRepo.toString "uv 1"
    IO.FS.writeFile (uvRepo / "uv.toml") "offline = true\n"
    let keySensOk := kA != kB && kUv1 != kUv2
    -- 1) compare v1 vs WORKTREE: verifies per-ref non-editable venvs & strict isolation (wt_only doesn't leak into v1)
    let rcUvCmp ← Melpomene.Cli.runCli [
      "compare", "--config", uvCfgPath, "--base", "v1", "--cand", "WORKTREE",
      "--bench", "iso", "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let venvAudit ← execTimed #[pyBin, "-c",
      "import pathlib, sys\n" ++
      "venvs = pathlib.Path(sys.argv[1]) / '.melpomene' / 'venvs'\n" ++
      "pths = list(venvs.rglob('*.pth'))\n" ++
      "inits = [p for p in venvs.rglob('mypkg/__init__.py')]\n" ++
      "dists = [p for p in venvs.rglob('mypkg-0.1.0.dist-info') if p.is_dir()]\n" ++
      "assert not pths, f'dangling pth found: {pths}'\n" ++
      "assert len(inits) == 2, f'expected 2 installed mypkg copies (v1 + WORKTREE), got {inits}'\n" ++
      "assert len(dists) == 2, f'expected 2 dist-info dirs, got {dists}'\n" ++
      "print('audit_ok')\n", uvRepo.toString] "" 10000
    -- 2) Post-worktree diagnose & diagnose --scale reuse the cached WORKTREE venv cleanly!
    let rcUvDiag ← Melpomene.Cli.runCli [
      "diagnose", "--config", uvCfgPath, "--bench", "iso", "--runtime", "uv_rt",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let rcUvScale ← Melpomene.Cli.runCli [
      "diagnose", "--scale", "--config", uvCfgPath, "--bench", "sc", "--runtime", "uv_rt", "--json"
    ]
    -- 3) mel store cache & mel store cache --clean (exit code + JSON schema; 2 venvs: v1 + WORKTREE)
    let listBeforeClean ← listUvVenvCache uvRepo.toString
    let (rcCacheList, cacheListJsonOk) ←
      if ← isExecutable melBin then
        let r ← execTimed #[melBin, "store", "cache", "--config", uvCfgPath, "--json"] "" 15000
        let ok := r.succeeded && match Lean.Json.parse r.stdout with
          | .ok j =>
            (j.getObjValAs? String "command").toOption == some "store" &&
            (j.getObjValAs? String "action").toOption == some "cache_list" &&
            (j.getObjValAs? Nat "count").toOption == some 2 &&
            (j.getObjValAs? Nat "total_bytes").isOk &&
            match j.getObjVal? "venvs" with
            | .ok (Lean.Json.arr arr) => arr.size == 2
            | _ => false
          | .error _ => false
        pure (if r.succeeded then (0 : UInt32) else 1, ok)
      else
        pure (← Melpomene.Cli.runCli ["store", "cache", "--config", uvCfgPath, "--json"], true)
    let (rcCacheClean, cacheCleanJsonOk) ←
      if ← isExecutable melBin then
        let r ← execTimed #[melBin, "store", "cache", "--clean", "--config", uvCfgPath, "--json"] "" 15000
        let ok := r.succeeded && match Lean.Json.parse r.stdout with
          | .ok j =>
            (j.getObjValAs? String "command").toOption == some "store" &&
            (j.getObjValAs? String "action").toOption == some "cache_clean" &&
            (j.getObjValAs? Nat "removed").toOption == some 2 &&
            (j.getObjValAs? Nat "freed_bytes").isOk
          | .error _ => false
        pure (if r.succeeded then (0 : UInt32) else 1, ok)
      else
        pure (← Melpomene.Cli.runCli ["store", "cache", "--clean", "--config", uvCfgPath, "--json"], true)
    let listAfterClean ← listUvVenvCache uvRepo.toString
    -- 4) Deferred provisioning: dirty WORKTREE uv.toml MUST NOT be provisioned during `--base v1 --cand v2` (2 venvs, not 3)!
    IO.FS.writeFile (uvRepo / "uv.toml") "offline = true\n# dirty_worktree_only\n"
    let rcUvV1V2 ← Melpomene.Cli.runCli [
      "compare", "--config", uvCfgPath, "--base", "v1", "--cand", "v2",
      "--bench", "iso", "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let listAfterV1V2 ← listUvVenvCache uvRepo.toString
    -- 5) Subdirectory invocation finds root pyproject.toml cleanly!
    let rcUvSub ← Melpomene.Cli.runCli [
      "compare", "--config", subCfgPath, "--base", "v1", "--cand", "v2",
      "--bench", "sub_b", "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    -- 6) Live `[uv]` defaults + inline `uv:` + `[benchmarks.matrix]` + orthogonal `--base-no-extras`/`--cand-no-extras`!
    let matUvCfg := (uvRepo / "mat_uv.toml").toString
    IO.FS.writeFile ⟨matUvCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"m_iso\"\n" ++
      "command = \"{runtime} bench_iso.py\"\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\"]\n" ++
      "extras = [[]]\n" ++
      "[benchmarks.matrix.env]\n" ++
      "M_TAG = [\"a\", \"b\"]\n")
    let rcUvMat ← Melpomene.Cli.runCli [
      "compare", "--config", matUvCfg, "--base", "v1", "--cand", "v2",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let rcUvOrthogonalNoEx ← Melpomene.Cli.runCli [
      "compare", "--config", matUvCfg, "--runtime", "py", "--base-no-extras", "--cand-no-extras",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    -- Bracketed runtime syntax MUST fail cleanly!
    let rcBracketFail ← Melpomene.Cli.runCli [
      "compare", "--config", matUvCfg, "--runtime", "py[]", "--blocks", "4", "--min-win-blocks", "4"
    ]
    -- 7) Per-side PYTHONSAFEPATH isolation & key deduplication
    let kDedup1 ← computeUvVenvKey { python := pyBin, extras := ["b", "a"] } uvRepo.toString "uv 1"
    let kDedup2 ← computeUvVenvKey { python := pyBin, extras := ["a", "b"] } uvRepo.toString "uv 1"
    let dedupKeyOk := kDedup1 == kDedup2
    let isoPyPathCfg := (uvRepo / "iso_pypath.toml").toString
    let isoCheckScript := (uvRepo / "check_side_pypath.py").toString
    IO.FS.writeFile ⟨isoCheckScript⟩ (
      "import os, pathlib, sys\n" ++
      "pp = os.environ.get('PYTHONPATH', '')\n" ++
      "sp = os.environ.get('PYTHONSAFEPATH', '')\n" ++
      "has_dist = any((pathlib.Path(sys.prefix) / 'lib').rglob('mypkg-*.dist-info'))\n" ++
      "if not has_dist:\n" ++
      "    assert not pp and not sp, f'bare_uv leaked PYTHONPATH={pp!r} PYTHONSAFEPATH={sp!r}'\n" ++
      "else:\n" ++
      "    assert sp == '1' and not pp, f'proj_uv expected PYTHONSAFEPATH=1 and empty PYTHONPATH, got sp={sp!r} pp={pp!r}'\n" ++
      "    import mypkg\n" ++
      "    assert mypkg.VAL == 2\n" ++
      "print('side_ok')\n")
    IO.FS.writeFile ⟨isoPyPathCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes.bare_uv]\n" ++
      s!"python = \"{pyBin}\"\n" ++
      "no_project = true\n" ++
      "[runtimes.proj_uv]\n" ++
      s!"python = \"{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"pp\"\n" ++
      s!"command = \"\{runtime} {isoCheckScript}\"\n")
    let rcIsoSide ← Melpomene.Cli.runCli [
      "compare", "--config", isoPyPathCfg, "--base-runtime", "bare_uv", "--cand-runtime", "proj_uv",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    -- 8) Real offline `uv.lock` sync (`uv sync --active --frozen --no-editable`) with local path
    --    extra + dependency-group + `src/` layout + `UV_*` env scrubbing + orthogonal `--extra` /
    --    `--cand-extra` + repeatable `--extra` coalescing + `[[verify]]`!
    let lockRepo := projDir / "uv_lock_repo"
    IO.FS.createDirAll (lockRepo / "src" / "apppkg" / "bin")
    IO.FS.createDirAll (lockRepo / "vendor" / "extdep" / "extdep")
    IO.FS.createDirAll (lockRepo / "vendor" / "grpdep" / "grpdep")
    IO.FS.writeFile (lockRepo / "vendor" / "extdep" / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"ext_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"extdep\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (lockRepo / "vendor" / "extdep" / "ext_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    name = 'extdep-0.1.0-py3-none-any.whl'\n" ++
      "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
      "        zf.writestr('extdep/__init__.py', 'EXT_VAL = 7\\n')\n" ++
      "        zf.writestr('extdep-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: extdep\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('extdep-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        zf.writestr('extdep-0.1.0.dist-info/RECORD', 'extdep/__init__.py,,\\nextdep-0.1.0.dist-info/METADATA,,\\nextdep-0.1.0.dist-info/WHEEL,,\\nextdep-0.1.0.dist-info/RECORD,,\\n')\n" ++
      "    return name\n")
    IO.FS.writeFile (lockRepo / "vendor" / "extdep" / "extdep" / "__init__.py") "EXT_VAL = 7\n"
    IO.FS.writeFile (lockRepo / "vendor" / "grpdep" / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"grp_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"grpdep\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (lockRepo / "vendor" / "grpdep" / "grp_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    name = 'grpdep-0.1.0-py3-none-any.whl'\n" ++
      "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
      "        zf.writestr('grpdep/__init__.py', pathlib.Path('grpdep/__init__.py').read_text())\n" ++
      "        zf.writestr('grpdep-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: grpdep\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('grpdep-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        zf.writestr('grpdep-0.1.0.dist-info/RECORD', 'grpdep/__init__.py,,\\ngrpdep-0.1.0.dist-info/METADATA,,\\ngrpdep-0.1.0.dist-info/WHEEL,,\\ngrpdep-0.1.0.dist-info/RECORD,,\\n')\n" ++
      "    return name\n")
    IO.FS.writeFile (lockRepo / "vendor" / "grpdep" / "grpdep" / "__init__.py") "GRP_VAL = 11\n"
    IO.FS.writeFile (lockRepo / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"app_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"apppkg\"\nversion = \"0.1.0\"\nrequires-python = \">=3.9\"\n" ++
      "[project.optional-dependencies]\nfmt = [\"extdep\"]\n" ++
      "[dependency-groups]\ntest = [\"grpdep\"]\n" ++
      "[tool.uv.sources]\nextdep = { path = \"vendor/extdep\" }\ngrpdep = { path = \"vendor/grpdep\" }\n")
    IO.FS.writeFile (lockRepo / "app_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    name = 'apppkg-0.1.0-py3-none-any.whl'\n" ++
      "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
      "        zf.writestr('apppkg/__init__.py', pathlib.Path('src/apppkg/__init__.py').read_text())\n" ++
      "        zf.writestr('apppkg/bin/__init__.py', '')\n" ++
      "        zf.writestr('apppkg/bin/cli.py', pathlib.Path('src/apppkg/bin/cli.py').read_text())\n" ++
      "        zf.writestr('apppkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: apppkg\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('apppkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        zf.writestr('apppkg-0.1.0.dist-info/RECORD', 'apppkg/__init__.py,,\\napppkg/bin/__init__.py,,\\napppkg/bin/cli.py,,\\napppkg-0.1.0.dist-info/METADATA,,\\napppkg-0.1.0.dist-info/WHEEL,,\\napppkg-0.1.0.dist-info/RECORD,,\\n')\n" ++
      "    return name\n")
    IO.FS.writeFile (lockRepo / "src" / "apppkg" / "__init__.py") "from apppkg.bin.cli import TAG\n"
    IO.FS.writeFile (lockRepo / "src" / "apppkg" / "bin" / "__init__.py") ""
    IO.FS.writeFile (lockRepo / "src" / "apppkg" / "bin" / "cli.py") "TAG = 'live_bin_subpkg'\n"
    let uvLockGen ← execTimed #["uv", "lock", "--offline", "--python", pyBin, "--python-preference", "only-system"] lockRepo.toString 30000
    let lockScript := (lockRepo / "bench_lock.py").toString
    IO.FS.writeFile ⟨lockScript⟩ (
      "import apppkg, extdep, grpdep, importlib.metadata\n" ++
      "assert apppkg.TAG == 'live_bin_subpkg'\n" ++
      "assert extdep.EXT_VAL == 7 and grpdep.GRP_VAL == 11\n" ++
      "assert importlib.metadata.version('apppkg') == '0.1.0'\n" ++
      "print('lock_ok')\n")
    let lockAbSuite := (lockRepo / "bench_lock_ab.py").toString
    IO.FS.writeFile ⟨lockAbSuite⟩ (
      "import apppkg, grpdep\n" ++
      "def bench_ab(b):\n" ++
      "    b.case('core', lambda: apppkg.TAG, parity='live_bin_subpkg', iters=1, warmup=1)\n" ++
      "    try:\n" ++
      "        import extdep\n" ++
      "        b.case('fmt_only', lambda: extdep.EXT_VAL, parity=7, iters=1, warmup=1)\n" ++
      "    except ImportError:\n" ++
      "        b.skip('fmt_only', 'fmt extra not installed')\n")
    let lockCfg := (lockRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨lockCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\ngroups = [\"test\"]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"lk\"\n" ++
      s!"command = \"\{runtime} {lockScript}\"\n" ++
      "[benchmarks.matrix]\nruntime = [\"py\"]\nextras = [[\"fmt\"]]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"lk_ab\"\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' {lockAbSuite}\"\n" ++
      "suite = true\n" ++
      "[benchmarks.matrix]\nruntime = [\"py\"]\nextras = [[], [\"fmt\"]]\n" ++
      "[[verify]]\nname = \"check_grp\"\ncommand = \"{runtime} -c 'import grpdep, extdep; assert grpdep.GRP_VAL == 11 and extdep.EXT_VAL == 7'\"\n")
    -- Run via `melBin` with hostile `UV_*` env vars to prove `uvScrubEnvBase` scrubs them and
    -- orthogonal `--base-runtime py --cand-runtime py --extra fmt --verify`, `--runtime py --cand-extra fmt`,
    -- repeatable `--extra fmt --extra fmt`, and probe `--runtime py --cand-extra fmt` all work cleanly!
    let lockSyncOk ←
      if uvLockGen.succeeded && (← isExecutable melBin) then
        let r ← execTimed #[melBin, "compare", "--config", lockCfg, "--bench", "lk",
          "--base-runtime", "py", "--cand-runtime", "py", "--extra", "fmt", "--verify",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
          #[("UV_NO_INSTALL_PROJECT", "1"), ("UV_NO_SYNC", "1"), ("UV_ALL_EXTRAS", "0")]
        let binAudit ← execTimed #[pyBin, "-c",
          "import pathlib, sys\n" ++
          "venvs = pathlib.Path(sys.argv[1]) / '.melpomene' / 'venvs'\n" ++
          "pths = list(venvs.rglob('*.pth'))\n" ++
          "bins = list(venvs.rglob('apppkg/bin/cli.py'))\n" ++
          "assert not pths, f'unexpected .pth file: {pths}'\n" ++
          "assert len(bins) >= 1, 'apppkg/bin/cli.py missing from installed site-packages!'\n", lockRepo.toString] "" 10000
        -- Asymmetric extras A/B on the SAME runtime: `--runtime py --cand-extra fmt --verify --json`
        let rAb ← execTimed #[melBin, "compare", "--config", lockCfg, "--bench", "lk_ab",
          "--runtime", "py", "--cand-extra", "fmt", "--verify",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
        let abJsonOk := rAb.succeeded &&
          rAb.stdout.contains "\"base_runtime\": \"py\"" &&
          rAb.stdout.contains "\"cand_runtime\": \"py\"" &&
          rAb.stdout.contains "\"cand_extras\": [\"fmt\"]"
        -- Probe with `--runtime py --cand-extra fmt`
        let rProbeAb ← execTimed #[melBin, "probe", "--config", lockCfg, "--bench", "lk_ab",
          "--runtime", "py", "--cand-extra", "fmt", "--reps", "1", "--profiler", "none", "--json"] "" 60000
        let probeAbOk := rProbeAb.succeeded && rProbeAb.stdout.contains "\"cand_extras\": [\"fmt\"]"
        -- Repeatable `--extra fmt --extra fmt` coalescing on `diagnose`
        let rDiagRep ← execTimed #[melBin, "diagnose", "--config", lockCfg, "--bench", "lk",
          "--runtime", "py", "--extra", "fmt", "--extra", "fmt",
          "--reps", "1", "--profiler", "none", "--json"] "" 60000
        let diagRepOk := rDiagRep.succeeded && rDiagRep.stdout.contains "\"extras\": [\"fmt\"]"
        -- `diagnose --scales` with `--extra fmt` and `--all-extras` emits extras/all_extras JSON
        let rDiagScaleEx ← execTimed #[melBin, "diagnose", "--config", lockCfg, "--runtime", "py",
          "--extra", "fmt", "--scales", "10,20,40", "--reps", "1", "--json",
          "--cmd", "{runtime} -c 'import extdep, sys; assert extdep.EXT_VAL == 7; print(sys.argv[1])' {input}"] "" 60000
        let diagScaleExOk := rDiagScaleEx.succeeded && match Lean.Json.parse rDiagScaleEx.stdout with
          | .ok j =>
            (j.getObjValAs? String "command").toOption == some "diagnose" &&
            (j.getObjValAs? Bool "scale").toOption == some true &&
            (j.getObjValAs? String "runtime").toOption == some "py" &&
            (j.getObjValAs? (Array String) "extras").toOption == some #["fmt"]
          | .error _ => false
        let rDiagScaleAllEx ← execTimed #[melBin, "diagnose", "--config", lockCfg, "--runtime", "py",
          "--all-extras", "--scales", "10,20,40", "--reps", "1", "--json",
          "--cmd", "{runtime} -c 'import extdep, sys; assert extdep.EXT_VAL == 7; print(sys.argv[1])' {input}"] "" 60000
        let diagScaleAllExOk := rDiagScaleAllEx.succeeded && match Lean.Json.parse rDiagScaleAllEx.stdout with
          | .ok j =>
            (j.getObjValAs? String "command").toOption == some "diagnose" &&
            (j.getObjValAs? Bool "scale").toOption == some true &&
            (j.getObjValAs? Bool "all_extras").toOption == some true
          | .error _ => false
        -- `--all --base-runtime py --cand-runtime py` preserves `[benchmarks.matrix] extras = [[], ["fmt"]]` (2 cells!)
        -- and `--all --runtime py --cand-extra fmt` runs side-extra A/B across `--all`!
        let lockAllExCfg := (lockRepo / "lock_all_ex.toml").toString
        IO.FS.writeFile ⟨lockAllExCfg⟩ (
          "build_cmd = false\n" ++
          "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
          "[runtimes]\n" ++
          s!"py = \"uv:{pyBin}\"\n" ++
          "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
          "[[benchmarks]]\n" ++
          "id = \"lk_mat\"\n" ++
          "command = \"{runtime} -c \\\"import apppkg; print('ok')\\\"\"\n" ++
          "[benchmarks.matrix]\n" ++
          "runtime = [\"py\"]\n" ++
          "extras = [[], [\"fmt\"]]\n")
        let rAllUvEx ← execTimed #[melBin, "compare", "--config", lockAllExCfg, "--all",
          "--base-runtime", "py", "--cand-runtime", "py",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
        let allUvExOk := rAllUvEx.succeeded && match Lean.Json.parse rAllUvEx.stdout with
          | .ok j =>
            (j.getObjValAs? Nat "batch_k").toOption == some 2 &&
            match j.getObjVal? "benchmarks" with
            | .ok (Lean.Json.arr arr) =>
              arr.filterMap (fun x => (x.getObjValAs? String "benchmark_id").toOption) ==
                #["lk_mat", "lk_mat[extras=fmt]"]
            | _ => false
          | .error _ => false
        let rAllCandEx ← execTimed #[melBin, "compare", "--config", lockAllExCfg, "--all",
          "--runtime", "py", "--cand-extra", "fmt",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
        let allCandExOk := rAllCandEx.succeeded &&
          rAllCandEx.stdout.contains "\"cand_extras\": [\"fmt\"]" &&
          match Lean.Json.parse rAllCandEx.stdout with
          | .ok j =>
            match j.getObjVal? "benchmarks" with
            | .ok (Lean.Json.arr arr) => arr.size == 1
            | _ => false
          | .error _ => false
        if !r.succeeded then IO.eprintln s!"  uvLive lockSync fail: {r.errSummary}"
        if !binAudit.succeeded then IO.eprintln s!"  uvLive binAudit fail: {binAudit.errSummary}"
        if !abJsonOk then IO.eprintln s!"  uvLive abJson fail: {rAb.errSummary} stdout={rAb.stdout.take 240}"
        if !probeAbOk then IO.eprintln s!"  uvLive probeAb fail: {rProbeAb.errSummary}"
        if !diagRepOk then IO.eprintln s!"  uvLive diagRep fail: {rDiagRep.errSummary}"
        if !diagScaleExOk then IO.eprintln s!"  uvLive diagScaleEx fail: {rDiagScaleEx.errSummary}"
        if !diagScaleAllExOk then IO.eprintln s!"  uvLive diagScaleAllEx fail: {rDiagScaleAllEx.errSummary}"
        if !allUvExOk then IO.eprintln s!"  uvLive allUvEx fail: {rAllUvEx.errSummary} stdout={rAllUvEx.stdout.take 300}"
        if !allCandExOk then IO.eprintln s!"  uvLive allCandEx fail: {rAllCandEx.errSummary} stdout={rAllCandEx.stdout.take 300}"
        pure (r.succeeded && binAudit.succeeded && abJsonOk && probeAbOk && diagRepOk && diagScaleExOk && diagScaleAllExOk && allUvExOk && allCandExOk)
      else
        if !uvLockGen.succeeded then IO.eprintln s!"  uvLive uv lock fail: {uvLockGen.errSummary}"
        pure false
    -- Fail-closed extra CLI flag validation checks
    let rcBadCandNoRt ← Melpomene.Cli.runCli ["compare", "--config", lockCfg, "--cand-extra", "fmt"]
    let rcBadMixEx ← Melpomene.Cli.runCli ["compare", "--config", lockCfg, "--runtime", "py", "--extra", "fmt", "--cand-extra", "fmt"]
    let rcBadConflictEx ← Melpomene.Cli.runCli ["diagnose", "--config", lockCfg, "--runtime", "py", "--extra", "fmt", "--no-extras"]
    let rcBadAllNoEx ← Melpomene.Cli.runCli ["diagnose", "--config", lockCfg, "--runtime", "py", "--all-extras", "--no-extras"]
    let rcBadSideGit ← Melpomene.Cli.runCli ["compare", "--config", lockCfg, "--runtime", "py", "--cand-extra", "fmt", "--base", "HEAD"]
    let rcBadBracketRt ← Melpomene.Cli.runCli ["diagnose", "--config", lockCfg, "--runtime", "py[fmt]"]
    let extraFlagsRejected := rcBadCandNoRt == 1 && rcBadMixEx == 1 && rcBadConflictEx == 1 &&
      rcBadAllNoEx == 1 && rcBadSideGit == 1 && rcBadBracketRt == 1
    -- 9) Native extension isolation, `.melpomene/` fingerprint stability, `--reinstall-package`
    --    wheel-cache bypass, root `{py_suite}` `sys.path` ordering, wrapped `argvHasInstalledUvProject`,
    --    and hostile ambient `PYTHONPATH` clearing!
    let natRepo := projDir / "uv_native_repo"
    IO.FS.createDirAll (natRepo / "natpkg")
    IO.FS.createDirAll (natRepo / "benchmarks")
    IO.FS.writeFile (natRepo / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"nat_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"natpkg\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (natRepo / "nat_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    name = 'natpkg-0.1.0-py3-none-any.whl'\n" ++
      "    ver = pathlib.Path('natpkg/ver.txt').read_text().strip()\n" ++
      "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
      "        zf.writestr('natpkg/__init__.py', f'NAT_VER = {ver!r}\\n')\n" ++
      "        zf.writestr('natpkg/_dummy_ext.so', b'ELF')\n" ++
      "        zf.writestr('natpkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: natpkg\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('natpkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        zf.writestr('natpkg-0.1.0.dist-info/RECORD', 'natpkg/__init__.py,,\\nnatpkg/_dummy_ext.so,,\\nnatpkg-0.1.0.dist-info/METADATA,,\\nnatpkg-0.1.0.dist-info/WHEEL,,\\nnatpkg-0.1.0.dist-info/RECORD,,\\n')\n" ++
      "    return name\n")
    IO.FS.writeFile (natRepo / "natpkg" / "__init__.py") "raise ImportError('worktree PYTHONPATH shadowed site-packages native package!')\n"
    IO.FS.writeFile (natRepo / "natpkg" / "ver.txt") "v1_native\n"
    IO.FS.writeFile (natRepo / "benchmarks" / "bench_nat.py") (
      "import natpkg, pathlib\n" ++
      "assert (pathlib.Path(natpkg.__file__).parent / '_dummy_ext.so').is_file()\n" ++
      "def bench_nat(b):\n" ++
      "    b.case('ver', lambda: natpkg.NAT_VER, parity=natpkg.NAT_VER, iters=1, warmup=1)\n")
    IO.FS.writeFile (natRepo / "bench_root_nat.py") (
      "import natpkg, pathlib\n" ++
      "assert (pathlib.Path(natpkg.__file__).parent / '_dummy_ext.so').is_file()\n" ++
      "assert natpkg.NAT_VER == 'v3_native', f'expected v3_native, got {natpkg.NAT_VER!r}'\n" ++
      "def bench_root(b):\n" ++
      "    b.case('ver', lambda: natpkg.NAT_VER, parity=natpkg.NAT_VER, iters=1, warmup=1)\n")
    let natCfg := (natRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨natCfg⟩ (
      "build_cmd = false\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"nat\"\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' benchmarks/bench_nat.py\"\n" ++
      "suite = true\n" ++
      "runtimes = [\"py\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"nat_root\"\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' bench_root_nat.py\"\n" ++
      "suite = true\n" ++
      "runtimes = [\"py\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"nat_wrap\"\n" ++
      "command = \"env KEEP=1 {runtime} -c \\\"import natpkg; assert natpkg.NAT_VER == 'v3_native'\\\"\"\n" ++
      "runtimes = [\"py\"]\n")
    let _ ← execTimed #["git", "init", "-q"] natRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.email", "t@t"] natRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "t"] natRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] natRepo.toString 5000
    let _ ← execTimed #["git", "add", "."] natRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "v1"] natRepo.toString 5000
    IO.FS.writeFile (natRepo / "natpkg" / "ver.txt") "v2_native\n"
    let rcNatIso ← Melpomene.Cli.runCli [
      "compare", "--config", natCfg, "--base", "HEAD", "--cand", "WORKTREE", "--bench", "nat",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let natVenvs1 ← listUvVenvCache natRepo.toString
    let rcNatIso2 ← Melpomene.Cli.runCli [
      "compare", "--config", natCfg, "--base", "HEAD", "--cand", "WORKTREE", "--bench", "nat",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let natVenvs2 ← listUvVenvCache natRepo.toString
    let natNoChurnOk := rcNatIso2 == 5 &&
      natVenvs1.toOption.map Array.size == natVenvs2.toOption.map Array.size
    IO.FS.writeFile (natRepo / "natpkg" / "ver.txt") "v3_native\n"
    let rcNatRoot ← Melpomene.Cli.runCli [
      "diagnose", "--config", natCfg, "--bench", "nat_root", "--runtime", "py",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let rcNatWrap ← Melpomene.Cli.runCli [
      "diagnose", "--config", natCfg, "--bench", "nat_wrap", "--runtime", "py",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    -- Subdirectory native package with untracked source file (`projectSourceFingerprint` uses
    -- `cwd := topRoot` + `--full-name`), single-compile cold builds, LRU eviction cap,
    -- and poisoned inherited `PYTHONPATH` clearing!
    let subNatDir := natRepo / "sub_nat"
    IO.FS.createDirAll (subNatDir / "subpkg")
    let subBuildCountFile := (projDir / "sub_builds.log").toString
    IO.FS.writeFile (subNatDir / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"sub_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"subpkg\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (subNatDir / "sub_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      s!"    with open({repr subBuildCountFile}, 'a') as f: f.write('1\\n')\n" ++
      "    name = 'subpkg-0.1.0-py3-none-any.whl'\n" ++
      "    ver = pathlib.Path('subpkg/untracked_ver.txt').read_text().strip()\n" ++
      "    with zipfile.ZipFile(pathlib.Path(wheel_directory) / name, 'w') as zf:\n" ++
      "        zf.writestr('subpkg/__init__.py', f'SUB_VER = {ver!r}\\n')\n" ++
      "        zf.writestr('subpkg/_ext.so', b'ELF')\n" ++
      "        zf.writestr('subpkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: subpkg\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('subpkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: test\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        zf.writestr('subpkg-0.1.0.dist-info/RECORD', 'subpkg/__init__.py,,\\nsubpkg/_ext.so,,\\nsubpkg-0.1.0.dist-info/METADATA,,\\nsubpkg-0.1.0.dist-info/WHEEL,,\\nsubpkg-0.1.0.dist-info/RECORD,,\\n')\n" ++
      "    return name\n")
    IO.FS.writeFile (subNatDir / "subpkg" / "__init__.py") "raise ImportError('shadowed')\n"
    IO.FS.writeFile (subNatDir / "subpkg" / "untracked_ver.txt") "u1\n"
    let subNatCfg := (subNatDir / "melpomene.toml").toString
    IO.FS.writeFile ⟨subNatCfg⟩ (
      "build_cmd = false\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sn1\"\n" ++
      "command = \"{runtime} -c \\\"import subpkg; assert subpkg.SUB_VER == 'u1'\\\"\"\n" ++
      "runtimes = [\"py\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sn2\"\n" ++
      "command = \"{runtime} -c \\\"import subpkg; assert subpkg.SUB_VER == 'u2'\\\"\"\n" ++
      "runtimes = [\"py\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sn3\"\n" ++
      "command = \"{runtime} -c \\\"import subpkg; assert subpkg.SUB_VER == 'u3'\\\"\"\n" ++
      "runtimes = [\"py\"]\n")
    let rcSubNat1 ← Melpomene.Cli.runCli [
      "diagnose", "--config", subNatCfg, "--bench", "sn1", "--runtime", "py",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let subBuilds1 ← try pure ((← IO.FS.readFile ⟨subBuildCountFile⟩).splitOn "\n" |>.countP (!·.isEmpty)) catch _ => pure 0
    -- Seed `maxCachedUvVenvs + 4` dummy old venvs so the next build triggers LRU eviction down to `maxCachedUvVenvs`!
    for i in 0...<(maxCachedUvVenvs + 4) do
      let d := subNatDir / ".melpomene" / "venvs" / s!"py_old_{i}"
      IO.FS.createDirAll d
      IO.FS.writeFile (d / ".mel_uv_ready") "old\n"
    IO.FS.writeFile (subNatDir / "subpkg" / "untracked_ver.txt") "u2\n"
    let rcSubNat2 ← Melpomene.Cli.runCli [
      "diagnose", "--config", subNatCfg, "--bench", "sn2", "--runtime", "py",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let subVenvsAfterEvict ← listUvVenvCache subNatDir.toString
    let subEvictOk := match subVenvsAfterEvict with
      | .ok arr => arr.size <= maxCachedUvVenvs
      | .error _ => false
    -- Cold rebuild after `mel store cache --clean` + source edit without touching
    -- `pyproject.toml`: MUST bypass `~/.cache/uv` (building fresh `u3`) AND compile only ONCE!
    let subBuildsBeforeClean ← try pure ((← IO.FS.readFile ⟨subBuildCountFile⟩).splitOn "\n" |>.countP (!·.isEmpty)) catch _ => pure 0
    let _ ← cleanUvVenvCache subNatDir.toString
    IO.FS.writeFile (subNatDir / "subpkg" / "untracked_ver.txt") "u3\n"
    let rcSubNat3 ← Melpomene.Cli.runCli [
      "diagnose", "--config", subNatCfg, "--bench", "sn3", "--runtime", "py",
      "--reps", "1", "--profiler", "none", "--json"
    ]
    let subBuildsAfterClean ← try pure ((← IO.FS.readFile ⟨subBuildCountFile⟩).splitOn "\n" |>.countP (!·.isEmpty)) catch _ => pure 0
    let subPostCleanFreshSingleBuild := rcSubNat3 == 0 && subBuildsAfterClean == subBuildsBeforeClean + 1
    -- Verify `discoverLocalReinstallPackages` handles hyphenated/dotted `[tool.uv.sources]` keys
    -- without `Name.toString` guillemet escaping!
    let hyphDir := projDir / "hyph_src_pkg"
    IO.FS.createDirAll hyphDir
    IO.FS.writeFile (hyphDir / "pyproject.toml") (
      "[project]\nname = \"my-app\"\nversion = \"0.1.0\"\n" ++
      "[tool.uv.sources]\n" ++
      "my-native-core = { workspace = true }\n" ++
      "\"zope.ext-lib\" = { path = \"crates/zope-ext\" }\n" ++
      "remote-pkg = { index = \"pypi\" }\n")
    let discHyph ← discoverLocalReinstallPackages hyphDir.toString
    let discHyphOk := discHyph == ["my-app", "my-native-core", "zope.ext-lib"]
    -- Dirty submodule file-byte edits MUST change `projectSourceFingerprint` (not just filename-only git status)!
    let submodFpOk ← do
      let parDir := projDir / "submod_parent"
      let childSrc := projDir / "submod_src"
      IO.FS.createDirAll parDir
      IO.FS.createDirAll childSrc
      let runG (dir : System.FilePath) (args : Array String) : IO Unit := do
        let _ ← execTimed (#["git", "-c", "protocol.file.allow=always"] ++ args) dir.toString 10000
      runG childSrc #["init", "-q", "--template="]
      runG childSrc #["config", "user.email", "t@t"]
      runG childSrc #["config", "user.name", "t"]
      runG childSrc #["config", "commit.gpgsign", "false"]
      IO.FS.writeFile (childSrc / "c.txt") "v0\n"
      runG childSrc #["add", "."]
      runG childSrc #["commit", "-q", "-m", "init"]
      runG parDir #["init", "-q", "--template="]
      runG parDir #["config", "user.email", "t@t"]
      runG parDir #["config", "user.name", "t"]
      runG parDir #["config", "commit.gpgsign", "false"]
      runG parDir #["submodule", "add", "-q", childSrc.toString, "sub"]
      runG parDir #["commit", "-q", "-m", "add sub"]
      -- Even with `.git/config` `submodule.sub.ignore = dirty`, tracked edits AND untracked files
      -- inside the submodule MUST change `projectSourceFingerprint`!
      runG parDir #["config", "submodule.sub.ignore", "dirty"]
      let fpClean ← projectSourceFingerprint parDir.toString
      IO.FS.writeFile (parDir / "sub" / "untracked.c") "int a = 1;\n"
      let fpUntracked1 ← projectSourceFingerprint parDir.toString
      IO.FS.writeFile (parDir / "sub" / "untracked.c") "int a = 2;\n"
      let fpUntracked2 ← projectSourceFingerprint parDir.toString
      IO.FS.writeFile (parDir / "sub" / "c.txt") "dirty_a\n"
      let fpA ← projectSourceFingerprint parDir.toString
      IO.FS.writeFile (parDir / "sub" / "c.txt") "dirty_b\n"
      let fpB ← projectSourceFingerprint parDir.toString
      pure (fpClean != fpUntracked1 && fpUntracked1 != fpUntracked2 && fpA != fpB)
    -- Local `--base-runtime/--cand-runtime` preserves benchmark `matrix.extras = [["fmt"]]` when no CLI extras passed,
    -- works cleanly and symmetrically for mixed non-UV + UV runtimes with `matrix.exclude`,
    -- AND `diagnose --save` records resolved `scales.getLast?` ("400") into `SavedBaseline.input?`!
    let rcRtMatEx ← Melpomene.Cli.runCli [
      "compare", "--config", lockCfg, "--bench", "lk", "--base-runtime", "py", "--cand-runtime", "py",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let mixPairCfg := (lockRepo / "mix_pair.toml").toString
    IO.FS.writeFile ⟨mixPairCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\ngroups = [\"test\"]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"uvpy = \"uv:{pyBin}\"\n" ++
      s!"plain = \"{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"mp\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"uvpy\", \"plain\"]\n" ++
      "extras = [[\"fmt\"]]\n" ++
      "exclude = [{ runtime = \"plain\", extras = [\"fmt\"] }]\n")
    let mixPairSymOk ←
      if ← isExecutable melBin then
        let r1 ← execTimed #[melBin, "compare", "--config", mixPairCfg, "--bench", "mp",
          "--base-runtime", "plain", "--cand-runtime", "uvpy",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
        let r2 ← execTimed #[melBin, "compare", "--config", mixPairCfg, "--bench", "mp",
          "--base-runtime", "uvpy", "--cand-runtime", "plain",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 60000
        let ok1 := r1.succeeded && r1.stdout.contains "\"benchmark_id\": \"mp\"" && r1.stdout.contains "\"cand_extras\": [\"fmt\"]"
        let ok2 := r2.succeeded && r2.stdout.contains "\"benchmark_id\": \"mp\"" && r2.stdout.contains "\"base_extras\": [\"fmt\"]" && !r2.stdout.contains "\"cand_extras\""
        if !(ok1 && ok2) then IO.eprintln s!"  uvLive mixPairSym fail: r1={r1.errSummary} r2={r2.errSummary}"
        pure (ok1 && ok2)
      else pure true
    -- Git `compare --all -k` with `[[verify]]`: deduplicated `none` vs `some []` cells MUST STILL
    -- run the verify gate when the first cell (`extras?=none`) is filtered out and the second (`extras?=some []`) stays active!
    let filterVerifyCfg := (uvRepo / "filter_verify.toml").toString
    let fvSentinel := (uvRepo / "fv_verify_ran.txt").toString
    IO.FS.writeFile ⟨filterVerifyCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b_none\"\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' bench_fv_a.py\"\n" ++
      "suite = true\n" ++
      "runtimes = [\"py\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b_empty\"\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' bench_fv_b.py\"\n" ++
      "suite = true\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\"]\n" ++
      "extras = [[]]\n" ++
      "[[verify]]\n" ++
      "name = \"fv_gate\"\n" ++
      s!"command = \"\{runtime} -c 'open(\\\"{fvSentinel}\\\", \\\"w\\\").write(\\\"ran\\\")'\"\n")
    IO.FS.writeFile (uvRepo / "bench_fv_a.py") "def bench_a(b): b.case('only_a', lambda: 1, expect=1, iters=1, warmup=1)\n"
    IO.FS.writeFile (uvRepo / "bench_fv_b.py") "def bench_b(b): b.case('only_b', lambda: 2, expect=2, iters=1, warmup=1)\n"
    let rcFv ← Melpomene.Cli.runCli [
      "compare", "--config", filterVerifyCfg, "--base", "WORKTREE", "--cand", "WORKTREE",
      "--all", "-k", "only_b", "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let fvVerifyRan ← System.FilePath.pathExists ⟨fvSentinel⟩
    let rcScaleSave ← Melpomene.Cli.runCli [
      "diagnose", "--config", uvCfgPath, "--bench", "sc", "--runtime", "uv_rt",
      "--reps", "1", "--profiler", "none", "--save", "0001_sc_inp", "--overwrite", "--json"
    ]
    let savedScaleInputOk := match ← loadBaseline uvRepo.toString "0001_sc_inp" with
      | .ok sb => sb.input? == some "400"
      | .error _ => false
    -- Inherited shell `PYTHONPATH=<natRepo>` MUST be unset on native `uv` runs so it cannot shadow `site-packages/natpkg/`!
    let natPyPathUnsetOk ←
      if ← isExecutable melBin then
        let r ← execTimed #[melBin, "diagnose", "--config", natCfg, "--bench", "nat_wrap",
          "--runtime", "py", "--reps", "1", "--profiler", "none", "--json"] "" 60000
          #[("PYTHONPATH", natRepo.toString)]
        if !r.succeeded then IO.eprintln s!"  uvLive natPyPathUnset fail: {r.errSummary}"
        pure r.succeeded
      else pure true
    -- Non-blocking `cleanUvVenvCache` MUST refuse immediately while either `.venvs.use.lock` (LOCK_SH)
    -- or `.venvs.lock` (LOCK_EX) is held by another open file description!
    let cleanBusyOk ← do
      let beforeBusy ← listUvVenvCache uvRepo.toString
      let beforeN := beforeBusy.toOption.map Array.size |>.getD 0
      let useLock := (uvRepo / ".melpomene" / ".venvs.use.lock").toString
      let provLock := (uvRepo / ".melpomene" / ".venvs.lock").toString
      let useBusyOk ← match ← acquireSharedFileLock useLock with
        | .error _ => pure false
        | .ok g =>
          let rBusy ← try cleanUvVenvCache uvRepo.toString finally g.release
          let stillThere ← listUvVenvCache uvRepo.toString
          let errOk := match rBusy with | .error msg => msg.contains "running benchmarks" | .ok _ => false
          pure (errOk && beforeN >= 1 && stillThere.toOption.map Array.size == some beforeN)
      let provBusyOk ← match ← withFileLock provLock (cleanUvVenvCache uvRepo.toString) with
        | .ok (.error msg) => pure (msg.contains "provisioning virtualenvs")
        | _ => pure false
      let stillThereAfter ← listUvVenvCache uvRepo.toString
      pure (useBusyOk && provBusyOk && stillThereAfter.toOption.map Array.size == some beforeN)
    -- `resolveRuntimePairTarget` MUST preserve `pt.inputOverride?` from matrix `input = [...]` axis
    -- AND mixed uv + non-uv `extras = [[], ["fmt"]]` matrix excluding non-uv+fmt MUST expand cleanly!
    let inpMatCfg := (uvRepo / "inp_mat.toml").toString
    IO.FS.writeFile ⟨inpMatCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[uv]\npython_preference = \"only-system\"\noffline = true\n" ++
      "[runtimes]\n" ++
      s!"py = \"uv:{pyBin}\"\n" ++
      s!"plain = \"{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"inpm\"\n" ++
      "command = \"{runtime} -c \\\"import sys; assert sys.argv[1] in ('123', '456'); print('inp_ok')\\\" {input}\"\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\", \"plain\"]\n" ++
      "input = [\"123\", \"456\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"mixed\"\n" ++
      "command = \"{runtime} -c \\\"print('mix_ok')\\\"\"\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\", \"plain\"]\n" ++
      "extras = [[], [\"fmt\"]]\n" ++
      "exclude = [{ runtime = \"plain\", extras = [\"fmt\"] }]\n")
    let rcInpMatPair ← Melpomene.Cli.runCli [
      "compare", "--config", inpMatCfg, "--bench", "inpm", "--base-runtime", "plain", "--cand-runtime", "plain",
      "--blocks", "4", "--min-win-blocks", "4", "--json"
    ]
    let mixedMatCellsOk ← match ← loadConfig (some inpMatCfg) uvRepo.toString with
      | .ok cfg =>
        match cfg.benchmarks.find? (·.id == "mixed") with
        | some b =>
          match ← expandBenchmarkCells cfg b none none uvRepo.toString true (deferUvProvision := true) with
          | .ok cs => pure (cs.size == 3)
          | .error e => IO.eprintln s!"  uvLive mixedMat fail: {e}"; pure false
        | none => pure false
      | .error _ => pure false
    if !keySensOk then IO.eprintln "  uvLive fail: keySensOk"
    if !dedupKeyOk then IO.eprintln "  uvLive fail: dedupKeyOk"
    if rcUvCmp != 0 then IO.eprintln s!"  uvLive fail: rcUvCmp={rcUvCmp}"
    if !venvAudit.succeeded then IO.eprintln s!"  uvLive fail: venvAudit {venvAudit.errSummary}"
    if rcUvDiag != 0 then IO.eprintln s!"  uvLive fail: rcUvDiag={rcUvDiag}"
    if rcUvScale != 0 then IO.eprintln s!"  uvLive fail: rcUvScale={rcUvScale}"
    if listBeforeClean.toOption.map Array.size != some 2 then IO.eprintln s!"  uvLive fail: listBeforeClean={listBeforeClean.toOption.map Array.size}"
    if rcCacheList != 0 || !cacheListJsonOk then IO.eprintln s!"  uvLive fail: rcCacheList={rcCacheList} jsonOk={cacheListJsonOk}"
    if rcCacheClean != 0 || !cacheCleanJsonOk then IO.eprintln s!"  uvLive fail: rcCacheClean={rcCacheClean} jsonOk={cacheCleanJsonOk}"
    if listAfterClean.toOption.map Array.size != some 0 then IO.eprintln s!"  uvLive fail: listAfterClean={listAfterClean.toOption.map Array.size}"
    if rcUvV1V2 != 0 then IO.eprintln s!"  uvLive fail: rcUvV1V2={rcUvV1V2}"
    if listAfterV1V2.toOption.map Array.size != some 2 then IO.eprintln s!"  uvLive fail: listAfterV1V2={listAfterV1V2.toOption.map Array.size}"
    if rcUvSub != 0 then IO.eprintln s!"  uvLive fail: rcUvSub={rcUvSub}"
    if rcUvMat != 0 then IO.eprintln s!"  uvLive fail: rcUvMat={rcUvMat}"
    if rcUvOrthogonalNoEx != 0 then IO.eprintln s!"  uvLive fail: rcUvOrthogonalNoEx={rcUvOrthogonalNoEx}"
    if rcBracketFail != 1 then IO.eprintln s!"  uvLive fail: rcBracketFail={rcBracketFail}"
    if rcIsoSide != 0 then IO.eprintln s!"  uvLive fail: rcIsoSide={rcIsoSide}"
    if !lockSyncOk then IO.eprintln "  uvLive fail: lockSyncOk"
    if !extraFlagsRejected then IO.eprintln s!"  uvLive fail: extraFlagsRejected ({rcBadCandNoRt},{rcBadMixEx},{rcBadConflictEx},{rcBadAllNoEx},{rcBadSideGit},{rcBadBracketRt})"
    if rcNatIso != 5 then IO.eprintln s!"  uvLive fail: rcNatIso={rcNatIso}"
    if !natNoChurnOk then IO.eprintln s!"  uvLive fail: natNoChurnOk rc2={rcNatIso2} v1={natVenvs1.toOption.map Array.size} v2={natVenvs2.toOption.map Array.size}"
    if rcNatRoot != 0 then IO.eprintln s!"  uvLive fail: rcNatRoot={rcNatRoot}"
    if rcNatWrap != 0 then IO.eprintln s!"  uvLive fail: rcNatWrap={rcNatWrap}"
    if rcSubNat1 != 0 || rcSubNat2 != 0 then IO.eprintln s!"  uvLive fail: subNat rc1={rcSubNat1} rc2={rcSubNat2}"
    if subBuilds1 != 1 then IO.eprintln s!"  uvLive fail: subBuilds1={subBuilds1} (expected 1; double-compile detected)"
    if !subEvictOk then IO.eprintln s!"  uvLive fail: subEvictOk count={subVenvsAfterEvict.toOption.map Array.size}"
    if !subPostCleanFreshSingleBuild then IO.eprintln s!"  uvLive fail: subPostCleanFreshSingleBuild rc3={rcSubNat3} delta={subBuildsAfterClean - subBuildsBeforeClean}"
    if !discHyphOk then IO.eprintln s!"  uvLive fail: discHyphOk got={repr discHyph}"
    if !submodFpOk then IO.eprintln "  uvLive fail: submodFpOk"
    if rcRtMatEx != 0 then IO.eprintln s!"  uvLive fail: rcRtMatEx={rcRtMatEx}"
    if !mixPairSymOk then IO.eprintln "  uvLive fail: mixPairSymOk"
    if rcFv != 0 || !fvVerifyRan then IO.eprintln s!"  uvLive fail: filterVerify rc={rcFv} ran={fvVerifyRan}"
    if rcScaleSave != 0 || !savedScaleInputOk then IO.eprintln s!"  uvLive fail: scaleSave rc={rcScaleSave} inpOk={savedScaleInputOk}"
    if !natPyPathUnsetOk then IO.eprintln "  uvLive fail: natPyPathUnsetOk"
    if !cleanBusyOk then IO.eprintln "  uvLive fail: cleanBusyOk"
    if rcInpMatPair != 0 then IO.eprintln s!"  uvLive fail: rcInpMatPair={rcInpMatPair}"
    if !mixedMatCellsOk then IO.eprintln "  uvLive fail: mixedMatCellsOk"
    let uvRound2Ok ← testCliUvLiveRound2 pyBin melBin projDir uvRepo uvCfgPath subCfgPath lockRepo natRepo uvLockGen.succeeded
    let uvLiveOk := [
      keySensOk, dedupKeyOk, rcUvCmp == 0, venvAudit.succeeded,
      rcUvDiag == 0, rcUvScale == 0,
      listBeforeClean.toOption.map Array.size == some 2,
      rcCacheList == 0, cacheListJsonOk, rcCacheClean == 0, cacheCleanJsonOk,
      listAfterClean.toOption.map Array.size == some 0,
      rcUvV1V2 == 0, listAfterV1V2.toOption.map Array.size == some 2,
      rcUvSub == 0, rcUvMat == 0, rcUvOrthogonalNoEx == 0, rcBracketFail == 1,
      rcIsoSide == 0, lockSyncOk, extraFlagsRejected, rcNatIso == 5,
      natNoChurnOk, rcNatRoot == 0, rcNatWrap == 0, rcSubNat1 == 0, rcSubNat2 == 0,
      subBuilds1 == 1, subEvictOk, subPostCleanFreshSingleBuild, discHyphOk,
      submodFpOk, rcRtMatEx == 0, mixPairSymOk, rcFv == 0, fvVerifyRan,
      rcScaleSave == 0, savedScaleInputOk,
      natPyPathUnsetOk, cleanBusyOk,
      rcInpMatPair == 0, mixedMatCellsOk, uvRound2Ok
    ].all id
    check "CLI Section 3f: offline uv isolation, orthogonal --extra/--cand-extra/--no-extras, native reinstall/no-churn, and mel store cache GC" uvLiveOk

private def testUvDeferredLiveRegressions : IO Unit := do
  let pyBin := (← findInPath "python3").getD "python3"
  let melBin := (← IO.FS.realPath ⟨".lake/build/bin/mel"⟩).toString
  if (← findInPath "uv").isNone then
    check "UV deferred live regressions (--cmd {runtime} --runtime uv:, env-only [[verify]], literal '{runtime}' vars/inputs) (skipped: uv not installed)" true
    return
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    let repo := dir / "def_uv_live_repo"
    IO.FS.createDirAll (repo / "mypkg")
    initTempGitRepo repo
    IO.FS.writeFile (repo / "build_backend.py") (
      "import pathlib, zipfile\n" ++
      "def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):\n" ++
      "    whl = pathlib.Path(wheel_directory) / 'mypkg-0.1.0-py3-none-any.whl'\n" ++
      "    rec = []\n" ++
      "    with zipfile.ZipFile(whl, 'w') as zf:\n" ++
      "        for p in sorted(pathlib.Path('mypkg').glob('*.py')):\n" ++
      "            arc = f'mypkg/{p.name}'\n" ++
      "            zf.writestr(arc, p.read_text())\n" ++
      "            rec.append(f'{arc},,')\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/METADATA', 'Metadata-Version: 2.1\\nName: mypkg\\nVersion: 0.1.0\\n')\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/WHEEL', 'Wheel-Version: 1.0\\nGenerator: local\\nRoot-Is-Purelib: true\\nTag: py3-none-any\\n')\n" ++
      "        rec += ['mypkg-0.1.0.dist-info/METADATA,,', 'mypkg-0.1.0.dist-info/WHEEL,,', 'mypkg-0.1.0.dist-info/RECORD,,']\n" ++
      "        zf.writestr('mypkg-0.1.0.dist-info/RECORD', '\\n'.join(rec) + '\\n')\n" ++
      "    return whl.name\n")
    IO.FS.writeFile (repo / "pyproject.toml") (
      "[build-system]\nrequires = []\nbuild-backend = \"build_backend\"\nbackend-path = [\".\"]\n" ++
      "[project]\nname = \"mypkg\"\nversion = \"0.1.0\"\n")
    IO.FS.writeFile (repo / "uv.toml") "offline = true\n"
    IO.FS.writeFile (repo / "mypkg" / "__init__.py") "VAL = 1\n"
    IO.FS.writeFile (repo / "expected_val.txt") "1\n"
    IO.FS.writeFile (repo / "cmd_check.py") (
      "import mypkg\n" ++
      "expected = open('expected_val.txt').read().strip()\n" ++
      "assert str(mypkg.VAL) == expected, f'wrong venv isolation: VAL={mypkg.VAL}, expected={expected}'\n" ++
      "print('cmd_ok')\n")
    IO.FS.writeFile (repo / "bench_lit.py") (
      "import mypkg, sys\n" ++
      "assert sys.argv[1] == '{runtime}', f'var re-expanded: {sys.argv[1]!r}'\n" ++
      "assert sys.argv[2] == '{runtime}', f'input re-expanded: {sys.argv[2]!r}'\n" ++
      "expected = open('expected_val.txt').read().strip()\n" ++
      "assert str(mypkg.VAL) == expected, f'wrong venv isolation: VAL={mypkg.VAL}, expected={expected}'\n" ++
      "print('lit_ok')\n")
    IO.FS.writeFile (repo / "verify_env_only.sh") (
      "#!/bin/sh\nset -eu\n" ++
      "\"$MY_PY\" -c \"import mypkg; assert mypkg.VAL == 2, f'got {mypkg.VAL}'\"\n" ++
      "test \"$MY_LIT\" = '{runtime}'\n")
    let cfgPath := (repo / "melpomene.toml").toString
    IO.FS.writeFile ⟨cfgPath⟩ (
      "build_cmd = false\n" ++
      "[vars]\n" ++
      "lit_rt = \"{runtime}\"\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[runtimes.uvpy]\n" ++
      s!"python = \"{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"def_bench\"\n" ++
      "command = \"{runtime} bench_lit.py {lit_rt} {input}\"\n" ++
      "scales = [\"{runtime}\"]\n" ++
      "runtimes = [\"uvpy\"]\n" ++
      "[[verify]]\n" ++
      "name = \"env_rt_only\"\n" ++
      "command = \"/bin/sh verify_env_only.sh\"\n" ++
      "env = { MY_PY = \"{runtime}\", MY_LIT = \"{lit_rt}\" }\n")
    let _ ← runGitIn repo.toString #["add", "."]
    let _ ← runGitIn repo.toString #["commit", "-q", "-m", "v1"]
    let _ ← runGitIn repo.toString #["tag", "v1"]
    -- Mutate WORKTREE to VAL = 2 with matching per-ref expected_val.txt
    IO.FS.writeFile (repo / "mypkg" / "__init__.py") "VAL = 2\n"
    IO.FS.writeFile (repo / "expected_val.txt") "2\n"

    -- 1. `mel compare --cmd "{runtime} ..." --runtime uv:...` works end-to-end across git refs
    let rCmdUv ← execClean #[melBin, "compare", "--cmd", "{runtime} cmd_check.py",
      "--runtime", s!"uv:{pyBin}", "--base", "v1", "--cand", "WORKTREE",
      "--blocks", "4", "--min-win-blocks", "4", "--rope", "500", "--max-regression", "500", "--json"]
      repo.toString 60000
    let cmdUvOk := rCmdUv.succeeded && match Lean.Json.parse rCmdUv.stdout with
      | .ok j => (j.getObjValAs? String "command").toOption == some "compare"
      | .error _ => false

    -- 2. Deferred UV config with literal "{runtime}" in [vars] & {input}, and `{runtime}` ONLY in [[verify]].env
    let rDefCfg ← execClean #[melBin, "compare", "--config", cfgPath, "--bench", "def_bench",
      "--base", "v1", "--cand", "WORKTREE", "--blocks", "4", "--min-win-blocks", "4", "--verify", "--json"]
      repo.toString 60000
    let defCfgOk := rDefCfg.succeeded && match Lean.Json.parse rDefCfg.stdout with
      | .ok j =>
        match j.getObjVal? "verify" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 && (arr[0]?.bind fun v => (v.getObjValAs? Bool "passed").toOption) == some true
        | _ => false
      | .error _ => false
    if !(cmdUvOk && defCfgOk) then
      IO.eprintln s!"  uvDeferredLive fail: cmdUv={cmdUvOk}({rCmdUv.exitCode}|{rCmdUv.stdout}|{rCmdUv.stderr}) defCfg={defCfgOk}({rDefCfg.exitCode}|{rDefCfg.stdout}|{rDefCfg.stderr})"
    check "UV deferred live regressions: --cmd '{runtime} ...' --runtime uv:, env-only [[verify]] gate, and literal '{runtime}' [vars]/{input} work end-to-end"
      (cmdUvOk && defCfgOk)

def runUvLiveTests : IO Unit := do
  testCliUvLive
  testUvDeferredLiveRegressions

end Test.UvLive
