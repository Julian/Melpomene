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

namespace Test.CliCore

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

private def testCli : IO Unit := do
  -- resolveRuntimeExeWithUv & detectRuntimeIsJit: aliases, PEP 405 venv preservation, symlink/pyvenv.cfg JIT detection
  let relRes ← resolveRuntimeExeWithUv ".venv/bin/python"
  let badAbs ← resolveRuntimeExeWithUv "/nonexistent_mel_py_999"
  let emptyRt ← resolveRuntimeExeWithUv "   "
  let missingRt ← resolveRuntimeExeWithUv "no_such_mel_rt_999"
  check "resolveRuntimeExeWithUv preserves relative paths and rejects empty/missing/non-executable runtimes" (
    relRes.toOption.map Prod.fst == some ".venv/bin/python" &&
    badAbs.toOption.isNone && emptyRt.toOption.isNone && missingRt.toOption.isNone)

  IO.FS.withTempDir fun rawDir => do
    let d ← IO.FS.realPath rawDir
    -- Fake PyPy target binary + symlinked venv `bin/python -> .../pypy3.12` (generic label `"myrt"`)
    IO.FS.createDirAll (d / "opt" / "bin")
    let pypyBin := (d / "opt" / "bin" / "pypy3.12").toString
    IO.FS.writeFile ⟨pypyBin⟩ "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", pypyBin]
    IO.FS.createDirAll (d / "nox_pypy" / "bin")
    IO.FS.writeFile (d / "nox_pypy" / "pyvenv.cfg") "home = /opt/bin\nimplementation = PyPy\n"
    let _ ← execTimed #["ln", "-s", "--", pypyBin, (d / "nox_pypy" / "bin" / "python").toString]
    -- Copied (non-symlink) PyPy venv detected via pyvenv.cfg, and CPython venv with misleading
    -- `home = /Users/pypy_fan/...` + `implementation = CPython` (and even label `"pypy"`) detected as non-JIT
    IO.FS.createDirAll (d / "copy_pypy" / "bin")
    IO.FS.writeFile (d / "copy_pypy" / "pyvenv.cfg") "implementation = PyPy\n"
    IO.FS.writeFile (d / "copy_pypy" / "bin" / "python") "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", (d / "copy_pypy" / "bin" / "python").toString]
    IO.FS.createDirAll (d / "cpy_venv" / "bin")
    IO.FS.writeFile (d / "cpy_venv" / "pyvenv.cfg") "home = /Users/pypy_fan/miniconda/bin\nimplementation = CPython\n"
    IO.FS.writeFile (d / "cpy_venv" / "bin" / "python") "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", (d / "cpy_venv" / "bin" / "python").toString]
    -- Non-venv relative binary must remain relative
    IO.FS.createDirAll (d / "target")
    IO.FS.writeFile (d / "target" / "app") "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", (d / "target" / "app").toString]

    let aliases := [("myrt", "nox_pypy/bin/python"), ("app", "target/app")]
    let venvResolved ← resolveRuntimeExeWithUv "myrt" aliases
    let appResolved ← resolveRuntimeExeWithUv "app" aliases
    -- Symlinked PyPy venv (including `/./` in path), copied PyPy venv, CPython venv with misleading home/label, and bare PATH cmd
    let symJit ← detectRuntimeIsJit none (some "myrt") (some "nox_pypy/bin/./python") d.toString
    let copyJit ← detectRuntimeIsJit none (some "x") (some "copy_pypy/bin/python") d.toString
    let cpyJit ← detectRuntimeIsJit none (some "pypy") (some "cpy_venv/bin/python") d.toString
    let overrideFalse ← detectRuntimeIsJit (some false) (some "myrt") (venvResolved.toOption.map Prod.fst) d.toString
    let overrideTrue ← detectRuntimeIsJit (some true) (some "x") (some "cpy_venv/bin/python") d.toString
    let barePyJit ← detectRuntimeIsJit none none (some "python3") d.toString
    -- pythonWorktreeEnv preserves user PYTHONPATH after worktree dirs and honors explicit empty PYTHONPATH
    let pyEnvExtra ← pythonWorktreeEnv d.toString d.toString (some "/extra/lib")
    let pyEnvEmpty ← pythonWorktreeEnv d.toString d.toString (some "")
    -- resolveWorktreeVenvArgv checks Python manifests/lockfiles before reusing `.nox/...` across commits
    let anchorDir := d / "anchor_nox"
    let wtMatch := d / "wt_match"
    let wtDrift := d / "wt_drift"
    IO.FS.createDirAll (anchorDir / ".nox" / "b" / "bin")
    IO.FS.createDirAll wtMatch
    IO.FS.createDirAll wtDrift
    IO.FS.writeFile (anchorDir / ".nox" / "b" / "pyvenv.cfg") "implementation = CPython\n"
    IO.FS.writeFile (anchorDir / ".nox" / "b" / "bin" / "python") "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", (anchorDir / ".nox" / "b" / "bin" / "python").toString]
    IO.FS.writeFile (anchorDir / "pyproject.toml") "[project]\nname = \"demo\"\ndependencies = [\"rpds==0.1\"]\n"
    IO.FS.writeFile (wtMatch / "pyproject.toml") "[project]\nname = \"demo\"\ndependencies = [\"rpds==0.1\"]\n"
    IO.FS.writeFile (wtDrift / "pyproject.toml") "[project]\nname = \"demo\"\ndependencies = [\"rpds==0.2\"]\n"
    let noxMatched ← Melpomene.Runtime.resolveWorktreeVenvArgv #[".nox/b/bin/python", "-V"] wtMatch.toString anchorDir.toString true
    let noxDrifted ← Melpomene.Runtime.resolveWorktreeVenvArgv #[".nox/b/bin/python", "-V"] wtDrift.toString anchorDir.toString true
    -- Subdirectory invocation still checks repo-root manifests (`wtRoot` vs `liveRoot`)
    let anchorSub := anchorDir / "benchmarks"
    let wtDriftSub := wtDrift / "benchmarks"
    IO.FS.createDirAll anchorSub
    IO.FS.createDirAll wtDriftSub
    let noxSubDrifted ← Melpomene.Runtime.resolveWorktreeVenvArgv #["../.nox/b/bin/python", "-V"]
      wtDriftSub.toString anchorSub.toString true wtDrift.toString anchorDir.toString
    check "resolveRuntimeExeWithUv, detectRuntimeIsJit, pythonWorktreeEnv, and resolveWorktreeVenvArgv lockfile gating (root & subdir) work"
      (venvResolved.toOption.map Prod.fst == some "nox_pypy/bin/python" && appResolved.toOption.map Prod.fst == some "target/app" &&
       symJit && copyJit && !cpyJit && !overrideFalse && overrideTrue && !barePyJit &&
       pyEnvExtra.any (fun (k, v) => k == "PYTHONPATH" && v.endsWith ":/extra/lib") &&
       pyEnvEmpty.any (fun (k, v) => k == "PYTHONPATH" && v == d.toString) &&
       noxMatched[0]! == (anchorDir / ".nox" / "b" / "bin" / "python").toString &&
       noxDrifted[0]! == ".nox/b/bin/python" &&
       noxSubDrifted[0]! == "../.nox/b/bin/python")
  if (← findInPath "python3").isSome then
    let cpyRes ← resolveRuntimeExeWithUv "cpython"
    check "resolveRuntimeExeWithUv maps bare 'cpython' alias to python3/python" cpyRes.toOption.isSome

    -- End-to-end mixed-language (Cargo.toml + pyproject.toml) detached-worktree verify isolation,
    -- {runtime} expansion in [[verify]], trimmed --runtime, VERIFY_FAILED exit 6, and --no-verify
    IO.FS.withTempDir fun rawDir => do
      let repoDir := (← IO.FS.realPath rawDir).toString
      let runGit (args : Array String) : IO String := do
        let r ← execTimed (#["git"] ++ args) repoDir 15000
        if !r.succeeded then throw <| IO.userError s!"git {args} failed: {r.errSummary}"
        return r.stdout.trimAscii.copy
      let _ ← runGit #["init", "--template="]
      let _ ← runGit #["config", "user.email", "test@mel.local"]
      let _ ← runGit #["config", "user.name", "Mel Test"]
      let _ ← runGit #["config", "commit.gpgsign", "false"]
      let _ ← runGit #["config", "core.hooksPath", "/dev/null"]
      IO.FS.writeFile ⟨s!"{repoDir}/Cargo.toml"⟩ "[package]\nname = \"mixed\"\n"
      IO.FS.writeFile ⟨s!"{repoDir}/pyproject.toml"⟩ "[project]\nname = \"mixed\"\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mymod.py"⟩ "VAL = 'v1'\n"
      IO.FS.writeFile ⟨s!"{repoDir}/melpomene.toml"⟩ (
        "build_cmd = false\n" ++
        "[runtimes]\n" ++
        "py_alias = \"python3\"\n" ++
        "[env]\n" ++
        "MEL_GLOBAL = \"g1\"\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"py\"\n" ++
        "command = \"{runtime} -c 'import os, mymod; assert os.environ[\\\"MEL_GLOBAL\\\"] == \\\"g1\\\" and os.environ[\\\"MEL_BENCH\\\"] == \\\"b1\\\"; print(len(mymod.VAL))'\"\n" ++
        "runtimes = [\"cpython\", \"py_alias\"]\n" ++
        "env = { MEL_BENCH = \"b1\" }\n" ++
        "[[verify]]\n" ++
        "name = \"check_v2\"\n" ++
        "command = \"{runtime} -c 'import os, mymod; assert \\\"MEL_TIMING_FD\\\" not in os.environ and os.environ[\\\"MEL_GLOBAL\\\"] == \\\"g1\\\" and os.environ[\\\"MEL_VER\\\"] == \\\"v1\\\" and mymod.VAL == \\\"v2\\\"'\"\n" ++
        "timeout_seconds = 30\n" ++
        "env = { MEL_VER = \"v1\" }\n")
      let _ ← runGit #["add", "."]
      let _ ← runGit #["commit", "-m", "v1"]
      let sha1 ← runGit #["rev-parse", "HEAD"]
      IO.FS.writeFile ⟨s!"{repoDir}/mymod.py"⟩ "VAL = 'v2'\n"
      let _ ← runGit #["add", "mymod.py"]
      let _ ← runGit #["commit", "-m", "v2"]
      let sha2 ← runGit #["rev-parse", "HEAD"]
      -- Dirty live working tree (same output length, wrong value) so any PYTHONPATH leak fails verify
      IO.FS.writeFile ⟨s!"{repoDir}/mymod.py"⟩ "VAL = 'v3'\n"
      let cfgPath := s!"{repoDir}/melpomene.toml"
      let rcDetached ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", sha2,
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcFailVerify ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--runtime", " python3 ", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcNoVerify ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--runtime", " python3 ", "--blocks", "4", "--min-win-blocks", "4", "--no-verify", "--json"
      ]
      let rcBadPlaceholder ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--cmd", "/bin/echo hi", "--runtime", "no_such_rt_999"
      ]
      -- Also test per-worktree .nox venv resolution with build_cmd set (PyO3-style) AND --no-share-caches blocking it
      let pyBin := (← findInPath "python3").getD "python3"
      IO.FS.createDirAll ⟨s!"{repoDir}/.nox/py/bin"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/.nox/py/pyvenv.cfg"⟩ "implementation = CPython\n"
      let _ ← execTimed #["ln", "-s", "--", pyBin, s!"{repoDir}/.nox/py/bin/python"]
      let noxCfg := s!"{repoDir}/nox_mel.toml"
      IO.FS.writeFile ⟨noxCfg⟩ (
        "build_cmd = \"/bin/sh -c 'test -z \\\"${MEL_TIMING_FD:-}\\\" && test \\\"$MEL_BUILD\\\" = ok'\"\n" ++
        "[runtimes]\n" ++
        "noxpy = \".nox/py/bin/python\"\n" ++
        "[env]\n" ++
        "MEL_BUILD = \"ok\"\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"nox\"\n" ++
        "command = \"{runtime} -c 'import mymod; print(len(mymod.VAL))'\"\n" ++
        "runtimes = [\"noxpy\"]\n")
      let rcNoxBuild ← Melpomene.Cli.runCli [
        "compare", "--config", noxCfg, "--base", sha1, "--cand", sha2,
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcNoxNoShare ← Melpomene.Cli.runCli [
        "compare", "--config", noxCfg, "--base", sha1, "--cand", sha2,
        "--no-share-caches", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let wtOut ← runGit #["worktree", "list", "--porcelain"]
      let wtCount := (wtOut.splitOn "\n").countP (·.startsWith "worktree ")
      -- Timing-mode parity & consistency across compare, probe, diagnose, and diagnose --scale
      let rcTimingMismatch ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--blocks", "4", "--min-win-blocks", "4", "--json",
        "--cmd-base", "/bin/sh -c 'printf \"READY\\n\" >&3; echo same'",
        "--cmd-cand", "/bin/sh -c 'echo same'"
      ]
      let rcTimingBoth ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--blocks", "4", "--min-win-blocks", "4", "--json",
        "--cmd-base", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'",
        "--cmd-cand", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'"
      ]
      -- Mid-run READY flip: candidate emits READY only on first invocation (warmup), then stops -> exit 5
      let flipFlag := s!"{repoDir}/flip_once"
      let rcTimingMidFlip ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--blocks", "4", "--min-win-blocks", "4", "--json",
        "--cmd-base", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'",
        "--cmd-cand", s!"/bin/sh -c 'if [ ! -f \"{flipFlag}\" ]; then touch \"{flipFlag}\"; printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; fi; echo same'"
      ]
      let rcProbeSteady ← Melpomene.Cli.runCli [
        "probe", "--reps", "2", "--profiler", "none", "--json",
        "--cmd-base", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'",
        "--cmd-cand", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'"
      ]
      let rcProbeMismatch ← Melpomene.Cli.runCli [
        "probe", "--reps", "1", "--profiler", "none", "--json",
        "--cmd-base", "/bin/sh -c 'printf \"READY\\n\" >&3; echo same'",
        "--cmd-cand", "/bin/sh -c 'echo same'"
      ]
      let diagFlip := s!"{repoDir}/diag_flip"
      let rcDiagSteady ← Melpomene.Cli.runCli [
        "diagnose", "--reps", "2", "--profiler", "none", "--json",
        "--cmd", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo same'"
      ]
      let rcDiagFlip ← Melpomene.Cli.runCli [
        "diagnose", "--reps", "2", "--profiler", "none", "--json",
        "--cmd", s!"/bin/sh -c 'if [ ! -f \"{diagFlip}\" ]; then touch \"{diagFlip}\"; printf \"READY\\n\" >&3; fi; echo same'"
      ]
      let scaleFlip := s!"{repoDir}/scale_flip"
      let rcScaleSteady ← Melpomene.Cli.runCli [
        "diagnose", "--scales", "10,20,40", "--json",
        "--cmd", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo {input}'"
      ]
      let rcScaleFlip ← Melpomene.Cli.runCli [
        "diagnose", "--scales", "10,20,40", "--json",
        "--cmd", s!"/bin/sh -c 'if [ ! -f \"{scaleFlip}\" ]; then touch \"{scaleFlip}\"; printf \"READY\\n\" >&3; fi; echo \{input}'"
      ]
      check "CLI compare isolates detached mixed-repo [[verify]] PYTHONPATH, expands {runtime}, forwards [env] to build_cmd, strips MEL_TIMING_FD from build_cmd/[[verify]], resolves .nox venvs when shareCaches=true (and blocks on --no-share-caches), enforces READY parity/consistency across compare/probe/diagnose/diagnose --scale, and exits 6 on VERIFY_FAILED"
        (rcDetached == 0 && rcFailVerify == 6 && rcNoVerify == 0 && rcBadPlaceholder == 1 &&
         rcNoxBuild == 0 && rcNoxNoShare == 1 && rcTimingMismatch == 5 && rcTimingBoth == 0 &&
         rcTimingMidFlip == 5 && rcProbeSteady == 0 && rcProbeMismatch == 5 &&
         rcDiagSteady == 0 && rcDiagFlip == 1 && rcScaleSteady == 0 && rcScaleFlip == 1 && wtCount == 1)


private def testStoreAndWorkflow : IO Unit := do
  -- 1. Baseline name validation & Store CRUD + diffBaselines (suite & single-command)
  check "Store.validateBaselineName accepts clean names and rejects path traversal, leading dot/dash, spaces, and >128 chars" (
    (validateBaselineName "0001_baseline").isOk &&
    (validateBaselineName "v1.2-rc_3").isOk &&
    !(validateBaselineName "").isOk &&
    !(validateBaselineName ".hidden").isOk &&
    !(validateBaselineName "-flag").isOk &&
    !(validateBaselineName "a..b").isOk &&
    !(validateBaselineName "a/b").isOk &&
    !(validateBaselineName "a b").isOk &&
    !(validateBaselineName (String.ofList (List.replicate 129 'a'))).isOk)

  IO.FS.withTempDir fun tmpDir => do
    let anchor := (← IO.FS.realPath tmpDir).toString
    let emptyList ← listBaselinesWithDiagnostics anchor
    let snapA : SavedBaseline := {
      name := "0001_base", createdEpochS := 1000, gitSha? := some "abcdef123456", gitDirty? := some false,
      os := "Darwin", arch := "arm64", benchmarkId? := some "suite", runtime? := some "cpython",
      suiteMode := true, wallNs := 3000000, peakMemBytes := 20000000,
      cases := #[
        { id := "g1[a]", group := "g1", iters := 10, perIterNs := 2000, medianPerIterNs? := some 2000, minPerIterNs? := some 1900, iqrPerIterNs? := some 50 },
        { id := "g2[b]", group := "g2", iters := 10, perIterNs := 4000, medianPerIterNs? := some 4000 },
        { id := "g2[zero]", group := "g2", iters := 10, perIterNs := 0, medianPerIterNs? := some 0 },
        { id := "g2[only_a]", group := "g2", iters := 10, perIterNs := 1000, medianPerIterNs? := some 1000 }
      ],
      skippedCases := #[("g3[fmt]", "g3", "requires format extra")]
    }
    let snapB : SavedBaseline := {
      name := "0002_fast", createdEpochS := 2000, gitSha? := some "999999888888", gitDirty? := some true,
      os := "Darwin", arch := "arm64", benchmarkId? := some "suite", runtime? := some "cpython",
      suiteMode := true, wallNs := 1500000, peakMemBytes := 21000000,
      cases := #[
        { id := "g1[a]", group := "g1", iters := 10, perIterNs := 1000, medianPerIterNs? := some 1000 },
        { id := "g2[b]", group := "g2", iters := 10, perIterNs := 2000, medianPerIterNs? := some 2000 },
        { id := "g2[zero]", group := "g2", iters := 10, perIterNs := 100, medianPerIterNs? := some 100 },
        { id := "g2[only_b]", group := "g2", iters := 10, perIterNs := 500, medianPerIterNs? := some 500 }
      ],
      skippedCases := #[("g3[fmt]", "g3", "requires format extra")]
    }
    let snapSingle : SavedBaseline := {
      name := "0003_single", createdEpochS := 3000, os := "Linux", arch := "x86_64",
      suiteMode := false, wallNs := 500000, medianWallNs? := some 500000, peakMemBytes := 10000000
    }
    let s1 ← saveBaseline anchor snapA false
    let sDup ← saveBaseline anchor snapA false
    let sOv ← saveBaseline anchor snapA true
    let s2 ← saveBaseline anchor snapB false
    let s3 ← saveBaseline anchor snapSingle false
    let loadedA ← loadBaseline anchor "0001_base"
    let listed ← listBaselinesWithDiagnostics anchor
    let diffOk := match diffBaselines snapA snapB none with
      | .ok r =>
        r.cases.size == 3 && r.geoCount == 2 && r.onlyInBase == #["g2[only_a]"] && r.onlyInCand == #["g2[only_b]"] &&
        r.warnings.any (·.contains "dirty") &&
        r.warnings.any (·.contains "suite case sets differ") &&
        (match r.overallGeoFactor with | some gm => Float.abs (gm - 2.0) < 1.0e-6 | none => false)
      | .error _ => false
    let diffFiltOk := match diffBaselines snapA snapB (some "g1") with
      | .ok r    => r.cases.size == 1 && r.cases[0]?.map (·.id) == some "g1[a]" && r.warnings.any (·.contains "filtered subset")
      | .error _ => false
    -- Workload identity & quality warnings: runtime_spec, filter, suite_args, parity, extra_info, iters, P-core share, IQR
    let snapIdA : SavedBaseline := {
      snapA with
      runtimeSpec? := some "uv:3.15", filter? := some "alpha", suiteArgs := #["--max-docs", "10"],
      pCoreShareBps? := some 9900,
      cases := #[{ id := "g1[a]", group := "g1", iters := 10, perIterNs := 2000,
                   medianPerIterNs? := some 2000, iqrPerIterNs? := some 50,
                   parity? := some "ok_1", extraInfo? := some "{\"n\":10}" }]
    }
    let snapIdB : SavedBaseline := {
      snapB with
      extras? := some #["format"], runtimeSpec? := some "uv:3.15+extras(format)", filter? := some "beta", suiteArgs := #["--max-docs", "0"],
      pCoreShareBps? := some 7500,
      cases := #[{ id := "g1[a]", group := "g1", iters := 100, perIterNs := 1000,
                   medianPerIterNs? := some 1000, iqrPerIterNs? := some 400,
                   parity? := some "ok_2", extraInfo? := some "{\"n\":0}" }]
    }
    let extrasRoundTripOk :=
      (parseSavedBaseline snapIdB.toJsonObj.pretty).toOption == some snapIdB &&
      (let snapAll := { snapSingle with allExtras? := some true }
       (parseSavedBaseline snapAll.toJsonObj.pretty).toOption == some snapAll) &&
      -- Zero-extra baselines (`none` vs `some #[]` vs `allExtras?=some false`) and reordered extras MUST NOT falsely warn!
      (match diffBaselines { snapSingle with extras? := none, allExtras? := some false }
                           { snapSingle with extras? := some #[] } none with
       | .ok r => !(r.warnings.any (·.contains "extras differ"))
       | .error _ => false) &&
      (match diffBaselines { snapSingle with extras? := some #["b", "a"] }
                           { snapSingle with extras? := some #["a", "b"] } none with
       | .ok r => !(r.warnings.any (·.contains "extras differ"))
       | .error _ => false)
    let idWarningsOk := extrasRoundTripOk && match diffBaselines snapIdA snapIdB none with
      | .ok r =>
        r.warnings.any (·.contains "extras differ") &&
        r.warnings.any (·.contains "runtime spec differs") &&
        r.warnings.any (·.contains "filter differs") &&
        r.warnings.any (·.contains "suite args differ") &&
        r.warnings.any (·.contains "E-core") &&
        r.warnings.any (·.contains "P-core share") &&
        r.warnings.any (·.contains "parity differs") &&
        r.warnings.any (·.contains "case metadata differs") &&
        r.warnings.any (·.contains "iters") &&
        r.warnings.any (·.contains "IQR >= 15%")
      | .error _ => false
    let singleIqrWarnOk := match diffBaselines
        { snapSingle with iqrWallNs? := some 150000, input? := some "100", timingMode? := some "wall" }
        { snapSingle with input? := some "200", cmd? := some "other", timingMode? := some "steady_state" } none with
      | .ok r =>
        r.warnings.any (fun w : String => w.contains "high timing variance") &&
        r.warnings.any (fun w : String => w.contains "input differs") &&
        r.warnings.any (fun w : String => w.contains "command differs") &&
        r.warnings.any (fun w : String => w.contains "timing mode differs")
      | .error _ => false
    -- Extended telemetry round-trip (instructions/cycles/user/sys/faults/ctx), legacy v1 parse, & invol-ctx skew warning
    let snapTelA : SavedBaseline := {
      snapSingle with
      userNs? := some 400000, sysNs? := some 50000,
      instructions? := some 5000000, cycles? := some 2500000, ipcX100? := some 200,
      minorFaults? := some 350, majorFaults? := some 0,
      volCtxSwitches? := some 12, involCtxSwitches? := some 8
    }
    let snapTelB : SavedBaseline := {
      snapTelA with
      name := "0004_tel_b", instructions? := some 4000000, cycles? := some 2000000,
      minorFaults? := some 300, involCtxSwitches? := some 180
    }
    let legacyV1Json := "{\"schema_version\":1,\"name\":\"legacy\",\"created_epoch_s\":1,\"os\":\"Linux\",\"arch\":\"x86_64\",\"suite_mode\":false,\"wall_ns\":1000,\"peak_mem_bytes\":2048}"
    let telStoreOk :=
      (parseSavedBaseline snapTelA.toJsonObj.pretty).toOption == some snapTelA &&
      (match parseSavedBaseline legacyV1Json with
       | .ok sb => sb.name == "legacy" && sb.instructions?.isNone && sb.minorFaults?.isNone && sb.involCtxSwitches?.isNone
       | .error _ => false) &&
      (match diffBaselines snapTelA snapTelB none with
       | .ok r => r.warnings.any (fun w : String => w.contains "involuntary context switches")
       | .error _ => false) &&
      (match diffBaselines snapTelA { snapTelA with name := "0005_sym", involCtxSwitches? := some 12 } none with
       | .ok r => !(r.warnings.any (fun w : String => w.contains "involuntary context switches"))
       | .error _ => false)
    let diffMixedFail := !(diffBaselines snapA snapSingle none).isOk
    let diffSingleFiltFail := !(diffBaselines snapSingle snapSingle (some "foo")).isOk
    let delOk ← deleteBaseline anchor "0003_single"
    let delMissing ← deleteBaseline anchor "0003_single"
    -- Strict JSON integrity checks: reject duplicate case IDs, iters=0, negative wall_ns, wrong types, renamed file
    let dupIdBad := !(parseSavedBaseline "{\"schema_version\":1,\"name\":\"x\",\"created_epoch_s\":1,\"suite_mode\":true,\"cases\":[{\"id\":\"a\",\"per_iter_ns\":1},{\"id\":\"a\",\"per_iter_ns\":2}]}").isOk
    let zeroItBad := !(parseSavedBaseline "{\"schema_version\":1,\"name\":\"x\",\"created_epoch_s\":1,\"suite_mode\":true,\"cases\":[{\"id\":\"a\",\"iters\":0,\"per_iter_ns\":1}]}").isOk
    let negWallBad := !(parseSavedBaseline "{\"schema_version\":1,\"name\":\"x\",\"created_epoch_s\":1,\"wall_ns\":-5}").isOk
    let badBool := !(parseSavedBaseline "{\"schema_version\":1,\"name\":\"x\",\"created_epoch_s\":1,\"suite_mode\":\"yes\"}").isOk
    IO.FS.writeFile (baselinesDir anchor / "renamed_bad.json") (snapA.toJsonObj.pretty ++ "\n")
    let renamedFail := !(← loadBaseline anchor "renamed_bad").isOk
    let listedWithRenamed ← listBaselinesWithDiagnostics anchor
    IO.FS.removeFile (baselinesDir anchor / "renamed_bad.json")
    -- Corrupt JSON file in .melpomene/baselines/ is skipped with a warning by listBaselinesWithDiagnostics (never aborts listing)
    let corruptPath := baselinesDir anchor / "zz_corrupt.json"
    IO.FS.writeFile corruptPath "{not valid json\n"
    let listedWithCorrupt ← listBaselinesWithDiagnostics anchor
    IO.FS.removeFile corruptPath
    let listSkipsCorruptOk :=
      (match listedWithRenamed with | .ok (arr, skipped) => arr.map SavedBaseline.name == #["0001_base", "0002_fast"] && skipped == #["renamed_bad.json"] | .error _ => false) &&
      (match listedWithCorrupt with
       | .ok (arr, skipped) => arr.map SavedBaseline.name == #["0001_base", "0002_fast"] && skipped == #["zz_corrupt.json"]
       | .error _ => false)
    -- Dangling symlink at `<name>.json` and symlinked `.melpomene/` directory are BOTH refused!
    let dangPath := baselinesDir anchor / "dang_sym.json"
    let _ ← execTimed #["ln", "-s", "--", "/tmp/no_such_mel_target_9999", dangPath.toString] "" 5000
    let dangPreFail := !(← checkSaveBaselinePrecondition anchor "dang_sym" true).isOk
    let dangSaveFail := !(← saveBaseline anchor { snapSingle with name := "dang_sym" } true).isOk
    let dangLoadFail := !(← loadBaseline anchor "dang_sym").isOk
    let dangDelFail := !(← deleteBaseline anchor "dang_sym").isOk
    IO.FS.removeFile dangPath
    let symAnchor := (← IO.FS.realPath tmpDir) / "sym_store_anchor"
    let symTarget := (← IO.FS.realPath tmpDir) / "sym_store_ext"
    IO.FS.createDirAll symAnchor
    IO.FS.createDirAll symTarget
    let _ ← execTimed #["ln", "-s", "--", symTarget.toString, (symAnchor / ".melpomene").toString] "" 5000
    let symDirSaveFail := !(← saveBaseline symAnchor.toString snapSingle true).isOk
    let symDirListFail := !(← listBaselinesWithDiagnostics symAnchor.toString).isOk
    check "Store CRUD, skipped reason round-trip, symlink/dangling-symlink guards, strict JSON validation, corrupt-file skip in listBaselinesWithDiagnostics, sorting, suite/single diffBaselines, and delete work cleanly" (
      emptyList.toOption == some (#[], #[]) && s1.isOk && !sDup.isOk && sOv.isOk && s2.isOk && s3.isOk &&
      loadedA.toOption == some snapA &&
      (match listed with | .ok (arr, skipped) => arr.map SavedBaseline.name == #["0001_base", "0002_fast", "0003_single"] && skipped.isEmpty | _ => false) &&
      diffOk && diffFiltOk && idWarningsOk && singleIqrWarnOk && telStoreOk && diffMixedFail && diffSingleFiltFail && delOk.isOk && !delMissing.isOk &&
      dupIdBad && zeroItBad && negWallBad && badBool && renamedFail && listSkipsCorruptOk &&
      dangPreFail && dangSaveFail && dangLoadFail && dangDelFail && symDirSaveFail && symDirListFail)

    -- 2. CLI integration: --base-runtime/--cand-runtime (wrapped {runtime} + verify, compare + probe +
    --    --smoke with seed_env=["PYTHONHASHSEED"] + --save single-round iters),
    --    -- <script_args> forwarding (b.args & sys.argv), and `mel store`!
    if let some pyBin ← findInPath "python3" then
      let pyAdapter ← adapterPath "python/mel_suite.py"
      let projDir := (← IO.FS.realPath tmpDir) / "s3_proj"
      IO.FS.createDirAll projDir
      let _ ← execTimed #["git", "init", "-q"] projDir.toString 10000
      let _ ← execTimed #["git", "config", "user.email", "t@example.com"] projDir.toString 5000
      let _ ← execTimed #["git", "config", "user.name", "Test"] projDir.toString 5000
      let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] projDir.toString 5000
      let benchScript := (projDir / "bench_s3.py").toString
      IO.FS.writeFile ⟨benchScript⟩ (
        "import os, sys\n" ++
        "def _parse_scale(args):\n" ++
        "    if '--scale' in args:\n" ++
        "        return int(args[args.index('--scale') + 1])\n" ++
        "    return 1\n" ++
        "def bench_s3(b):\n" ++
        "    assert b.args == sys.argv[1:], f'args mismatch: {b.args!r} != {sys.argv[1:]!r}'\n" ++
        "    sc = _parse_scale(b.args)\n" ++
        "    tag = os.environ.get('MEL_RT_TAG', 'ok')\n" ++
        "    # Hash-seed sensitive set iteration (enabled via --check-hash) verifies shared PYTHONHASHSEED in --smoke!\n" ++
        "    h_ord = (':' + ','.join(list({'alpha', 'beta', 'gamma', 'delta'}))) if '--check-hash' in b.args else ''\n" ++
        "    b.case('alpha', lambda: sum(range(1000 * sc)), expect=sum(range(1000 * sc)), parity=f'{tag}:{sc}{h_ord}', extra_info={'scale': sc}, iters=5, warmup=1)\n" ++
        "    b.case('beta', lambda: sum(range(800 * sc)), expect=sum(range(800 * sc)), iters=5, warmup=1)\n" ++
        "    if os.environ.get('MEL_NO_FMT') == '1':\n" ++
        "        b.skip('fmt_only', 'missing format extra')\n" ++
        "    else:\n" ++
        "        b.case('fmt_only', lambda: sum(range(600 * sc)), expect=sum(range(600 * sc)), iters=5, warmup=1)\n")
      let wrapA := (projDir / "rt_a.sh").toString
      let wrapB := (projDir / "rt_b.sh").toString
      let wrapDiv := (projDir / "rt_div.sh").toString
      let wrapNoFmt := (projDir / "rt_nofmt.sh").toString
      let verifySentinel := (projDir / "verify_ran.txt").toString
      IO.FS.writeFile ⟨wrapA⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨wrapB⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨wrapDiv⟩ s!"#!/bin/sh\nMEL_RT_TAG=div exec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨wrapNoFmt⟩ s!"#!/bin/sh\nMEL_NO_FMT=1 exec '{pyBin}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", wrapA, wrapB, wrapDiv, wrapNoFmt] "" 5000
      let cfgPath := (projDir / "melpomene.toml").toString
      IO.FS.writeFile ⟨cfgPath⟩ (
        "build_cmd = false\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[runtimes]\n" ++
        s!"rt_a = \"{wrapA}\"\n" ++
        s!"rt_b = \"{wrapB}\"\n" ++
        s!"rt_div = \"{wrapDiv}\"\n" ++
        s!"rt_nofmt = \"{wrapNoFmt}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"s3\"\n" ++
        s!"command = \"/usr/bin/env MEL_WRAP=1 \{runtime} '{pyAdapter}' \{repo_root}/bench_s3.py\"\n" ++
        "suite = true\n" ++
        "seed_env = [\"PYTHONHASHSEED\"]\n" ++
        "runtimes = [\"rt_a\", \"rt_b\"]\n" ++
        "[[verify]]\n" ++
        "name = \"v_rt\"\n" ++
        s!"command = \"\{runtime} -c 'open(\\\"{verifySentinel}\\\", \\\"w\\\").write(\\\"ran\\\")'\"\n")
      -- Note: NO git commit yet (unborn HEAD!) — proves `--base-runtime`/`--cand-runtime` requires zero git commits or worktrees!
      -- Diagnose --smoke + custom `-- --scale 4`
      let rcDiagSmoke ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--smoke", "--json", "--", "--scale", "4"
      ]
      -- Diagnose --save (multi-rep true median/min/IQR + suite_args/parity/extra_info) + collision guard + --overwrite
      let rcDiagSave ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "3", "--profiler", "none",
        "--save", "0001_diag", "--json", "--", "--scale", "2"
      ]
      let savedDiagMetaOk := match ← loadBaseline projDir.toString "0001_diag" with
        | .ok sb =>
          sb.suiteArgs == #["--scale", "2"] && sb.medianWallNs?.isSome &&
          sb.minWallNs?.isSome && sb.iqrWallNs?.isSome &&
          sb.cases.any fun c => c.id == "bench_s3[alpha]" && c.parity? == some "\"ok:2\"" && c.extraInfo?.isSome
        | .error _ => false
      let rcDiagSaveDup ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "1", "--profiler", "none",
        "--save", "0001_diag", "--json"
      ]
      let rcDiagSaveOv ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "1", "--profiler", "none",
        "--save", "0001_diag", "--overwrite", "--json", "--", "--scale", "2"
      ]
      -- Runtime-vs-runtime compare (--base-runtime/--cand-runtime): skips [[verify]] by default on unchanged code,
      -- runs [[verify]] when --verify is passed, and intersects explicit b.skip() cases without PARITY_MISMATCH!
      let rcRtSmokeOk ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
        "--smoke", "--json", "--", "--scale", "3", "--check-hash"
      ]
      let rcRtSmokeDiv ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_div",
        "--smoke", "--json", "--", "--scale", "3", "--check-hash"
      ]
      let rcRtSmokeSkipInt ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_nofmt",
        "--smoke", "--json", "--", "--scale", "2"
      ]
      -- Retry up to 4 times if a noisy shared CI VM transiently hits INCONCLUSIVE (differential_drift)
      -- and refuses saving 0002_cmp (drift-refusal behavior is tested deterministically in Section 3b below).
      let mut rcRtCompareSave : UInt32 := 1
      for _ in 0...<4 do
        rcRtCompareSave ← Melpomene.Cli.runCli [
          "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
          "--blocks", "16", "--min-win-blocks", "16", "--save", "0002_cmp", "--json", "--", "--scale", "2"
        ]
        if rcRtCompareSave != 0 || (← (projDir / ".melpomene" / "baselines" / "0002_cmp.json").pathExists) then
          break
      let verifySkippedByDefault := !(← System.FilePath.pathExists ⟨verifySentinel⟩)
      let rcRtCompareVerify ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
        "--verify", "--blocks", "4", "--min-win-blocks", "4", "--json", "--", "--scale", "2"
      ]
      let verifyRanWithFlag ← System.FilePath.pathExists ⟨verifySentinel⟩
      let rcRtCompareSkipInt ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_nofmt",
        "--blocks", "4", "--min-win-blocks", "4", "--json", "--", "--scale", "2"
      ]
      let rcRtProbeSkipInt ← Melpomene.Cli.runCli [
        "probe", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_nofmt",
        "--reps", "1", "--profiler", "none", "--json", "--", "--scale", "2"
      ]
      -- Same skip mismatch via --cmd-base/--cmd-cand still fails closed with exit 5 PARITY_MISMATCH
      let rcCmdSkipStillStrict ← Melpomene.Cli.runCli [
        "compare", "--suite", "--blocks", "4", "--min-win-blocks", "4", "--json",
        "--cmd-base", s!"{wrapA} '{pyAdapter}' {benchScript} -- --scale 2",
        "--cmd-cand", s!"{wrapNoFmt} '{pyAdapter}' {benchScript} -- --scale 2"
      ]
      let rcVerifyConflict ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b", "--verify", "--no-verify"
      ]
      -- Verify compare --save recorded single-round iters=5 (NOT wave-inflated iters=15) + suite_args + parity/extra_info!
      let savedCmpItersOk := match ← loadBaseline projDir.toString "0002_cmp" with
        | .ok sb =>
          sb.cases.size == 3 && sb.cases.all (·.iters == 5) &&
          sb.suiteArgs == #["--scale", "2"] && sb.verdict?.isSome &&
          sb.cases.any fun c => c.id == "bench_s3[alpha]" && c.parity? == some "\"ok:2\"" && c.extraInfo?.isSome
        | .error _ => false
      -- Verify compare --save --json writes ZERO stdout on save failure (save-before-stdout)
      -- AND refuses saving INCONCLUSIVE (differential_drift) baselines!
      let melBin := ".lake/build/bin/mel"
      let saveFailNoJson ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
            "--blocks", "4", "--min-win-blocks", "4", "--save", "0002_cmp", "--json"] "" 30000
          pure (r.exitCode == 1 && r.stdout.trimAscii.isEmpty)
        else pure false
      let driftCtr := (projDir / "drift_ctr.txt").toString
      let driftScript := (projDir / "drift_suite.py").toString
      IO.FS.writeFile ⟨driftScript⟩ (
        "import json, os, sys\n" ++
        "mode = sys.argv[1]\n" ++
        s!"ctr_p = {repr driftCtr}\n" ++
        "for line in sys.stdin:\n" ++
        "    req = json.loads(line)\n" ++
        "    if req['cmd'] == 'init':\n" ++
        "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'g[a]', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}]}), flush=True)\n" ++
        "    elif req['cmd'] == 'run':\n" ++
        "        ns = 100000\n" ++
        "        if mode == 'cand' and req.get('phase') == 'measure':\n" ++
        "            k = int(open(ctr_p).read()) if os.path.exists(ctr_p) else 0\n" ++
        "            open(ctr_p, 'w').write(str(k + 1))\n" ++
        "            ns = 100000 + k * 2000\n" ++
        "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
        "    elif req['cmd'] == 'quit':\n" ++
        "        break\n")
      let (rcDriftSave, driftJsonOk) ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "compare", "--config", cfgPath, "--suite", "--blocks", "8", "--min-win-blocks", "8",
            "--save", "0099_drifted", "--json",
            "--cmd-base", s!"{pyBin} {driftScript} base",
            "--cmd-cand", s!"{pyBin} {driftScript} cand"] "" 30000
          let jOk := match Lean.Json.parse r.stdout with
            | .ok j =>
              (j.getObjValAs? String "verdict").toOption == some "INCONCLUSIVE" &&
              (j.getObjValAs? String "reason").toOption == some "differential_drift" &&
              (j.getObjValAs? Bool "baseline_saved").toOption == some false &&
              (j.getObjValAs? String "baseline_save_refused_reason").isOk
            | .error _ => false
          pure (r.exitCode.toNat.toUInt32, jOk)
        else pure ((1 : UInt32), false)
      let driftedNotSaved := !(← (projDir / ".melpomene" / "baselines" / "0099_drifted.json").pathExists)
      -- Even when another case triggers REGRESSION, a drifted suite MUST NOT be saved by --save!
      let driftRegCtr := (projDir / "drift_reg_ctr.txt").toString
      let driftRegScript := (projDir / "drift_reg_suite.py").toString
      IO.FS.writeFile ⟨driftRegScript⟩ (
        "import json, os, sys\n" ++
        "mode = sys.argv[1]\n" ++
        s!"ctr_p = {repr driftRegCtr}\n" ++
        "for line in sys.stdin:\n" ++
        "    req = json.loads(line)\n" ++
        "    if req['cmd'] == 'init':\n" ++
        "        print(json.dumps({'protocol': 1, 'cases': [\n" ++
        "            {'id': 'g[reg]', 'iters': 10, 'warmup_iters': 0, 'rounds': 1},\n" ++
        "            {'id': 'g[drift]', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}\n" ++
        "        ]}), flush=True)\n" ++
        "    elif req['cmd'] == 'run':\n" ++
        "        if req['idx'] == 0:\n" ++
        "            ns = 100000 if mode == 'base' else 1000000\n" ++
        "        else:\n" ++
        "            ns = 100000\n" ++
        "            if mode == 'cand' and req.get('phase') == 'measure':\n" ++
        "                k = int(open(ctr_p).read()) if os.path.exists(ctr_p) else 0\n" ++
        "                open(ctr_p, 'w').write(str(k + 1))\n" ++
        "                ns = 100000 + k * 2500\n" ++
        "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
        "    elif req['cmd'] == 'quit':\n" ++
        "        break\n")
      let (rcDriftRegSave, driftRegJsonOk) ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "compare", "--config", cfgPath, "--suite", "--blocks", "8", "--min-win-blocks", "8",
            "--rope", "1", "--save", "0098_drifted_reg", "--json",
            "--cmd-base", s!"{pyBin} {driftRegScript} base",
            "--cmd-cand", s!"{pyBin} {driftRegScript} cand"] "" 30000
          let jOk := match Lean.Json.parse r.stdout with
            | .ok j =>
              (j.getObjValAs? String "verdict").toOption == some "REGRESSION" &&
              (j.getObjValAs? Bool "baseline_saved").toOption == some false &&
              (j.getObjValAs? String "baseline_save_refused_reason").isOk
            | .error _ => false
          pure (r.exitCode.toNat.toUInt32, jOk)
        else pure ((1 : UInt32), false)
      -- Positive `--save --json` check: diagnose --save --json emits baseline_saved = true + baseline_name + baseline_path
      let diagSaveJsonOk ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "diagnose", "--config", cfgPath, "--cmd", s!"{pyBin} -c 'print(1)'",
            "--reps", "1", "--profiler", "none", "--save", "0003_diag_json", "--json"] "" 30000
          let ok := match Lean.Json.parse r.stdout with
            | .ok j =>
              (j.getObjValAs? Bool "baseline_saved").toOption == some true &&
              (j.getObjValAs? String "baseline_name").toOption == some "0003_diag_json" &&
              (j.getObjValAs? String "baseline_path").isOk
            | .error _ => false
          pure (r.succeeded && ok)
        else pure false
      let driftedRegNotSaved := !(← (projDir / ".melpomene" / "baselines" / "0098_drifted_reg.json").pathExists)
      -- Probe --profiler python & --profiler auto with reps > 1 (wall < 400ms, taking captureLiveProfileMulti):
      -- when candidate rejects Tachyon (`profiling.sampling`), symmetric ITIMER_PROF fallback succeeds on BOTH!
      let noTachyonWrap := (projDir / "pypy3").toString
      IO.FS.writeFile ⟨noTachyonWrap⟩ (
        "#!/bin/sh\n" ++
        "for a in \"$@\"; do\n" ++
        "  if [ \"$a\" = \"profiling.sampling\" ]; then echo 'no tachyon' >&2; exit 1; fi\n" ++
        "done\n" ++
        s!"exec '{pyBin}' \"$@\"\n")
      let _ ← execTimed #["/bin/chmod", "+x", noTachyonWrap] "" 5000
      let burnScript := (projDir / "py_probe_burn.py").toString
      IO.FS.writeFile ⟨burnScript⟩ (
        "def hot_loop(n):\n" ++
        "    return sum(i * i for i in range(n))\n" ++
        "print(sum(hot_loop(6000) for _ in range(30)))\n")
      let rcProbePyFallback ← Melpomene.Cli.runCli [
        "probe", "--reps", "2", "--profiler", "python", "--json",
        "--owned-prefix", "py_probe_burn.py",
        "--cmd-base", s!"{pyBin} {burnScript}",
        "--cmd-cand", s!"{noTachyonWrap} {burnScript}"
      ]
      let (rcProbeAutoFallback, probeAutoProfOk) ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "probe", "--reps", "2", "--profiler", "auto", "--json",
            "--owned-prefix", "py_probe_burn.py",
            "--cmd-base", s!"{pyBin} {burnScript}",
            "--cmd-cand", s!"{noTachyonWrap} {burnScript}"] "" 30000
          let pOk := match Lean.Json.parse r.stdout with
            | .ok j => (j.getObjValAs? String "profiler").toOption == some "python"
            | .error _ => false
          pure (r.exitCode.toNat.toUInt32, pOk)
        else pure ((1 : UInt32), false)
      -- Intersected-out cases in mel probe --base-runtime / --cand-runtime MUST NOT be executed or profiled on candidate!
      IO.FS.createDirAll (projDir / "nofmt_bin")
      IO.FS.createDirAll (projDir / "full_bin")
      let pyNoFmtWrap := (projDir / "nofmt_bin" / "python3").toString
      let pyFullWrap := (projDir / "full_bin" / "python3").toString
      IO.FS.writeFile ⟨pyNoFmtWrap⟩ s!"#!/bin/sh\nMEL_NO_FMT=1 exec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨pyFullWrap⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", pyNoFmtWrap, pyFullWrap] "" 5000
      let skipProfScript := (projDir / "bench_skip_prof.py").toString
      IO.FS.writeFile ⟨skipProfScript⟩ (
        "import os\n" ++
        "def shared_hot():\n" ++
        "    return sum(i * i for i in range(15000))\n" ++
        "def extra_only_must_not_profile():\n" ++
        "    raise RuntimeError('intersected-out case ran during probe/profiling!')\n" ++
        "def bench_sp(b):\n" ++
        "    b.case('shared', shared_hot, expect=1124887502500, iters=5, warmup=1)\n" ++
        "    if os.environ.get('MEL_NO_FMT') == '1':\n" ++
        "        b.skip('fmt_only', 'missing format extra')\n" ++
        "    else:\n" ++
        "        b.case('fmt_only', extra_only_must_not_profile, expect=42, iters=5, warmup=1)\n")
      let skipProfCfg := (projDir / "skip_prof.toml").toString
      IO.FS.writeFile ⟨skipProfCfg⟩ (
        "build_cmd = false\n" ++
        "owned_prefixes = [\"bench_skip_prof.py\"]\n" ++
        "[runtimes]\n" ++
        s!"rt_nofmt = \"{pyNoFmtWrap}\"\n" ++
        s!"rt_full = \"{pyFullWrap}\"\n" ++
        "[[benchmarks]]\n" ++
        "id = \"sp\"\n" ++
        s!"command = \"\{runtime} '{pyAdapter}' {skipProfScript}\"\n" ++
        "suite = true\n")
      let probeAllowlistOk ←
        if ← isExecutable melBin then
          let r ← execTimed #[melBin, "probe", "--config", skipProfCfg,
            "--base-runtime", "rt_nofmt", "--cand-runtime", "rt_full",
            "--reps", "2", "--profiler", "python", "--json"] "" 30000
          let out := r.stdout
          if !r.succeeded then IO.eprintln s!"  probeAllowlist fail: {r.errSummary}"
          pure (r.succeeded && (out.splitOn "extra_only_must_not_profile").length == 1)
        else pure false
      -- PyPy warmup dual-threshold regression test (mock pypyjit):
      -- Case A (100us/call + early inner-loop compile at call #50) must NOT bail at 150ms (must reach >= 1055 calls);
      -- Case B (1.25ms/call, no inner-loop compile) must NOT hit the 1.21ms cliff (must reach >= 1055 calls).
      let mockPypyDir := projDir / "mock_pypy"
      IO.FS.createDirAll mockPypyDir
      IO.FS.writeFile (mockPypyDir / "pypyjit.py") (
        "defaults = {'threshold': 1039, 'function_threshold': 1619}\n" ++
        "_hook = None\n" ++
        "def set_compile_hook(fn, operations=False):\n" ++
        "    global _hook\n" ++
        "    _hook = fn\n" ++
        "def fire():\n" ++
        "    if _hook is not None:\n" ++
        "        _hook(None)\n")
      let pypyWarmScript := (projDir / "bench_pypy_warm.py").toString
      let pypyWarmLog := (projDir / "pypy_warm_counts.json").toString
      IO.FS.writeFile ⟨pypyWarmScript⟩ (
        "import json, time, pypyjit\n" ++
        "def _spin_ns(ns):\n" ++
        "    end = time.perf_counter_ns() + ns\n" ++
        "    while time.perf_counter_ns() < end:\n" ++
        "        pass\n" ++
        "def bench_pw(b):\n" ++
        "    ca = [0]; cb = [0]\n" ++
        "    def case_inner():\n" ++
        "        ca[0] += 1\n" ++
        "        _spin_ns(100_000)\n" ++
        "        if ca[0] == 50 or ca[0] == 1040:\n" ++
        "            pypyjit.fire()\n" ++
        "        return 1\n" ++
        "    def case_125ms():\n" ++
        "        cb[0] += 1\n" ++
        "        _spin_ns(1_250_000)\n" ++
        "        if cb[0] == 1040:\n" ++
        "            pypyjit.fire()\n" ++
        "        return 2\n" ++
        "    b.case('inner_early', case_inner, expect=1, iters=1)\n" ++
        "    b.case('slow_125ms', case_125ms, expect=2, iters=1)\n" ++
        "    import atexit\n" ++
        s!"    atexit.register(lambda: open({repr pypyWarmLog}, 'w').write(json.dumps(\{'a': ca[0], 'b': cb[0]})))\n")
      let pypyWarmOk ← do
        let wRes ← runSingleSuiteWorker #[pyBin, pyAdapter, pypyWarmScript] "" none
          #[("PYTHONPATH", mockPypyDir.toString), ("MEL_SUITE_JIT", "1")] 1 30000 true
        if !wRes.isOk then pure false
        else
          match ← (try pure (some (← IO.FS.readFile ⟨pypyWarmLog⟩)) catch _ => pure none) with
          | none => pure false
          | some raw =>
            match Lean.Json.parse raw with
            | .ok j =>
              let a := (j.getObjValAs? Nat "a").toOption.getD 0
              let b := (j.getObjValAs? Nat "b").toOption.getD 0
              pure (a >= 1650 && b >= 1055)
            | .error _ => pure false
      -- Medium-latency (4 ms/call) JIT warmup convergence, single-spike resilience on fast JIT cases,
      -- and case-major replay profiling order.
      let medJitLog := (projDir / "med_jit_count.txt").toString
      let spikeLog := (projDir / "spike_jit_count.txt").toString
      let medJitOk ← do
        -- 1. Case-major replay script order: 3 rounds of c_cold followed by 3 rounds of c_warm.
        let replay := buildProfileReplayScript #[
          { workerIdx := 0, id := "c_cold", iters := 2, warmIters := 1, maxIters := 10 },
          { workerIdx := 1, id := "c_warm", iters := 4, warmIters := 2, maxIters := 10 }
        ] none false true 42 3
        let rLines := (replay.splitOn "\n").filter (!·.isEmpty)
        let measIds := rLines.filterMap fun l =>
          match Lean.Json.parse l with
          | .ok j =>
            if (j.getObjValAs? String "cmd").toOption == some "run" &&
               (j.getObjValAs? String "phase").toOption == some "measure" then
              (j.getObjValAs? String "id").toOption
            else none
          | .error _ => none
        let replayOrderOk := measIds == ["c_cold", "c_cold", "c_cold", "c_warm", "c_warm", "c_warm"]
        -- 2. Real-time check on 4 ms/call sleep: converges well before 1700 ms (not exhausting 2000 ms cap).
        let medRealScript := (projDir / "bench_med_jit_real.py").toString
        IO.FS.writeFile ⟨medRealScript⟩ (
          "import json, sys, time\n" ++
          "calls = 0\n" ++
          "for raw in sys.stdin:\n" ++
          "    req = json.loads(raw)\n" ++
          "    cmd = req['cmd']\n" ++
          "    if cmd == 'init':\n" ++
          "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'med_real', 'iters': 1}], 'runtime': {'jit': True, 'jit_min_iters': 2000, 'jit_loop_iters': 1000}}), flush=True)\n" ++
          "    elif cmd == 'run':\n" ++
          "        n = req['iters']\n" ++
          "        if req.get('phase') == 'warm':\n" ++
          "            calls += n\n" ++
          "        t0 = time.perf_counter_ns()\n" ++
          "        target = t0 + n * 4_000_000\n" ++
          "        while time.perf_counter_ns() < target:\n" ++
          "            pass\n" ++
          "        print(json.dumps({'iters': n, 'total_ns': time.perf_counter_ns() - t0, 'parity': 'ok'}), flush=True)\n" ++
          "    elif cmd == 'quit':\n" ++
          s!"        open({repr medJitLog}, 'w').write(str(calls))\n" ++
          "        break\n")
        let tStart ← IO.monoNanosNow
        let wReal ← runSingleSuiteWorker #[pyBin, medRealScript] "" none
          #[("MEL_SUITE_JIT", "1")] 1 30000 true
        let tElapsed := (← IO.monoNanosNow) - tStart
        let warmCalls := (← (try pure (← IO.FS.readFile ⟨medJitLog⟩) catch _ => pure "0")).trimAscii.toNat?.getD 9999
        -- 3. Single transient wall-time stall (80 ms) on a fast JIT case must NOT poison `loopUnreachable`
        --    and exit before `jit_loop_iters` (1000).
        let spikeScript := (projDir / "bench_spike_jit.py").toString
        IO.FS.writeFile ⟨spikeScript⟩ (
          "import json, sys, time\n" ++
          "calls = 0\n" ++
          "warm_inv = 0\n" ++
          "for raw in sys.stdin:\n" ++
          "    req = json.loads(raw)\n" ++
          "    cmd = req['cmd']\n" ++
          "    if cmd == 'init':\n" ++
          "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'fast_spike', 'iters': 1, 'max_iters': 16}], 'runtime': {'jit': True, 'jit_min_iters': 2000, 'jit_loop_iters': 1000}}), flush=True)\n" ++
          "    elif cmd == 'run':\n" ++
          "        n = req['iters']\n" ++
          "        if req.get('phase') == 'warm':\n" ++
          "            warm_inv += 1\n" ++
          "            calls += n\n" ++
          "            if warm_inv == 6:\n" ++
          "                time.sleep(0.08)\n" ++
          "        print(json.dumps({'iters': n, 'total_ns': n * 400_000, 'parity': 'ok'}), flush=True)\n" ++
          "    elif cmd == 'quit':\n" ++
          s!"        open({repr spikeLog}, 'w').write(str(calls))\n" ++
          "        break\n")
        let wSpike ← runSingleSuiteWorker #[pyBin, spikeScript] "" none
          #[("MEL_SUITE_JIT", "1")] 1 30000 true
        let spikeCalls := (← (try pure (← IO.FS.readFile ⟨spikeLog⟩) catch _ => pure "0")).trimAscii.toNat?.getD 0
        pure (replayOrderOk && wReal.isOk && warmCalls >= 6 && warmCalls < 300 && tElapsed < 1_700_000_000 && wSpike.isOk && spikeCalls >= 1000)
      check "CLI Section 3d2: medium-latency (4 ms) JIT warmup converges before 2 s cap, transient stall resilient & replay case-major" medJitOk
      -- `mel store` list / show / diff / delete end-to-end + skipped_corrupt JSON + missing explicit --config error
      let rcStoreList ← Melpomene.Cli.runCli ["store", "--config", cfgPath, "--json"]
      let storeCorruptJsonOk ←
        if ← isExecutable melBin then
          let rBare ← execTimed #[melBin, "store", "--config", cfgPath, "--json"] "" 15000
          let bareOk := rBare.succeeded && match Lean.Json.parse rBare.stdout with
            | .ok j =>
              (j.getObjValAs? String "command").toOption == some "store" &&
              (j.getObjValAs? String "action").toOption == some "list"
            | .error _ => false
          let badJson := projDir / ".melpomene" / "baselines" / "zz_bad.json"
          IO.FS.writeFile badJson "{corrupt\n"
          let r ← try execTimed #[melBin, "store", "list", "--config", cfgPath, "--json"] "" 15000
                  finally (try IO.FS.removeFile badJson catch _ => pure ())
          let ok := match Lean.Json.parse r.stdout with
            | .ok j =>
              (j.getObjValAs? String "command").toOption == some "store" &&
              (j.getObjValAs? String "action").toOption == some "list" &&
              match j.getObjValAs? (Array String) "skipped_corrupt" with
              | .ok arr => arr == #["zz_bad.json"]
              | .error _ => false
            | .error _ => false
          pure (bareOk && r.succeeded && ok)
        else pure true
      let rcStoreBadCfg ← Melpomene.Cli.runCli ["store", "--config", s!"{projDir}/no_such.toml"]
      let rcStoreShow ← Melpomene.Cli.runCli ["store", "show", "--config", cfgPath, "0001_diag", "--json"]
      let rcStoreDiff ← Melpomene.Cli.runCli ["store", "diff", "--config", cfgPath, "0001_diag", "0002_cmp", "-v", "--json"]
      let (rcStoreDel, storeCrudJsonOk) ←
        if ← isExecutable melBin then
          let rShow ← execTimed #[melBin, "store", "show", "--config", cfgPath, "0001_diag", "--json"] "" 15000
          let showOk := rShow.succeeded && match Lean.Json.parse rShow.stdout with
            | .ok j =>
              (j.getObjValAs? String "command").toOption == some "store" &&
              (j.getObjValAs? String "action").toOption == some "show" &&
              match j.getObjVal? "baseline" with
              | .ok bj => (bj.getObjValAs? String "name").toOption == some "0001_diag"
              | .error _ => false
            | .error _ => false
          let rDiff ← execTimed #[melBin, "store", "diff", "--config", cfgPath, "0001_diag", "0002_cmp", "-v", "--json"] "" 15000
          let diffOk := rDiff.succeeded && match Lean.Json.parse rDiff.stdout with
            | .ok j =>
              (j.getObjValAs? String "command").toOption == some "store" &&
              (j.getObjValAs? String "action").toOption == some "diff" &&
              (j.getObjValAs? Bool "offline_snapshot_diff").toOption == some true
            | .error _ => false
          let rDel ← execTimed #[melBin, "store", "delete", "--config", cfgPath, "0001_diag", "--json"] "" 15000
          let delOk := rDel.succeeded && match Lean.Json.parse rDel.stdout with
            | .ok j =>
              (j.getObjValAs? String "command").toOption == some "store" &&
              (j.getObjValAs? String "action").toOption == some "delete" &&
              (j.getObjValAs? String "deleted").toOption == some "0001_diag"
            | .error _ => false
          pure (if rDel.succeeded then (0 : UInt32) else 1, showOk && diffOk && delOk)
        else
          let rc ← Melpomene.Cli.runCli ["store", "delete", "--config", cfgPath, "0001_diag", "--json"]
          pure (rc, true)
      let cmpSavedExists ← (projDir / ".melpomene" / "baselines" / "0002_cmp.json").pathExists
      let diagDeleted := !(← (projDir / ".melpomene" / "baselines" / "0001_diag.json").pathExists)
      -- Validation / error paths: partial runtime pair, conflict with --base/--runtime, `--` on store or non-{py_suite}
      let rcOneRt ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--base-runtime", "rt_a"]
      let rcRtConflict ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b", "--base", "HEAD"
      ]
      let rcBadPassStore ← Melpomene.Cli.runCli ["store", "--", "--scale", "2"]
      let rcBadPassPlain ← Melpomene.Cli.runCli ["diagnose", "--cmd", "/bin/echo hi", "--", "--scale", "2"]
      let rcBadSmokeNonSuite ← Melpomene.Cli.runCli ["diagnose", "--cmd", "/bin/echo hi", "--smoke"]
      check "CLI Section 3a: diagnose --smoke/--save/--overwrite & --base-runtime/--cand-runtime (skip-verify default, --verify opt-in, skip intersection)" (
        rcDiagSmoke == 0 && rcDiagSave == 0 && savedDiagMetaOk && rcDiagSaveDup == 1 && rcDiagSaveOv == 0 &&
        rcRtSmokeOk == 0 && rcRtSmokeDiv == 5 && rcRtSmokeSkipInt == 0 &&
        rcRtCompareSave == 0 && verifySkippedByDefault &&
        rcRtCompareVerify == 0 && verifyRanWithFlag &&
        rcRtCompareSkipInt == 0 && rcRtProbeSkipInt == 0 && rcCmdSkipStillStrict == 5 && rcVerifyConflict == 1 &&
        savedCmpItersOk && saveFailNoJson)
      check "CLI Section 3b: compare/diagnose --save --json reports baseline_saved & refuses drifted/drifted-regression suites" (
        rcDriftSave == 0 && driftJsonOk && driftedNotSaved &&
        rcDriftRegSave == 3 && driftRegJsonOk && driftedRegNotSaved && diagSaveJsonOk)
      check "CLI Section 3c: probe multi-rep python/auto ITIMER_PROF fallback & intersected-out allowlist" (
        rcProbePyFallback == 0 && rcProbeAutoFallback == 0 && probeAutoProfOk && probeAllowlistOk)
      check "CLI Section 3d: PyPy dual-threshold warmup (early inner-loop compile + 1.25ms/call cliff)" pypyWarmOk
      check "CLI Section 3e: mel store CRUD, skipped_corrupt JSON, and fail-closed flag validation" (
        rcStoreList == 0 && storeCorruptJsonOk && rcStoreBadCfg == 1 &&
        rcStoreShow == 0 && rcStoreDiff == 0 && rcStoreDel == 0 && storeCrudJsonOk &&
        cmpSavedExists && diagDeleted &&
        rcOneRt == 1 && rcRtConflict == 1 && rcBadPassStore == 1 && rcBadPassPlain == 1 && rcBadSmokeNonSuite == 1)


private def testOutputConventions : IO Unit := do
  let pyAdapter ← adapterPath "python/mel_suite.py"
  -- 0. Pure unit checks for Format/Scaling edge cases & boundaries
  let fmtBoundariesOk :=
    Melpomene.Format.divRound 5 2 == 3 && Melpomene.Format.divRound 4 2 == 2 &&
    Melpomene.Format.divRound 10 0 == 0 &&
    Melpomene.Format.plural 1 "case" "cases" == "case" &&
    Melpomene.Format.plural 0 "case" "cases" == "cases" &&
    Melpomene.Format.plural 2 "case" "cases" == "cases" &&
    Melpomene.Format.fmtDurationNs 999 == "999 ns" &&
    Melpomene.Format.fmtDurationNs 1000 == "1.00 us" &&
    Melpomene.Format.fmtDurationNs 999994 == "999.99 us" &&
    Melpomene.Format.fmtDurationNs 999995 == "1.00 ms" &&
    Melpomene.Format.fmtDurationNs 999994999 == "999.99 ms" &&
    Melpomene.Format.fmtDurationNs 999995000 == "1.00 s" &&
    Melpomene.Format.fmtBytes 1023 == "1023 B" &&
    Melpomene.Format.fmtBytes 1024 == "1.00 KiB" &&
    Melpomene.Format.fmtBytes 1048570 == "1023.99 KiB" &&
    Melpomene.Format.fmtBytes 1048571 == "1.00 MiB" &&
    Melpomene.Format.fmtBytes 1073741824 == "1.00 GiB" &&
    Melpomene.Format.fmtCountShort 999 == "999" &&
    Melpomene.Format.fmtCountShort 999995 == "1.00M" &&
    Melpomene.Format.fmtDeltaBps 0 == "0.00%" &&
    Melpomene.Format.fmtDeltaBps (-1822) == "-18.22%" &&
    Melpomene.Format.fmtDeltaBps 2500 == "+25.00%" &&
    Melpomene.Format.fmtPeakRssDelta 0 0 == "n/a" &&
    Melpomene.Format.fmtPeakRssDelta 1024 (-2000) == "-20.00%" &&
    Melpomene.Format.fmtTimeDeltaBps 0 0 0.0 == "n/a" &&
    Melpomene.Format.fmtTimeDeltaWithFactor 0 0 0.0 == "n/a" &&
    Melpomene.Format.fmtTimeDeltaWithFactor 100 (-10000) 0.0 == "-100.00%" &&
    Melpomene.Format.fmtTimeDeltaWithFactor 0 (-6000) 2.5 == "-60.00%, 2.50x faster" &&
    Melpomene.Format.fmtFactor 0.0 == "n/a" &&
    Melpomene.Format.fmtFactor 1.004 == "1.00x" &&
    Melpomene.Format.fmtFactor 0.996 == "1.00x" &&
    Melpomene.Format.fmtFactor 1.22 == "1.22x faster" &&
    Melpomene.Format.fmtFactor 0.8 == "1.25x slower" &&
    Melpomene.Format.fmtDeltaRange 0.0 2.0 == "[range: n/a]" &&
    Melpomene.Format.fmtDeltaRange (0.0 / 0.0) 2.0 == "[range: n/a]" &&
    Melpomene.Format.fmtDeltaRange (1.0 / 0.0) 2.0 == "[range: n/a]" &&
    Melpomene.Format.fmtDeltaRange 0.8 2.0 == "[range: -50.00% .. +25.00%]" &&
    -- Amdahl ceiling dedup on formatted-string equality (even when exact Rats differ slightly!)
    Melpomene.Format.fmtAmdahlSummary (.bound (mkRat 1411 1000)) (.bound (mkRat 1419 1000)) false == "max speedup <= 1.42x" &&
    Melpomene.Format.fmtAmdahlSummary (.unavailable "no wall") (.bound (mkRat 2 1)) true == "max on-CPU speedup <= 2.00x" &&
    Melpomene.Format.fmtCeil .unbounded == "unbounded" &&
    Melpomene.Format.fmtCeil (.unavailable "multi-threaded") == "n/a: multi-threaded" &&
    -- formatCellLabel merges extras cleanly into existing [...] instead of ][...]
    Melpomene.Format.formatCellLabel (some "parse[n=10]") (some "cpython") (some { extras := ["fmt"] }) == some "parse[n=10,extras=fmt]@cpython" &&
    Melpomene.Format.formatCellLabel (some "parse[extras=fmt]") (some "cpython") (some { extras := ["fmt"] }) == some "parse[extras=fmt]@cpython" &&
    Melpomene.Format.formatCellLabel (some "parse") (some "cpython") (some { extras := ["fmt"] }) == some "parse[extras=fmt]@cpython" &&
    -- verdictReason? covers provisionalWin, memRegression (no redundant '+'), and all fmtVerdictReason / ScalingClass variants
    Melpomene.Format.verdictReason? .provisionalWin true == some "below_layout_floor" &&
    Melpomene.Format.verdictReason? (.memRegression 2850) false == some "peak RSS increased by 28.50%" &&
    Melpomene.Format.verdictReason? (.memRegression 2850) true == some "max peak RSS increased by 28.50%" &&
    Melpomene.Format.fmtVerdictReason "below_layout_floor" 300 == "below 3.00% layout floor" &&
    Melpomene.Format.fmtVerdictReason "below_layout_floor" 0 == "below layout floor" &&
    Melpomene.Format.fmtVerdictReason "underpowered" == "underpowered; try increasing --blocks" &&
    Melpomene.Format.fmtVerdictReason "differential_drift" == "differential drift detected, rho > 0.45" &&
    Melpomene.Format.fmtVerdictReason "insufficient_df_eff" == "insufficient effective df < 3" &&
    Melpomene.Format.fmtVerdictReason "e_core_skew" == "asymmetric Apple Silicon E-core scheduling" &&
    Melpomene.Format.fmtVerdictReason "suspected_case_regression" == "suspected per-case regression" &&
    Melpomene.Format.fmtVerdictReason "mixed_shifts" == "mixed shifts: case win offset by aggregate slowdown" &&
    Melpomene.Format.fmtVerdictReason "insufficient_samples" == "insufficient samples" &&
    Melpomene.Format.fmtVerdictReason "empty_suite" == "empty suite" &&
    Melpomene.Scaling.ScalingClass.flatOrNoise.jsonName == "flat_or_noise" &&
    Melpomene.Scaling.ScalingClass.sublinear.jsonName == "sublinear" &&
    Melpomene.Scaling.ScalingClass.linear.jsonName == "linear" &&
    Melpomene.Scaling.ScalingClass.logLinear.jsonName == "n_log_n" &&
    (Melpomene.Scaling.ScalingClass.mixedQuadratic 2500).jsonName == "quadratic_mixed" &&
    (Melpomene.Scaling.ScalingClass.superlinear 8500).jsonName == "superlinear" &&
    Melpomene.Scaling.ScalingClass.exponential.jsonName == "exponential" &&
    Melpomene.Scaling.ScalingClass.insufficientData.jsonName == "insufficient_data" &&
    (Melpomene.Scaling.ScalingClass.mixedQuadratic 2500).toString == "mixed linear + quadratic (25.00% quadratic at N_max)"
  check "Format & Scaling boundary unit tests (divRound, carry, zero-n/a, Amdahl dedup, cell labels, verdictReason?)" fmtBoundariesOk

  -- Multi-cell group derivation, factor geomean, rollups, and JSON fields
  let grpDeriveOk :=
    Melpomene.Format.deriveBenchGroup "check_st[input=cslib]@rpylean" == "check_st" &&
    Melpomene.Format.deriveBenchGroup "validate[extras=a,b]@cpython" == "validate" &&
    Melpomene.Format.deriveBenchGroup "foo@bar" == "foo" &&
    Melpomene.Format.deriveBenchGroup "plain" == "plain" &&
    Melpomene.Format.deriveBenchGroup "check_st[input=cslib]" == "check_st" &&
    Melpomene.Format.deriveBenchGroup "pkg@v2@rpylean" == "pkg@v2" &&
    Melpomene.Format.deriveBenchGroup "pkg@v2[input=a]@rpylean" == "pkg@v2" &&
    Melpomene.Format.deriveBenchGroup "pkg@v2[input=a]" == "pkg@v2"
  let gmFactorsOk :=
    (Melpomene.Format.geoMeanFactors []).isNone &&
    (Melpomene.Format.geoMeanFactors [0.0, -1.0, 0.0 / 0.0, 1.0 / 0.0]).isNone &&
    Melpomene.Format.geoMeanFactors [2.5] == some 2.5 &&
    (match Melpomene.Format.geoMeanFactors [1.0, 4.0] with
     | some gm => Float.abs (gm - 2.0) < 1.0e-9
     | none    => false) &&
    (match Melpomene.Format.geoMeanFactors [0.0, 1.0, 4.0, -2.0] with
     | some gm => Float.abs (gm - 2.0) < 1.0e-9
     | none    => false)
  let homRows : Array MultiCellSummaryRow := #[
    { label := "alpha[input=a]@rt", group := "alpha", metric := .wall, basePrimary := 100, candPrimary := 100, factor := 1.0 },
    { label := "alpha[input=b]@rt", group := "alpha", metric := .wall, basePrimary := 400, candPrimary := 100, factor := 4.0 },
    { label := "beta[input=c]@rt",  group := "beta",  metric := .wall, basePrimary := 100, candPrimary := 200, factor := 0.5 }
  ]
  let homRoll := computeMultiCellRollups homRows
  let homJson := Lean.Json.mkObj (multiCellRollupJsonFields homRows)
  let homOk :=
    homRoll.groups.size == 2 &&
    homRoll.groups[0]!.group == "alpha" &&
    homRoll.groups[0]!.metric == .wall &&
    homRoll.groups[0]!.summary.count == 2 &&
    Float.abs (homRoll.groups[0]!.summary.geoMeanFactor - 2.0) < 1.0e-9 &&
    homRoll.groups[0]!.summary.minFactor == 1.0 &&
    homRoll.groups[0]!.summary.maxFactor == 4.0 &&
    homRoll.groups[1]!.group == "beta" &&
    homRoll.groups[1]!.summary.count == 1 &&
    homRoll.groups[1]!.summary.geoMeanFactor == 0.5 &&
    (match homRoll.overall? with
     | some (m, cnt, gm, lo, hi) =>
       m == .wall && cnt == 3 && Float.abs (gm - Float.pow 2.0 (1.0 / 3.0)) < 1.0e-9 && lo == 0.5 && hi == 4.0
     | none => false) &&
    (homJson.getObjValAs? String "overall_geo_mean_metric").toOption == some "wall" &&
    (homJson.getObjValAs? Float "overall_geo_mean_factor").isOk &&
    (homJson.getObjValAs? Int "overall_geo_mean_delta_bps").isOk &&
    (match homJson.getObjVal? "groups" with | .ok (Lean.Json.arr arr) => arr.size == 2 | _ => false)
  let mixRows : Array MultiCellSummaryRow := #[
    { label := "check_st[input=a]", group := "check_st", metric := .instructions, basePrimary := 200, candPrimary := 100, factor := 2.0 },
    { label := "check_par[input=a]", group := "check_parallel", metric := .wall, basePrimary := 400, candPrimary := 100, factor := 4.0 }
  ]
  let mixRoll := computeMultiCellRollups mixRows
  let mixJson := Lean.Json.mkObj (multiCellRollupJsonFields mixRows)
  let mixOk :=
    mixRoll.overall?.isNone &&
    mixRoll.groups.size == 2 &&
    mixRoll.groups[0]!.group == "check_parallel" && mixRoll.groups[0]!.metric == .wall &&
    mixRoll.groups[1]!.group == "check_st" && mixRoll.groups[1]!.metric == .instructions &&
    !(mixJson.getObjVal? "overall_geo_mean_factor").isOk &&
    (match mixJson.getObjVal? "groups" with | .ok (Lean.Json.arr arr) => arr.size == 2 | _ => false)
  let paritySkipRows : Array MultiCellSummaryRow := #[
    { label := "g1[a]", group := "g1", metric := .wall, basePrimary := 200, candPrimary := 100, factor := 2.0 },
    { label := "g1[b]", group := "g1", metric := .wall, basePrimary := 800, candPrimary := 100, factor := 8.0 },
    { label := "bad[x]", group := "bad", metric := .instructions, parityMismatch := true, factor := 99.0 }
  ]
  let parityRoll := computeMultiCellRollups paritySkipRows
  let paritySkipOk :=
    parityRoll.groups.size == 1 &&
    parityRoll.groups[0]!.group == "g1" &&
    parityRoll.groups[0]!.summary.count == 2 &&
    Float.abs (parityRoll.groups[0]!.summary.geoMeanFactor - 4.0) < 1.0e-9 &&
    (match parityRoll.overall? with
     | some (m, cnt, gm, _, _) => m == .wall && cnt == 2 && Float.abs (gm - 4.0) < 1.0e-9
     | none => false)
  let oneValidOneParityRows : Array MultiCellSummaryRow := #[
    { label := "g1[a]", group := "g1", metric := .wall, basePrimary := 200, candPrimary := 100, factor := 2.0 },
    { label := "bad[x]", group := "bad", metric := .wall, parityMismatch := true, factor := 99.0 }
  ]
  let oneValidRoll := computeMultiCellRollups oneValidOneParityRows
  let oneValidJson := Lean.Json.mkObj (multiCellRollupJsonFields oneValidOneParityRows)
  let oneValidParityJsonOk :=
    oneValidRoll.overall?.isNone &&
    oneValidRoll.groups.size == 1 &&
    !(oneValidJson.getObjVal? "overall_geo_mean_factor").isOk &&
    (match oneValidJson.getObjVal? "groups" with
     | .ok (Lean.Json.arr arr) =>
       arr.size == 1 &&
       (arr[0]!.getObjValAs? String "group").toOption == some "g1" &&
       (arr[0]!.getObjValAs? String "metric").toOption == some "wall" &&
       (arr[0]!.getObjValAs? Nat "count").toOption == some 1 &&
       (arr[0]!.getObjValAs? Float "geo_mean_factor").toOption == some 2.0
     | _ => false)
  let emptyRoll := computeMultiCellRollups #[]
  let singleRow : Array MultiCellSummaryRow := #[
    { label := "solo", group := "solo", metric := .wall, basePrimary := 200, candPrimary := 100, factor := 2.0 }
  ]
  let singleRoll := computeMultiCellRollups singleRow
  let emptySingleOk :=
    emptyRoll.overall?.isNone && emptyRoll.groups.isEmpty && (multiCellRollupJsonFields #[]).isEmpty &&
    singleRoll.overall?.isNone && singleRoll.groups.size == 1 && (multiCellRollupJsonFields singleRow).isEmpty
  check "Format.deriveBenchGroup, geoMeanFactors, computeMultiCellRollups, and multiCellRollupJsonFields handle homogeneous, mixed-metric, parityMismatch, single-group/no-overall JSON parity, empty, and single-row inputs"
    (grpDeriveOk && gmFactorsOk && homOk && mixOk && paritySkipOk && oneValidParityJsonOk && emptySingleOk)

  let melBin := ".lake/build/bin/mel"
  if !(← isExecutable melBin) then
    throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"
  let some pyBin ← findInPath "python3" | return
  IO.FS.withTempDir fun dir => do
    -- 1. Single-benchmark compare (text + JSON, symmetric pre-READY CPU warmup so macOS keeps both
    --    sides on P-cores + deterministic alternating jitter so lag-1 rho clamps to 0.0):
    let spinScript := (dir / "single.py").toString
    let togBase := (dir / "tog_base.txt").toString
    let togCand := (dir / "tog_cand.txt").toString
    IO.FS.writeFile ⟨spinScript⟩ (
      "import os, sys, time\n" ++
      "ms = float(sys.argv[1])\n" ++
      "tog_path = sys.argv[2]\n" ++
      "n = int(open(tog_path).read().strip()) if os.path.exists(tog_path) else 0\n" ++
      "open(tog_path, 'w').write(str(n + 1))\n" ++
      "jitter = 400_000 if (tog_path.endswith('base.txt') and n % 2 == 0) else 0\n" ++
      "w_end = time.perf_counter_ns() + 8_000_000\n" ++
      "while time.perf_counter_ns() < w_end: pass\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "end = time.perf_counter_ns() + int(ms * 1_000_000) + jitter\n" ++
      "while time.perf_counter_ns() < end: pass\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
      "print('ok')\n")
    let rCmpTxt ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "16",
      "--rope", "1", "--layout-floor", "0",
      "--cmd-base", s!"{pyBin} {spinScript} 16 {togBase}",
      "--cmd-cand", s!"{pyBin} {spinScript} 4 {togCand}"] "" 30000
    let rCmpJson ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "16",
      "--rope", "1", "--layout-floor", "0", "--json",
      "--cmd-base", s!"{pyBin} {spinScript} 16 {togBase}",
      "--cmd-cand", s!"{pyBin} {spinScript} 4 {togCand}"] "" 30000
    let cmpTxtOk :=
      rCmpTxt.succeeded &&
      rCmpTxt.stdout.contains "Verdict: DOMINANT_WIN" &&
      rCmpTxt.stdout.contains "Steady-state (mean):" &&
      rCmpTxt.stdout.contains "Startup (median):" &&
      rCmpTxt.stdout.contains "x faster" &&
      rCmpTxt.stdout.contains "(-" &&
      rCmpTxt.stdout.contains "95% CI [-" &&
      rCmpTxt.stdout.contains "Peak RSS:" &&
      (rCmpTxt.stdout.contains "MiB" || rCmpTxt.stdout.contains "KiB") &&
      !rCmpTxt.stdout.contains "1 looks"
    let cmpJsonOk :=
      rCmpJson.succeeded &&
      !rCmpJson.stdout.contains "\"speedup_bps\"" &&
      !rCmpJson.stdout.contains "\"speedup_ci_low_bps\"" &&
      match Lean.Json.parse rCmpJson.stdout with
      | .ok j =>
        let d := (j.getObjValAs? Int "delta_bps").toOption.getD 0
        let lo := (j.getObjValAs? Int "delta_ci_low_bps").toOption.getD 0
        let hi := (j.getObjValAs? Int "delta_ci_high_bps").toOption.getD 0
        let fac := (j.getObjValAs? Float "factor").toOption.getD 0.0
        let memB := (j.getObjValAs? Nat "base_peak_mem_bytes").toOption.getD 0
        (j.getObjValAs? String "verdict").toOption == some "DOMINANT_WIN" &&
        d < -5000 && lo <= hi && hi < 0 && fac > 2.0 && memB > 0
      | .error _ => false
    -- Also test REGRESSION (exit 3) and MEMORY_REGRESSION (exit 4, no redundant '+')
    let rCmpReg ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "16",
      "--rope", "1", "--layout-floor", "0",
      "--cmd-base", s!"{pyBin} {spinScript} 4 {togBase}",
      "--cmd-cand", s!"{pyBin} {spinScript} 16 {togCand}"] "" 30000
    let cmpRegOk :=
      rCmpReg.exitCode == 3 &&
      rCmpReg.stdout.contains "Verdict: REGRESSION" &&
      rCmpReg.stdout.contains "x slower" &&
      rCmpReg.stdout.contains "(+"
    let memScript := (dir / "mem.py").toString
    IO.FS.writeFile ⟨memScript⟩ (
      "import os, sys, time\n" ++
      "mb = int(sys.argv[1])\n" ++
      "buf = bytearray(mb * 1024 * 1024)\n" ++
      "for i in range(0, len(buf), 4096): buf[i] = 1\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "end = time.perf_counter_ns() + 2_000_000\n" ++
      "while time.perf_counter_ns() < end: pass\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
      "print('ok')\n")
    let rCmpMem ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "16",
      "--rope", "50", "--layout-floor", "0",
      "--cmd-base", s!"{pyBin} {memScript} 1",
      "--cmd-cand", s!"{pyBin} {memScript} 40"] "" 30000
    let cmpMemOk :=
      rCmpMem.exitCode == 4 &&
      rCmpMem.stdout.contains "Verdict: MEMORY_REGRESSION (peak RSS increased by " &&
      !rCmpMem.stdout.contains "increased by +"
    -- 2. Suite compare early-stop (16 of 32 blocks) + -v:
    --    - Long group name preserves `(n=1):`
    --    - Early-stop note emitted ONCE unconditionally
    --    - `Top >=5% shifts` shows `base -> cand/iter` and negative delta
    --    - `Drifted / low-df cases` are NOT duplicated in `Uncertified >=5% shifts`
    --    - `probe -v` omits duplicate `Med(B/C)`, shows `Factor`, and `probe --json` includes `"factor"`
    --    - `n = 1` suite skips redundant 1-row `-v` table in `probe`
    let suiteScript := (dir / "suite.py").toString
    IO.FS.writeFile ⟨suiteScript⟩ (
      "import json, sys\n" ++
      "mode = sys.argv[1]\n" ++
      "b_ns = 10000000 if mode == 'base' else 5000000\n" ++
      "c_ns = 8000000 if mode == 'base' else 6000000\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [\n" ++
      "            {'id': 'very_long_group_name_exceeding_28_chars[very_long_benchmark_case_name_that_exceeds_forty_columns_easily]', 'group': 'very_long_group_name_exceeding_28_chars', 'iters': 10, 'warmup_iters': 0, 'rounds': 1},\n" ++
      "            {'id': 'grp2[beta]', 'group': 'grp2', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}\n" ++
      "        ]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        ns = b_ns if req['idx'] == 0 else c_ns\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let rSuiteEarly ← execTimed #[melBin, "compare", "--suite", "--blocks", "32", "--min-win-blocks", "16",
      "--rope", "1", "--layout-floor", "0", "-v",
      "--cmd-base", s!"{pyBin} {suiteScript} base",
      "--cmd-cand", s!"{pyBin} {suiteScript} cand"] "" 30000
    let earlyNoteCount := (rSuiteEarly.stdout.splitOn "stopped early on aggregate win").length - 1
    let suiteEarlyOk :=
      rSuiteEarly.succeeded &&
      earlyNoteCount == 1 &&
      rSuiteEarly.stdout.contains "Suite aggregate (n=2, tested): -" &&
      rSuiteEarly.stdout.contains "Suite geomean (n=2): -" &&
      rSuiteEarly.stdout.contains "very_long_group_name_exce... (n=1):" &&
      rSuiteEarly.stdout.contains "Note: stopped early on aggregate win (per-case win tests skipped)" &&
      rSuiteEarly.stdout.contains "Top >=5% shifts (2):" &&
      rSuiteEarly.stdout.contains "1.00 ms -> 500.00 us/iter (-50.00%, 2.00x faster)" &&
      rSuiteEarly.stdout.contains "800.00 us -> 600.00 us/iter (-25.00%, 1.33x faster)" &&
      rSuiteEarly.stdout.contains "All active cases (2, per-iter means):" &&
      rSuiteEarly.stdout.contains "..." &&
      rSuiteEarly.stdout.contains "Factor" &&
      rSuiteEarly.stdout.contains "Med(B/C)" &&
      !rSuiteEarly.stdout.contains "0.50x ("
    -- Drifted suite case must appear in `Drifted / low-df cases` and NOT in `Uncertified >=5% shifts`
    let driftStateFile := (dir / "drift_cnt.txt").toString
    let driftSuiteScript := (dir / "drift_suite.py").toString
    IO.FS.writeFile ⟨driftSuiteScript⟩ (
      "import json, os, sys\n" ++
      "mode = sys.argv[1]\n" ++
      "st = sys.argv[2]\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [\n" ++
      "            {'id': 'g[clean]', 'group': 'g', 'iters': 10, 'warmup_iters': 0, 'rounds': 1},\n" ++
      "            {'id': 'g[drifty]', 'group': 'g', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}\n" ++
      "        ]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        if req['idx'] == 0:\n" ++
      "            ns = 10000000\n" ++
      "        else:\n" ++
      "            n = 0\n" ++
      "            if mode == 'cand' and req.get('phase') == 'measure':\n" ++
      "                if os.path.exists(st): n = int(open(st).read().strip() or '0')\n" ++
      "                open(st, 'w').write(str(n + 1))\n" ++
      "            ns = 10000000 if mode == 'base' else (10000000 + n * 400000)\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let rSuiteDrift ← execTimed #[melBin, "compare", "--suite", "--blocks", "16", "--min-win-blocks", "16",
      "--rope", "1", "--layout-floor", "0",
      "--cmd-base", s!"{pyBin} {driftSuiteScript} base {driftStateFile}",
      "--cmd-cand", s!"{pyBin} {driftSuiteScript} cand {driftStateFile}"] "" 30000
    let suiteDriftOk :=
      rSuiteDrift.succeeded &&
      rSuiteDrift.stdout.contains "Verdict: INCONCLUSIVE (differential drift detected" &&
      rSuiteDrift.stdout.contains "Drifted / low-df cases (1):" &&
      rSuiteDrift.stdout.contains "g[drifty]:" &&
      !rSuiteDrift.stdout.contains "Uncertified >=5% shifts"
    let rProbeSuite ← execTimed #[melBin, "probe", "--suite", "--reps", "1", "--profiler", "none", "-v",
      "--cmd-base", s!"{pyBin} {suiteScript} base",
      "--cmd-cand", s!"{pyBin} {suiteScript} cand"] "" 30000
    let rProbeSuiteJson ← execTimed #[melBin, "probe", "--suite", "--reps", "1", "--profiler", "none", "--json",
      "--cmd-base", s!"{pyBin} {suiteScript} base",
      "--cmd-cand", s!"{pyBin} {suiteScript} cand"] "" 30000
    let singleCaseSuite := (dir / "suite1.py").toString
    IO.FS.writeFile ⟨singleCaseSuite⟩ (
      "import json, sys\n" ++
      "ns = 10000000 if sys.argv[1] == 'base' else 5000000\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'g[only]', 'group': 'g', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let rProbeSuite1 ← execTimed #[melBin, "probe", "--suite", "--reps", "1", "--profiler", "none", "-v",
      "--cmd-base", s!"{pyBin} {singleCaseSuite} base",
      "--cmd-cand", s!"{pyBin} {singleCaseSuite} cand"] "" 30000
    let probeSuiteOk :=
      rProbeSuite.succeeded &&
      rProbeSuite.stdout.contains "Largest shifts (top 2 of 2 >=3%):" &&
      rProbeSuite.stdout.contains "All active cases (2, per-iter medians):" &&
      rProbeSuite.stdout.contains "Factor" &&
      !rProbeSuite.stdout.contains "Med(B/C)" &&
      rProbeSuite.stdout.contains "-50.00%" &&
      rProbeSuite.stdout.contains "2.00x faster" &&
      rProbeSuite1.succeeded &&
      rProbeSuite1.stdout.contains "Case (median): g[only]: 1.00 ms -> 500.00 us/iter (-50.00%, 2.00x faster)" &&
      !rProbeSuite1.stdout.contains "All active cases" &&
      rProbeSuiteJson.succeeded &&
      match Lean.Json.parse rProbeSuiteJson.stdout with
      | .ok j =>
        let fac := (j.getObjValAs? Float "factor").toOption.getD 0.0
        fac > 1.5 && (j.getObjValAs? Int "delta_bps").toOption.getD 0 < -3000
      | .error _ => false
    -- 3. probe --profile-base/--profile-cand text (adaptive units, signed, empty `(none)`) &
    --    JSON (`cost_a_ns`, `cost_b_ns`, `delta_ns`, `total_delta_ns`)
    let fA := (dir / "a.folded").toString
    let fB := (dir / "b.folded").toString
    let fEmpty := (dir / "empty.folded").toString
    IO.FS.writeFile ⟨fA⟩ "main;app::work 100\n"
    IO.FS.writeFile ⟨fB⟩ "main;app::work 50\n"
    IO.FS.writeFile ⟨fEmpty⟩ ""
    let rDpTxt ← execTimed #[melBin, "probe", "--owned-prefix", "app::", "--profile-base", fA, "--profile-cand", fB] "" 10000
    let rDpEmpty ← execTimed #[melBin, "probe", "--owned-prefix", "app::", "--profile-base", fEmpty, "--profile-cand", fEmpty] "" 10000
    let rDpJson ← execTimed #[melBin, "probe", "--owned-prefix", "app::", "--profile-base", fA, "--profile-cand", fB, "--json"] "" 10000
    let dpOk :=
      rDpTxt.succeeded &&
      rDpTxt.stdout.contains "total delta = -50.00 ms" &&
      rDpTxt.stdout.contains "app::work: -50.00 ms (100.00 ms -> 50.00 ms)" &&
      rDpEmpty.succeeded &&
      rDpEmpty.stdout.contains "(none)" &&
      rDpJson.succeeded &&
      match Lean.Json.parse rDpJson.stdout with
      | .ok j =>
        let diffKeysOk := match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            match arr[0]? with
            | some d0 =>
              arr.size == 1 &&
              (d0.getObjValAs? Nat "cost_a_ns").toOption == some 100000000 &&
              (d0.getObjValAs? Nat "cost_b_ns").toOption == some 50000000 &&
              (d0.getObjValAs? Int "delta_ns").toOption == some (-50000000)
            | none => false
          | _ => false
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? String "profiler").toOption == some "file" &&
        (j.getObjValAs? Int "total_delta_ns").toOption == some (-50000000) &&
        diffKeysOk
      | .error _ => false
    -- 4. diagnose offline `--profile` (omits repeated `wall n/a: no wall-time measurement`) &
    --    `diagnose --scales` text/JSON using deterministic busy-wait + steady-state READY/DONE
    let rDiagProf ← execTimed #[melBin, "diagnose", "--owned-prefix", "app::", "--profile", fA] "" 10000
    let rDiagExtOnly ← execTimed #[melBin, "diagnose", "--owned-prefix", "other::", "--profile", fA] "" 10000
    let rDiagEmpty ← execTimed #[melBin, "diagnose", "--owned-prefix", "app::", "--profile", fEmpty] "" 10000
    let diagProfOk :=
      rDiagProf.succeeded &&
      rDiagProf.stdout.contains "app::work: 100.00% (max on-CPU speedup unbounded)" &&
      !rDiagProf.stdout.contains "wall n/a: no wall-time measurement" &&
      rDiagExtOnly.succeeded &&
      rDiagExtOnly.stdout.contains "Top Owned Hotspots (external=100.00%):\n    (none)\n  Top External Call Paths" &&
      rDiagEmpty.succeeded &&
      rDiagEmpty.stdout.contains "(no samples)"
    let scScript := (dir / "sc.py").toString
    IO.FS.writeFile ⟨scScript⟩ (
      "import os, sys, time\n" ++
      "n = int(sys.argv[1])\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "end = time.perf_counter_ns() + n * 1_000_000\n" ++
      "while time.perf_counter_ns() < end: pass\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n")
    let rScTxt ← execTimed #[melBin, "diagnose", "--cmd", s!"{pyBin} {scScript} \{input}", "--scales", "10,20,40,80"] "" 30000
    let rScJson ← execTimed #[melBin, "diagnose", "--cmd", s!"{pyBin} {scScript} \{input}", "--scales", "10,20,40,80", "--json"] "" 30000
    let scOk :=
      rScTxt.succeeded && rScTxt.stdout.contains "O(N) linear" &&
      rScJson.succeeded &&
      match Lean.Json.parse rScJson.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "diagnose" &&
        (j.getObjValAs? Bool "scale").toOption == some true &&
        (j.getObjValAs? String "classification").toOption == some "linear" &&
        (j.getObjValAs? String "timing_mode").toOption == some "steady_state" &&
        (j.getObjValAs? Nat "quad_share_bps").isOk &&
        match j.getObjVal? "observations" with
        | .ok (Lean.Json.arr arr) => arr.size == 4
        | _ => false
      | .error _ => false
    -- 5. `--list --json` preserves actual subcommand (`diagnose`/`compare`/`probe`) + `"list": true`
    let pySuiteMod := (dir / "list_bench.py").toString
    IO.FS.writeFile ⟨pySuiteMod⟩ (
      "def register(b):\n" ++
      "    b.case('g[a]', lambda: 1, expect=1)\n")
    let listCmd := s!"{pyBin} '{pyAdapter}' {pySuiteMod}"
    let rListDiag ← execTimed #[melBin, "diagnose", "--suite", "--list", "--json", "--cmd", listCmd] "" 10000
    let rListCmp ← execTimed #[melBin, "compare", "--suite", "--list", "--json", "--cmd-base", listCmd, "--cmd-cand", listCmd] "" 10000
    let rListPrb ← execTimed #[melBin, "probe", "--suite", "--list", "--json", "--cmd-base", listCmd, "--cmd-cand", listCmd] "" 10000
    let checkListJson (r : ExecResult) (expectedCmd : String) : Bool :=
      r.succeeded && match Lean.Json.parse r.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some expectedCmd &&
        (j.getObjValAs? Bool "list").toOption == some true
      | .error _ => false
    let listJsonOk :=
      checkListJson rListDiag "diagnose" &&
      checkListJson rListCmp "compare" &&
      checkListJson rListPrb "probe"
    -- 6. Multi-cell `compare --all`: Summary table, `Verification:` header, `PROVISIONAL_WIN` reason in text & JSON
    let mcDir := dir / "mc_repo"
    IO.FS.createDirAll mcDir
    let _ ← execTimed #["git", "init", "-q", "--template="] mcDir.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] mcDir.toString 10000
    let _ ← execTimed #["git", "config", "user.name", "T"] mcDir.toString 10000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] mcDir.toString 10000
    IO.FS.writeFile (mcDir / "work.py") (
      "import json, sys\n" ++
      "cid = sys.argv[1]\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [{'id': cid, 'group': 'g', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': 10000000, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    IO.FS.writeFile (mcDir / "melpomene.toml") (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 1.0\nlayout_floor_percent = 80.0\n" ++
      "[[benchmarks]]\nid = \"b1\"\nsuite = true\n" ++
      s!"command = \"{pyBin} work.py b1\"\n" ++
      "[[benchmarks]]\nid = \"b2\"\nsuite = true\n" ++
      s!"command = \"{pyBin} work.py b2\"\n" ++
      "[[verify]]\nname = \"smoke\"\ncommand = \"/bin/echo ok\"\n")
    let _ ← execTimed #["git", "add", "."] mcDir.toString 10000
    let _ ← execTimed #["git", "commit", "-q", "-m", "base"] mcDir.toString 10000
    -- Speed up cand to 5ms (-50%), below 80% layout_floor -> PROVISIONAL_WIN
    IO.FS.writeFile (mcDir / "work.py") (
      "import json, sys\n" ++
      "cid = sys.argv[1]\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [{'id': cid, 'group': 'g', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': 5000000, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let mcCfg := (mcDir / "melpomene.toml").toString
    let rMcTxt ← execTimed #[melBin, "compare", "--all", "--config", mcCfg, "--blocks", "16", "--min-win-blocks", "16"] "" 60000
    let rMcJson ← execTimed #[melBin, "compare", "--all", "--config", mcCfg, "--blocks", "16", "--min-win-blocks", "16", "--json"] "" 60000
    let mcOk :=
      rMcTxt.succeeded &&
      rMcTxt.stdout.contains "Verification:" &&
      rMcTxt.stdout.contains "Verify [smoke]: PASS" &&
      rMcTxt.stdout.contains "Summary (2 cells):" &&
      rMcTxt.stdout.contains "Suite Verdict (2 cells): PROVISIONAL_WIN (below 80.00% layout floor)" &&
      rMcJson.succeeded &&
      match Lean.Json.parse rMcJson.stdout with
      | .ok j =>
        (j.getObjValAs? String "verdict").toOption == some "PROVISIONAL_WIN" &&
        (j.getObjValAs? String "reason").toOption == some "below_layout_floor"
      | .error _ => false
    -- 7. store list/show/diff text & JSON (negative delta for faster, human RSS, Steady-state/Verdict/empty-filter,
    --    `base_ns_per_iter`, `>=3%`, `n=1` skips redundant `-v` table & matches exact `overall_geo_mean_delta_bps`)
    IO.FS.writeFile (dir / "pyproject.toml") "[project]\nname = \"store-test\"\nversion = \"0.1.0\"\n"
    let snap1 : SavedBaseline := {
      name := "0001_b", createdEpochS := 1000, os := "Darwin", arch := "arm64",
      suiteMode := true, wallNs := 100000000, peakMemBytes := 52428800,
      verdict? := some "PROVISIONAL_WIN", verdictReason? := some "below_layout_floor",
      cases := #[
        { id := "g[a]", group := "g", iters := 10, perIterNs := 100000, medianPerIterNs? := some 100000 },
        { id := "g[b]", group := "g", iters := 10, perIterNs := 200000, medianPerIterNs? := some 200000 }
      ]
    }
    let snap2 : SavedBaseline := {
      name := "0002_c", createdEpochS := 2000, os := "Darwin", arch := "arm64",
      suiteMode := true, wallNs := 50000000, peakMemBytes := 41943040,
      cases := #[
        { id := "g[a]", group := "g", iters := 10, perIterNs := 50000, medianPerIterNs? := some 50000 },
        { id := "g[b]", group := "g", iters := 10, perIterNs := 250000, medianPerIterNs? := some 250000 }
      ]
    }
    let snapSteady0 : SavedBaseline := {
      name := "0003_st", createdEpochS := 3000, os := "", arch := "",
      suiteMode := false, timingMode? := some "steady_state",
      wallNs := 1000000, medianWallNs? := some 1000000, iqrWallNs? := some 50000,
      peakMemBytes := 0, ipcX100? := some 245
    }
    let _ ← saveBaseline dir.toString snap1 true
    let _ ← saveBaseline dir.toString snap2 true
    let _ ← saveBaseline dir.toString snapSteady0 true
    let cfgStore := (dir / "melpomene.toml").toString
    IO.FS.writeFile ⟨cfgStore⟩ "build_cmd = false\n"
    let rSList ← execTimed #[melBin, "store", "list", "--config", cfgStore] "" 10000
    let rSShow ← execTimed #[melBin, "store", "show", "0001_b", "--config", cfgStore] "" 10000
    let rSShowEmpty ← execTimed #[melBin, "store", "show", "0001_b", "-k", "no_match", "--config", cfgStore] "" 10000
    let rSShowSt ← execTimed #[melBin, "store", "show", "0003_st", "--config", cfgStore] "" 10000
    let rSDiff ← execTimed #[melBin, "store", "diff", "0001_b", "0002_c", "-v", "--config", cfgStore] "" 10000
    let rSDiff1 ← execTimed #[melBin, "store", "diff", "0001_b", "0002_c", "-k", "g[a]", "-v", "--config", cfgStore] "" 10000
    let rSDiffJson ← execTimed #[melBin, "store", "diff", "0001_b", "0002_c", "--json", "--config", cfgStore] "" 10000
    let storeOk :=
      rSList.succeeded && rSList.stdout.contains "50.00 MiB" && rSList.stdout.contains "40.00 MiB" &&
      rSShow.succeeded && rSShow.stdout.contains "Peak RSS: 50.00 MiB" &&
      rSShow.stdout.contains "Verdict:  PROVISIONAL_WIN (below layout floor)" &&
      !rSShow.stdout.contains "median=" &&
      rSShowEmpty.succeeded && rSShowEmpty.stdout.contains "(none)" &&
      rSShowSt.succeeded && rSShowSt.stdout.contains "Steady-state: 1.00 ms (IQR 50.00 us) | Peak RSS: n/a | IPC 2.45" &&
      !rSShowSt.stdout.contains ", /)" &&
      rSDiff.succeeded &&
      rSDiff.stdout.contains "Largest shifts (top 2 of 2 >=3%):" &&
      rSDiff.stdout.contains "100.00 us -> 50.00 us/iter (-50.00%, 2.00x faster)" &&
      rSDiff.stdout.contains "200.00 us -> 250.00 us/iter (+25.00%, 1.25x slower)" &&
      rSDiff.stdout.contains "Peak RSS: 50.00 MiB -> 40.00 MiB (-20.00%)" &&
      !rSDiff.stdout.contains "0.80x (" &&
      rSDiff1.succeeded && rSDiff1.stdout.contains "Case: g[a]:" && !rSDiff1.stdout.contains "All matched cases" &&
      rSDiffJson.succeeded &&
      match Lean.Json.parse rSDiffJson.stdout with
      | .ok j =>
        let casesKeyOk := match j.getObjVal? "cases" with
          | .ok (Lean.Json.arr arr) =>
            match arr[0]? with
            | some c0 => (c0.getObjValAs? Nat "base_ns_per_iter").toOption == some 100000 &&
                         (c0.getObjValAs? Nat "cand_ns_per_iter").toOption == some 50000
            | none => false
          | _ => false
        (j.getObjValAs? String "command").toOption == some "store" &&
        (j.getObjValAs? String "action").toOption == some "diff" &&
        (j.getObjValAs? Int "wall_delta_bps").toOption == some (-5000) &&
        (j.getObjValAs? Int "mem_delta_bps").toOption == some (-2000) &&
        casesKeyOk
      | .error _ => false
    if !cmpTxtOk then IO.eprintln s!"  outConv fail cmpTxt:\n{rCmpTxt.stdout}"
    if !cmpJsonOk then IO.eprintln s!"  outConv fail cmpJson:\n{rCmpJson.stdout}"
    if !cmpRegOk then IO.eprintln s!"  outConv fail cmpReg rc={rCmpReg.exitCode}:\n{rCmpReg.stdout}"
    if !cmpMemOk then IO.eprintln s!"  outConv fail cmpMem rc={rCmpMem.exitCode}:\n{rCmpMem.stdout}"
    if !suiteEarlyOk then IO.eprintln s!"  outConv fail suiteEarly:\n{rSuiteEarly.stdout}"
    if !suiteDriftOk then IO.eprintln s!"  outConv fail suiteDrift:\n{rSuiteDrift.stdout}"
    if !probeSuiteOk then IO.eprintln s!"  outConv fail probeSuite:\n{rProbeSuite.stdout}\n{rProbeSuite1.stdout}\n{rProbeSuiteJson.stdout}"
    if !dpOk then IO.eprintln s!"  outConv fail dp:\n{rDpTxt.stdout}\n{rDpEmpty.stdout}\n{rDpJson.stdout}"
    if !diagProfOk then IO.eprintln s!"  outConv fail diagProf:\n{rDiagProf.stdout}\n{rDiagEmpty.stdout}"
    if !scOk then IO.eprintln s!"  outConv fail sc:\n{rScTxt.stdout}\n{rScJson.stdout}"
    if !listJsonOk then IO.eprintln s!"  outConv fail listJson:\n{rListDiag.stdout}\n{rListCmp.stdout}\n{rListPrb.stdout}"
    if !mcOk then IO.eprintln s!"  outConv fail mc:\n{rMcTxt.stdout}\n{rMcJson.stdout}"
    if !storeOk then IO.eprintln s!"  outConv fail store:\n{rSList.stdout}\n{rSShow.stdout}\n{rSShowEmpty.stdout}\n{rSShowSt.stdout}\n{rSDiff.stdout}\n{rSDiff1.stdout}\n{rSDiffJson.stdout}"
    check "CLI output conventions: unified delta signs, steady-state, reg/mem-reg, early-stop, drift dedup, probe -v/json, offline profile, --list json, multi-cell --all, and store"
      (cmpTxtOk && cmpJsonOk && cmpRegOk && cmpMemOk && suiteEarlyOk && suiteDriftOk &&
       probeSuiteOk && dpOk && diagProfOk && scOk && listJsonOk && mcOk && storeOk)

    -- 8. End-to-end telemetry (rusage/PMU), --min-stack-mb (incl. {py_suite}, verify, scale, & offline conflicts),
    --    --metric (minor-faults, instructions, user, steady-state scope, mixed --all & --all -k), and saved baselines
    let pyCheckStack :=
      "import resource; s, h = resource.getrlimit(resource.RLIMIT_STACK); " ++
      "assert s == resource.RLIM_INFINITY or s >= (32*1024*1024 if h == resource.RLIM_INFINITY else min(32*1024*1024, h))"
    let rDiagTel ← execTimed #[melBin, "diagnose", "--json", "--reps", "1", "--profiler", "none", "--min-stack-mb", "32",
      "--cmd", s!"{pyBin} -c \"{pyCheckStack}\""] "" 15000
    let rDiagTelTxt ← execTimed #[melBin, "diagnose", "--reps", "1", "--profiler", "none",
      "--cmd", s!"{pyBin} -c \"print('ok')\""] "" 15000
    let rDiagBadStack ← execTimed #[melBin, "diagnose", "--min-stack-mb", "0", "--cmd", "/bin/echo ok"] "" 10000
    let rCmpBadStack ← execTimed #[melBin, "compare", "--min-stack-mb", "0", "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 10000
    let rPrbBadStack ← execTimed #[melBin, "probe", "--min-stack-mb", "0", "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 10000
    let rScaleBadStack ← execTimed #[melBin, "diagnose", "--scales", "10,20,40", "--min-stack-mb", "0", "--cmd", "/bin/echo {input}"] "" 10000
    let rScaleStack ← execTimed #[melBin, "diagnose", "--scales", "10,20,40", "--reps", "1", "--min-stack-mb", "32", "--json",
      "--cmd", s!"{pyBin} -c \"{pyCheckStack}; print(\{input})\""] "" 15000
    let profTmp := (dir / "tel_prof.folded").toString
    IO.FS.writeFile ⟨profTmp⟩ "app::main;app::work 100\n"
    let rDiagOffStackBad ← execTimed #[melBin, "diagnose", "--profile", profTmp, "--min-stack-mb", "32"] "" 10000
    let rDiagProfCmdStackOk ← execTimed #[melBin, "diagnose", "--profile", profTmp, "--reps", "1", "--min-stack-mb", "32",
      "--cmd", s!"{pyBin} -c \"{pyCheckStack}\""] "" 15000
    let diagTelOk :=
      rDiagTel.succeeded && rDiagTelTxt.succeeded && rDiagTelTxt.stdout.contains "OS:" &&
      rDiagBadStack.exitCode == 1 && rCmpBadStack.exitCode == 1 && rPrbBadStack.exitCode == 1 &&
      rScaleBadStack.exitCode == 1 && rScaleStack.succeeded &&
      rDiagOffStackBad.exitCode == 1 && rDiagProfCmdStackOk.succeeded &&
      match Lean.Json.parse rDiagTel.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "minor_faults").toOption.isSome &&
        (j.getObjValAs? Nat "major_faults").toOption.isSome &&
        (j.getObjValAs? Nat "vol_ctx_switches").toOption.isSome &&
        (j.getObjValAs? Nat "invol_ctx_switches").toOption.isSome
      | .error _ => false
    let rProbeTel ← execTimed #[melBin, "probe", "--json", "--reps", "1", "--profiler", "none", "--min-stack-mb", "32",
      "--cmd-base", s!"{pyBin} -c \"print('ok')\"",
      "--cmd-cand", s!"{pyBin} -c \"print('ok')\""] "" 15000
    let rProbeTelTxt ← execTimed #[melBin, "probe", "--reps", "1", "--profiler", "none",
      "--cmd-base", s!"{pyBin} -c \"print('ok')\"",
      "--cmd-cand", s!"{pyBin} -c \"print('ok')\""] "" 15000
    let probeTelOk :=
      rProbeTel.succeeded && rProbeTelTxt.succeeded && rProbeTelTxt.stdout.contains "OS (median):" &&
      match Lean.Json.parse rProbeTel.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "base_user_ns").toOption.isSome &&
        (j.getObjValAs? Nat "cand_user_ns").toOption.isSome &&
        (j.getObjValAs? Nat "base_minor_faults").toOption.isSome &&
        (j.getObjValAs? Nat "cand_minor_faults").toOption.isSome &&
        (j.getObjValAs? Nat "base_invol_ctx_switches").toOption.isSome &&
        (j.getObjValAs? Nat "cand_invol_ctx_switches").toOption.isSome
      | .error _ => false
    -- `--metric minor-faults`: base touches 32 MiB freshly allocated pages (with alternating +64-page
    -- jitter so lag-1 autocorrelation clamps to 0.0 deterministically), cand touches tiny buffer
    let mfScript := (dir / "mf_bench.py").toString
    let mfTog := (dir / "mf_tog.txt").toString
    IO.FS.writeFile ⟨mfScript⟩ (
      "import os, sys\n" ++
      "pages = int(sys.argv[1])\n" ++
      "tog = sys.argv[2]\n" ++
      "extra = 0\n" ++
      "if tog != '-':\n" ++
      "    n = int(open(tog).read().strip()) if os.path.exists(tog) else 0\n" ++
      "    open(tog, 'w').write(str(n + 1))\n" ++
      "    extra = 64 if n % 2 == 0 else 0\n" ++
      "tot = pages + extra\n" ++
      "b = bytearray(tot * 16384)\n" ++
      "b[::16384] = bytes(tot)\n" ++
      "print('ok')\n")
    let mfBaseCmd := s!"{pyBin} {mfScript} 2048 {mfTog}"
    let mfCandCmd := s!"{pyBin} {mfScript} 1 -"
    let rCmpMfJson ← execTimed #[melBin, "compare", "--json", "--blocks", "16", "--min-win-blocks", "8",
      "--layout-floor", "0", "--metric", "minor-faults",
      "--cmd-base", mfBaseCmd, "--cmd-cand", mfCandCmd] "" 30000
    let rCmpMfTxt ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "8",
      "--layout-floor", "0", "--metric", "minor-faults",
      "--cmd-base", mfBaseCmd, "--cmd-cand", mfCandCmd] "" 30000
    let cmpMfOk :=
      rCmpMfJson.succeeded && rCmpMfTxt.succeeded &&
      rCmpMfTxt.stdout.contains "Minor faults (mean):" && rCmpMfTxt.stdout.contains "fewer" &&
      rCmpMfTxt.stdout.contains "OS (median):" &&
      match Lean.Json.parse rCmpMfJson.stdout with
      | .ok j =>
        (j.getObjValAs? String "metric").toOption == some "minor-faults" &&
        (j.getObjValAs? String "verdict").toOption == some "DOMINANT_WIN" &&
        (j.getObjValAs? Nat "base_metric_mean").toOption.getD 0 > (j.getObjValAs? Nat "cand_metric_mean").toOption.getD 0 &&
        (j.getObjValAs? Nat "base_minor_faults").toOption.isSome &&
        (j.getObjValAs? Nat "cand_minor_faults").toOption.isSome
      | .error _ => false
    -- `--metric instructions`: full win verification when host exposes PMU counters, or fail-closed exit 1 otherwise
    let pmuProbe ← execTimed #[pyBin, "-c", "sum(range(50000))"] "" 10000
    let instScript := (dir / "inst_bench.py").toString
    let instTog := (dir / "inst_tog.txt").toString
    IO.FS.writeFile ⟨instScript⟩ (
      "import os, sys\n" ++
      "iters = int(sys.argv[1])\n" ++
      "tog = sys.argv[2]\n" ++
      "extra = 0\n" ++
      "if tog != '-':\n" ++
      "    n = int(open(tog).read().strip()) if os.path.exists(tog) else 0\n" ++
      "    open(tog, 'w').write(str(n + 1))\n" ++
      "    extra = 20000 if n % 2 == 0 else 0\n" ++
      "sum(range(iters + extra))\n" ++
      "print('ok')\n")
    let instBaseCmd := s!"{pyBin} {instScript} 250000 {instTog}"
    let instCandCmd := s!"{pyBin} {instScript} 10000 -"
    let rCmpInstJson ← execTimed #[melBin, "compare", "--json", "--blocks", "16", "--min-win-blocks", "8",
      "--layout-floor", "0", "--metric", "instructions",
      "--cmd-base", instBaseCmd, "--cmd-cand", instCandCmd] "" 30000
    let rCmpInstTxt ← execTimed #[melBin, "compare", "--blocks", "16", "--min-win-blocks", "8",
      "--layout-floor", "0", "--metric", "instructions",
      "--cmd-base", instBaseCmd, "--cmd-cand", instCandCmd] "" 30000
    let cmpInstOk :=
      if pmuProbe.usage.instructions.isSome then
        rCmpInstJson.succeeded && rCmpInstTxt.succeeded &&
        rCmpInstTxt.stdout.contains "Instructions (mean):" && rCmpInstTxt.stdout.contains "fewer" &&
        rCmpInstTxt.stdout.contains "CPU (mean):" &&
        match Lean.Json.parse rCmpInstJson.stdout with
        | .ok j =>
          (j.getObjValAs? String "metric").toOption == some "instructions" &&
          (j.getObjValAs? String "verdict").toOption == some "DOMINANT_WIN" &&
          (j.getObjValAs? Nat "base_instructions").toOption.getD 0 > (j.getObjValAs? Nat "cand_instructions").toOption.getD 0 &&
          (j.getObjValAs? Nat "base_metric_mean").toOption == (j.getObjValAs? Nat "base_instructions").toOption
        | .error _ => false
      else
        rCmpInstJson.exitCode == 1
    -- Suite benchmark + non-wall metric fails closed with exit 1
    let rSuiteMetricBad ← execTimed #[melBin, "compare", "--suite", "--metric", "instructions",
      "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 10000
    -- Store show/diff display extended CPU & OS telemetry + invol_ctx_warning
    let snapTel1 : SavedBaseline := {
      name := "0010_tel1", createdEpochS := 4000, os := "Darwin", arch := "arm64",
      suiteMode := false, wallNs := 10000000, peakMemBytes := 10485760,
      instructions? := some 20000000, cycles? := some 10000000, ipcX100? := some 200,
      minorFaults? := some 500, majorFaults? := some 0, volCtxSwitches? := some 20, involCtxSwitches? := some 5
    }
    let snapTel2 : SavedBaseline := {
      name := "0011_tel2", createdEpochS := 4100, os := "Darwin", arch := "arm64",
      suiteMode := false, wallNs := 8000000, peakMemBytes := 10485760,
      instructions? := some 15000000, cycles? := some 8000000, ipcX100? := some 187,
      minorFaults? := some 400, majorFaults? := some 0, volCtxSwitches? := some 18, involCtxSwitches? := some 150
    }
    let _ ← saveBaseline dir.toString snapTel1 true
    let _ ← saveBaseline dir.toString snapTel2 true
    let rShowTel ← execTimed #[melBin, "store", "show", "0010_tel1", "--config", cfgStore] "" 10000
    let rDiffTel ← execTimed #[melBin, "store", "diff", "0010_tel1", "0011_tel2", "--config", cfgStore] "" 10000
    let rDiffTelJson ← execTimed #[melBin, "store", "diff", "0010_tel1", "0011_tel2", "--json", "--config", cfgStore] "" 10000
    let storeTelOk :=
      rShowTel.succeeded && rShowTel.stdout.contains "CPU:" && rShowTel.stdout.contains "OS:" &&
      rDiffTel.succeeded && rDiffTel.stdout.contains "CPU:" && rDiffTel.stdout.contains "OS:" &&
      rDiffTel.stdout.contains "involuntary context switches" &&
      rDiffTelJson.succeeded &&
      match Lean.Json.parse rDiffTelJson.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "base_instructions").toOption == some 20000000 &&
        (j.getObjValAs? Nat "cand_instructions").toOption == some 15000000 &&
        (j.getObjValAs? Nat "base_minor_faults").toOption == some 500 &&
        (j.getObjValAs? Nat "cand_invol_ctx_switches").toOption == some 150
      | .error _ => false
    if !diagTelOk then IO.eprintln s!"  tel fail diag:\n{rDiagTel.stdout}\n{rDiagTel.stderr}\n{rDiagTelTxt.stdout}"
    if !probeTelOk then IO.eprintln s!"  tel fail probe:\n{rProbeTel.stdout}\n{rProbeTel.stderr}\n{rProbeTelTxt.stdout}"
    if !cmpMfOk then IO.eprintln s!"  tel fail cmpMf:\n{rCmpMfJson.stdout}\n{rCmpMfJson.stderr}\n{rCmpMfTxt.stdout}"
    if !cmpInstOk then IO.eprintln s!"  tel fail cmpInst:\n{rCmpInstJson.stdout}\n{rCmpInstJson.stderr}\n{rCmpInstTxt.stdout}"
    if !storeTelOk then IO.eprintln s!"  tel fail storeTel:\n{rShowTel.stdout}\n{rDiffTel.stdout}\n{rDiffTelJson.stdout}"
    -- Additional end-to-end checks:
    -- (a) --metric user (incl. fast zero-userNs command) & steady-state whole-process metric_scope note
    let rCmpUser ← execTimed #[melBin, "compare", "--json", "--blocks", "4", "--min-win-blocks", "4",
      "--metric", "user", "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 15000
    let steadyMfScript := (dir / "steady_mf.py").toString
    IO.FS.writeFile ⟨steadyMfScript⟩ (
      "import os\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
      "print('ok')\n")
    let rCmpSteadyMfJson ← execTimed #[melBin, "compare", "--json", "--blocks", "4", "--min-win-blocks", "4",
      "--metric", "minor-faults",
      "--cmd-base", s!"{pyBin} {steadyMfScript}", "--cmd-cand", s!"{pyBin} {steadyMfScript}"] "" 15000
    let rCmpSteadyMfTxt ← execTimed #[melBin, "compare", "--blocks", "4", "--min-win-blocks", "4",
      "--metric", "minor-faults",
      "--cmd-base", s!"{pyBin} {steadyMfScript}", "--cmd-cand", s!"{pyBin} {steadyMfScript}"] "" 15000
    let userAndScopeOk :=
      rCmpUser.succeeded && rCmpSteadyMfJson.succeeded && rCmpSteadyMfTxt.succeeded &&
      rCmpSteadyMfTxt.stdout.contains "not scoped to READY..DONE" &&
      (match Lean.Json.parse rCmpUser.stdout with
       | .ok j => (j.getObjValAs? String "metric").toOption == some "user"
       | .error _ => false) &&
      (match Lean.Json.parse rCmpSteadyMfJson.stdout with
       | .ok j =>
         (j.getObjValAs? String "timing_mode").toOption == some "steady_state" &&
         (j.getObjValAs? String "metric_scope").toOption == some "whole_process"
       | .error _ => false)
    -- (b) {py_suite} with --min-stack-mb (diagnose --smoke, diagnose --reps 1, compare, probe, plus `-- <args>`),
    --     mixed [objectives] metric = "minor-faults" with --all (Metric column), --all -k, ad-hoc --suite,
    --     [[verify]] min_stack_mb, and --save persisting telemetry + non-wall metric!
    let mixRepo := dir / "mix_tel_repo"
    IO.FS.createDirAll mixRepo
    let _ ← execTimed #["git", "init", "-q"] mixRepo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] mixRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] mixRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] mixRepo.toString 5000
    let pySuiteStackFile := (mixRepo / "suite_stack.py").toString
    IO.FS.writeFile ⟨pySuiteStackFile⟩ (
      "import resource\n" ++
      "def bench_stack(b):\n" ++
      "    def chk():\n" ++
      "        s, h = resource.getrlimit(resource.RLIMIT_STACK)\n" ++
      "        req = 32 * 1024 * 1024\n" ++
      "        assert s == resource.RLIM_INFINITY or s >= (req if h == resource.RLIM_INFINITY else min(req, h)), (s, h)\n" ++
      "        return len(b.args)\n" ++
      "    b.case('stack_ok', chk, expect=len(b.args), iters=2, warmup=1)\n")
    let mixCfg := (mixRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨mixCfg⟩ (
      "build_cmd = false\n" ++
      "min_stack_mb = 32\n" ++
      "[objectives]\n" ++
      "metric = \"minor-faults\"\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"single_b\"\n" ++
      s!"command = \"{pyBin} -c 'print(1)'\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"suite_b\"\n" ++
      "suite = true\n" ++
      s!"command = \"{pyBin} '{pyAdapter}' {pySuiteStackFile}\"\n" ++
      "[[verify]]\n" ++
      "name = \"v_stack\"\n" ++
      s!"command = \"{pyBin} -c \\\"{pyCheckStack}\\\"\"\n" ++
      "min_stack_mb = 32\n")
    let _ ← execTimed #["git", "add", "."] mixRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] mixRepo.toString 5000
    let rPySmokeStack ← execTimed #[melBin, "diagnose", "--config", mixCfg, "--bench", "suite_b", "--smoke", "--min-stack-mb", "32", "--", "--flag", "x"] "" 15000
    let rPyDiagStack ← execTimed #[melBin, "diagnose", "--config", mixCfg, "--bench", "suite_b", "--reps", "1", "--profiler", "none", "--min-stack-mb", "32", "--", "--flag", "x"] "" 15000
    let rPyPrbStack ← execTimed #[melBin, "probe", "--config", mixCfg, "--bench", "suite_b", "--reps", "1", "--profiler", "none", "--min-stack-mb", "32", "--", "--flag", "x"] "" 15000
    let rMixAll ← execTimed #[melBin, "compare", "--config", mixCfg, "--all", "--blocks", "4", "--min-win-blocks", "4"] "" 30000
    let rMixFilterSingle ← execTimed #[melBin, "compare", "--config", mixCfg, "--all", "-k", "single_b", "--metric", "minor-faults", "--blocks", "4", "--min-win-blocks", "4"] "" 20000
    let rMixAdHocSuite ← execTimed #[melBin, "compare", "--config", mixCfg, "--suite", "--blocks", "4", "--min-win-blocks", "4",
      "--cmd-base", s!"{pyBin} '{pyAdapter}' {pySuiteStackFile}",
      "--cmd-cand", s!"{pyBin} '{pyAdapter}' {pySuiteStackFile}"] "" 20000
    -- Diagnose --save & Compare --metric minor-faults --save persist real telemetry + metric!
    let rDiagSaveTel ← execTimed #[melBin, "diagnose", "--config", mixCfg, "--bench", "single_b", "--reps", "1", "--profiler", "none", "--save", "0001_diag_tel", "--json"] "" 15000
    let rCmpSaveTel ← execTimed #[melBin, "compare", "--config", mixCfg, "--blocks", "16", "--min-win-blocks", "8",
      "--layout-floor", "0", "--metric", "minor-faults", "--save", "0002_cmp_mf", "--json",
      "--cmd-base", mfBaseCmd, "--cmd-cand", mfCandCmd] "" 30000
    let rShowSavedMf ← execTimed #[melBin, "store", "show", "0002_cmp_mf", "--config", mixCfg] "" 10000
    let savedRealTelOk :=
      rDiagSaveTel.succeeded && rCmpSaveTel.succeeded && rShowSavedMf.succeeded &&
      rShowSavedMf.stdout.contains "[metric: minor-faults]" &&
      rShowSavedMf.stdout.contains "OS:" &&
      (match ← loadBaseline mixRepo.toString "0001_diag_tel" with
       | .ok sb => sb.minorFaults?.isSome && sb.userNs?.isSome && sb.involCtxSwitches?.isSome
       | .error _ => false) &&
      (match ← loadBaseline mixRepo.toString "0002_cmp_mf" with
       | .ok sb => sb.metric? == some "minor-faults" && sb.minorFaults?.isSome && sb.userNs?.isSome
       | .error _ => false)
    let mixSuiteStackOk :=
      rPySmokeStack.succeeded && rPyDiagStack.succeeded && rPyPrbStack.succeeded &&
      rMixAll.succeeded && rMixAll.stdout.contains "Metric" && rMixAll.stdout.contains "minor-faults" &&
      rMixAll.stdout.contains "Verify [v_stack]: PASS" &&
      rMixFilterSingle.succeeded && rMixAdHocSuite.succeeded && savedRealTelOk
    if !userAndScopeOk then IO.eprintln s!"  tel fail user/scope:\n{rCmpUser.stdout}\n{rCmpSteadyMfJson.stdout}\n{rCmpSteadyMfTxt.stdout}"
    if !mixSuiteStackOk then IO.eprintln s!"  tel fail mix/stack: smoke={rPySmokeStack.exitCode} diag={rPyDiagStack.exitCode} prb={rPyPrbStack.exitCode} all={rMixAll.exitCode} filt={rMixFilterSingle.exitCode} adhoc={rMixAdHocSuite.exitCode} save={savedRealTelOk}\n{rMixAll.stdout}\n{rMixAll.stderr}\n{rPySmokeStack.stderr}\n{rShowSavedMf.stdout}"
    check "CLI end-to-end telemetry: wait4 rusage, --min-stack-mb (incl. suite = true, verify, scale), --metric (minor-faults/instructions/user/steady-state/mixed --all), and saved baseline telemetry"
      (diagTelOk && probeTelOk && cmpMfOk && cmpInstOk && rSuiteMetricBad.exitCode == 1 && storeTelOk &&
       userAndScopeOk && mixSuiteStackOk)

    -- 9. Phase 1 rpylean workflow features: build_timeout_seconds, [vars] in command/verify/scale,
    --    --all / --all -k / --all -- <suite-args> / multi-point matrix --bench / multi-cell --smoke
    --    with --base-runtime/--cand-runtime, symmetric matrix.exclude, upfront relative preflight,
    --    and lazy git-ref --all -k filtering on displayId@runtime!
    let p1Repo := dir / "p1_rpylean_like"
    IO.FS.createDirAll (p1Repo / "my data")
    IO.FS.writeFile (p1Repo / "my data" / "small.txt") "small_ok\n"
    IO.FS.writeFile (p1Repo / "my data" / "big.txt") "big_ok\n"
    let _ ← execTimed #["git", "init", "-q"] p1Repo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] p1Repo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] p1Repo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] p1Repo.toString 5000
    let rtA := (p1Repo / "rt_a.sh").toString
    let rtB := (p1Repo / "rt_b.sh").toString
    IO.FS.writeFile ⟨rtA⟩ s!"#!/bin/sh\nexport MEL_TEST_SIDE=A\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨rtB⟩ s!"#!/bin/sh\nexport MEL_TEST_SIDE=B\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", rtA, rtB] "" 5000
    let p1Suite := (p1Repo / "p1_suite.py").toString
    IO.FS.writeFile ⟨p1Suite⟩ (
      "import os\n" ++
      "def bench_p1(b):\n" ++
      "    extra = 1 if '--bump' in b.args else 0\n" ++
      "    b.case('suite_only', lambda: sum(range(100)) + extra, expect=sum(range(100)) + extra, iters=2, warmup=1)\n" ++
      "    if os.environ.get('MEL_TEST_SIDE') == 'B':\n" ++
      "        b.skip('a_only_case', 'not supported on B')\n" ++
      "    else:\n" ++
      "        b.case('a_only_case', lambda: 7, expect=7, iters=2, warmup=1)\n")
    let p1VerifyFlag := (p1Repo / "p1_verify_ran.txt").toString
    let p1Cfg := (p1Repo / "melpomene.toml").toString
    IO.FS.writeFile ⟨p1Cfg⟩ (
      "build_cmd = false\n" ++
      "min_stack_mb = 32\n" ++
      "[vars]\n" ++
      "data_root = \"${MEL_UNSET_P1_ROOT:-{repo_root}}\"\n" ++
      "data_dir = \"${MEL_UNSET_P1_DATA:-{data_root}/my data}\"\n" ++
      "scale_lit = \"${MEL_P1_SCALE_INJ:-{input}_lit}\"\n" ++
      "[runtimes]\n" ++
      "def_rt = \"./rt_a.sh\"\n" ++
      "alt_rt = \"./rt_b.sh\"\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"alpha\"\n" ++
      "command = \"{runtime} -c \\\"import os, sys; assert 'data_dir' not in os.environ; print(open(sys.argv[1]).read().strip())\\\" {data_dir}/{input}.txt\"\n" ++
      "runtimes = [\"def_rt\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"small\", \"big\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"beta\"\n" ++
      "command = \"{runtime} -c \\\"import sys; print(open(sys.argv[1]).read().strip())\\\" {data_dir}/{input}.txt\"\n" ++
      "runtimes = [\"def_rt\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"big\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"s\"\n" ++
      "suite = true\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' {p1Suite}\"\n" ++
      "runtimes = [\"def_rt\"]\n" ++
      "[[verify]]\n" ++
      "name = \"v_env\"\n" ++
      s!"command = \"\{runtime} -c \\\"import sys; assert open(sys.argv[1]).read().strip() == 'small_ok'; open('{p1VerifyFlag}', 'w').write('ok')\\\" \{data_dir}/small.txt\"\n")
    let _ ← execTimed #["git", "add", "."] p1Repo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] p1Repo.toString 5000
    -- build_timeout_seconds = 1 times out a sleeping build_cmd promptly
    let p1SlowBuildCfg := (p1Repo / "slow_build.toml").toString
    IO.FS.writeFile ⟨p1SlowBuildCfg⟩ (
      "build_cmd = \"/bin/sleep 10\"\n" ++
      "build_timeout_seconds = 1\n" ++
      "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo ok\"\n")
    let rBuildTo ← execTimed #[melBin, "compare", "--config", p1SlowBuildCfg, "--blocks", "4", "--min-win-blocks", "4"] "" 15000
    -- --all --base-runtime ./rt_a.sh --cand-runtime ./rt_b.sh (JSON; skips verify by default;
    -- also verifies `-- --bump` passes suite args ONLY to `{py_suite}` in mixed config!)
    let rRtAllJson ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json", "--", "--bump"] "" 30000
    let verifySkippedAll := !(← System.FilePath.pathExists ⟨p1VerifyFlag⟩)
    -- --all --verify runs [[verify]] with `{data_dir}` expanded (even with space in "my data")
    -- and JSON VerifyOutcome.command matches expanded path (no raw `{data_dir}`)
    let rRtAllVerify ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "--verify",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4"] "" 30000
    let verifyRanAll ← System.FilePath.pathExists ⟨p1VerifyFlag⟩
    let rRtAllVerifyJson ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "--verify",
      "-k", "beta", "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    let verifyCmdExpandedOk := rRtAllVerifyJson.succeeded &&
      !rRtAllVerifyJson.stdout.contains "{data_dir}" &&
      rRtAllVerifyJson.stdout.contains "my data/small.txt"
    -- --all -k big filters matrix displayIds & narrows out unmatched {py_suite} `s`
    let rRtAllFiltJson ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "-k", "big",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    -- --all -k a_only_case: active on rt_a.sh, skipped on rt_b.sh -> active-case intersection is empty -> exit 1!
    let rRtAllSkipBoth ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "-k", "a_only_case",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4"] "" 15000
    -- --bench alpha expands both matrix points (batch_k = 2); --bench alpha --input small emits single-cell JSON
    let rRtBenchMatJson ← execTimed #[melBin, "compare", "--config", p1Cfg, "--bench", "alpha",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 20000
    let rRtBenchOne ← execTimed #[melBin, "compare", "--config", p1Cfg, "--bench", "alpha", "--input", "small",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 20000
    let rRtBenchOneShapeOk := rRtBenchOne.succeeded && match Lean.Json.parse rRtBenchOne.stdout with
      | .ok j =>
        (j.getObjValAs? String "benchmark_id").toOption == some "alpha[input=small]" &&
        (j.getObjValAs? String "base_runtime").toOption == some "./rt_a.sh" &&
        !(j.getObjVal? "benchmarks").isOk
      | .error _ => false
    -- --all --list --base-runtime/--cand-runtime lists {py_suite} cases
    let rRtAllList ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "--list",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh", "--json"] "" 15000
    -- Upfront relative-executable preflight fails immediately on typo in `--cand-runtime`
    let rRtPreflightBad ← execTimed #[melBin, "compare", "--config", p1Cfg, "--bench", "beta",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_missing_typo.sh",
      "--blocks", "4", "--min-win-blocks", "4"] "" 10000
    let preflightOk := rRtPreflightBad.exitCode == 1 && rRtPreflightBad.stderr.contains "relative executable"
    -- Git-ref --all -k big filters matrix displayIds cleanly!
    let rGitAllFiltJson ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "-k", "big",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    -- Git-ref `--all -k` lazy filtering (skips unavailable runtime in excluded benchmark) + `@runtime` matching!
    let p1LazyCfg := (p1Repo / "lazy_and_sym.toml").toString
    IO.FS.writeFile ⟨p1LazyCfg⟩ (
      "build_cmd = false\n" ++
      "[runtimes]\n" ++
      "def_rt = \"./rt_a.sh\"\n" ++
      "alt_rt = \"./rt_b.sh\"\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"good_b\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "runtimes = [\"def_rt\", \"alt_rt\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"bad_rt_b\"\n" ++
      "command = \"{runtime} -c 'print(2)'\"\n" ++
      "runtimes = [\"no_such_runtime_xyz_999\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"excl_alt\"\n" ++
      "command = \"{runtime} -c 'print(3)' {input}\"\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"def_rt\", \"alt_rt\"]\n" ++
      "input = [\"only\"]\n" ++
      "exclude = [{ runtime = \"alt_rt\", input = \"only\" }]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"non_rt_suite\"\n" ++
      s!"command = \"'{pyBin}' '{pyAdapter}' {p1Suite}\"\n" ++
      "suite = true\n")
    -- Git-ref `--all -k alt_rt` skips `bad_rt_b` (never resolves missing runtime!) AND matches `good_b@alt_rt`!
    let rGitLazyAtRt ← execTimed #[melBin, "compare", "--config", p1LazyCfg, "--all", "-k", "good_b+alt_rt",
      "--base", "WORKTREE", "--cand", "WORKTREE",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    let gitLazyAtRtOk := rGitLazyAtRt.succeeded && match Lean.Json.parse rGitLazyAtRt.stdout with
      | .ok j =>
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 &&
          (arr[0]!.getObjValAs? String "benchmark_id").toOption == some "good_b" &&
          (arr[0]!.getObjValAs? String "runtime").toOption == some "alt_rt"
        | _ => false
      | .error _ => false
    -- Runtime-pair symmetry on `excl_alt`: `--all -k good_b,excl_alt` skips `excl_alt` (and skips `non_rt_suite`)
    -- identically in BOTH `def_rt vs alt_rt` and `alt_rt vs def_rt`, while `--bench excl_alt` fails closed in BOTH!
    let rSymAll1 ← execTimed #[melBin, "compare", "--config", p1LazyCfg, "--all", "-k", "good_b,excl_alt",
      "--base-runtime", "def_rt", "--cand-runtime", "alt_rt",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 25000
    let rSymAll2 ← execTimed #[melBin, "compare", "--config", p1LazyCfg, "--all", "-k", "good_b,excl_alt",
      "--base-runtime", "alt_rt", "--cand-runtime", "def_rt",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 25000
    let rSymBench1 ← execTimed #[melBin, "compare", "--config", p1LazyCfg, "--bench", "excl_alt",
      "--base-runtime", "def_rt", "--cand-runtime", "alt_rt",
      "--blocks", "4", "--min-win-blocks", "4"] "" 10000
    let rSymBench2 ← execTimed #[melBin, "compare", "--config", p1LazyCfg, "--bench", "excl_alt",
      "--base-runtime", "alt_rt", "--cand-runtime", "def_rt",
      "--blocks", "4", "--min-win-blocks", "4"] "" 10000
    -- Runtime-pair multi-cell `--smoke` on a 2-cell `{py_suite}` matrix
    let p1SmokeCfg := (p1Repo / "smoke_mat.toml").toString
    IO.FS.writeFile ⟨p1SmokeCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sm\"\n" ++
      "suite = true\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' {p1Suite}\"\n" ++
      "[benchmarks.matrix]\n" ++
      "args = [\"\", \"--bump\"]\n")
    let rRtSmokeMulti ← execTimed #[melBin, "compare", "--config", p1SmokeCfg, "--bench", "sm", "--smoke",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh", "--json"] "" 20000
    let smokeMultiOk := rRtSmokeMulti.succeeded && match Lean.Json.parse rRtSmokeMulti.stdout with
      | .ok j =>
        (j.getObjValAs? Bool "smoke").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "PARITY_OK" &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) => arr.size == 2
        | _ => false
      | .error _ => false
    -- `diagnose --scale` with `[vars]` (including live-env `{input}` injection resistance!)
    let p1ScaleCfg := (p1Repo / "scale_vars.toml").toString
    IO.FS.writeFile ⟨p1ScaleCfg⟩ (
      "build_cmd = false\n" ++
      "[vars]\n" ++
      "data_dir = \"{repo_root}/my data\"\n" ++
      "inj = \"${MEL_SCALE_INJ:-literal}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"scv\"\n" ++
      "command = \"{runtime} -c \\\"import sys; assert sys.argv[2] == '{' + 'input}_tag'; assert open(sys.argv[1]).read().strip() == 'small_ok'; sum(range(int(sys.argv[3])))\\\" {data_dir}/small.txt {inj} {input}\"\n" ++
      "scales = [\"100\", \"200\", \"400\"]\n" ++
      "runtimes = [\"./rt_a.sh\"]\n")
    let rDiagScaleVars ← execTimed #[melBin, "diagnose", "--config", p1ScaleCfg, "--bench", "scv",
      "--scale", "--reps", "1", "--json"] "" 20000 #[("MEL_SCALE_INJ", "{input}_tag")]
    -- Conflicts: --all + --bench, --all + --save, multi-cell --bench + --save fail closed
    let rRtAllBenchBad ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "--bench", "alpha",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh"] "" 10000
    let rRtAllSaveBad ← execTimed #[melBin, "compare", "--config", p1Cfg, "--all", "--save", "bad_all",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh"] "" 10000
    let rRtMatSaveBad ← execTimed #[melBin, "compare", "--config", p1Cfg, "--bench", "alpha", "--save", "bad_mat",
      "--base-runtime", "./rt_a.sh", "--cand-runtime", "./rt_b.sh"] "" 10000
    let benchIdsFromJson (raw : String) : Option (Array String × Option Nat × Option String) :=
      match Lean.Json.parse raw with
      | .ok j =>
        let bk := (j.getObjValAs? Nat "batch_k").toOption
        let br := (j.getObjValAs? String "base_runtime").toOption
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          some (arr.filterMap fun x => (x.getObjValAs? String "benchmark_id").toOption, bk, br)
        | _ => none
      | .error _ => none
    let symOk :=
      rSymAll1.succeeded && benchIdsFromJson rSymAll1.stdout == some (#["good_b"], none, some "def_rt") &&
      rSymAll2.succeeded && benchIdsFromJson rSymAll2.stdout == some (#["good_b"], none, some "alt_rt") &&
      rSymBench1.exitCode == 1 && rSymBench2.exitCode == 1
    let p1Ok :=
      rBuildTo.exitCode == 1 && rBuildTo.stderr.contains "timedOut=true" && rBuildTo.wallNs < 9000000000 &&
      rRtAllJson.succeeded && verifySkippedAll &&
      benchIdsFromJson rRtAllJson.stdout == some (#["alpha[input=small]", "alpha[input=big]", "beta[input=big]", "s"], some 4, some "./rt_a.sh") &&
      rRtAllVerify.succeeded && verifyRanAll && rRtAllVerify.stdout.contains "Verify [v_env@./rt_b.sh]: PASS" &&
      rRtAllVerify.stdout.contains "Summary (4 cells):" && verifyCmdExpandedOk &&
      rRtAllFiltJson.succeeded &&
      benchIdsFromJson rRtAllFiltJson.stdout == some (#["alpha[input=big]", "beta[input=big]"], some 2, some "./rt_a.sh") &&
      rRtAllSkipBoth.exitCode == 1 &&
      rRtBenchMatJson.succeeded &&
      benchIdsFromJson rRtBenchMatJson.stdout == some (#["alpha[input=small]", "alpha[input=big]"], some 2, some "./rt_a.sh") &&
      rRtBenchOneShapeOk &&
      rRtAllList.succeeded && rRtAllList.stdout.contains "suite_only" &&
      preflightOk &&
      rGitAllFiltJson.succeeded &&
      (match benchIdsFromJson rGitAllFiltJson.stdout with
       | some (ids, bk, _) => ids == #["alpha[input=big]", "beta[input=big]"] && bk == some 2
       | none => false) &&
      gitLazyAtRtOk && symOk && smokeMultiOk && rDiagScaleVars.succeeded &&
      rRtAllBenchBad.exitCode == 1 && rRtAllSaveBad.exitCode == 1 && rRtMatSaveBad.exitCode == 1
    if !p1Ok then
      IO.eprintln s!"  p1 fail: buildTo={rBuildTo.exitCode}({rBuildTo.stderr}) all={rRtAllJson.exitCode} ver={rRtAllVerify.exitCode} vcmd={verifyCmdExpandedOk} filt={rRtAllFiltJson.exitCode} skipBoth={rRtAllSkipBoth.exitCode} bmat={rRtBenchMatJson.exitCode} bone={rRtBenchOneShapeOk} list={rRtAllList.exitCode} pre={preflightOk} gfilt={rGitAllFiltJson.exitCode} glazy={gitLazyAtRtOk} sym={symOk} smk={smokeMultiOk} scv={rDiagScaleVars.exitCode}({rDiagScaleVars.stderr})\nALL:\n{rRtAllJson.stdout}\n{rRtAllJson.stderr}\nGLAZY:\n{rGitLazyAtRt.stdout}\n{rGitLazyAtRt.stderr}\nSYM1:\n{rSymAll1.stdout}\n{rSymAll1.stderr}\nSMK:\n{rRtSmokeMulti.stdout}\n{rRtSmokeMulti.stderr}"
    check "Phase 1 rpylean workflow: build_timeout_seconds, [vars] in command/verify/scale, --all/--all -k/--all -- <suite-args>/matrix --bench/multi-smoke with --base-runtime/--cand-runtime, symmetric exclude, preflight, and lazy @runtime -k" p1Ok

def runCliCoreTests : IO Unit := do
  testCli
  testStoreAndWorkflow
  testOutputConventions

end Test.CliCore
