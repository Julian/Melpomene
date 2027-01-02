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
import MelSuite

namespace Test.Suite

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

private def testSuite : IO Unit := do
  let pyAdapter ← adapterPath "python/mel_suite.py"
  -- Filter matching (OR, +-AND, !NOT), degenerate-pattern guard, worker env scrubbing, & default group derivation
  let (wEnv, wUnset) ← buildWorkerEnv
    #[("KEEP", "1"), ("MEL_SUITE_FILTER", "bad"), ("MEL_SUITE_WORKER", "0"), ("MEL_SUITE_JIT", "1"), ("MEL_SUITE_LIST", "1")]
    4242 #["MY_SEED"] none false
  check "Suite.matchesFilter (OR, +-AND, !NOT), hasEffectiveFilterTerms, and buildWorkerEnv work cleanly" (
    matchesFilter "fhir" "bench_is_valid[fhir-patient]" &&
    matchesFilter "is_valid,contains" "bench_contains[end]" &&
    !matchesFilter "is_valid,contains" "bench_sourcemeta[deno]" &&
    matchesFilter "!sourcemeta" "bench_contains[end]" &&
    !matchesFilter "!sourcemeta" "bench_sourcemeta[deno]" &&
    matchesFilter "is_valid,!fhir" "bench_is_valid[openapi-zuora]" &&
    !matchesFilter "is_valid,!fhir" "bench_is_valid[fhir-patient]" &&
    matchesFilter "is_valid+openapi,!zuora" "bench_is_valid[openapi31-petstore]" &&
    !matchesFilter "is_valid+openapi,!zuora" "bench_is_valid[fast-valid]" &&
    !matchesFilter "is_valid+openapi,!zuora" "bench_is_valid[openapi-zuora]" &&
    matchesFilter "is_valid+valid,contains+empty" "bench_contains[empty]" &&
    matchesFilter "" "anything" &&
    hasEffectiveFilterTerms "fhir" && hasEffectiveFilterTerms "!sourcemeta" &&
    hasEffectiveFilterTerms "a+b" &&
    !hasEffectiveFilterTerms "" && !hasEffectiveFilterTerms "," &&
    !hasEffectiveFilterTerms "!" && !hasEffectiveFilterTerms " , ! , + , " &&
    defaultSymbolIsOwned "validate" (some "/tmp/xyz/validator.py") &&
    wEnv.contains ("KEEP", "1") &&
    wEnv.contains ("MEL_SUITE_SEED", "4242") &&
    wEnv.contains ("MY_SEED", "4242") &&
    wEnv.contains ("MEL_SUITE_WORKER", "1") &&
    wEnv.contains ("MEL_SUITE_PROTOCOL", "1") &&
    wUnset.contains "MEL_SUITE_JIT" && wUnset.contains "MEL_SUITE_LIST" && wUnset.contains "MEL_SUITE_FILTER")
  check "Suite.deriveCaseGroup extracts bracket or :: prefix and falls back to full id" (
    deriveCaseGroup "bench_is_valid[fhir]" == "bench_is_valid" &&
    deriveCaseGroup "mod::fn" == "mod" &&
    deriveCaseGroup "plain_id" == "plain_id" &&
    deriveCaseGroup "[weird]" == "[weird]")

  -- Format duration, bytes, delta, factor, Amdahl, truncation, and canonical cell/extras label helpers
  check "Format.fmtDurationNs, fmtSignedDurationNs, fmtBytes, fmtDeltaBps, fmtFactor, fmtDeltaRange, fmtAmdahlSummary, truncRight, and cell labels work cleanly" (
    fmtDurationNs 42 == "42 ns" && fmtDurationNs 12340 == "12.34 us" &&
    fmtDurationNs 999994 == "999.99 us" && fmtDurationNs 999995 == "1.00 ms" &&
    fmtDurationNs 4560000 == "4.56 ms" && fmtDurationNs 999994999 == "999.99 ms" &&
    fmtDurationNs 999995000 == "1.00 s" && fmtDurationNs 1250000000 == "1.25 s" &&
    fmtSignedDurationNs 0 == "0 ns" && fmtSignedDurationNs (-18220000) == "-18.22 ms" &&
    fmtSignedDurationNs 5400 == "+5.40 us" &&
    fmtBytes 0 == "0 B" && fmtBytes 1023 == "1023 B" &&
    fmtBytes 1024 == "1.00 KiB" && fmtBytes 1536 == "1.50 KiB" &&
    fmtBytes 1048575 == "1.00 MiB" && fmtBytes (50 * 1024 * 1024) == "50.00 MiB" &&
    fmtBytes 1073741823 == "1.00 GiB" && fmtBytes (2684354560) == "2.50 GiB" &&
    fmtDeltaBps 0 == "0.00%" && fmtDeltaBps (-1822) == "-18.22%" && fmtDeltaBps 2500 == "+25.00%" &&
    fmtFactor 1.5 == "1.50x faster" && fmtFactor 0.5 == "2.00x slower" &&
    fmtFactor 1.0001 == "1.00x" && fmtFactor 0.9999 == "1.00x" && fmtFactor 0.0 == "n/a" &&
    fmtTimeDeltaWithFactor 1000 (-1822) 1.2228 == "-18.22%, 1.22x faster" &&
    fmtTimeDeltaWithFactor 1000 2500 0.80 == "+25.00%, 1.25x slower" &&
    fmtTimeDeltaWithFactor 1000 (-20) 1.002 == "-0.20%" &&
    fmtTimeDeltaWithFactor 0 0 0.0 == "n/a" &&
    fmtDeltaParenFactor (-1822) 1.2228 == "-18.22% (1.22x faster)" &&
    fmtDeltaRange 0.80 2.00 == "[range: -50.00% .. +25.00%]" &&
    fmtAmdahlSummary (.bound (mkRat 3 2)) (.bound (mkRat 3 2)) false == "max speedup <= 1.50x" &&
    fmtAmdahlSummary (.unavailable "parallel workload") (.bound (mkRat 3 2)) false == "max on-CPU speedup <= 1.50x; wall n/a: parallel workload" &&
    fmtAmdahlSummary (.unavailable "steady") (.bound (mkRat 3 2)) true == "max on-CPU speedup <= 1.50x" &&
    fmtVerdictReason "underpowered" == "underpowered; try increasing --blocks" &&
    fmtVerdictReason "below_layout_floor" 300 == "below 3.00% layout floor" &&
    truncRight "abcdefghij" 6 == "abc..." && truncRight "abc" 6 == "abc   " && truncRight "abcdef" 3 == "abc" &&
    ScalingClass.jsonName (.mixedQuadratic 6250) == "quadratic_mixed" &&
    ScalingClass.toString (.mixedQuadratic 6250) == "mixed linear + quadratic (62.50% quadratic at N_max)" &&
    ScalingClass.jsonName .logLinear == "n_log_n" && ScalingClass.toString .logLinear == "O(N log N)" &&
    formatCellLabel (some "val") (some "cpython") (some { extras := [] }) == some "val[extras=none]@cpython" &&
    formatCellLabel (some "val[extras=none]") (some "cpython") (some { extras := [] }) == some "val[extras=none]@cpython" &&
    formatRuntimeLabel "cpython" (some { extras := [] }) == "cpython[extras=none]" &&
    formatTargetTag (some "val") (some "cpython") false (some { extras := [] }) == " [val[extras=none]@cpython]" &&
    formatTargetTag (some "val[extras=none]") (some "cpython") true (some { extras := [] }) == " [val[extras=none]@cpython, jit]")

  -- Python adapter strips leading/trailing whitespace in `_full_id` and honors explicit `group=` + `iters=`
  if let some pyBin ← findInPath "python3" then
    IO.FS.withTempDir fun sd => do
      let countFile := (sd / "calls.txt").toString
      let scriptFile := (sd / "bench_lockwarm.py").toString
      IO.FS.writeFile ⟨scriptFile⟩ (
        "import atexit\n" ++
        "calls = [0]\n" ++
        "def work():\n" ++
        "    calls[0] += 1\n" ++
        "    return 1\n" ++
        "def bench_lw(b):\n" ++
        "    b.case(' case1 ', work, group=' grp ', expect=1, iters=7, warmup=7)\n" ++
        s!"    atexit.register(lambda: open({repr countFile}, 'w').write(str(calls[0])))\n")
      let ok ← match ← runSingleSuiteWorker #[pyBin, pyAdapter, scriptFile] sd.toString none #[] 1 15000 false with
        | .error _ => pure false
        | .ok sr =>
          let cnt := (← try IO.FS.readFile ⟨countFile⟩ catch _ => pure "").trimAscii.copy
          pure (cnt == "14" && sr.active.size == 1 && sr.active[0]!.id == "bench_lw[case1]" && sr.active[0]!.group == "grp")
      check "Python adapter honors explicit warmup + iters (7 + 7 = 14) and strips whitespace in _full_id" ok

  -- expandVerifyGates deduplicates `none` vs `some []` when effective uvSpec extras match, while keeping distinct extras separate
  let vgBaseCfg : Config := {
    verify := [{ name := some "unit", command := "{runtime} -c 'pass'" }]
  }
  let mkCell (rt exe : String) (ex? : Option MatrixExtrasOpt) (uvEx : List String) : CompareCell := {
    benchId? := some "b", runtime? := some rt, extras? := ex?,
    runtimeExe? := some exe, uvSpec? := some { python := "3.15", extras := uvEx },
    argv := #[exe], isJit := false
  }
  let vgSame ← expandVerifyGates vgBaseCfg #[
    mkCell "py" "/bin/sh" none [],
    mkCell "py" "/bin/sh" (some { extras := [] }) []
  ]
  let vgDiff ← expandVerifyGates vgBaseCfg #[
    mkCell "py" "/bin/sh" none ["fmt"],
    mkCell "py" "/bin/sh" (some { extras := [] }) []
  ]
  let vgOrder1 ← expandVerifyGates vgBaseCfg #[
    mkCell "py" "/bin/sh" none [],
    mkCell "py" "/bin/sh" (some { extras := [] }) [],
    mkCell "py" "/bin/sh" (some { extras := ["fmt"] }) ["fmt"]
  ]
  let vgOrder2 ← expandVerifyGates vgBaseCfg #[
    mkCell "py" "/bin/sh" (some { extras := [] }) [],
    mkCell "py" "/bin/sh" none [],
    mkCell "py" "/bin/sh" (some { extras := ["fmt"] }) ["fmt"]
  ]
  check "Runtime.expandVerifyGates deduplicates none vs some [] order-independently with identical effective extras and keeps differing defaults separate" (
    (match vgSame with | .ok gs => gs.size == 1 && (gs[0]?.map (·.effExtras?)) == some (some { extras := [] }) | _ => false) &&
    (match vgDiff with | .ok gs => gs.size == 2 | _ => false) &&
    (match vgOrder1, vgOrder2 with
     | .ok g1, .ok g2 => g1.size == 2 && g1.map (fun g => (g.name, g.extras?, g.effExtras?)) == g2.map (fun g => (g.name, g.extras?, g.effExtras?))
     | _, _ => false))

  -- expandVerifyGates expands `{runtime}` in `[[verify]].env` even when `command` does not contain `{runtime}`,
  -- populates `runtimeExe?`, and `uvVenvHasInstalledProject` / `runVerifyGatesLocal` recognizes `.mel_uv_project_installed` next to `runtimeExe?`
  let vgEnvCfg : Config := {
    verify := [
      { name := some "env_gate", command := "/bin/echo ok", env := [("TARGET_RT", "{runtime}"), ("KEEP", "lit")] },
      { name := none, command := "/bin/echo unnamed", env := [("RT_BIN", "{runtime}")] },
      { name := some "static_gate", command := "/bin/echo static", env := [("KEEP", "lit")] }
    ]
  }
  let vgEnvCells : Array CompareCell := #[
    { benchId? := some "b", runtime? := some "rtA", runtimeExe? := some "/bin/sh", argv := #["/bin/sh"], isJit := false },
    { benchId? := some "b", runtime? := some "rtB", runtimeExe? := some "/bin/echo", argv := #["/bin/echo"], isJit := false }
  ]
  let vgEnvRes ← expandVerifyGates vgEnvCfg vgEnvCells
  let vgEnvNoRt ← expandVerifyGates { verify := [{ name := some "env_gate", command := "/bin/echo ok", env := [("TARGET_RT", "{runtime}")] }] } #[
    { benchId? := some "b", runtime? := none, runtimeExe? := none, argv := #["/bin/echo"], isJit := false }
  ]
  let vgEnvEmpty ← expandVerifyGates { verify := [{ name := some "env_gate", command := "/bin/echo ok", env := [("TARGET_RT", "{runtime}")] }] } #[]
  let vgEnvOk :=
    (match vgEnvRes with
     | .ok gs =>
       match gs.toList with
       | [g0, g1, g2, g3, g4] =>
         g0.name == "env_gate@rtA" &&
         g0.runtime? == some "rtA" &&
         g0.runtimeExe? == some "/bin/sh" &&
         g0.command == "/bin/echo ok" &&
         g0.env == #[("TARGET_RT", "/bin/sh"), ("KEEP", "lit")] &&
         g1.name == "env_gate@rtB" &&
         g1.runtime? == some "rtB" &&
         g1.runtimeExe? == some "/bin/echo" &&
         g1.env == #[("TARGET_RT", "/bin/echo"), ("KEEP", "lit")] &&
         g2.name == "/bin/echo unnamed@rtA" &&
         g2.runtimeExe? == some "/bin/sh" &&
         g2.env == #[("RT_BIN", "/bin/sh")] &&
         g3.name == "/bin/echo unnamed@rtB" &&
         g3.runtimeExe? == some "/bin/echo" &&
         g3.env == #[("RT_BIN", "/bin/echo")] &&
         g4.name == "static_gate" &&
         g4.runtime? == none &&
         g4.runtimeExe? == none
       | _ => false
     | .error _ => false) &&
    !vgEnvNoRt.isOk && !vgEnvEmpty.isOk
  let vgInstalledMarkerOk ← IO.FS.withTempDir fun tmpDir => do
    let projVenv := tmpDir / "uv_proj_venv"
    let depsVenv := tmpDir / "uv_deps_venv"
    let noCfgVenv := tmpDir / "uv_nocfg_venv"
    let symVenv := tmpDir / "uv_sym_venv"
    IO.FS.createDirAll (projVenv / "bin")
    IO.FS.createDirAll (projVenv / "notbin")
    IO.FS.createDirAll (projVenv / "lib" / "python3.13" / "site-packages" / "mypkg")
    IO.FS.createDirAll (depsVenv / "bin")
    IO.FS.createDirAll (noCfgVenv / "bin")
    IO.FS.createDirAll (symVenv / "bin")
    let projPy := (projVenv / "bin" / "python").toString
    let notBinPy := (projVenv / "notbin" / "python").toString
    let depsPy := (depsVenv / "bin" / "python").toString
    let noCfgPy := (noCfgVenv / "bin" / "python").toString
    let symPy := (symVenv / "bin" / "python").toString
    IO.FS.writeFile ⟨projPy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨notBinPy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨depsPy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨noCfgPy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨symPy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile (projVenv / "pyvenv.cfg") "home = /usr/bin\n"
    IO.FS.writeFile (depsVenv / "pyvenv.cfg") "home = /usr/bin\n"
    IO.FS.writeFile (symVenv / "pyvenv.cfg") "home = /usr/bin\n"
    IO.FS.writeFile (projVenv / ".mel_uv_project_installed") "1\nmypkg/\n"
    IO.FS.writeFile (noCfgVenv / ".mel_uv_project_installed") "1\n"
    let _ ← execTimed #["/bin/ln", "-s", (projVenv / ".mel_uv_project_installed").toString, (symVenv / ".mel_uv_project_installed").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "+x", projPy, notBinPy, depsPy, noCfgPy, symPy] "" 5000
    let hasProj ← uvVenvHasInstalledProject projPy
    let hasDeps ← uvVenvHasInstalledProject depsPy
    let negNotBin ← uvVenvHasInstalledProject notBinPy
    let negNoCfg ← uvVenvHasInstalledProject noCfgPy
    let negSym ← uvVenvHasInstalledProject symPy
    let negRel ← uvVenvHasInstalledProject "bin/python"
    -- Verify `uvVenvOwnershipInfo` + `makeOwnershipFn` + `normDiffFileRoots` on site-packages
    let (uvSites, uvOwned) ← uvVenvOwnershipInfo #[projPy] (some projPy) #[]
    let spDir := uvSites.headD ""
    let defOwn := makeOwnershipFn [] [tmpDir.toString] uvSites uvOwned
    let expOwn := makeOwnershipFn ["mypkg/"] [tmpDir.toString] uvSites uvOwned
    let ownUnitOk :=
      uvSites.length == 1 && uvOwned == ["mypkg/"] &&
      defOwn "spin" (some s!"{spDir}/mypkg/mod.py") &&
      !defOwn "dep_fn" (some s!"{spDir}/thirdparty/dep.py") &&
      expOwn "spin" (some s!"{spDir}/mypkg/mod.py") &&
      !expOwn "dep_fn" (some s!"{spDir}/thirdparty/dep.py") &&
      normDiffFileRoots [tmpDir.toString, spDir] (some s!"{spDir}/mypkg/mod.py") == some "mypkg/mod.py"
    let projCfg : Config := {
      repoRoot := tmpDir.toString
      verify := [{
        name := some "check_installed_env"
        command := "/bin/sh -c 'test \"$PYTHONSAFEPATH\" = \"1\" && test -z \"${PYTHONPATH+x}\"'"
        env := [("TARGET_RT", "{runtime}")]
      }]
    }
    let projCells : Array CompareCell := #[{
      benchId? := some "b", runtime? := some "uv_proj", runtimeExe? := some projPy,
      uvSpec? := some { python := "3.13" }, argv := #[projPy], isJit := false
    }]
    let projRunOk ← match ← expandVerifyGates projCfg projCells tmpDir.toString false with
      | .error _ => pure false
      | .ok gs =>
        let gateExeOk := match gs.toList with
          | [g] => g.runtimeExe? == some projPy && g.env == #[("TARGET_RT", projPy)]
          | _   => false
        let (outs, failed?) ← runVerifyGatesLocal projCfg gs tmpDir.toString tmpDir.toString
        let outOk := match outs.toList with
          | [o] => o.passed
          | _   => false
        pure (gateExeOk && failed?.isNone && outOk)
    let depsCfg : Config := {
      repoRoot := tmpDir.toString
      verify := [{
        name := some "check_deps_env"
        command := "/bin/sh -c 'test -z \"${PYTHONSAFEPATH:-}\"'"
        env := [("TARGET_RT", "{runtime}")]
      }]
    }
    let depsCells : Array CompareCell := #[{
      benchId? := some "b", runtime? := some "uv_deps", runtimeExe? := some depsPy,
      uvSpec? := some { python := "3.13", noInstallProject := true }, argv := #[depsPy], isJit := false
    }]
    let depsRunOk ← match ← expandVerifyGates depsCfg depsCells tmpDir.toString false with
      | .error _ => pure false
      | .ok gs =>
        let gateExeOk := match gs.toList with
          | [g] => g.runtimeExe? == some depsPy
          | _   => false
        let (outs, failed?) ← runVerifyGatesLocal depsCfg gs tmpDir.toString tmpDir.toString
        let outOk := match outs.toList with
          | [o] => o.passed
          | _   => false
        pure (gateExeOk && failed?.isNone && outOk)
    return hasProj && !hasDeps && !negNotBin && !negNoCfg && !negSym && !negRel && ownUnitOk && projRunOk && depsRunOk
  check "Runtime.expandVerifyGates expands {runtime} in [[verify]].env (populating runtimeExe?), recognizes .mel_uv_project_installed next to runtimeExe?, and fails closed without active runtimes"
    (vgEnvOk && vgInstalledMarkerOk)

  -- Runtime.warnIdenticalExecutables detects same path, symlink, same-venv alias, and >64 KiB byte-for-byte copy,
  -- while allowing distinct PEP 405 virtualenvs sharing a base executable, distinct >64 KiB files, and missing files
  IO.FS.withTempDir fun tmpDir => do
    let fA := (tmpDir / "bin_a.sh").toString
    let fCopy := (tmpDir / "bin_copy.sh").toString
    let fDiff := (tmpDir / "bin_diff.sh").toString
    let fLink := (tmpDir / "bin_link.sh").toString
    let fMissing := (tmpDir / "does_not_exist.sh").toString
    IO.FS.writeFile ⟨fA⟩ "#!/bin/sh\necho identical_payload\n"
    IO.FS.writeFile ⟨fCopy⟩ "#!/bin/sh\necho identical_payload\n"
    IO.FS.writeFile ⟨fDiff⟩ "#!/bin/sh\necho different_payload\n"
    let _ ← execTimed #["/bin/chmod", "+x", fA, fCopy, fDiff] "" 5000
    let _ ← execTimed #["/bin/ln", "-s", fA, fLink] "" 5000
    -- Distinct PEP 405 virtualenvs symlinking to the SAME base executable vs aliases inside the SAME virtualenv
    let venvA := tmpDir / "venv_a"
    let venvB := tmpDir / "venv_b"
    IO.FS.createDirAll (venvA / "bin")
    IO.FS.createDirAll (venvB / "bin")
    IO.FS.writeFile (venvA / "pyvenv.cfg") "home = /usr/bin\nimplementation = CPython\n"
    IO.FS.writeFile (venvB / "pyvenv.cfg") "home = /usr/bin\nimplementation = CPython\n"
    let venvAPy := (venvA / "bin" / "python").toString
    let venvAPy3 := (venvA / "bin" / "python3").toString
    let venvBPy := (venvB / "bin" / "python").toString
    let _ ← execTimed #["/bin/ln", "-s", fA, venvAPy] "" 5000
    let _ ← execTimed #["/bin/ln", "-s", fA, venvAPy3] "" 5000
    let _ ← execTimed #["/bin/ln", "-s", fA, venvBPy] "" 5000
    -- Streaming chunked byte comparison across >64 KiB boundary (130 KiB files differing ONLY at last byte vs identical)
    let bigPrefix := ByteArray.mk (Array.replicate (130 * 1024 - 1) (UInt8.ofNat 65))
    let bigA := (tmpDir / "big_a.bin").toString
    let bigSame := (tmpDir / "big_same.bin").toString
    let bigDiffLast := (tmpDir / "big_diff_last.bin").toString
    IO.FS.writeBinFile ⟨bigA⟩ (bigPrefix.push (UInt8.ofNat 48))
    IO.FS.writeBinFile ⟨bigSame⟩ (bigPrefix.push (UInt8.ofNat 48))
    IO.FS.writeBinFile ⟨bigDiffLast⟩ (bigPrefix.push (UInt8.ofNat 49))
    let _ ← execTimed #["/bin/chmod", "+x", bigA, bigSame, bigDiffLast] "" 5000
    let wSame ← warnIdenticalExecutables fA fA
    let wRelSame ← warnIdenticalExecutables "./bin_a.sh" "./bin_a.sh" tmpDir.toString
    let wSymlink ← warnIdenticalExecutables fA fLink
    let wCopy ← warnIdenticalExecutables fA fCopy
    let wDiff ← warnIdenticalExecutables fA fDiff
    let wMissing ← warnIdenticalExecutables fA fMissing
    let wDistinctVenvs ← warnIdenticalExecutables venvAPy venvBPy
    let wDistinctVenvsRel ← warnIdenticalExecutables "./venv_a/bin/python" "./venv_b/bin/python" tmpDir.toString
    let wSameVenv ← warnIdenticalExecutables venvAPy venvAPy3
    let wBigSame ← warnIdenticalExecutables bigA bigSame
    let wBigDiffLast ← warnIdenticalExecutables bigA bigDiffLast
    check "Runtime.warnIdenticalExecutables handles same path, symlinks, distinct vs same PEP 405 virtualenvs, >64 KiB streaming byte comparisons, and distinct/missing files"
      (wSame.isSome && wRelSame.isSome && wSymlink.isSome && wCopy.isSome && wDiff.isNone && wMissing.isNone &&
       wDistinctVenvs.isNone && wDistinctVenvsRel.isNone && wSameVenv.isSome &&
       wBigSame.isSome && wBigDiffLast.isNone)

  -- Config suite, timeout_seconds, share_paths & ${ENV:-default}/{repo_root} expansion
  let cfgSuiteOk ← parseTomlString "share_paths = [\".cache/benchmarks/\"]\n[[benchmarks]]\nid = \"s\"\ncommand = \"./my-suite\"\nsuite = true\ntimeout_seconds = 600\n"
  let cfgSuiteBad ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\nsuite = \"yes\"\n"
  let cfgTimeoutZero ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\ntimeout_seconds = 0\n"
  let cfgTimeoutStr ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\ntimeout_seconds = \"60\"\n"
  let cfgShareAbs ← parseTomlString "share_paths = [\"/etc/passwd\"]\n"
  let cfgShareDotDot ← parseTomlString "share_paths = [\"../escape\"]\n"
  let cfgShareGit ← parseTomlString "share_paths = [\"sub/.git\"]\n"
  let cfgShareNul ← parseTomlString "share_paths = [\"foo\\u0000bar\"]\n"
  let expNested ← expandEnvAndVars "${MEL_UNSET_999:-{repo_root}/.cache/bench}" "/my/repo"
  let expDeepNested ← expandEnvAndVars "${MEL_UNSET_A:-${MEL_UNSET_B:-{repo_root}/deep}}" "/my repo/path"
  let expHome ← expandEnvAndVars "${HOME:-fallback}" "/my/repo"
  -- Live env var values containing `{repo_root}` or `${OTHER}` must NOT be re-expanded!
  let expNoReexpand ← expandEnvAndVars "{repo_root}/${LIVE_VAL}/end" "/my/repo" [] 16
    (lookupEnv := fun k => pure (if k == "LIVE_VAL" then some "{repo_root}/${OTHER}" else none))
  let spArgv ← Melpomene.Runtime.resolveTemplateArgvWithUvIO "python3 {repo_root}/bench.py" [] none false none false [] [] "/my repo/with spaces"
  check "Config parses suite, timeout_seconds, share_paths (rejecting abs/../.git/NUL), expands nested ${ENV:-default} without re-expanding live env values, and preserves spaces in {repo_root} argv tokens" (
    (match cfgSuiteOk with
     | .ok c =>
       c.sharePaths == [".cache/benchmarks"] &&
       c.benchmarks.head?.map (·.suite) == some true &&
       c.benchmarks.head?.bind (·.timeoutSeconds) == some 600
     | .error _ => false) &&
    !cfgSuiteBad.isOk && !cfgTimeoutZero.isOk && !cfgTimeoutStr.isOk &&
    !cfgShareAbs.isOk && !cfgShareDotDot.isOk && !cfgShareGit.isOk && !cfgShareNul.isOk &&
    expNested == "/my/repo/.cache/bench" &&
    expDeepNested == "/my repo/path/deep" &&
    !expHome.isEmpty && expHome != "fallback" &&
    expNoReexpand == "/my/repo/{repo_root}/${OTHER}/end" &&
    (match spArgv with
     | .ok (a, _, _, _) => a == #["python3", "/my repo/with spaces/bench.py"]
     | .error _ => false))

  -- checkSuitePairParity: reordered matching passes; count/group/skip/iters/parity/extra_info/drift (including parity drift!) fail
  let srBase : SuiteRunResult := {
    cases := #[
      { id := "grp[a]", group := "grp", totalNs := 2000, iters := 4, parity := some "true", extraInfo := some "{\"a\":1,\"b\":2}" },
      { id := "grp[b]", group := "custom", totalNs := 5000, iters := 1, parity := some "\"ok\"" },
      { id := "grp[s]", group := "grp", totalNs := 0, iters := 0, skipped := some "missing extra" }
    ]
  }
  let srReordered : SuiteRunResult := { cases := #[srBase.cases[1]!, srBase.cases[2]!, srBase.cases[0]!] }
  let srBadParity : SuiteRunResult := { cases := srBase.cases.set! 0 { srBase.cases[0]! with parity := some "false" } }
  let srBadIters : SuiteRunResult := { cases := srBase.cases.set! 0 { srBase.cases[0]! with iters := 5 } }
  let srBadExtra : SuiteRunResult := { cases := srBase.cases.set! 0 { srBase.cases[0]! with extraInfo := some "{\"a\":2}" } }
  let srBadSkip : SuiteRunResult := { cases := srBase.cases.set! 2 { srBase.cases[2]! with skipped := none, totalNs := 1, iters := 1 } }
  let srBadGroup : SuiteRunResult := { cases := srBase.cases.set! 1 { srBase.cases[1]! with group := "other" } }
  let srShort : SuiteRunResult := { cases := srBase.cases.extract 0 2 }
  let alignedOk := match checkSuitePairParity srBase srReordered (some srBase) with
    | .ok (bA, cA, sk) => bA.size == 2 && cA.size == 2 && sk.size == 1 && bA[0]!.id == "grp[a]" && cA[0]!.id == "grp[a]"
    | .error _ => false
  -- Cross-runtime skip intersection: allowSkipIntersection=true intersects active cases when one runtime skips,
  -- AND detects baseline<->candidate skip-side swaps across blocks!
  let (skipIntersectOk, skipSwapRejected) : Bool × Bool := match checkSuitePairParity srBase srBadSkip none true with
    | .ok (bA, cA, sk) =>
      let ok0 := bA.size == 2 && cA.size == 2 && sk.size == 1 &&
        (sk[0]?.bind (·.skipped)).map (fun s : String => s.contains "skipped on baseline") == some true
      let tmpl : SuiteRunResult := { cases := bA ++ sk }
      let sameSideOk := (checkSuitePairParity srBase srBadSkip (some tmpl) true).isOk
      let swapSideBad := !(checkSuitePairParity srBadSkip srBase (some tmpl) true).isOk
      (ok0 && sameSideOk, swapSideBad)
    | .error _ => (false, false)
  check "checkSuitePairParity aligns reordered runs, supports opt-in cross-runtime skip intersection (catching skip-side swaps), and rejects parity, iters, extra_info, skip, group, count, and across-block parity/iter drift" (
    alignedOk && skipIntersectOk && skipSwapRejected &&
    !(checkSuitePairParity srBase srBadParity none).isOk &&
    !(checkSuitePairParity srBase srBadIters none).isOk &&
    !(checkSuitePairParity srBase srBadExtra none).isOk &&
    !(checkSuitePairParity srBase srBadSkip none).isOk &&
    !(checkSuitePairParity srBase srBadGroup none).isOk &&
    !(checkSuitePairParity srBase srShort none).isOk &&
    !(checkSuitePairParity srBadIters srBadIters (some srBase)).isOk &&
    !(checkSuitePairParity srBadParity srBadParity (some srBase)).isOk)

  -- PyPy warmup regression check (1.1): no suite-wide _jit_compiles_total or 600ms bailout;
  -- Case #2 must reach PyPy's function_threshold (>=1650 calls) even after Case #1 compiled!
  let pyAdapterSrc ← IO.FS.readFile ⟨pyAdapter⟩
  let pypyScriptClean := !pyAdapterSrc.contains "_jit_compiles_total" && !pyAdapterSrc.contains "600_000_000"
  let mut pypyCase2Warmed := true
  if let some pyBin ← findInPath "python3" then
    pypyCase2Warmed ← IO.FS.withTempDir fun pypyDir => do
      let fakeModDir := pypyDir / "fake_pypyjit"
      IO.FS.createDirAll fakeModDir
      IO.FS.writeFile (fakeModDir / "pypyjit.py") (
        "defaults = {'function_threshold': 1619}\n" ++
        "_hook = None\n" ++
        "def set_compile_hook(fn):\n" ++
        "    global _hook\n" ++
        "    _hook = fn\n" ++
        "def trigger_compile():\n" ++
        "    if _hook is not None:\n" ++
        "        _hook(object())\n")
      let logFile := (pypyDir / "wcalls.log").toString
      let benchFile := (pypyDir / "bench_pypy_warm.py").toString
      IO.FS.writeFile ⟨benchFile⟩ (
        "import pypyjit, time\n" ++
        "c2_calls = [0]\n" ++
        "def f1():\n" ++
        "    pypyjit.trigger_compile()\n" ++
        "    return 1\n" ++
        "def f2():\n" ++
        "    c2_calls[0] += 1\n" ++
        "    # ~180 us busy loop so old 150 ms suite-wide bailout would have stopped around ~830 calls\n" ++
        "    t1 = time.perf_counter_ns() + 180_000\n" ++
        "    while time.perf_counter_ns() < t1:\n" ++
        "        pass\n" ++
        "    return 2\n" ++
        "def bench_warm(b):\n" ++
        "    b.case('c1', f1, expect=1, iters=1)\n" ++
        "    b.case('c2', f2, expect=2, iters=1)\n" ++
        "import atexit\n" ++
        "def _write_calls():\n" ++
        s!"    with open({repr logFile}, 'w') as _f:\n" ++
        "        _f.write(str(c2_calls[0]))\n" ++
        "atexit.register(_write_calls)\n")
      let res ← runSingleSuiteWorker #[pyBin, pyAdapter, benchFile] "" none #[("PYTHONPATH", fakeModDir.toString), ("MEL_SUITE_WARMUP_MS", "2000")] 1 30000 true
      let calls := (← try IO.FS.readFile ⟨logFile⟩ catch _ => pure "0").trimAscii.toNat?.getD 0
      return res.isOk && calls >= 1650
  check "PyPy warmup has no suite-wide _jit_compiles_total/600ms bailout and warms Case #2 past 1650 calls after Case #1 compiles"
    (pypyScriptClean && pypyCase2Warmed)

  -- End-to-end live CLI suite test with Python adapter, auto-calibration locking, bracketed case names,
  -- multi-rep diagnose measured timings, inherited MEL_SUITE_FILTER scrubbing, --all --filter, & error paths
  if (← findInPath "python3").isSome then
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
      IO.FS.createDirAll ⟨s!"{repoDir}/benches"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/pyproject.toml"⟩ "[project]\nname = \"suitetest\"\n"
      IO.FS.writeFile ⟨s!"{repoDir}/work.py"⟩ (
        "def alpha(n):\n    return sum(range(n))\n" ++
        "def beta(n):\n    return sum(range(n))\n")
      -- Leave `iters` unset on `list[int]` so auto-calibration locking is exercised,
      -- and verify bracketed names keep the `bench_alpha[...]` group prefix.
      IO.FS.writeFile ⟨s!"{repoDir}/benches/bench_demo.py"⟩ (
        "import work\n" ++
        "def bench_alpha(b):\n" ++
        "    if b.selected('list[int]'):\n" ++
        "        b.case('list[int]', work.alpha, 200, expect=19900, extra_info={'n': 200})\n" ++
        "    b.skip('opt', 'optional extra missing')\n" ++
        "def bench_beta(b):\n" ++
        "    if b.selected('work'):\n" ++
        "        b.case('work', work.beta, 400, expect=79800, iters=20, warmup=1)\n")
      IO.FS.writeFile ⟨s!"{repoDir}/melpomene.toml"⟩ (
        "build_cmd = false\n" ++
        "owned_prefixes = [\"work.py\"]\n" ++
        "[env]\n" ++
        "MEL_SUITE_TARGET_MS = \"1\"\n" ++
        "MEL_SUITE_SEED = \"12345\"\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"suite\"\n" ++
        "suite = true\n" ++
        s!"command = \"\{runtime} '{pyAdapter}' \{harness_root}/benches\"\n" ++
        "runtimes = [\"python3\"]\n" ++
        "[[verify]]\n" ++
        "name = \"clean_env\"\n" ++
        "command = \"{runtime} -c 'import os; assert all(k not in os.environ for k in (\\\"MEL_SUITE_WORKER\\\", \\\"MEL_SUITE_SEED\\\", \\\"MEL_SUITE_FILTER\\\"))'\"\n")
      let _ ← runGit #["add", "."]
      let _ ← runGit #["commit", "-m", "v1"]
      let sha1 ← runGit #["rev-parse", "HEAD"]
      let cfgPath := s!"{repoDir}/melpomene.toml"
      -- 1. Diagnose suite (multi-rep & -k filter) + Python live profiler
      let rcDiag ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--reps", "2", "-k", "alpha,beta", "--profiler", "python", "--json"
      ]
      -- Verify multi-rep diagnose reports measured reps (123000) rather than warmup (999000) AND scrubs inherited MEL_SUITE_FILTER
      let diagProbeScript := s!"{repoDir}/diag_rep_check.py"
      IO.FS.writeFile ⟨diagProbeScript⟩ (
        "import json, os, sys\n" ++
        "assert 'MEL_SUITE_FILTER' not in os.environ, 'leaked MEL_SUITE_FILTER'\n" ++
        "for line in sys.stdin:\n" ++
        "    req = json.loads(line)\n" ++
        "    if req['cmd'] == 'init':\n" ++
        "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'c1', 'iters': 1, 'warmup_iters': 1}]}), flush=True)\n" ++
        "    elif req['cmd'] == 'run':\n" ++
        "        ns = 123000 if req.get('phase') == 'measure' else 999000\n" ++
        "        print(json.dumps({'iters': req['iters'], 'total_ns': ns}), flush=True)\n" ++
        "    elif req['cmd'] == 'quit':\n" ++
        "        break\n")
      let melBin := ".lake/build/bin/mel"
      let diagCheckRes : ExecResult ←
        if ← isExecutable melBin then
          execTimed #[melBin, "diagnose", "--suite", "--reps", "2", "--profiler", "none", "--json",
                      "--cmd", s!"python3 {diagProbeScript}"] "" 30000 #[("MEL_SUITE_FILTER", "leaked_parent")]
        else
          throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"
      let diagMeasuredOk := diagCheckRes.succeeded && diagCheckRes.stdout.contains "\"ns_per_iter\": 123000" &&
        !diagCheckRes.stdout.contains "999000"
      -- 2. Probe suite (HEAD vs WORKTREE) in text mode + JSON mode with Python live profiler
      let rcProbeJson ← Melpomene.Cli.runCli [
        "probe", "--config", cfgPath, "--reps", "2", "--profiler", "python", "--json"
      ]
      let rcProbeText ← Melpomene.Cli.runCli [
        "probe", "--config", cfgPath, "--reps", "1", "--profiler", "none"
      ]
      -- 3. Compare suite (all cases text + JSON) + single-case filtered (-k list[int]) + --all -k alpha + [[verify]] scrubbing
      let rcCmpAll ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4"
      ]
      let rcCmpAllFilt ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--all", "-k", "alpha", "--base", sha1, "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcCmpOne ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "-k", "list[int]", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- 4. Parity mismatch: change work.alpha return value in WORKTREE
      IO.FS.writeFile ⟨s!"{repoDir}/work.py"⟩ (
        "def alpha(n):\n    return sum(range(n)) + 1\n" ++
        "def beta(n):\n    return sum(range(n))\n")
      IO.FS.writeFile ⟨s!"{repoDir}/benches/bench_demo.py"⟩ (
        "import work\n" ++
        "def bench_alpha(b):\n" ++
        "    if b.selected('list[int]'):\n" ++
        "        r = work.alpha(200)\n" ++
        "        b.case('list[int]', work.alpha, 200, parity=r, iters=20, warmup=1, extra_info={'n': 200})\n" ++
        "    b.skip('opt', 'optional extra missing')\n" ++
        "def bench_beta(b):\n" ++
        "    if b.selected('work'):\n" ++
        "        b.case('work', work.beta, 400, expect=79800, iters=20, warmup=1)\n")
      let rcCmpParity ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--no-verify", "--json"
      ]
      -- 5. Deterministic suite regression (alpha unchanged, beta +50% slower) -> exit 3 REGRESSION
      --    (synthetic total_ns avoids OS E-core scheduling drift flakes while exercising full CLI + Holm path)
      let regScript := s!"{repoDir}/reg_suite.py"
      IO.FS.writeFile ⟨regScript⟩ (
        "import json, sys\n" ++
        "is_cand = (sys.argv[1] == 'cand')\n" ++
        "beta_ns = 150000 if is_cand else 100000\n" ++
        "for line in sys.stdin:\n" ++
        "    req = json.loads(line)\n" ++
        "    if req['cmd'] == 'init':\n" ++
        "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'g[alpha]', 'iters': 10, 'warmup_iters': 0}, {'id': 'g[beta]', 'iters': 10, 'warmup_iters': 0}]}), flush=True)\n" ++
        "    elif req['cmd'] == 'run':\n" ++
        "        ns = 100000 if req['idx'] == 0 else beta_ns\n" ++
        "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
        "    elif req['cmd'] == 'quit':\n" ++
        "        break\n")
      let rcCmpReg ← Melpomene.Cli.runCli [
        "compare", "--suite", "--blocks", "8", "--min-win-blocks", "8", "--json",
        "--cmd-base", s!"python3 {regScript} base",
        "--cmd-cand", s!"python3 {regScript} cand"
      ]
      -- 6. --all --filter on non-suite & mixed suite/non-suite configs, --list, --harness-from cand,
      --    external --config anchor fallback, relative [[verify]] preflight, and error paths
      let nonSuiteCfg := s!"{repoDir}/nonsuite.toml"
      IO.FS.writeFile ⟨nonSuiteCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
        "[[benchmarks]]\nid = \"fast_one\"\ncommand = \"/bin/echo a\"\n" ++
        "[[benchmarks]]\nid = \"other_two\"\ncommand = \"/bin/echo b\"\n")
      let mixedCfg := s!"{repoDir}/mixed.toml"
      IO.FS.writeFile ⟨mixedCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
        s!"[[benchmarks]]\nid = \"s\"\nsuite = true\ncommand = \"python3 '{pyAdapter}' benches\"\n" ++
        "[[benchmarks]]\nid = \"plain\"\ncommand = \"/bin/echo a\"\n")
      let rcAllNonSuite ← Melpomene.Cli.runCli [
        "compare", "--config", nonSuiteCfg, "--all", "-k", "fast", "--base", "WORKTREE", "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcAllNonSuiteMiss ← Melpomene.Cli.runCli [
        "compare", "--config", nonSuiteCfg, "--all", "-k", "missing_999", "--base", "WORKTREE", "--cand", "WORKTREE"
      ]
      -- Mixed suite + non-suite `--all -k`: matches plain by id, or suite cases by case filter!
      let rcAllMixedPlain ← Melpomene.Cli.runCli [
        "compare", "--config", mixedCfg, "--all", "-k", "plain", "--base", "WORKTREE", "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcAllMixedSuite ← Melpomene.Cli.runCli [
        "compare", "--config", mixedCfg, "--all", "-k", "beta+work", "--base", "WORKTREE", "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      let rcAllMixedMiss ← Melpomene.Cli.runCli [
        "compare", "--config", mixedCfg, "--all", "-k", "no_such_999", "--base", "WORKTREE", "--cand", "WORKTREE"
      ]
      -- `--list` on diagnose, compare, and probe (including invalid --base rejection and multi-suite JSON)
      let rcListDiag ← Melpomene.Cli.runCli ["diagnose", "--config", cfgPath, "--list", "-k", "beta+work", "--json"]
      let rcListCmp ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--list", "--json"]
      let rcListProbe ← Melpomene.Cli.runCli ["probe", "--config", cfgPath, "--list"]
      let rcListBadBase ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--base", "no_such_ref_999", "--list"]
      let multiSuiteCfg := s!"{repoDir}/multi_suite.toml"
      IO.FS.writeFile ⟨multiSuiteCfg⟩ (
        "build_cmd = false\n" ++
        s!"[[benchmarks]]\nid = \"s1\"\ncommand = \"python3 '{pyAdapter}' benches\"\nsuite = true\n" ++
        s!"[[benchmarks]]\nid = \"s2\"\ncommand = \"python3 '{pyAdapter}' benches\"\nsuite = true\n")
      let rcListMulti ← Melpomene.Cli.runCli ["compare", "--config", multiSuiteCfg, "--all", "--list", "--json"]
      -- Mixed --all -k propagates syntax/import errors in suite instead of swallowing them
      let brokenBench := s!"{repoDir}/broken_bench.py"
      IO.FS.writeFile ⟨brokenBench⟩ "def broken(:\n"
      let brokenCfg := s!"{repoDir}/broken_mixed.toml"
      IO.FS.writeFile ⟨brokenCfg⟩ (
        "build_cmd = false\n" ++
        "[[benchmarks]]\nid = \"plain\"\ncommand = \"/bin/echo ok\"\n" ++
        s!"[[benchmarks]]\nid = \"bad_suite\"\ncommand = \"python3 '{pyAdapter}' broken_bench.py\"\nsuite = true\n")
      let rcBrokenMixed ← Melpomene.Cli.runCli [
        "compare", "--config", brokenCfg, "--all", "-k", "plain", "--base", "WORKTREE", "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4"
      ]
      -- `--harness-from cand`: add a brand-new case in WORKTREE -> default compare hits exit 5 PARITY_MISMATCH,
      -- while `--harness-from cand` runs WORKTREE's new harness on both refs (importing each ref's own `work.py`!) -> exit 0!
      IO.FS.writeFile ⟨s!"{repoDir}/work.py"⟩ (
        "def alpha(n):\n    return sum(range(n))\n" ++
        "def beta(n):\n    return sum(range(n))\n")
      IO.FS.writeFile ⟨s!"{repoDir}/benches/bench_demo.py"⟩ (
        "import work\n" ++
        "def bench_alpha(b):\n" ++
        "    if b.selected('list[int]'):\n" ++
        "        b.case('list[int]', work.alpha, 200, expect=19900, iters=10, warmup=1)\n" ++
        "    if b.selected('added_in_wt'):\n" ++
        "        b.case('added_in_wt', work.alpha, 100, expect=4950, iters=10, warmup=1)\n" ++
        "def bench_beta(b):\n" ++
        "    if b.selected('work'):\n" ++
        "        b.case('work', work.beta, 400, expect=79800, iters=10, warmup=1)\n")
      let rcAddedFail ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--blocks", "4", "--min-win-blocks", "4", "--no-verify", "--json"
      ]
      let rcHarnessCand ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--no-verify", "--json"
      ]
      let rcProbeHarness ← Melpomene.Cli.runCli [
        "probe", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "--harness-from", "cand", "--reps", "1", "--profiler", "none", "--json"
      ]
      -- Package-qualified helper import (`from mypkg.benches.helper import VAL`) added ONLY in WORKTREE
      -- works under `--harness-from cand` while still importing `mypkg.core` from each ref's own worktree!
      IO.FS.createDirAll ⟨s!"{repoDir}/mypkg/benches"⟩
      IO.FS.createDirAll ⟨s!"{repoDir}/mypkg/sub"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/__init__.py"⟩ ""
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/core.py"⟩ "def calc(n): return n + 1\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/benches/__init__.py"⟩ ""
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/benches/bench_base_only.py"⟩ (
        "import mypkg.core\n" ++
        "def bench_base_only(b):\n" ++
        "    b.case('c', mypkg.core.calc, 41, expect=42, iters=5, warmup=1)\n")
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/__init__.py"⟩ ""
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/lib.py"⟩ "def val(): return 10\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/bench_coloc.py"⟩ (
        "import mypkg.sub.lib\n" ++
        "def bench_coloc(b):\n" ++
        "    b.case('coloc', mypkg.sub.lib.val, parity=mypkg.sub.lib.val(), iters=5, warmup=1)\n")
      -- Subdir config with `{repo_root}/benches` tests subdir-relative `{repo_root}` rewriting under `--harness-from base`
      IO.FS.createDirAll ⟨s!"{repoDir}/subproj/benches"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/subproj/benches/bench_sub.py"⟩ (
        "def bench_sub(b):\n" ++
        "    b.case('s', lambda: 7, expect=7, iters=5, warmup=1)\n")
      IO.FS.writeFile ⟨s!"{repoDir}/subproj/melpomene.toml"⟩ (
        "build_cmd = false\n" ++
        "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
        s!"[[benchmarks]]\nid = \"sub\"\ncommand = \"python3 '{pyAdapter}' \{harness_root}/benches\"\nsuite = true\n")
      let _ ← runGit #["add", "mypkg", "subproj"]
      let _ ← runGit #["commit", "-m", "add mypkg and subproj base"]
      let shaPkg ← runGit #["rev-parse", "HEAD"]
      -- Add helper + bench in WORKTREE (and keep `mypkg.core` matching for rcPkgHarness, then diverge
      -- `mypkg.core` and `mypkg.sub.lib` to prove BOTH load from each ref's own worktree without shadowing!).
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/benches/helper.py"⟩ "VAL = 41\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/benches/bench_pkg.py"⟩ (
        "from mypkg.benches.helper import VAL\n" ++
        "import mypkg.core\n" ++
        "def bench_pkg(b):\n" ++
        "    b.case('c', mypkg.core.calc, VAL, expect=42, iters=5, warmup=1)\n")
      let pkgCfg := s!"{repoDir}/pkg_harness.toml"
      IO.FS.writeFile ⟨pkgCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
        s!"[[benchmarks]]\nid = \"pkg\"\ncommand = \"python3 '{pyAdapter}' \{harness_root}/mypkg/benches\"\nsuite = true\n")
      let rcPkgHarness ← Melpomene.Cli.runCli [
        "compare", "--config", pkgCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- `--harness-from base` with `{harness_root}/mypkg/benches` must run `shaPkg`'s bench_base_only (ignoring bench_pkg added in WORKTREE)
      let rcPkgHarnessBase ← Melpomene.Cli.runCli [
        "compare", "--config", pkgCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "base", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- Subdir config (`subproj/melpomene.toml`) with `{harness_root}/benches` under `--harness-from base` must preserve `subproj/`!
      IO.FS.writeFile ⟨s!"{repoDir}/subproj/benches/bench_sub.py"⟩ (
        "def bench_sub(b):\n" ++
        "    b.case('s', lambda: 7, expect=7, iters=5, warmup=1)\n" ++
        "    b.case('extra_wt', lambda: 9, expect=9, iters=5, warmup=1)\n")
      let rcSubprojHarnessBase ← Melpomene.Cli.runCli [
        "compare", "--config", s!"{repoDir}/subproj/melpomene.toml", "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "base", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- Diverge `mypkg/core.py` AND colocated `mypkg/sub/lib.py` in WORKTREE (changing byte lengths so
      -- CPython's 1-second `(mtime, size)` `.pyc` cache always invalidates): BOTH must return PARITY_MISMATCH
      -- (exit 5) under `--harness-from cand`, proving neither `mypkg.core` nor colocated `mypkg.sub.lib` is shadowed!
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/core.py"⟩ "def calc(n): return n + 100\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/benches/bench_pkg.py"⟩ (
        "from mypkg.benches.helper import VAL\n" ++
        "import mypkg.core\n" ++
        "def bench_pkg(b):\n" ++
        "    b.case('c', mypkg.core.calc, VAL, parity=mypkg.core.calc(VAL), iters=5, warmup=1)\n")
      let rcPkgCoreIsolated ← Melpomene.Cli.runCli [
        "compare", "--config", pkgCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "cand", "-k", "bench_pkg", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/lib.py"⟩ "def val(): return 999\n"
      let colocCfg := s!"{repoDir}/coloc_harness.toml"
      IO.FS.writeFile ⟨colocCfg⟩ (
        "build_cmd = false\n" ++
        s!"[[benchmarks]]\nid = \"coloc\"\ncommand = \"python3 '{pyAdapter}' \{harness_root}/mypkg/sub\"\nsuite = true\n")
      let rcColocIsolated ← Melpomene.Cli.runCli [
        "compare", "--config", colocCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/core.py"⟩ "def calc(n): return n + 1\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/lib.py"⟩ "def val(): return 10\n"
      -- Nested subpackage & PEP 420 namespace package (`ns_benches/sub/bench_ns.py` with NO `__init__.py`!)
      -- importing `from ns_benches.common import NS_VAL` added ONLY in WORKTREE while isolating `ns_lib/mod.py`!
      IO.FS.createDirAll ⟨s!"{repoDir}/ns_lib"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/ns_lib/__init__.py"⟩ ""
      IO.FS.writeFile ⟨s!"{repoDir}/ns_lib/mod.py"⟩ "def compute(x): return x + 5\n"
      let _ ← runGit #["add", "ns_lib"]
      let _ ← runGit #["commit", "-m", "add ns_lib"]
      let shaNs ← runGit #["rev-parse", "HEAD"]
      IO.FS.createDirAll ⟨s!"{repoDir}/ns_benches/sub"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/ns_benches/common.py"⟩ "NS_VAL = 37\n"
      IO.FS.writeFile ⟨s!"{repoDir}/ns_benches/sub/bench_ns.py"⟩ (
        "from ns_benches.common import NS_VAL\n" ++
        "import ns_lib.mod\n" ++
        "def bench_ns(b):\n" ++
        "    b.case('ns_case', ns_lib.mod.compute, NS_VAL, parity=ns_lib.mod.compute(NS_VAL), iters=5, warmup=1)\n")
      let nsCfg := s!"{repoDir}/ns_harness.toml"
      IO.FS.writeFile ⟨nsCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
        s!"[[benchmarks]]\nid = \"ns\"\ncommand = \"python3 '{pyAdapter}' \{harness_root}/ns_benches/sub\"\nsuite = true\n")
      let rcNsHarnessOk ← Melpomene.Cli.runCli [
        "compare", "--config", nsCfg, "--base", shaNs, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      IO.FS.writeFile ⟨s!"{repoDir}/ns_lib/mod.py"⟩ "def compute(x): return x + 99\n"
      let rcNsLibIsolated ← Melpomene.Cli.runCli [
        "compare", "--config", nsCfg, "--base", shaNs, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      IO.FS.writeFile ⟨s!"{repoDir}/ns_lib/mod.py"⟩ "def compute(x): return x + 5\n"
      -- Relative [[verify]] typo fails preflight BEFORE worktree creation
      let badVerifyCfg := s!"{repoDir}/bad_verify.toml"
      IO.FS.writeFile ⟨badVerifyCfg⟩ (
        "build_cmd = false\n" ++
        "[[benchmarks]]\nid = \"ok\"\ncommand = \"/bin/echo hi\"\n" ++
        "[[verify]]\nname = \"typo\"\ncommand = \".nox/missing_env/bin/python -V\"\n")
      let rcBadVerifyPre ← Melpomene.Cli.runCli [
        "compare", "--config", badVerifyCfg, "--base", sha1, "--cand", "WORKTREE", "--blocks", "4", "--min-win-blocks", "4"
      ]
      -- External --config outside any git repo falls back to CWD for relative paths
      let rcExtCfg ← IO.FS.withTempDir fun extDir => do
        let extCfg := (extDir / "ext.toml").toString
        IO.FS.writeFile ⟨extCfg⟩ (
          "build_cmd = false\n" ++
          "[[benchmarks]]\nid = \"b\"\ncommand = \"/bin/echo ext_ok\"\n")
        Melpomene.Cli.runCli ["diagnose", "--config", extCfg, "--reps", "1", "--profiler", "none", "--json"]
      let rcEmptyFilt ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--filter", "   "]
      let rcDegenFilt ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--filter", " , ! , + "]
      let rcDiagProfSuite ← Melpomene.Cli.runCli ["diagnose", "--profile", "/tmp/none.folded", "--suite"]
      let rcDiagProfFilt ← Melpomene.Cli.runCli ["diagnose", "--profile", "/tmp/none.folded", "-k", "foo"]
      let rcDiagProfList ← Melpomene.Cli.runCli ["diagnose", "--profile", "/tmp/none.folded", "--list"]
      let rcZeroCases ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base", sha1, "--cand", "WORKTREE",
        "-k", "no_such_case_999", "--blocks", "4", "--min-win-blocks", "4"
      ]
      let rcAllSuite ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--all", "--suite"]
      let rcNonSuiteFilt ← Melpomene.Cli.runCli [
        "compare", "--cmd-base", "/bin/echo hi", "--cmd-cand", "/bin/echo hi", "-k", "foo"
      ]
      let wtOut ← runGit #["worktree", "list", "--porcelain"]
      let wtCount := (wtOut.splitOn "\n").countP (·.startsWith "worktree ")
      check "CLI suite mode (adapters/python/mel_suite.py) runs diagnose/probe/compare, locks auto-calibration, reports measured reps, supports --list, mixed --all -k, --harness-from cand, relative verify preflight, external --config, detects parity (exit 5) & Holm regression (exit 3), and cleans all worktrees"
        (rcDiag == 0 && diagMeasuredOk && rcProbeJson == 0 && rcProbeText == 0 &&
         rcCmpAll == 0 && rcCmpAllFilt == 0 && rcCmpOne == 0 &&
         rcCmpParity == 5 && rcCmpReg == 3 &&
         rcAllNonSuite == 0 && rcAllNonSuiteMiss == 1 &&
         rcAllMixedPlain == 0 && rcAllMixedSuite == 0 && rcAllMixedMiss == 1 &&
         rcListDiag == 0 && rcListCmp == 0 && rcListProbe == 0 &&
         rcListBadBase == 1 && rcListMulti == 0 && rcBrokenMixed == 1 &&
         rcAddedFail == 5 && rcHarnessCand == 0 && rcProbeHarness == 0 &&
         rcPkgHarness == 0 && rcPkgHarnessBase == 0 && rcSubprojHarnessBase == 0 &&
         rcPkgCoreIsolated == 5 && rcColocIsolated == 5 &&
         rcNsHarnessOk == 0 && rcNsLibIsolated == 5 &&
         rcBadVerifyPre == 1 && rcExtCfg == 0 &&
         rcEmptyFilt == 1 && rcDegenFilt == 1 && rcDiagProfSuite == 1 && rcDiagProfFilt == 1 && rcDiagProfList == 1 &&
         rcZeroCases == 1 && rcAllSuite == 1 && rcNonSuiteFilt == 1 &&
         wtCount == 1)

      -- 7. Independent-wave {py_suite} worker edge cases: late-binding lambda closure snapshot,
      --    reordered cases aligned by id, fd-1 stdout parity (init + per-case), all-skipped failure,
      --    and SIGALRM worker timeout enforcement.
      IO.FS.withTempDir fun wDir => do
        let wCfg := (wDir / "relaxed.toml").toString
        IO.FS.writeFile ⟨wCfg⟩ (
          "build_cmd = false\n" ++
          "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n")
        let bLambda := (wDir / "bench_lambda.py").toString
        IO.FS.writeFile ⟨bLambda⟩ (
          "import functools\n" ++
          "def _kw_target(name='def'):\n" ++
          "    return name\n" ++
          "def bench_closures(b):\n" ++
          "    for k in (1, 2, 3):\n" ++
          "        b.case(f'k{k}', lambda: k * 10, expect=k * 10, iters=5, warmup=1)\n" ++
          "        def _helper():\n" ++
          "            return k * 2\n" ++
          "        def _outer():\n" ++
          "            return _helper()\n" ++
          "        b.case(f'nested{k}', _outer, expect=k * 2, iters=5, warmup=1)\n" ++
          "        def _pbase(add):\n" ++
          "            return k * 10 + add\n" ++
          "        b.case(f'part{k}', functools.partial(_pbase, 1), expect=k * 10 + 1, iters=5, warmup=1)\n" ++
          "        def _even(m):\n" ++
          "            return k if m == 0 else _odd(m - 1)\n" ++
          "        def _odd(m):\n" ++
          "            return -k if m == 0 else _even(m - 1)\n" ++
          "        b.case(f'mut{k}', _even, 4, expect=k, iters=5, warmup=1)\n" ++
          "    b.case('kw', _kw_target, name='ok_kw', expect='ok_kw', iters=5, warmup=1)\n")
        let rcLambda ← Melpomene.Cli.runCli [
          "compare", "--suite", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bLambda}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bLambda}"
        ]
        -- Worker crashing before emitting RPC JSON must report real exit code (exit=7), NOT SIGKILL (-9)!
        let bCrash := (wDir / "bench_crash.py").toString
        IO.FS.writeFile ⟨bCrash⟩ "import os, sys\nsys.stderr.write('boom_trace\\n')\nsys.stderr.flush()\nos._exit(7)\n"
        let crashRes ← listSuiteWorkerCases #["python3", pyAdapter, bCrash] "" none #[] 15000
        let crashExitOk := match crashRes with
          | .error e => e.contains "exit=7" && e.contains "boom_trace" && !e.contains "exit=-9"
          | .ok _    => false
        check "worker init crash reports actual exit status and stderr traceback (no SIGKILL race)" crashExitOk
        -- Identical stdout-printing case with auto-calibration (iters=None) must NOT false-parity-fail during warmup
        let bStdSame := (wDir / "bench_std_same.py").toString
        IO.FS.writeFile ⟨bStdSame⟩ (
          "def bench_same_out(b):\n" ++
          "    def f():\n        print('same_out')\n        return 42\n" ++
          "    b.case('p', f, expect=42)\n")
        let rcStdSame ← Melpomene.Cli.runCli [
          "compare", "--suite", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bStdSame}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bStdSame}"
        ]
        -- Reordered cases between baseline and candidate align by id cleanly
        let bOrdA := (wDir / "bench_ord_a.py").toString
        let bOrdB := (wDir / "bench_ord_b.py").toString
        IO.FS.writeFile ⟨bOrdA⟩ (
          "def bench_g(b):\n" ++
          "    b.case('first', lambda: 1, expect=1, iters=5, warmup=1)\n" ++
          "    b.case('second', lambda: 2, expect=2, iters=5, warmup=1)\n")
        IO.FS.writeFile ⟨bOrdB⟩ (
          "def bench_g(b):\n" ++
          "    b.case('second', lambda: 2, expect=2, iters=5, warmup=1)\n" ++
          "    b.case('first', lambda: 1, expect=1, iters=5, warmup=1)\n")
        let rcReorder ← Melpomene.Cli.runCli [
          "compare", "--suite", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bOrdA}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bOrdB}"
        ]
        -- fd-1 stdout mismatch inside case and during module init both fail closed with exit 5
        let bStdA := (wDir / "bench_std_a.py").toString
        let bStdB := (wDir / "bench_std_b.py").toString
        IO.FS.writeFile ⟨bStdA⟩ (
          "def bench_s(b):\n" ++
          "    def f():\n        print('out_a')\n        return 1\n" ++
          "    b.case('p', f, expect=1, iters=1, warmup=1)\n")
        IO.FS.writeFile ⟨bStdB⟩ (
          "def bench_s(b):\n" ++
          "    def f():\n        print('out_b')\n        return 1\n" ++
          "    b.case('p', f, expect=1, iters=1, warmup=1)\n")
        let rcStdCase ← Melpomene.Cli.runCli [
          "compare", "--suite", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bStdA}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bStdB}"
        ]
        let bInitA := (wDir / "bench_init_a.py").toString
        let bInitB := (wDir / "bench_init_b.py").toString
        IO.FS.writeFile ⟨bInitA⟩ "print('init_a')\ndef bench_i(b):\n    b.case('x', lambda: 1, expect=1, iters=1, warmup=1)\n"
        IO.FS.writeFile ⟨bInitB⟩ "print('init_b')\ndef bench_i(b):\n    b.case('x', lambda: 1, expect=1, iters=1, warmup=1)\n"
        let rcStdInit ← Melpomene.Cli.runCli [
          "compare", "--suite", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bInitA}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bInitB}"
        ]
        -- All-skipped suite fails cleanly
        let bSkip := (wDir / "bench_skip.py").toString
        IO.FS.writeFile ⟨bSkip⟩ "def bench_sk(b):\n    b.skip('only', 'disabled')\n"
        let rcListAllSkip ← Melpomene.Cli.runCli [
          "compare", "--suite", "--list", "--cmd-base", s!"python3 '{pyAdapter}' {bSkip}", "--cmd-cand", s!"python3 '{pyAdapter}' {bSkip}"
        ]
        let rcAllSkip ← Melpomene.Cli.runCli [
          "compare", "--suite", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bSkip}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bSkip}"
        ]
        -- Worker parent-enforced wall-clock timeout (even if child ignores SIGALRM or hangs in init/atexit!),
        -- nested `def` closure snapshot in loops, and zero-execution `--list` (`MEL_SUITE_LIST=1`)
        let bDefLoop := (wDir / "bench_defloop.py").toString
        IO.FS.writeFile ⟨bDefLoop⟩ (
          "def bench_defs(b):\n" ++
          "    for k in (1, 2, 3):\n" ++
          "        def run_k(): return k * 7\n" ++
          "        b.case(f'd{k}', run_k, expect=k * 7, iters=3, warmup=1)\n")
        let rcDefLoop ← Melpomene.Cli.runCli [
          "compare", "--suite", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 '{pyAdapter}' {bDefLoop}",
          "--cmd-cand", s!"python3 '{pyAdapter}' {bDefLoop}"
        ]
        let bNoExecList := (wDir / "bench_noexec.py").toString
        IO.FS.writeFile ⟨bNoExecList⟩ (
          "def bench_ne(b):\n" ++
          "    def boom(): raise RuntimeError('must_not_run_on_list')\n" ++
          "    b.case('c1', boom, expect=1)\n")
        let rcListNoExec ← Melpomene.Cli.runCli [
          "diagnose", "--suite", "--list", "--cmd", s!"python3 '{pyAdapter}' {bNoExecList}"
        ]
        let bSlow := (wDir / "bench_slow.py").toString
        IO.FS.writeFile ⟨bSlow⟩ (
          "import signal, time\n" ++
          "signal.signal(signal.SIGALRM, signal.SIG_IGN)\n" ++
          "def bench_sl(b):\n" ++
          "    b.case('hang', time.sleep, 5.0, iters=1, warmup=0)\n")
        let t0 ← IO.monoNanosNow
        let slowRes ← runSingleSuiteWorker #["python3", pyAdapter, bSlow] "" none #[] 1 900
        let slowElapsed := (← IO.monoNanosNow) - t0
        let slowTimedOut := !slowRes.isOk && slowElapsed < 3500000000
        -- Init-phase hang (before RPC loop) also terminates cleanly via parent timeout
        let bInitHang := (wDir / "bench_inithang.py").toString
        IO.FS.writeFile ⟨bInitHang⟩ "import time\ntime.sleep(5.0)\ndef bench_ih(b):\n    b.case('x', lambda: 1)\n"
        let t1 ← IO.monoNanosNow
        let initHangRes ← runSingleSuiteWorker #["python3", pyAdapter, bInitHang] "" none #[] 1 900
        let initHangElapsed := (← IO.monoNanosNow) - t1
        let initHangTimedOut := !initHangRes.isOk && initHangElapsed < 3500000000
        check "Independent-wave Python adapter worker snapshots lambda & nested def closures, zero-executes --list, avoids kwarg collision, passes identical stdout-printing cases, aligns reordered cases, detects init & per-case fd-1 stdout parity mismatch (exit 5), lists all-skipped suites cleanly while rejecting them on compare, and enforces parent-side timeouts even against SIGALRM-ignoring and init-hanging children"
          (rcLambda == 0 && rcDefLoop == 0 && rcListNoExec == 0 && rcStdSame == 0 && rcReorder == 0 &&
           rcStdCase == 5 && rcStdInit == 5 && rcListAllSkip == 0 && rcAllSkip == 1 &&
           slowTimedOut && initHangTimedOut)


private def testLanguageAgnosticWorkerProtocol : IO Unit := do
  IO.println "\n=== Language-Agnostic Suite Worker Protocol v1 & Diagnostics Tests ==="
  let melBin := ".lake/build/bin/mel"
  if !(← isExecutable melBin) then
    throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"

  -- 1. Pure unit tests: boolean `suite`, `seed_env`, and `{harness_root}` reservation/late-binding
  let isErr {ε α : Type} : Except ε α → Bool
    | .error _ => true
    | .ok _    => false
  let cfgSuiteOk := match ← parseTomlString (
    "build_cmd = false\n" ++
    "[[benchmarks]]\n" ++
    "id = \"w_ext\"\n" ++
    "command = \"./roche-bench run\"\n" ++
    "suite = true\n" ++
    "seed_env = [\"RUST_HASH_SEED\", \"GO_SEED\"]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"w_optout\"\n" ++
    "command = \"python3 bench.py\"\n" ++
    "suite = true\n" ++
    "seed_env = []\n" ++
    "[[benchmarks]]\n" ++
    "id = \"w_default\"\n" ++
    "command = \"python3 bench.py\"\n" ++
    "suite = true\n" ++
    "[[benchmarks]]\n" ++
    "id = \"plain_f\"\n" ++
    "command = \"./plain\"\n" ++
    "suite = false\n" ++
    "[[benchmarks]]\n" ++
    "id = \"plain_def\"\n" ++
    "command = \"./default\"\n") with
    | .ok cfg =>
      match cfg.benchmarks with
      | [b1, bOptOut, bDef, b2, b3] =>
        b1.suite && b1.seedEnv? == some ["RUST_HASH_SEED", "GO_SEED"] &&
        bOptOut.suite && bOptOut.seedEnv? == some [] &&
        bDef.suite && bDef.seedEnv?.isNone &&
        !b2.suite && !b3.suite
      | _ => false
    | .error _ => false
  let cfgBadSuiteStr := isErr (← parseTomlString "[[benchmarks]]\nid = \"x\"\ncommand = \"./x\"\nsuite = \"worker\"\n")
  let cfgSeedNonSuite := isErr (← parseTomlString "[[benchmarks]]\nid = \"x\"\ncommand = \"./x\"\nseed_env = [\"FOO\"]\n") &&
    isErr (← parseTomlString "[[benchmarks]]\nid = \"x\"\ncommand = \"./x\"\nseed_env = []\n")
  let cfgSeedMelPfx := isErr (← parseTomlString "[[benchmarks]]\nid = \"x\"\ncommand = \"./x\"\nsuite = true\nseed_env = [\"MEL_SUITE_SEED\"]\n")
  let cfgSeedBadKey := isErr (← parseTomlString "[[benchmarks]]\nid = \"x\"\ncommand = \"./x\"\nsuite = true\nseed_env = [\"BAD=KEY\"]\n")
  -- Top-level [matrix] runtime inheritance into [benchmarks.matrix] (extras + exclude)
  let matInheritOk := match ← parseTomlString (
    "[runtimes]\n" ++
    "cpython = \"uv:3.15\"\n" ++
    "pypy = \"uv:pypy3.12\"\n" ++
    "[matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"formats\"\n" ++
    "command = \"{runtime} -m mel_suite benches\"\n" ++
    "suite = true\n" ++
    "[benchmarks.matrix]\n" ++
    "extras = [[\"format\"], [\"format-nongpl\"]]\n" ++
    "exclude = [{ runtime = \"pypy\", extras = [\"format\"] }]\n") with
    | .ok cfg =>
      match cfg.benchmarks.head? with
      | some b =>
        let singleOk := match expandBenchmarkMatrix cfg b none none with
          | .ok pts =>
            pts.map (fun p => (p.displayId, p.runtime?, p.extras?)) ==
              #[("formats[extras=format]", some "cpython", some { extras := ["format"] }),
                ("formats[extras=format-nongpl]", some "cpython", some { extras := ["format-nongpl"] }),
                ("formats[extras=format-nongpl]", some "pypy", some { extras := ["format-nongpl"] })]
          | .error _ => false
        let pairOk := match expandBenchmarkMatrixPair cfg b "cpython" "pypy" none with
          | .ok pts =>
            pts.map (fun p => (p.displayId, p.extras?)) ==
              #[("formats[extras=format-nongpl]", some { extras := ["format-nongpl"] })]
          | .error _ => false
        singleOk && pairOk
      | none => false
    | .error _ => false
  let matNoRtExtrasErr := isErr (← parseTomlString (
    "[[benchmarks]]\n" ++
    "id = \"formats\"\n" ++
    "command = \"{runtime} -m mel_suite benches\"\n" ++
    "[benchmarks.matrix]\n" ++
    "extras = [[\"format\"]]\n"))
  let autoPySeedUnitOk :=
    effectiveSeedEnvKeys #["/repo/.melpomene/venvs/3.15/bin/python", "-m", "mel_suite"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["python3.15", "mel_suite.py"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["python3t", "-m", "mel_suite"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["python3.15t", "-m", "mel_suite"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["python3.15-dbg", "-m", "mel_suite"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["pypy3.12", "-m", "mel_suite"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["mel-suite", "benches"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["uv", "run", "mel-suite", "benches"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["env", "FOO=1", "python3", "-m", "mel_suite", "benches"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["/usr/bin/env", "-u", "BAR", "uv", "run", "mel-suite", "benches"] none == #["PYTHONHASHSEED"] &&
    effectiveSeedEnvKeys #["python3", "mel_suite.py"] (some #[]) == #[] &&
    effectiveSeedEnvKeys #["python3", "mel_suite.py"] (some #["CUSTOM_SEED"]) == #["CUSTOM_SEED"] &&
    effectiveSeedEnvKeys #["/bin/sh", "worker.sh"] none == #[] &&
    effectiveSeedEnvKeys #["env", "FOO=1", "node", "mel_suite.mjs"] none == #[] &&
    effectiveSeedEnvKeys #["node", "mel_suite.mjs"] none == #[] &&
    effectiveSeedEnvKeys #["./rust_worker"] none == #[]
  let cfgResHarnessVar := isErr (← parseTomlString "[vars]\nharness_root = \"/tmp\"\n")
  let cfgResHarnessMat := isErr (← parseTomlString "[matrix]\nharness_root = [\"a\"]\n")
  let lateHarnessOk ← match ← parseTomlString (
    "build_cmd = false\n" ++
    "[env]\n" ++
    "HARNESS_DIR = \"{harness_root}/bench\"\n" ++
    "[[benchmarks]]\n" ++
    "id = \"h\"\n" ++
    "command = \"node {harness_root}/bench/worker.mjs\"\n" ++
    "suite = true\n") with
    | .error _ => pure false
    | .ok rawCfg =>
      match ← rawCfg.expandPlaceholders "/repo" "melpomene.toml" (fun _ => pure none) with
      | .error _ => pure false
      | .ok cfg =>
        let envKeep := cfg.env == [("HARNESS_DIR", "{harness_root}/bench")]
        let cmdKeep := (cfg.benchmarks.head?.map (·.command)) == some "node {harness_root}/bench/worker.mjs"
        let (exArgv, exEnv) := expandHarnessRootArgvEnv
          #["node", "{harness_root}/bench/worker.mjs", "${harness_root}/keep"]
          (cfg.env.toArray.push ("SHELL_REF", "${harness_root}/keep")) "/wt/cand"
        pure (envKeep && cmdKeep &&
          exArgv == #["node", "/wt/cand/bench/worker.mjs", "${harness_root}/keep"] &&
          exEnv == #[("HARNESS_DIR", "/wt/cand/bench"), ("SHELL_REF", "${harness_root}/keep")])
  let envInjectHarnessRejected ← match ← parseTomlString (
    "build_cmd = false\n" ++
    "[vars]\n" ++
    "legit = \"{harness_root}/ok\"\n" ++
    "p = \"${EVIL_VAR}\"\n") with
    | .error _ => pure false
    | .ok rawCfg =>
      match ← rawCfg.expandPlaceholders "/repo" "melpomene.toml" (fun k => pure (if k == "EVIL_VAR" then some "{harness_root}" else none)) with
      | .error _ => pure true
      | .ok _    => pure false
  check "Config boolean suite, seed_env validation, auto-PYTHONHASHSEED, [matrix] runtime inheritance, and {harness_root} reservation/late-binding"
    (cfgSuiteOk && cfgBadSuiteStr && cfgSeedNonSuite && cfgSeedMelPfx && cfgSeedBadKey &&
     matInheritOk && matNoRtExtrasErr && autoPySeedUnitOk &&
     cfgResHarnessVar && cfgResHarnessMat && lateHarnessOk && envInjectHarnessRejected)

  -- 2. Pure unit tests: diagnostics validation, shallow merge, 16 KiB cap, diff, and SavedBaseline compat
  let diagNullOk := match parseDiagnosticsJson "ctx" Lean.Json.null with | .ok none => true | _ => false
  let diagEmptyOk := match parseDiagnosticsJson "ctx" (Lean.Json.mkObj []) with | .ok none => true | _ => false
  let diagBadType := isErr (parseDiagnosticsJson "ctx" (Lean.Json.num 42)) &&
    isErr (parseDiagnosticsJson "ctx" (Lean.Json.arr #[]))
  let bigStr := String.ofList (List.replicate 17000 'x')
  let diagTooBig := isErr (parseDiagnosticsJson "ctx" (Lean.Json.mkObj [("big", Lean.Json.str bigStr)]))
  let diagMergeDiffOk := match
    parseDiagnosticsJson "init" (Lean.Json.mkObj [("b", Lean.Json.num 2), ("a", Lean.Json.str "v1")]),
    parseDiagnosticsJson "run" (Lean.Json.mkObj [("b", Lean.Json.num 99), ("c", Lean.Json.bool true)])
    with
    | .ok dInit, .ok dRun =>
      match mergeDiagnostics dInit dRun "m" with
      | .ok (some merged) =>
        let keys := merged.map (·.1)
        let diffs := diffDiagnostics dInit (some merged)
        let sameDiffs := diffDiagnostics (some merged) (some merged)
        keys == #["a", "b", "c"] &&
        merged[1]!.2 == { val := Lean.Json.num 99 } &&
        diffs.size == 2 &&
        diffs[0]!.key == "b" && diffs[0]!.base? == some { val := Lean.Json.num 2 } && diffs[0]!.cand? == some { val := Lean.Json.num 99 } &&
        diffs[1]!.key == "c" && diffs[1]!.base?.isNone && diffs[1]!.cand? == some { val := Lean.Json.bool true } &&
        sameDiffs.isEmpty
      | _ => false
    | _, _ => false
  let diagSample : DiagnosticsEntries := #[("hits", { val := Lean.Json.num 7 }), ("mode", { val := Lean.Json.str "fast" })]
  let sbWithDiag : SavedBaseline := {
    name := "diag_rt", createdEpochS := 1700000000, suiteMode := true,
    cases := #[{ id := "c1", group := "g", iters := 4, perIterNs := 1000, diagnostics? := some diagSample }]
  }
  let sbRoundTripOk := match parseSavedBaseline sbWithDiag.toJsonObj.pretty with
    | .ok parsed => parsed.cases.size == 1 && (parsed.cases[0]?.bind (·.diagnostics?)) == some diagSample
    | .error _   => false
  let legacyJson := (Lean.Json.mkObj [
    ("schema_version", Lean.toJson (1 : Nat)),
    ("name", Lean.Json.str "legacy_v1"),
    ("created_epoch_s", Lean.toJson (1700000000 : Int)),
    ("suite_mode", Lean.Json.bool true),
    ("cases", Lean.Json.arr #[Lean.Json.mkObj [
      ("id", Lean.Json.str "c1"), ("group", Lean.Json.str "g"),
      ("iters", Lean.toJson (4 : Nat)), ("per_iter_ns", Lean.toJson (1000 : Nat))
    ]])
  ]).pretty
  let sbLegacyCompatOk := match parseSavedBaseline legacyJson with
    | .ok parsed => parsed.cases.size == 1 && (parsed.cases[0]?.bind (·.diagnostics?)).isNone
    | .error _   => false
  check "Diagnostics parsing, shallow merge, 16 KiB cap, diffDiagnostics, and SavedBaseline round-trip/v1 compat"
    (diagNullOk && diagEmptyOk && diagBadType && diagTooBig && diagMergeDiffOk && sbRoundTripOk && sbLegacyCompatOk)

  -- 3. Pure unit tests: Worker Protocol v1 `parseInitCases` fail-closed validation & idx-preserving `-k`
  let mkInitDoc (casesArr : Array Lean.Json) : Lean.Json :=
    Lean.Json.mkObj [("protocol", Lean.toJson (1 : Nat)), ("cases", Lean.Json.arr casesArr)]
  let initDupErr := isErr (parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "a")],
    Lean.Json.mkObj [("id", Lean.Json.str "a")]
  ]))
  let initZeroItersErr := isErr (parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "a"), ("iters", Lean.toJson (0 : Nat))]
  ]))
  let initBoundsErr := isErr (parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "a"), ("min_iters", Lean.toJson (10 : Nat)), ("max_iters", Lean.toJson (5 : Nat))]
  ]))
  let initItersOutOfBoundsErr := isErr (parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "a"), ("iters", Lean.toJson (2 : Nat)), ("min_iters", Lean.toJson (5 : Nat))]
  ]))
  let initBadDiagErr := isErr (parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "a"), ("diagnostics", Lean.Json.str "not_an_object")]
  ]))
  let initColdAndFilterOk := match parseInitCases (mkInitDoc #[
    Lean.Json.mkObj [("id", Lean.Json.str "alpha")],
    Lean.Json.mkObj [("id", Lean.Json.str "beta"), ("cold", Lean.Json.bool true), ("rounds", Lean.toJson (3 : Nat))],
    Lean.Json.mkObj [("id", Lean.Json.str "gamma")]
  ]) (some "beta") with
    | .ok cs =>
      cs.size == 1 && cs[0]!.id == "beta" && cs[0]!.workerIdx == 1 &&
      cs[0]!.hints.cold && cs[0]!.hints.iters? == some 1 && cs[0]!.hints.warmupIters? == some 0 &&
      cs[0]!.hints.rounds? == some 3
    | .error _ => false
  check "Worker Protocol v1 parseInitCases fail-closed hints/duplicates/diagnostics and idx-preserving -k filter"
    (initDupErr && initZeroItersErr && initBoundsErr && initItersOutOfBoundsErr && initBadDiagErr && initColdAndFilterOk)

  -- 4. Minimal POSIX `/bin/sh` external worker (~35 LOC, zero built-in knowledge in Melpomene)
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    let shDir := dir / "sh_worker"
    IO.FS.createDirAll shDir
    IO.FS.writeFile (shDir / "Makefile") ""
    let shWorker := (shDir / "worker.sh").toString
    IO.FS.writeFile ⟨shWorker⟩ (
      "#!/bin/sh\n" ++
      "set -eu\n" ++
      "if [ -n \"${SH_LOG_FILE:-}\" ]; then\n" ++
      "  printf 'ARGS:%s|MEL_SEED:%s|CUST_SEED:%s\\n' \"$*\" \"${MEL_SUITE_SEED:-}\" \"${MY_CUSTOM_SEED:-}\" >> \"$SH_LOG_FILE\"\n" ++
      "fi\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    *'\"cmd\":\"init\"'*)\n" ++
      "      if [ -n \"${SH_SENTINEL:-}\" ]; then : > \"$SH_SENTINEL\"; fi\n" ++
      "      if [ \"${SH_BAD_PROTO:-}\" = \"1\" ]; then\n" ++
      "        printf '{\"protocol\":2,\"cases\":[{\"id\":\"alpha\"}]}\\n'\n" ++
      "      else\n" ++
      "        printf '{\"protocol\":1,\"cases\":[{\"id\":\"alpha\",\"iters\":5,\"min_iters\":3},{\"id\":\"beta\",\"iters\":4}]}\\n'\n" ++
      "      fi\n" ++
      "      ;;\n" ++
      "    *'\"cmd\":\"run\"'*)\n" ++
      "      idx=$(printf '%s' \"$line\" | sed -n 's/.*\"idx\":[[:space:]]*\\([0-9][0-9]*\\).*/\\1/p')\n" ++
      "      iters=$(printf '%s' \"$line\" | sed -n 's/.*\"iters\":[[:space:]]*\\([0-9][0-9]*\\).*/\\1/p')\n" ++
      "      phase=$(printf '%s' \"$line\" | sed -n 's/.*\"phase\":[[:space:]]*\"\\([^\"]*\\)\".*/\\1/p')\n" ++
      "      if [ -n \"${SH_LOG_FILE:-}\" ]; then\n" ++
      "        printf 'RUN:idx=%s,iters=%s,phase=%s\\n' \"$idx\" \"$iters\" \"$phase\" >> \"$SH_LOG_FILE\"\n" ++
      "      fi\n" ++
      "      if [ \"${SH_STRAY_OUT:-}\" = \"1\" ]; then\n" ++
      "        printf 'not-valid-json-noise\\n'\n" ++
      "      fi\n" ++
      "      rep_iters=\"$iters\"\n" ++
      "      if [ \"${SH_WRONG_ITERS:-}\" = \"1\" ]; then rep_iters=$((iters + 1)); fi\n" ++
      "      per_ns=\"${SH_PER_NS:-200000}\"\n" ++
      "      tot_ns=$((rep_iters * per_ns))\n" ++
      "      par=\"${SH_PARITY:-ok}\"\n" ++
      "      printf '{\"iters\":%s,\"total_ns\":%s,\"parity\":\"%s\"}\\n' \"$rep_iters\" \"$tot_ns\" \"$par\"\n" ++
      "      ;;\n" ++
      "    *'\"cmd\":\"quit\"'*)\n" ++
      "      if [ -n \"${SH_SENTINEL:-}\" ]; then rm -f \"$SH_SENTINEL\"; fi\n" ++
      "      exit 0\n" ++
      "      ;;\n" ++
      "  esac\n" ++
      "done\n")
    let _ ← execTimed #["/bin/chmod", "+x", shWorker] "" 5000
    let shCfg := (shDir / "melpomene.toml").toString
    IO.FS.writeFile ⟨shCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sh_suite\"\n" ++
      "command = \"./worker.sh\"\n" ++
      "suite = true\n" ++
      "seed_env = [\"MY_CUSTOM_SEED\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"plain_only\"\n" ++
      "command = \"/bin/echo plain_ok\"\n")

    -- 4a. --list, --list -k, --smoke (verifying iters=1, phase=smoke despite iters=5/min_iters=3), and direct -- <args>
    let rShList ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--list", "--json"] "" 20000
    let shListOk := rShList.succeeded && match Lean.Json.parse rShList.stdout with
      | .ok j => (j.getObjValAs? Nat "active_cases").toOption == some 2 && rShList.stdout.contains "alpha" && rShList.stdout.contains "beta"
      | .error _ => false
    let rShListK ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--list", "-k", "beta", "--json"] "" 20000
    let shListKOk := rShListK.succeeded && match Lean.Json.parse rShListK.stdout with
      | .ok j => (j.getObjValAs? Nat "active_cases").toOption == some 1 && rShListK.stdout.contains "beta" && !rShListK.stdout.contains "alpha"
      | .error _ => false
    let smokeLog := (shDir / "smoke.log").toString
    let rShSmoke ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--smoke", "--json", "--", "--custom-flag", "val"] "" 20000
      #[("SH_LOG_FILE", smokeLog)]
    let smokeLogTxt ← if ← (System.FilePath.mk smokeLog).pathExists then IO.FS.readFile ⟨smokeLog⟩ else pure ""
    let shSmokeOk := rShSmoke.succeeded &&
      smokeLogTxt.contains "ARGS:--custom-flag val|" &&
      !smokeLogTxt.contains "ARGS:-- " &&
      smokeLogTxt.contains "RUN:idx=0,iters=1,phase=smoke" &&
      smokeLogTxt.contains "RUN:idx=1,iters=1,phase=smoke" &&
      match Lean.Json.parse rShSmoke.stdout with
      | .ok j => (j.getObjValAs? Bool "smoke").toOption == some true && (j.getObjValAs? Nat "active_cases").toOption == some 2
      | .error _ => false
    let diagLog := (shDir / "diag.log").toString
    let rShDiag ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "-k", "beta", "--reps", "1", "--profiler", "none", "--json", "--", "--flag-x"] "" 25000
      #[("SH_LOG_FILE", diagLog)]
    let diagLogTxt ← if ← (System.FilePath.mk diagLog).pathExists then IO.FS.readFile ⟨diagLog⟩ else pure ""
    let shDiagOk := rShDiag.succeeded &&
      diagLogTxt.contains "ARGS:--flag-x|" &&
      diagLogTxt.contains "RUN:idx=1,iters=4,phase=measure" &&
      !diagLogTxt.contains "RUN:idx=0," &&
      match Lean.Json.parse rShDiag.stdout with
      | .ok j => (j.getObjValAs? Nat "active_cases").toOption == some 1 && rShDiag.stdout.contains "\"beta\""
      | .error _ => false
    if !(shListOk && shListKOk && shSmokeOk && shDiagOk) then
      IO.eprintln s!"  sh_basic fail: list={shListOk} listK={shListKOk} smoke={shSmokeOk}({rShSmoke.exitCode}|{rShSmoke.stderr}|{smokeLogTxt}) diag={shDiagOk}({rShDiag.exitCode}|{rShDiag.stderr}|{diagLogTxt})"
    check "POSIX /bin/sh worker: --list, -k idx preservation, --smoke (iters=1 despite hints), and direct -- <args> passthrough"
      (shListOk && shListKOk && shSmokeOk && shDiagOk)

    -- 4b. Paired compare with seed_env pairing, mixed --all -k, fail-closed checks, and graceful `quit` cleanup on PARITY_MISMATCH
    let baseLog := (shDir / "cmp_base.log").toString
    let candLog := (shDir / "cmp_cand.log").toString
    let shBaseWrap := (shDir / "wrap_base.sh").toString
    let shCandWrap := (shDir / "wrap_cand.sh").toString
    IO.FS.writeFile ⟨shBaseWrap⟩ s!"#!/bin/sh\nexport SH_LOG_FILE='{baseLog}'\nexport SH_PER_NS=200000\nexec '{shWorker}' \"$@\"\n"
    IO.FS.writeFile ⟨shCandWrap⟩ s!"#!/bin/sh\nexport SH_LOG_FILE='{candLog}'\nexport SH_PER_NS=100000\nexec '{shWorker}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", shBaseWrap, shCandWrap] "" 5000
    let shPairCfg := (shDir / "pair.toml").toString
    IO.FS.writeFile ⟨shPairCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sh_pair\"\n" ++
      "command = \"{runtime}\"\n" ++
      "suite = true\n" ++
      "seed_env = [\"MY_CUSTOM_SEED\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"plain_rt\"\n" ++
      "command = \"/bin/sh -c 'test -x \\\"$1\\\" && echo plain_ok' _ {runtime}\"\n")
    let rShCmp ← execTimed #[melBin, "compare", "--config", shPairCfg, "--bench", "sh_pair", "-k", "beta",
      "--base-runtime", "./wrap_base.sh", "--cand-runtime", "./wrap_cand.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    let baseLines := ((← IO.FS.readFile ⟨baseLog⟩).splitOn "\n").filter (·.startsWith "ARGS:")
    let candLines := ((← IO.FS.readFile ⟨candLog⟩).splitOn "\n").filter (·.startsWith "ARGS:")
    let extractField (ln pfx : String) : String :=
      match ln.splitOn pfx with
      | _ :: rest :: _ => (rest.splitOn "|").headD ""
      | _              => ""
    let seedsPairedOk :=
      !baseLines.isEmpty && baseLines.length == candLines.length &&
      (baseLines.zip candLines).all fun (bl, cl) =>
        let bm := extractField bl "MEL_SEED:"
        let bc := extractField bl "CUST_SEED:"
        let cm := extractField cl "MEL_SEED:"
        let cc := extractField cl "CUST_SEED:"
        !bm.isEmpty && bm == bc && bm == cm && cm == cc
    let shCmpOk := rShCmp.succeeded && seedsPairedOk &&
      (← IO.FS.readFile ⟨baseLog⟩).contains "RUN:idx=1," &&
      !(← IO.FS.readFile ⟨baseLog⟩).contains "RUN:idx=0,"
    -- Mixed --all -k with plain benchmark + /bin/sh worker suite
    let rMixPlain ← execTimed #[melBin, "probe", "--config", shPairCfg, "--all", "-k", "plain_rt", "--reps", "1",
      "--base-runtime", "./wrap_base.sh", "--cand-runtime", "./wrap_cand.sh", "--json"] "" 25000
    let rMixWorker ← execTimed #[melBin, "probe", "--config", shPairCfg, "--all", "-k", "beta", "--reps", "1",
      "--base-runtime", "./wrap_base.sh", "--cand-runtime", "./wrap_cand.sh", "--json"] "" 25000
    let mixAllKOk :=
      rMixPlain.succeeded && rMixPlain.stdout.contains "plain_rt" && !rMixPlain.stdout.contains "sh_pair" &&
      rMixWorker.succeeded && rMixWorker.stdout.contains "sh_pair" && rMixWorker.stdout.contains "beta" && !rMixWorker.stdout.contains "plain_rt"
    -- Fail-closed protocol checks: bad seed, bad protocol, wrong reply.iters, stray stdout
    let rBadSeed ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--reps", "1", "--profiler", "none"] "" 15000
      #[("MEL_SUITE_SEED", "notanumber")]
    let rBadProto ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--reps", "1", "--profiler", "none"] "" 15000
      #[("SH_BAD_PROTO", "1")]
    let rWrongIters ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--reps", "1", "--profiler", "none"] "" 15000
      #[("SH_WRONG_ITERS", "1")]
    let rStrayOut ← execTimed #[melBin, "diagnose", "--config", shCfg, "--bench", "sh_suite", "--reps", "1", "--profiler", "none"] "" 15000
      #[("SH_STRAY_OUT", "1")]
    let failClosedOk :=
      rBadSeed.exitCode == 1 && rBadSeed.stderr.contains "MEL_SUITE_SEED" &&
      rBadProto.exitCode == 1 && rBadProto.stderr.contains "protocol" &&
      rWrongIters.exitCode == 1 && rWrongIters.stderr.contains "iters" &&
      rStrayOut.exitCode == 1 && rStrayOut.stderr.contains "JSON"
    -- Graceful `quit` sentinel cleanup on PARITY_MISMATCH (exit 5)
    let sentB := (shDir / "sentinel_base").toString
    let sentC := (shDir / "sentinel_cand").toString
    let parBaseWrap := (shDir / "par_base.sh").toString
    let parCandWrap := (shDir / "par_cand.sh").toString
    IO.FS.writeFile ⟨parBaseWrap⟩ s!"#!/bin/sh\nexport SH_SENTINEL='{sentB}'\nexport SH_PARITY=base_v\nexec '{shWorker}' \"$@\"\n"
    IO.FS.writeFile ⟨parCandWrap⟩ s!"#!/bin/sh\nexport SH_SENTINEL='{sentC}'\nexport SH_PARITY=cand_v\nexec '{shWorker}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", parBaseWrap, parCandWrap] "" 5000
    let rParQuit ← execTimed #[melBin, "compare", "--config", shPairCfg, "--bench", "sh_pair",
      "--base-runtime", "./par_base.sh", "--cand-runtime", "./par_cand.sh",
      "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 25000
    let sentBExists ← (System.FilePath.mk sentB).pathExists
    let sentCExists ← (System.FilePath.mk sentC).pathExists
    let parityQuitOk := rParQuit.exitCode == 5 && !sentBExists && !sentCExists
    if !(shCmpOk && mixAllKOk && failClosedOk && parityQuitOk) then
      IO.eprintln s!"  sh_adv fail: cmp={shCmpOk}(seeds={seedsPairedOk} rc={rShCmp.exitCode} err={rShCmp.stderr}) mix={mixAllKOk}(p={rMixPlain.exitCode}|{rMixPlain.stderr} w={rMixWorker.exitCode}|{rMixWorker.stderr}) fail={failClosedOk}(seed={rBadSeed.exitCode}|{rBadSeed.stderr} proto={rBadProto.exitCode}|{rBadProto.stderr} iters={rWrongIters.exitCode}|{rWrongIters.stderr} stray={rStrayOut.exitCode}|{rStrayOut.stderr}) parQuit={parityQuitOk}(rc={rParQuit.exitCode} sb={sentBExists} sc={sentCExists})"
    check "POSIX /bin/sh worker: paired MEL_SUITE_SEED + seed_env, mixed --all -k, fail-closed errors, and graceful quit on PARITY_MISMATCH"
      (shCmpOk && mixAllKOk && failClosedOk && parityQuitOk)

    -- 5. Node.js adapter (`adapters/js/mel_suite.mjs`): {harness_root} + --harness-from in git subdir,
    --    non-gating diagnostics across diagnose/probe/compare/store, cold/reordered/JIT self-report
    if let some nodeBin ← findInPath "node" then
      let jsAdapter ← adapterPath "js/mel_suite.mjs"
      let nodeRepo := dir / "node_worker_repo"
      IO.FS.createDirAll (nodeRepo / "src")
      IO.FS.createDirAll (nodeRepo / "benchmarks")
      let _ ← execTimed #["git", "init", "-q"] nodeRepo.toString 10000
      let _ ← execTimed #["git", "config", "user.email", "t@example.com"] nodeRepo.toString 5000
      let _ ← execTimed #["git", "config", "user.name", "Test"] nodeRepo.toString 5000
      let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] nodeRepo.toString 5000
      IO.FS.writeFile (nodeRepo / "src" / "work.json") "{\"iters_work\": 2000000, \"cache_hits\": 10, \"mode\": \"base\"}\n"
      let nodeSuiteV1 := (nodeRepo / "benchmarks" / "bench_core.mjs").toString
      IO.FS.writeFile ⟨nodeSuiteV1⟩ (
        "import fs from 'node:fs';\n" ++
        "import path from 'node:path';\n" ++
        "export default function(b) {\n" ++
        "  const cfg = JSON.parse(fs.readFileSync(path.join(process.cwd(), '..', 'src', 'work.json'), 'utf8'));\n" ++
        "  b.case('alpha', () => {\n" ++
        "    let s = 0;\n" ++
        "    for (let i = 0; i < cfg.iters_work; i++) s += (i & 7);\n" ++
        "    return 'p:' + (s > 0);\n" ++
        "  }, { group: 'core', iters: 4, warmupIters: 1, diagnostics: () => ({ engine: 'v8', cache_hits: cfg.cache_hits }) });\n" ++
        "}\n")
      let nodeSubCfg := (nodeRepo / "benchmarks" / "melpomene.toml").toString
      IO.FS.writeFile ⟨nodeSubCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"node_suite\"\n" ++
        s!"command = \"'{nodeBin}' --v8-pool-size=1 '{jsAdapter}' \{harness_root}/bench_core.mjs\"\n" ++
        "suite = true\n")
      let _ ← execTimed #["git", "add", "."] nodeRepo.toString 5000
      let _ ← execTimed #["git", "commit", "-q", "-m", "v1"] nodeRepo.toString 5000
      -- Commit 2 / WORKTREE: faster src/work.json + second case (`beta`, cold) + different diagnostics
      IO.FS.writeFile (nodeRepo / "src" / "work.json") "{\"iters_work\": 1000000, \"cache_hits\": 95, \"mode\": \"cand\"}\n"
      IO.FS.writeFile ⟨nodeSuiteV1⟩ (
        "import fs from 'node:fs';\n" ++
        "import path from 'node:path';\n" ++
        "export default function(b) {\n" ++
        "  const cfg = JSON.parse(fs.readFileSync(path.join(process.cwd(), '..', 'src', 'work.json'), 'utf8'));\n" ++
        "  const rev = process.env.NODE_REVERSE === '1';\n" ++
        "  const extraInfo = process.env.NODE_EXTRA_INFO ? { tag: process.env.NODE_EXTRA_INFO } : undefined;\n" ++
        "  const mkDiag = (kind) => () => {\n" ++
        "    const d = { engine: 'v8', cache_hits: cfg.cache_hits };\n" ++
        "    if (kind) d.kind = kind;\n" ++
        "    if (cfg.mode === 'cand') d.new_stat = 'enabled';\n" ++
        "    return d;\n" ++
        "  };\n" ++
        "  const work = (tag) => () => {\n" ++
        "    let s = 0;\n" ++
        "    for (let i = 0; i < cfg.iters_work; i++) s += (i & 7);\n" ++
        "    return 'p:' + (s > 0) + ':' + tag;\n" ++
        "  };\n" ++
        "  const addAlpha = () => b.case('alpha', work('alpha'), { group: 'core', iters: 4, warmupIters: 1, extraInfo, diagnostics: mkDiag(null) });\n" ++
        "  const addBeta = () => b.case('beta', work('beta'), { group: 'core', cold: true, extraInfo, diagnostics: mkDiag('cold') });\n" ++
        "  if (rev) { addBeta(); addAlpha(); } else { addAlpha(); addBeta(); }\n" ++
        "}\n")

      -- 5a. Git-ref compare --harness-from cand (2 cases, changed diagnostics does NOT trigger PARITY_MISMATCH) + probe --harness-from base (1 case)
      let rNodeCmpJson ← execClean #[melBin, "compare", "--config", nodeSubCfg, "--base", "HEAD", "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 40000
      let rNodeCmpTxt ← execClean #[melBin, "compare", "--config", nodeSubCfg, "--base", "HEAD", "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4"] "" 40000
      let rNodePrbJson ← execClean #[melBin, "probe", "--config", nodeSubCfg, "--base", "HEAD", "--cand", "WORKTREE",
        "--harness-from", "cand", "--reps", "1", "--profiler", "none", "--json"] "" 35000
      let rNodePrbBase ← execClean #[melBin, "probe", "--config", nodeSubCfg, "--base", "HEAD", "--cand", "WORKTREE",
        "--harness-from", "base", "--reps", "1", "--profiler", "none", "--json"] "" 35000
      let nodeCmpJsonOk := rNodeCmpJson.succeeded && match Lean.Json.parse rNodeCmpJson.stdout with
        | .ok j =>
          (j.getObjValAs? Nat "active_cases").toOption == some 2 &&
          (j.getObjValAs? String "jit_blocks_note").isOk &&
          rNodeCmpJson.stdout.contains "\"base_diagnostics\"" &&
          rNodeCmpJson.stdout.contains "\"cand_diagnostics\"" &&
          rNodeCmpJson.stdout.contains "\"diagnostics_diff\"" &&
          rNodeCmpJson.stdout.contains "\"engine\"" &&
          rNodeCmpJson.stdout.contains "\"new_stat\""
        | .error _ => false
      let nodeCmpTxtOk := rNodeCmpTxt.succeeded && rNodeCmpTxt.stdout.contains "Diagnostics changes"
      let nodePrbOk := rNodePrbJson.succeeded &&
        rNodePrbJson.stdout.contains "\"diagnostics_diff\"" &&
        rNodePrbBase.succeeded && match Lean.Json.parse rNodePrbBase.stdout with
        | .ok j => (j.getObjValAs? Nat "active_cases").toOption == some 1
        | .error _ => false
      if !(nodeCmpJsonOk && nodeCmpTxtOk && nodePrbOk) then
        IO.eprintln s!"  node_harness fail: cmpJ={nodeCmpJsonOk}({rNodeCmpJson.exitCode}|{rNodeCmpJson.stderr}|{rNodeCmpJson.stdout}) cmpT={nodeCmpTxtOk}({rNodeCmpTxt.exitCode}|{rNodeCmpTxt.stderr}) prb={nodePrbOk}({rNodePrbJson.exitCode}|{rNodePrbBase.exitCode}|{rNodePrbBase.stderr})"
      check "JS/Node adapter (adapters/js/mel_suite.mjs): subdir {harness_root} + --harness-from cand|base, cold: true, runtime.jit, and non-gating diagnostics in compare & probe"
        (nodeCmpJsonOk && nodeCmpTxtOk && nodePrbOk)

      -- 5b. diagnose (JSON + text inline diagnostics), store save/show/diff (diagnostics_diff without warnings),
      --     reordered cases across base/cand, and extra_info STILL triggers exit 5
      let rNodeDiagTxt ← execClean #[melBin, "diagnose", "--config", nodeSubCfg, "--reps", "1", "--profiler", "none"] "" 25000
      let saveNodeBaseline (name : String) : IO ExecResult := do
        let mut last ← execClean #[melBin, "diagnose", "--config", nodeSubCfg, "--reps", "1", "--profiler", "none",
          "--save", name, "--json"] "" 25000
        for _ in 0...<2 do
          let savedOk := last.succeeded && match Lean.Json.parse last.stdout with
            | .ok j => (j.getObjValAs? Bool "baseline_saved").toOption == some true
            | .error _ => false
          if savedOk || !last.stderr.contains "E-core contaminated" then break
          last ← execClean #[melBin, "diagnose", "--config", nodeSubCfg, "--reps", "1", "--profiler", "none",
            "--save", name, "--overwrite", "--json"] "" 25000
        return last
      let rNodeSaveA ← saveNodeBaseline "node_cand"
      IO.FS.writeFile (nodeRepo / "src" / "work.json") "{\"iters_work\": 2000000, \"cache_hits\": 10, \"mode\": \"base\"}\n"
      let rNodeSaveB ← saveNodeBaseline "node_base"
      let rNodeShow ← execTimed #[melBin, "store", "show", "node_cand", "--config", nodeSubCfg, "--json"] "" 15000
      let rNodeDiff ← execTimed #[melBin, "store", "diff", "node_base", "node_cand", "--config", nodeSubCfg, "--json"] "" 15000
      let nodeStoreOk :=
        rNodeDiagTxt.succeeded && rNodeDiagTxt.stdout.contains "cache_hits=95" &&
        rNodeSaveA.succeeded && rNodeSaveB.succeeded &&
        rNodeShow.succeeded && rNodeShow.stdout.contains "\"diagnostics\"" && rNodeShow.stdout.contains "\"new_stat\"" &&
        rNodeDiff.succeeded && match Lean.Json.parse rNodeDiff.stdout with
        | .ok j =>
          let noDiagWarn := match j.getObjVal? "warnings" with
            | .ok (Lean.Json.arr ws) => ws.all fun w =>
              let s := w.compress
              !(s.contains "diagnostic" || s.contains "parity" || s.contains "extra_info")
            | .error _               => true
            | _                      => false
          noDiagWarn && rNodeDiff.stdout.contains "\"diagnostics_diff\""
        | .error _ => false
      let nrWrapBase := (nodeRepo / "benchmarks" / "nb.sh").toString
      let nrWrapCand := (nodeRepo / "benchmarks" / "nc.sh").toString
      let nrWrapExtra := (nodeRepo / "benchmarks" / "ne.sh").toString
      IO.FS.writeFile ⟨nrWrapBase⟩ s!"#!/bin/sh\nexec '{nodeBin}' \"$@\"\n"
      IO.FS.writeFile ⟨nrWrapCand⟩ s!"#!/bin/sh\nexport NODE_REVERSE=1\nexec '{nodeBin}' \"$@\"\n"
      IO.FS.writeFile ⟨nrWrapExtra⟩ s!"#!/bin/sh\nexport NODE_EXTRA_INFO=changed\nexec '{nodeBin}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", nrWrapBase, nrWrapCand, nrWrapExtra] "" 5000
      let nodeRtCfg := (nodeRepo / "benchmarks" / "rt.toml").toString
      IO.FS.writeFile ⟨nodeRtCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"node_rt\"\n" ++
        s!"command = \"\{runtime} '{jsAdapter}' bench_core.mjs\"\n" ++
        "suite = true\n")
      let rNodeReord ← execClean #[melBin, "compare", "--config", nodeRtCfg, "--bench", "node_rt",
        "--base-runtime", "./nb.sh", "--cand-runtime", "./nc.sh",
        "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 35000
      let nodeReordJitOk := rNodeReord.succeeded && match Lean.Json.parse rNodeReord.stdout with
        | .ok j =>
          (j.getObjValAs? Nat "active_cases").toOption == some 2 &&
          (j.getObjValAs? String "jit_blocks_note").isOk
        | .error _ => false
      let rNodeExtraPar ← execClean #[melBin, "compare", "--config", nodeRtCfg, "--bench", "node_rt",
        "--base-runtime", "./nb.sh", "--cand-runtime", "./ne.sh",
        "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
      let extraStillParityOk := rNodeExtraPar.exitCode == 5
      if !(nodeStoreOk && nodeReordJitOk && extraStillParityOk) then
        IO.eprintln s!"  node_adv fail: store={nodeStoreOk}(diag={rNodeDiagTxt.exitCode} sA={rNodeSaveA.exitCode}|{rNodeSaveA.stderr} sB={rNodeSaveB.exitCode}|{rNodeSaveB.stderr} diff={rNodeDiff.stdout}) reordJit={nodeReordJitOk}({rNodeReord.exitCode}|{rNodeReord.stderr}|{rNodeReord.stdout}) extraPar={extraStillParityOk}({rNodeExtraPar.exitCode})"
      check "JS/Node adapter: diagnose/store diagnostics (no warnings), reordered cases, runtime.jit self-report, and extra_info still gates exit 5"
        (nodeStoreOk && nodeReordJitOk && extraStillParityOk)
    else
      IO.println "[SKIP] JS/Node adapter E2E tests (node not in PATH)"

    -- 6. Rust adapter (`adapters/rust/mel_suite.rs`, `#![forbid(unsafe_code)]`, zero Cargo crates)
    if let some rustcBin ← findInPath "rustc" then
      let rsAdapter ← adapterPath "rust/mel_suite.rs"
      let rsDir := dir / "rust_adapter_worker"
      IO.FS.createDirAll rsDir
      IO.FS.writeFile (rsDir / "mel_suite.rs") (← IO.FS.readFile ⟨rsAdapter⟩)
      let rsMain := (rsDir / "main.rs").toString
      let rsExe := (rsDir / "rust_worker").toString
      IO.FS.writeFile ⟨rsMain⟩ (
        "mod mel_suite;\n" ++
        "use mel_suite::{CaseOpts, RunOut, Suite};\n" ++
        "fn main() {\n" ++
        "    let fast = std::env::args().any(|a| a == \"--fast\");\n" ++
        "    let n: usize = if fast { 2000 } else { 10000 };\n" ++
        "    let mut s = Suite::new();\n" ++
        "    s.case(\"rs_sum\", CaseOpts { group: Some(\"native\".into()), iters: Some(8), warmup_iters: Some(1), ..Default::default() }, move || {\n" ++
        "        let mut acc: usize = 0;\n" ++
        "        for i in 0..n { acc = acc.wrapping_add(i & 7); }\n" ++
        "        RunOut::parity(format!(\"ok:{}\", acc > 0)).with_diagnostics_json(format!(r#\"{{\"lang\":\"rust\",\"fast\":{fast}}}\"#))\n" ++
        "    });\n" ++
        "    s.case(\"rs_cold\", CaseOpts { group: Some(\"native\".into()), cold: true, ..Default::default() }, move || {\n" ++
        "        RunOut::parity(\"cold_ok\")\n" ++
        "    });\n" ++
        "    s.case(\"rs_json[\\\"iters\\\":999]\", CaseOpts { group: Some(\"native\".into()), iters: Some(2), warmup_iters: Some(0), ..Default::default() }, move || {\n" ++
        "        RunOut::parity(\"json_ok\")\n" ++
        "    });\n" ++
        "    s.skip(\"rs_skip\", \"feature disabled\", CaseOpts { group: Some(\"native\".into()), ..Default::default() });\n" ++
        "    s.run_main();\n" ++
        "}\n")
      let rRsBuild ← execTimed #[rustcBin, "-O", "-D", "warnings", "-o", rsExe, rsMain] rsDir.toString 60000 #[] extToolchainUnset
      if !rRsBuild.succeeded then
        IO.eprintln s!"  rust_adapter build fail: rc={rRsBuild.exitCode} err={rRsBuild.stderr}"
      check "Rust adapter (adapters/rust/mel_suite.rs) compiles cleanly with rustc -O -D warnings" rRsBuild.succeeded
      if rRsBuild.succeeded then
        let rRsList ← execTimed #[melBin, "diagnose", "--suite", "--cmd", rsExe, "--list", "--json"] "" 20000
        let rRsSmoke ← execTimed #[melBin, "diagnose", "--suite", "--cmd", rsExe, "--smoke", "--json"] "" 20000
        let rRsDiag ← execTimed #[melBin, "diagnose", "--suite", "--cmd", rsExe, "--reps", "1", "--profiler", "none", "--json"] "" 25000
        let rRsCmp ← execTimed #[melBin, "compare", "--suite",
          "--cmd-base", rsExe, "--cmd-cand", s!"{rsExe} --fast",
          "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 35000
        let rsOk :=
          rRsList.succeeded && rRsList.stdout.contains "rs_sum" && rRsList.stdout.contains "rs_cold" && rRsList.stdout.contains "rs_skip" &&
          rRsSmoke.succeeded && rRsSmoke.stdout.contains "\"smoke\": true" &&
          rRsDiag.succeeded && rRsDiag.stdout.contains "\"lang\": \"rust\"" &&
          rRsCmp.succeeded && rRsCmp.stdout.contains "\"diagnostics_diff\""
        if !rsOk then
          IO.eprintln s!"  rust_adapter fail: list={rRsList.exitCode} smoke={rRsSmoke.exitCode} diag={rRsDiag.exitCode}|{rRsDiag.stderr} cmp={rRsCmp.exitCode}|{rRsCmp.stderr}"
        check "Rust adapter (adapters/rust/mel_suite.rs, forbid(unsafe_code)): zero-config --suite (--list/--smoke/diagnose/compare)" rsOk

      -- 6b. Rust adapter advanced API: `run_with` lazy init (`is_list` + `case_meta` + `selected`),
      --     `case_timed` (`measure_each_try_then` with untimed setup/drop/finish & `measure_try_then`),
      --     `case_try` JSON error reporting, `RuntimeOpts`, protocol error replies (malformed JSON,
      --     bad diagnostics, surrogate pairs), and `diagnose --suite --scales` scaling!
      let rsAdvMain := (rsDir / "adv_main.rs").toString
      let rsAdvExe := (rsDir / "rust_adv_worker").toString
      let rsSetupFlag := (rsDir / "setup_ran.txt").toString
      IO.FS.writeFile ⟨rsAdvMain⟩ (
        "mod mel_suite;\n" ++
        "use mel_suite::{CaseOpts, RunOut, RuntimeOpts, run_with};\n" ++
        "struct DropGuard;\n" ++
        "impl Drop for DropGuard {\n" ++
        "    fn drop(&mut self) { std::thread::sleep(std::time::Duration::from_millis(4)); }\n" ++
        "}\n" ++
        "fn main() {\n" ++
        "    let args: Vec<String> = std::env::args().collect();\n" ++
        "    let scale: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(10);\n" ++
        "    let fail_mode = args.iter().any(|a| a == \"--fail\");\n" ++
        "    let bad_diag = args.iter().any(|a| a == \"--bad-diag\");\n" ++
        s!"    let marker = {repr rsSetupFlag};\n" ++
        "    let res = run_with(|init, s| -> Result<(), String> {\n" ++
        "        s.set_runtime(RuntimeOpts { min_warm_iters: Some(1), ..Default::default() });\n" ++
        "        if bad_diag {\n" ++
        "            s.case_meta(\"adv[bad]\", CaseOpts { diagnostics_json: Some(\"{bad\".to_owned()), ..Default::default() });\n" ++
        "            return Ok(());\n" ++
        "        }\n" ++
        "        if init.is_list() {\n" ++
        "            s.case_meta(\"adv[each]\", CaseOpts::default());\n" ++
        "            s.case_meta(\"adv[then]\", CaseOpts::default());\n" ++
        "            s.case_meta(\"adv[lin]\", CaseOpts::default());\n" ++
        "            s.case_meta(\"adv[try_err]\", CaseOpts::default());\n" ++
        "            return Ok(());\n" ++
        "        }\n" ++
        "        let _ = std::fs::write(marker, \"ran\");\n" ++
        "        if init.selected(\"adv[each]\") {\n" ++
        "            s.case_timed(\"adv[each]\", CaseOpts { iters: Some(2), warmup_iters: Some(0), ..Default::default() }, move |ctx| {\n" ++
        "                ctx.measure_each_try_then(\n" ++
        "                    |_| -> Result<DropGuard, String> { std::thread::sleep(std::time::Duration::from_millis(4)); Ok(DropGuard) },\n" ++
        "                    |_| -> Result<u64, String> { Ok(scale + 1) },\n" ++
        "                    |v| { std::thread::sleep(std::time::Duration::from_millis(10)); RunOut::parity(format!(\"s={v}\")) },\n" ++
        "                )\n" ++
        "            });\n" ++
        "        }\n" ++
        "        if init.selected(\"adv[then]\") {\n" ++
        "            s.case_timed(\"adv[then]\", CaseOpts { iters: Some(2), warmup_iters: Some(0), ..Default::default() }, move |ctx| {\n" ++
        "                ctx.measure_try_then(\n" ++
        "                    |i| -> Result<u64, String> { Ok(scale + i) },\n" ++
        "                    |last| { std::thread::sleep(std::time::Duration::from_millis(10)); RunOut::parity(format!(\"t={last}\")) },\n" ++
        "                )\n" ++
        "            });\n" ++
        "        }\n" ++
        "        if init.selected(\"adv[lin]\") {\n" ++
        "            s.case_timed(\"adv[lin]\", CaseOpts { iters: Some(1), warmup_iters: Some(0), ..Default::default() }, move |_ctx| -> Result<mel_suite::TimedOut, String> {\n" ++
        "                Ok(mel_suite::TimedOut::new(scale * 1_000_000, RunOut::parity(format!(\"lin={scale}\"))))\n" ++
        "            });\n" ++
        "        }\n" ++
        "        if init.selected(\"adv[try_err]\") {\n" ++
        "            s.case_try(\"adv[try_err]\", CaseOpts { iters: Some(1), warmup_iters: Some(0), ..Default::default() }, move || -> Result<RunOut, String> {\n" ++
        "                if fail_mode { Err(\"injected_case_failure\".to_owned()) } else { Ok(RunOut::parity(\"ok\")) }\n" ++
        "            });\n" ++
        "        }\n" ++
        "        if init.selected(\"emoji[\\u{1F600}]\") {\n" ++
        "            s.case(\"emoji[\\u{1F600}]\", CaseOpts { iters: Some(1), warmup_iters: Some(0), ..Default::default() }, || RunOut::parity(\"grin\"));\n" ++
        "        }\n" ++
        "        Ok(())\n" ++
        "    });\n" ++
        "    if res.is_err() { std::process::exit(1); }\n" ++
        "}\n")
      let rRsAdvBuild ← execTimed #[rustcBin, "-O", "-D", "warnings", "-o", rsAdvExe, rsAdvMain] rsDir.toString 60000 #[] extToolchainUnset
      if !rRsAdvBuild.succeeded then
        IO.eprintln s!"  rust_adv build fail: rc={rRsAdvBuild.exitCode} err={rRsAdvBuild.stderr}"
      check "Rust adapter advanced API compiles cleanly with rustc -O -D warnings" rRsAdvBuild.succeeded
      if rRsAdvBuild.succeeded then
        let rAdvList ← execTimed #[melBin, "diagnose", "--suite", "--cmd", rsAdvExe, "--list", "--json"] "" 20000
        let listJsonOk := match Lean.Json.parse rAdvList.stdout with
          | .ok j =>
            (j.getObjValAs? Nat "active_cases").toOption == some 4 &&
            match j.getObjValAs? (Array Lean.Json) "cases" with
            | .ok arr =>
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "adv[each]") &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "adv[then]") &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "adv[lin]") &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "adv[try_err]")
            | .error _ => false
          | .error _ => false
        let listSkippedSetup := !(← System.FilePath.pathExists ⟨rsSetupFlag⟩)
        let rAdvDiag ← execTimed #[melBin, "diagnose", "--suite", "--cmd", s!"{rsAdvExe} 10", "-k", "each,then", "--reps", "1", "--profiler", "none", "--json"] "" 20000
        -- Verify untimed prep (4 ms), DropGuard teardown (4 ms), and finish (10 ms) are excluded from `ns_per_iter` (< 3.5 ms).
        let untimedOk := match Lean.Json.parse rAdvDiag.stdout with
          | .ok j =>
            match j.getObjValAs? (Array Lean.Json) "cases" with
            | .ok arr =>
              arr.size == 2 &&
              arr.all (fun c => (c.getObjValAs? Nat "ns_per_iter").toOption.getD 99_000_000 < 3_500_000)
            | .error _ => false
          | .error _ => false
        let rAdvFail ← execTimed #[melBin, "diagnose", "--suite", "--cmd", s!"{rsAdvExe} 10 --fail", "-k", "try_err", "--reps", "1", "--profiler", "none"] "" 20000
        let failErrOk := rAdvFail.exitCode == 1 && rAdvFail.stderr.contains "injected_case_failure"
        let rAdvScale ← execTimed #[melBin, "diagnose", "--suite", "--cmd", s!"{rsAdvExe} \{input}", "--scales", "10,20,40", "-k", "lin", "--reps", "1", "--json"] "" 20000
        let scaleLinOk := rAdvScale.succeeded && match Lean.Json.parse rAdvScale.stdout with
          | .ok j =>
            match j.getObjValAs? (Array Lean.Json) "cases" with
            | .ok arr => arr.size == 1 && (arr[0]!.getObjValAs? String "classification").toOption == some "linear"
            | .error _ => false
          | .error _ => false
        -- Direct wire-protocol edge cases on `rust_adv_worker`: RuntimeOpts emission, surrogate pair
        -- decoding (`\uD83D\uDE00`), `*_then` parity values (`s=11`, `t=11`), `format_init_reply`
        -- structured error reply, and malformed JSON rejection.
        let rProtoOk ← do
          let grin := String.singleton (Char.ofNat 0x1F600)
          let runProto (extra : Array String) (payload : String) : IO ExecResult := do
            let inFile := (rsDir / "proto_in.jsonl").toString
            IO.FS.writeFile ⟨inFile⟩ payload
            execTimed (#[rsAdvExe, "10"] ++ extra) "" 10000 #[] #[] false 0 (some inFile)
          let rBadDiag ← runProto #["--bad-diag"] "{\"cmd\":\"init\",\"mode\":\"list\"}\n"
          let badDiagOk := rBadDiag.exitCode == 1 && rBadDiag.stdout.contains "\"ok\":false" && rBadDiag.stdout.contains "diagnostics"
          let rSurrogate ← runProto #[] "{\"cmd\":\"init\",\"mode\":\"bench\",\"filter\":\"\\uD83D\\uDE00\"}\n{\"cmd\":\"quit\"}\n"
          let surrOk := rSurrogate.succeeded && rSurrogate.stdout.contains s!"emoji[{grin}]" && rSurrogate.stdout.contains "\"min_warm_iters\":1"
          let rThenParity ← runProto #[] "{\"cmd\":\"init\",\"mode\":\"bench\",\"filter\":\"each,then\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"measure\"}\n{\"cmd\":\"run\",\"idx\":1,\"iters\":2,\"phase\":\"measure\"}\n{\"cmd\":\"quit\"}\n"
          let thenParityOk := rThenParity.succeeded && rThenParity.stdout.contains "\"parity\":\"s=11\"" && rThenParity.stdout.contains "\"parity\":\"t=11\""
          let rMalformed ← runProto #[] "{\"cmd\":\"init\",\"mode\":\"list\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":1.5}\n"
          let malOk := rMalformed.exitCode == 1 && rMalformed.stdout.contains "\"ok\":false"
          let rDupInit ← runProto #[] "{\"cmd\":\"init\",\"mode\":\"list\"}\n{\"cmd\":\"init\",\"mode\":\"list\"}\n"
          let dupOk := rDupInit.exitCode == 1 && rDupInit.stdout.contains "duplicate init"
          let rTrunc ← runProto #[] "{\"cmd\":\"quit\"\n"
          let truncOk := rTrunc.exitCode == 1 && rTrunc.stdout.contains "\"ok\":false"
          pure (badDiagOk && surrOk && thenParityOk && malOk && dupOk && truncOk)
        let advOk := rAdvList.succeeded && listJsonOk && listSkippedSetup && rAdvDiag.succeeded && untimedOk && failErrOk && scaleLinOk && rProtoOk
        if !advOk then
          IO.eprintln s!"  rust_adv fail: list={rAdvList.exitCode}|json={listJsonOk} skipSetup={listSkippedSetup} diag={rAdvDiag.exitCode} untimed={untimedOk} fail={rAdvFail.exitCode}|{rAdvFail.stderr} scale={rAdvScale.exitCode} proto={rProtoOk}"
        check "Rust adapter `run_with` lazy list, `measure_each_try_then` / `measure_try_then` untimed setup/drop/finish, `case_try` & wire-protocol edge cases, and `diagnose --suite --scales`" advOk

      -- 6c. Rust adapter Cargo crate (`adapters/rust/Cargo.toml`): offline `cargo test` in temp copy
      --     (unit tests + runnable doctests, zero source-tree mutation).
      if let some cargoBin ← findInPath "cargo" then
        let rsCrateDir := rsDir / "crate"
        IO.FS.createDirAll rsCrateDir
        for fname in #["Cargo.toml", "mel_suite.rs", "README.md", "LICENSE"] do
          let src ← adapterPath s!"rust/{fname}"
          IO.FS.writeFile (rsCrateDir / fname) (← IO.FS.readFile ⟨src⟩)
        let rCargoTest ← execTimed #[cargoBin, "test", "--offline", "--manifest-path", (rsCrateDir / "Cargo.toml").toString] rsCrateDir.toString 60000 #[] extToolchainUnset
        if !rCargoTest.succeeded then
          IO.eprintln s!"  rust_crate cargo test fail: rc={rCargoTest.exitCode} out={rCargoTest.stdout} err={rCargoTest.stderr}"
        check "Rust adapter crate (adapters/rust/Cargo.toml): offline cargo test (unit + doctests)" rCargoTest.succeeded

      -- 6d. Cross-language comparison: Python (`adapters/python/mel_suite.py`, using `@dataclass`,
      --     flat sibling helper import, `expect=None`, unconditional `"timing_fd"` capability, and
      --     silent stdout) compared directly against Rust with ZERO spurious stdout_sha256 mismatch!
      if rRsBuild.succeeded then
        if let some pyBin ← findInPath "python3" then
          let pyAdapter ← adapterPath "python/mel_suite.py"
          let xDir := dir / "cross_lang_py"
          IO.FS.createDirAll xDir
          IO.FS.writeFile (xDir / "_sib_helper.py") "VAL = 42\n"
          IO.FS.writeFile (xDir / "sib_mod.py") "def ok_str():\n    s = 0\n    for i in range(1000): s += i & 3\n    return 'ok:true' if s > 0 else 'ok:false'\n"
          let pyBench := (xDir / "bench_xlang.py").toString
          IO.FS.writeFile ⟨pyBench⟩ (
            "from __future__ import annotations\n" ++
            "from dataclasses import dataclass\n" ++
            "import sib_mod\n" ++
            "@dataclass\n" ++
            "class Box:\n" ++
            "    v: int\n" ++
            "def register(b):\n" ++
            "    b.case('rs_sum', lambda: sib_mod.ok_str(), group='native', iters=8, warmup=1, diagnostics=lambda res: {'lang': 'python', 'res': res, 'box': Box(1).v})\n" ++
            "    b.case('rs_cold', lambda: 'cold_ok', group='native', cold=True)\n" ++
            "    b.case('rs_json[\"iters\":999]', lambda: 'json_ok', group='native', iters=2, warmup=0)\n" ++
            "    b.skip('rs_skip', 'feature disabled', group='native')\n")
          -- Verify unconditional `timing_fd` capability and `expect=None` in Python adapter
          let pyExpectNone := (xDir / "bench_expect_none.py").toString
          IO.FS.writeFile ⟨pyExpectNone⟩ (
            "def register(b):\n" ++
            "    b.case('none_ok', lambda: None, expect=None, iters=1, warmup=0)\n")
          let rPyNone ← execTimed #[melBin, "diagnose", "--suite",
            "--cmd", s!"'{pyBin}' '{pyAdapter}' '{pyExpectNone}'", "--smoke", "--json"] "" 20000
          let pyInitScript :=
            "import subprocess, json, sys\n" ++
            "p = subprocess.run(sys.argv[1:], input='{\"cmd\":\"init\",\"protocol\":1,\"mode\":\"bench\",\"jit\":false,\"seed\":1}\\n{\"cmd\":\"quit\"}\\n', text=True, capture_output=True, check=True)\n" ++
            "d = json.loads(p.stdout.splitlines()[0])\n" ++
            "assert 'timing_fd' in d['capabilities'] and 'stdout_sha256' not in d, d\n"
          let rPyInit ← execTimed #[pyBin, "-c", pyInitScript, pyBin, pyAdapter, pyBench] "" 15000
          let rCrossCmp ← execTimed #[melBin, "compare", "--suite",
            "--cmd-base", s!"'{pyBin}' '{pyAdapter}' '{pyBench}'",
            "--cmd-cand", rsExe,
            "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 35000
          let xlangOk :=
            rPyNone.succeeded && rPyInit.succeeded && rCrossCmp.succeeded &&
            rCrossCmp.stdout.contains "\"diagnostics_diff\""
          if !xlangOk then
            IO.eprintln s!"  xlang fail: pyNone={rPyNone.exitCode}|{rPyNone.stderr} pyInit={rPyInit.exitCode}|{rPyInit.stderr} cmp={rCrossCmp.exitCode}|{rCrossCmp.stderr}|{rCrossCmp.stdout}"
          check "Cross-language Python vs Rust comparison (no stdout_sha256 mismatch), Python @dataclass/flat sibling import/expect=None/unconditional timing_fd" xlangOk
    else
      IO.println "[SKIP] Rust adapter E2E tests (rustc not in PATH)"

    -- 7. Suite CLI conflict checks (`--suite --scale --list`, `--suite --profile`, missing `{input}`)
    let rSuiteScaleNoInput ← execTimed #[melBin, "diagnose", "--suite", "--scale", "--cmd", "/usr/bin/true"] "" 10000
    let rSuiteScaleList ← execTimed #[melBin, "diagnose", "--suite", "--scale", "--list", "--cmd", "/usr/bin/true {input}"] "" 10000
    let rSuiteProf ← execTimed #[melBin, "diagnose", "--suite", "--profile", "/tmp/none.folded"] "" 10000
    let cliConflictOk :=
      rSuiteScaleNoInput.exitCode == 1 && rSuiteScaleNoInput.stderr.contains "{input}" &&
      rSuiteScaleList.exitCode == 1 && rSuiteScaleList.stderr.contains "cannot be combined" &&
      rSuiteProf.exitCode == 1 && rSuiteProf.stderr.contains "cannot be combined"
    if !cliConflictOk then
      IO.eprintln s!"  suite_cli_conflict fail: noInput={rSuiteScaleNoInput.exitCode}|{rSuiteScaleNoInput.stderr} scaleList={rSuiteScaleList.exitCode}|{rSuiteScaleList.stderr} prof={rSuiteProf.exitCode}|{rSuiteProf.stderr}"
    check "Suite CLI conflict checks (--suite --scale without {input}, --suite --scale --list, --suite --profile reject with exit 1)" cliConflictOk

    -- 8. Auto-PYTHONHASHSEED mirroring for Python suite workers (and `seed_env = []` opt-out)
    if let some pyBin ← findInPath "python3" then
      let pyAdapter ← adapterPath "python/mel_suite.py"
      let pySeedDir := dir / "auto_py_seed"
      IO.FS.createDirAll pySeedDir
      let pySeedBench := (pySeedDir / "bench_seed.py").toString
      IO.FS.writeFile ⟨pySeedBench⟩ (
        "import os\n" ++
        "def register(b):\n" ++
        "    mode = b.args[0] if b.args else 'auto'\n" ++
        "    def check_seed():\n" ++
        "        hs = os.environ.get('PYTHONHASHSEED')\n" ++
        "        ms = os.environ.get('MEL_SUITE_SEED')\n" ++
        "        if mode == 'auto':\n" ++
        "            return hs is not None and hs == ms\n" ++
        "        if mode == 'optout':\n" ++
        "            return hs is None\n" ++
        "        return hs == '77'\n" ++
        "    b.case('hashseed', check_seed, expect=True, iters=1, warmup=0)\n")
      let pySeedCfg := (pySeedDir / "melpomene.toml").toString
      IO.FS.writeFile ⟨pySeedCfg⟩ (
        "build_cmd = false\n" ++
        "[[benchmarks]]\n" ++
        "id = \"auto\"\n" ++
        s!"command = \"'{pyBin}' '{pyAdapter}' '{pySeedBench}' -- auto\"\n" ++
        "suite = true\n" ++
        "[[benchmarks]]\n" ++
        "id = \"optout\"\n" ++
        s!"command = \"'{pyBin}' '{pyAdapter}' '{pySeedBench}' -- optout\"\n" ++
        "suite = true\n" ++
        "seed_env = []\n" ++
        "[[benchmarks]]\n" ++
        "id = \"pinned\"\n" ++
        s!"command = \"'{pyBin}' '{pyAdapter}' '{pySeedBench}' -- pinned\"\n" ++
        "suite = true\n" ++
        "env = { PYTHONHASHSEED = \"77\" }\n")
      let rAutoSeed ← execTimed #[melBin, "diagnose", "--config", pySeedCfg, "--bench", "auto", "--smoke", "--json"] "" 20000 #[] #["PYTHONHASHSEED"]
      let rOptOutSeed ← execTimed #[melBin, "diagnose", "--config", pySeedCfg, "--bench", "optout", "--smoke", "--json"] "" 20000 #[] #["PYTHONHASHSEED"]
      let rPinnedSeed ← execTimed #[melBin, "diagnose", "--config", pySeedCfg, "--bench", "pinned", "--smoke", "--json"] "" 20000 #[] #["PYTHONHASHSEED"]
      let autoSeedOk :=
        rAutoSeed.succeeded && rAutoSeed.stdout.contains "\"status\": \"PASS\"" &&
        rOptOutSeed.succeeded && rOptOutSeed.stdout.contains "\"status\": \"PASS\"" &&
        rPinnedSeed.succeeded && rPinnedSeed.stdout.contains "\"status\": \"PASS\""
      if !autoSeedOk then
        IO.eprintln s!"  auto_py_seed fail: auto={rAutoSeed.exitCode}|{rAutoSeed.stdout}|{rAutoSeed.stderr} optout={rOptOutSeed.exitCode}|{rOptOutSeed.stdout}|{rOptOutSeed.stderr} pinned={rPinnedSeed.exitCode}|{rPinnedSeed.stdout}|{rPinnedSeed.stderr}"
      check "Python suite workers auto-mirror MEL_SUITE_SEED -> PYTHONHASHSEED by default, honor seed_env = [] opt-out, and preserve explicit PYTHONHASHSEED" autoSeedOk

    -- 9. Lean 4 adapter (`adapters/lean/MelSuite.lean`): matchesFilter, RunCtx timing helpers,
    --    `runWithIO` lazy list / filter / `caseMeta` / `caseTimed` / `RuntimeOpts`, structured
    --    `{"ok":false,"error":...}` replies, and real subprocess E2E + `MEL_TIMING_FD` pipe.
    let runLeanStream (input : String) (runner : IO.FS.Stream → IO.FS.Stream → IO Unit) :
        IO (Array Lean.Json × Option String) := do
      let inRef ← IO.mkRef ({ data := input.toUTF8, pos := 0 } : IO.FS.Stream.Buffer)
      let outRef ← IO.mkRef ({ data := ByteArray.empty, pos := 0 } : IO.FS.Stream.Buffer)
      let inStream := IO.FS.Stream.ofBuffer inRef
      let outStream := IO.FS.Stream.ofBuffer outRef
      let err? ←
        try
          runner inStream outStream
          pure none
        catch err =>
          pure (some (toString err))
      let outText := String.fromUTF8! (← outRef.get).data
      let mut replies : Array Lean.Json := #[]
      for raw in outText.splitOn "\n" do
        let t := raw.trimAscii.copy
        if !t.isEmpty then
          match Lean.Json.parse t with
          | .ok j    => replies := replies.push j
          | .error e => throw <| IO.userError s!"MelSuite test: invalid JSONL output line {repr t}: {e}"
      pure (replies, err?)

    -- 9a. `matchesFilter` and `RunCtx` timing helpers (`measureThen`, `measureEachThen`, error safety)
    let filterOk :=
      MelSuite.matchesFilter "" "anything" &&
      MelSuite.matchesFilter "parse+json, !slow" "Parse[JSON_fast]" &&
      !MelSuite.matchesFilter "parse+json, !slow" "parse[json_slow]" &&
      MelSuite.matchesFilter "xml, parse+json" "xml[fast]"
    let ctx0 : MelSuite.RunCtx := { id := "z", iters := 0, phase := .measure }
    let calledRef ← IO.mkRef (0 : Nat)
    let r0 ← ctx0.measureEachThen
      (setup := fun _ => do calledRef.modify (· + 1); pure ())
      (work := fun _ => do calledRef.modify (· + 1); pure ())
      (finish := fun _ => do calledRef.modify (· + 1); pure (MelSuite.RunOut.parity "never"))
      (teardown := fun _ => calledRef.modify (· + 1))
    let zeroIterOk := r0.totalNs == 0 && r0.out.parity?.isNone && (← calledRef.get) == 0

    let ctx3 : MelSuite.RunCtx := { id := "mt", iters := 3, phase := .measure, round? := some 2 }
    let rThen ← ctx3.measureThen
      (work := fun i => pure (i * 10))
      (finish := fun last => do IO.sleep 15; pure (MelSuite.RunOut.parity s!"{last}"))
    let seqRef ← IO.mkRef (#[] : Array String)
    let rEach ← ctx3.measureEachThen
      (setup := fun i => do IO.sleep 8; seqRef.modify (·.push s!"s{i}"); pure (i + 1))
      (work := fun st => do seqRef.modify (·.push s!"w{st}"); pure (st * 3))
      (finish := fun last => do seqRef.modify (·.push s!"f{last}"); pure (MelSuite.RunOut.parity s!"{last}"))
      (teardown := fun st => do IO.sleep 8; seqRef.modify (·.push s!"t{st}"))
    let tdErrRef ← IO.mkRef (#[] : Array Nat)
    let bodyErrMsg ←
      try
        let _ ← ctx3.measureEach
          (setup := fun i => pure i)
          (work := fun _ => throw (IO.userError "primary-boom"))
          (teardown := fun st => do tdErrRef.modify (·.push st); throw (IO.userError "td-boom"))
        pure ""
      catch err => pure (toString err)
    let tdSkipRef ← IO.mkRef (0 : Nat)
    let setupErrMsg ←
      try
        let _ ← ctx3.measureEach
          (setup := fun _ => throw (IO.userError "setup-boom"))
          (work := fun (_ : Unit) => pure {})
          (teardown := fun _ => tdSkipRef.modify (· + 1))
        pure ""
      catch err => pure (toString err)
    let timingHelpersOk :=
      filterOk && zeroIterOk &&
      rThen.out.parity? == some "20" && rThen.totalNs < 12_000_000 &&
      rEach.out.parity? == some "9" && rEach.totalNs < 18_000_000 &&
      (← seqRef.get) == #["s0", "w1", "t1", "s1", "w2", "t2", "s2", "w3", "t3", "f9"] &&
      bodyErrMsg.contains "primary-boom" && (← tdErrRef.get) == #[0] &&
      setupErrMsg.contains "setup-boom" && (← tdSkipRef.get) == 0
    if !timingHelpersOk then
      IO.eprintln s!"  lean_adapter_helpers fail: filt={filterOk} z={zeroIterOk} rThen={rThen.totalNs}/{rThen.out.parity?} rEach={rEach.totalNs}/{rEach.out.parity?} seq={repr (← seqRef.get)} bodyErr={bodyErrMsg} setupErr={setupErrMsg}"
    check "Lean MelSuite adapter: matchesFilter and RunCtx.measureThen / measureEachThen untimed setup/teardown/finish & error safety" timingHelpersOk

    -- 9a2. `ScopeTimer`, `measureScoped` / `measureScopedThen`, nesting/expiry/missing-call guards, & `shouldBracketPerIter`
    let rScoped ← ctx3.measureScopedThen
      (work := fun i timer => do
        IO.sleep 15
        let a ← timer.time do
          let tStart ← IO.monoNanosNow
          while (← IO.monoNanosNow) == tStart do pure ()
          pure ((i + 1) * 10)
        IO.sleep 15
        let b ← timer.time (pure (i + 1))
        pure (a + b))
      (finish := fun last => do
        IO.sleep 15
        pure (MelSuite.RunOut.parity s!"sc:{last}"))
    let missingMsg ←
      try
        let _ ← ctx3.measureScoped fun _ _ => pure (MelSuite.RunOut.parity "nope")
        pure ""
      catch err => pure (toString err)
    let nestedMsg ←
      try
        let _ ← ctx3.measureScoped fun _ timer =>
          timer.time do
            let _ ← timer.time (pure ())
            pure (MelSuite.RunOut.parity "nested")
        pure ""
      catch err => pure (toString err)
    let leakedRef ← IO.mkRef (none : Option MelSuite.ScopeTimer)
    let _ ← ctx3.measureScoped fun _ timer => do
      leakedRef.set (some timer)
      timer.time (pure (MelSuite.RunOut.parity "ok"))
    let expiredMsg ←
      match ← leakedRef.get with
      | some leaked =>
        try
          let _ ← leaked.time (pure ())
          pure ""
        catch err => pure (toString err)
      | none => pure ""
    let bracketThreshOk :=
      MelSuite.shouldBracketPerIter 1 0 0 &&
      MelSuite.shouldBracketPerIter 64 1000 100 &&
      MelSuite.shouldBracketPerIter 500 5000 100000 &&
      MelSuite.shouldBracketPerIter 500 60000 6000 &&
      !MelSuite.shouldBracketPerIter 500 60000 5999 &&
      MelSuite.shouldBracketPerIter 500 10000 50000 &&
      !MelSuite.shouldBracketPerIter 500 10000 10000
    let scopedOk :=
      rScoped.out.parity? == some "sc:33" && rScoped.totalNs > 0 && rScoped.totalNs < 25_000_000 &&
      missingMsg.contains "without calling timer.time()" &&
      nestedMsg.contains "nested" &&
      expiredMsg.contains "outside its measureScoped" &&
      bracketThreshOk
    if !scopedOk then
      IO.eprintln s!"  lean_adapter_scoped fail: totalNs={rScoped.totalNs} parity={repr rScoped.out.parity?} missing={repr missingMsg} nested={repr nestedMsg} expired={repr expiredMsg} thresh={bracketThreshOk}"
    check "Lean MelSuite adapter: measureScoped / ScopeTimer guards (missing/nested/expired) & shouldBracketPerIter" scopedOk

    -- 9b. `runWithIO` lazy list / filter / `caseMeta` / `caseTimed` / `RuntimeOpts` / `extra_info` fallback
    let heavyRunsRef ← IO.mkRef (0 : Nat)
    let lazySetup : MelSuite.InitCtx → IO MelSuite.Suite := fun init => do
      let rt : MelSuite.RuntimeOpts := { jit? := some false, minWarmIters? := some 3, minWarmMs? := some 10 }
      if init.isList then
        return {
          cases := #[
            MelSuite.caseMeta "db[fast]" { cold := true, iters? := some 1 },
            MelSuite.caseMeta "db[slow]"
          ],
          runtime := rt
        }
      heavyRunsRef.modify (· + 1)
      let mut cs : Array MelSuite.CaseSpec := #[]
      if init.selected "db[fast]" then
        cs := cs.push (MelSuite.caseTimed "db[fast]" (fun ctx =>
          ctx.measureEachThen
            (setup := fun i => pure (i + 1))
            (work := fun st => pure (st * 2))
            (finish := fun last => pure (
              (MelSuite.RunOut.parity s!"{ctx.id}:{reprStr ctx.phase}:r{ctx.round?.getD 0}:{last}:s{init.seed}")
                |>.withDiagnostics (Lean.Json.mkObj [("iters", Lean.toJson ctx.iters)]))))
          { cold := true, extraInfo? := some (Lean.Json.mkObj [("static", Lean.toJson (1 : Nat))]) })
      if init.selected "db[slow]" then
        cs := cs.push (MelSuite.case "db[slow]" (pure (MelSuite.RunOut.parity "slow")))
      return { cases := cs, runtime := rt }

    let (listReps, listErr?) ← runLeanStream
      "{\"cmd\":\"init\",\"protocol\":1,\"mode\":\"list\",\"filter\":null,\"jit\":false,\"seed\":99}\n{\"cmd\":\"quit\"}\n"
      (fun inp out => MelSuite.runWithIO inp out lazySetup)
    let lazyListSkippedHeavy := (← heavyRunsRef.get) == 0
    let (benchReps, benchErr?) ← runLeanStream
      "{\"cmd\":\"init\",\"protocol\":1,\"mode\":\"bench\",\"filter\":\"fast\",\"jit\":false,\"seed\":99}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":4,\"phase\":\"measure\",\"round\":7}\n{\"cmd\":\"quit\"}\n"
      (fun inp out => MelSuite.runWithIO inp out lazySetup)
    let leanStreamOk :=
      listErr?.isNone && lazyListSkippedHeavy && listReps.size == 1 &&
      listReps[0]!.compress.contains "\"db[fast]\"" &&
      listReps[0]!.compress.contains "\"db[slow]\"" &&
      listReps[0]!.compress.contains "\"min_warm_iters\":3" &&
      listReps[0]!.compress.contains "\"min_warm_ms\":10" &&
      benchErr?.isNone && (← heavyRunsRef.get) == 1 && benchReps.size == 2 &&
      benchReps[0]!.compress.contains "\"db[fast]\"" &&
      !benchReps[0]!.compress.contains "\"db[slow]\"" &&
      benchReps[1]!.compress.contains "\"parity\":\"db[fast]:MelSuite.Phase.measure:r7:8:s99\"" &&
      benchReps[1]!.compress.contains "\"extra_info\":{\"static\":1}" &&
      benchReps[1]!.compress.contains "\"diagnostics\":{\"iters\":4}"
    if !leanStreamOk then
      IO.eprintln s!"  lean_adapter_stream fail: listErr={repr listErr?} list={listReps.map Lean.Json.compress} heavy={← heavyRunsRef.get} benchErr={repr benchErr?} bench={benchReps.map Lean.Json.compress}"
    check "Lean MelSuite adapter: runWithIO lazy list, filter, caseMeta, caseTimed, RuntimeOpts, and extra_info fallback" leanStreamOk

    -- 9c. Structured `{"ok":false,"error":...}` error replies on protocol & validation errors
    let errCases : Array MelSuite.CaseSpec := #[
      MelSuite.caseMeta "meta_only",
      MelSuite.skip "sk" "disabled",
      MelSuite.caseTimed "bad_diag" (fun _ => pure { totalNs := 1, out := { diagnostics? := some (Lean.Json.str "not-obj") } }),
      { id := "sk_with_fn", skipped? := some "manual", runTimed? := some (fun _ => pure {}) }
    ]
    let errInputs : Array (String × String) := #[
      ("not-json\n", "malformed JSON"),
      ("[]\n", "expected JSON object"),
      ("{\"cmd\":\"run\",\"idx\":0,\"iters\":1}\n", "before 'init'"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"init\"}\n", "duplicate init"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":0,\"iters\":1}\n", "metadata-only"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":1,\"iters\":1}\n", "skipped case"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":3,\"iters\":1}\n", "skipped case"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":9,\"iters\":1}\n", "out of bounds"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":2,\"iters\":0}\n", ">= 1"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"run\",\"idx\":2,\"iters\":1}\n", "JSON object"),
      ("{\"cmd\":\"init\"}\n{\"cmd\":\"bogus\"}\n", "unknown command")
    ]
    let mut errRepliesOk := true
    for (inp, needle) in errInputs do
      let (reps, err?) ← runLeanStream inp (fun i o => MelSuite.runIO i o errCases)
      let okOne :=
        err?.isSome && reps.size >= 1 &&
        reps.back!.compress.contains "\"ok\":false" &&
        reps.back!.compress.contains needle
      if !okOne then
        errRepliesOk := false
        IO.eprintln s!"  lean_adapter_err fail for {repr inp}: err={repr err?} reps={reps.map Lean.Json.compress}"
    -- Also check duplicate id, blank id, and oversized diagnostics (> 16 KiB) fail closed with {"ok":false}.
    let hugeDiag := Lean.Json.mkObj [("blob", Lean.Json.str (String.ofList (List.replicate 16500 'x')))]
    let badSuites : Array (Array MelSuite.CaseSpec × String) := #[
      (#[MelSuite.case "dup" (pure {}), MelSuite.case "dup" (pure {})], "duplicate"),
      (#[MelSuite.case "   " (pure {})], "non-blank"),
      (#[MelSuite.case "big" (pure {}) { diagnostics? := some hugeDiag }], "maximum size")
    ]
    for (badCs, needle) in badSuites do
      let (reps, err?) ← runLeanStream "{\"cmd\":\"init\"}\n" (fun i o => MelSuite.runIO i o badCs)
      let okOne :=
        err?.isSome && reps.size == 1 &&
        reps[0]!.compress.contains "\"ok\":false" &&
        reps[0]!.compress.contains needle
      if !okOne then
        errRepliesOk := false
        IO.eprintln s!"  lean_adapter_bad_suite fail: err={repr err?} reps={reps.map Lean.Json.compress}"
    check "Lean MelSuite adapter: fail-closed structured {\"ok\":false,\"error\":...} replies on protocol and validation errors" errRepliesOk

    -- 9d. Real subprocess E2E with `mel diagnose --suite` + `MEL_TIMING_FD` pipe via `lean --run`
    if let some leanBin ← findInPath "lean" then
      let leanDir := dir / "lean_adapter"
      IO.FS.createDirAll leanDir
      let leanBench := (leanDir / "bench_lean.lean").toString
      IO.FS.writeFile ⟨leanBench⟩ (
        "import MelSuite\n" ++
        "def main : IO Unit :=\n" ++
        "  MelSuite.runWith fun init => do\n" ++
        "    if init.isList then\n" ++
        "      return { cases := #[MelSuite.caseMeta \"lean[fast]\", MelSuite.skip \"lean[sk]\" \"skip-list\"] }\n" ++
        "    return {\n" ++
        "      cases := #[\n" ++
        "        MelSuite.caseTimed \"lean[fast]\" (fun ctx =>\n" ++
        "          ctx.measureEachThen\n" ++
        "            (setup := fun i => pure (i + 1))\n" ++
        "            (work := fun st => pure (st * 7))\n" ++
        "            (finish := fun last => pure (\n" ++
        "              (MelSuite.RunOut.parity s!\"v={last}\")\n" ++
        "                |>.withDiagnostics (Lean.Json.mkObj [(\"lang\", Lean.Json.str \"lean\")]))))\n" ++
        "          { iters? := some 2, warmupIters? := some 0 },\n" ++
        "        MelSuite.skip \"lean[sk]\" \"skip-bench\"\n" ++
        "      ]\n" ++
        "    }\n")
      let leanCmd := s!"'{leanBin}' --run '{leanBench}'"
      let leanLibDir : System.FilePath := ⟨".lake/build/lib/lean"⟩
      let leanEnv : Array (String × String) ←
        if ← leanLibDir.isDir then
          let absLib := (← IO.FS.realPath leanLibDir).toString
          let curPath := (← IO.getEnv "LEAN_PATH").getD ""
          let merged := if curPath.isEmpty then absLib else s!"{absLib}:{curPath}"
          pure #[("LEAN_PATH", merged)]
        else
          pure #[]
      let rLeanList ← execTimed #[melBin, "diagnose", "--suite", "--cmd", leanCmd, "--list", "--json"] "" 30000 leanEnv
      let rLeanSmoke ← execTimed #[melBin, "diagnose", "--suite", "--cmd", leanCmd, "--smoke", "--json"] "" 30000 leanEnv
      let rLeanDiag ← execTimed #[melBin, "diagnose", "--suite", "--cmd", leanCmd, "--reps", "1", "--profiler", "none", "--json"] "" 45000 leanEnv
      let replayPath := (leanDir / "timing_replay.jsonl").toString
      IO.FS.writeFile ⟨replayPath⟩ (
        "{\"cmd\":\"init\",\"protocol\":1,\"mode\":\"bench\",\"filter\":null,\"jit\":false,\"seed\":1}\n" ++
        "{\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"warm\"}\n" ++
        "{\"cmd\":\"run\",\"idx\":0,\"iters\":2,\"phase\":\"measure\"}\n" ++
        "{\"cmd\":\"quit\"}\n")
      let rLeanTiming ← execTimed #[leanBin, "--run", leanBench] "" 30000 leanEnv #[] (timingPipe := true) (stdinFile? := some replayPath)
      let leanE2eOk :=
        rLeanList.succeeded && rLeanList.stdout.contains "\"lean[fast]\"" && rLeanList.stdout.contains "\"skip-list\"" &&
        rLeanSmoke.succeeded && rLeanSmoke.stdout.contains "\"status\": \"PASS\"" &&
        rLeanDiag.succeeded && rLeanDiag.stdout.contains "\"lang\": \"lean\"" &&
        rLeanTiming.succeeded && (rLeanTiming.phaseTiming.map (·.sawDone)) == some true &&
        rLeanTiming.stdout.contains "\"capabilities\":[\"timing_fd\"]" &&
        rLeanTiming.stdout.contains "\"parity\":\"v=14\""
      if !leanE2eOk then
        IO.eprintln s!"  lean_e2e fail: list={rLeanList.exitCode}|{rLeanList.stdout}|{rLeanList.stderr} smoke={rLeanSmoke.exitCode}|{rLeanSmoke.stdout}|{rLeanSmoke.stderr} diag={rLeanDiag.exitCode}|{rLeanDiag.stdout}|{rLeanDiag.stderr} timing={rLeanTiming.exitCode}|pt={repr rLeanTiming.phaseTiming}|{rLeanTiming.stdout}|{rLeanTiming.stderr}"
      check "Lean MelSuite adapter E2E: mel diagnose --suite (--list, --smoke, diagnose) with lazy runWith, caseTimed, and MEL_TIMING_FD pipe" leanE2eOk

private def testSuiteEnvUnwrapRegressions : IO Unit := do
  let pyArgvCases : Array (Array String × Bool) := #[
    (#["env", "-u", "FOO", "python3", "bench.py"], true),
    (#["/usr/bin/env", "--unset=FOO", "python3", "bench.py"], true),
    (#["env", "-C", "/tmp", "python3", "bench.py"], true),
    (#["env", "--chdir", "/tmp", "python3", "bench.py"], true),
    (#["env", "-S", "python3 -O", "bench.py"], true),
    (#["env", "-iS", "FOO=1 python3 -u", "bench.py"], true),
    (#["env", "--split-string=python3 -B", "bench.py"], true),
    (#["env", "-uS", "python3", "bench.py"], true),
    (#["env", "-uS", "python3 -O", "bench.py"], false),
    (#["env", "-P", "/usr/bin", "python3", "bench.py"], true),
    (#["env", "-a", "py", "python3", "bench.py"], true),
    (#["env", "--argv0", "py", "python3", "bench.py"], true),
    (#["env", "-", "python3", "bench.py"], true),
    (#["env", "--", "python3", "bench.py"], true),
    (#["env", "FOO=1", "--", "python3", "bench.py"], false),
    (#["env", "--", "FOO=1", "python3", "bench.py"], true),
    (#["env", "FOO=1", "-u", "BAR", "python3", "bench.py"], false),
    (#["/usr/bin/env", "A=1", "env", "-u", "B", "C=2", "python3", "bench.py"], true),
    (#["env", "-S", "FOO=1 uv run bench.py"], true),
    (#["venv", "python3"], false),
    (#["/usr/local/bin/myenv", "python3"], false),
    (#["env", "-u"], false),
    (#["env", "-S"], false),
    (#["env", "-iS", "FOO=1 java -jar a.jar"], false)
  ]
  let mut ok := true
  for (argv, exp) in pyArgvCases do
    if isPythonSuiteArgv argv != exp then
      IO.eprintln s!"  isPythonSuiteArgv mismatch for {repr argv}: got {isPythonSuiteArgv argv}, exp {exp}"
      ok := false
  check "Suite.isPythonSuiteArgv unwraps full POSIX/BSD/GNU env flags and rejects non-env/malformed/non-Python launchers" ok

def runSuiteTests : IO Unit := do
  testSuite
  testLanguageAgnosticWorkerProtocol
  testSuiteEnvUnwrapRegressions

end Test.Suite
