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

namespace Test.Exec

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

private def testExec : IO Unit := do
  let r ← execTimed #["/bin/echo", "hello"]
  check "exec basic echo" (r.exitCode == 0 && !r.timedOut && r.wallNs > 0 && r.stdout.trimAscii.copy == "hello")

  -- Process telemetry helpers: IO.Process.getPID, stderr.isTty, pidRusage (live self + pid=0 safe zero)
  let myPid ← IO.Process.getPID
  let ruSelf ← pidRusage myPid
  let ruZero ← pidRusage 0
  let _ ← (← IO.getStderr).isTty
  check "getPID and pidRusage return valid telemetry for self and safe zeros for pid=0"
    (myPid > 0 && (!System.Platform.isOSX || ruSelf.peakMemBytes > 0) &&
     ruZero.peakMemBytes == 0 && ruZero.cycles.isNone && ruZero.pCoreCycles.isNone)

  -- Pure buildMelEnvPolicy unit check
  let polOff := buildMelEnvPolicy #[("OK", "1"), ("BAD=KEY", "x"), ("MEL_TIMING_FD", "9")] #["DROP", "BAD=UNSET"] false
  let polOn := buildMelEnvPolicy #[("PYTHONPATH", "/x"), ("MEL_TIMING_FD", "9")] #[] true
  let polPlain := buildMelEnvPolicy #[("OK", "1")] #[] false
  check "buildMelEnvPolicy filters invalid entries, applies unsetEnv first, and handles MEL_TIMING_FD"
    (polOff == .inherit #[("DROP", none), ("OK", some "1"), ("MEL_TIMING_FD", none)] &&
     polOn == .inherit #[("PYTHONPATH", some "/x"), ("MEL_TIMING_FD", some "9")] &&
     polPlain == .inherit #[("OK", some "1"), ("MEL_TIMING_FD", none)])

  -- Token-safe splitArgv & {input} expansion
  let rawToks := splitArgv "./bin --lit '{input}' --ok"
  check "splitArgv preserves literal {input} without stripping" (rawToks == #["./bin", "--lit", "{input}", "--ok"])
  let argv := (splitArgv "./bin --file {input} --ok").map (expandBracedPlaceholders · [("input", "path with spaces.json")])
  check "expandBracedPlaceholders preserves spaces in {input}" (argv == #["./bin", "--file", "path with spaces.json", "--ok"])

  -- errSummary falls back to stdout when stderr is empty and keeps both when both are non-empty
  let rStdoutFail ← execTimed #["/bin/sh", "-c", "echo build_err_on_stdout; exit 1"]
  let rBothFail ← execTimed #["/bin/sh", "-c", "echo warn_on_stderr >&2; echo FAILED_test_case; exit 1"]
  check "errSummary preserves stdout alone and preserves both stderr + stdout when both are non-empty"
    (rStdoutFail.errSummary.contains "build_err_on_stdout" &&
     rBothFail.errSummary.contains "warn_on_stderr" &&
     rBothFail.errSummary.contains "FAILED_test_case")

  -- Lossy UTF-8 decoding + exact binary stdoutBytes preservation
  let rBin ← execTimed #["/usr/bin/printf", "ok\\000\\377end"]
  check "exec preserves raw stdoutBytes and lossily decodes stdout"
    (rBin.exitCode == 0 && rBin.stdoutBytes.size == 7 && rBin.stdout.startsWith "ok" && rBin.stdout.endsWith "end")

  -- Timeout kills process group promptly
  let rTo ← execTimed #["/bin/sleep", "5"] "" 120
  check "exec timeout killpg" (rTo.timedOut && rTo.exitCode < 0 && rTo.wallNs < 2000000000)

  -- Detached grandchild holding stdout open does not hang AND is killed when child exits
  let rGc ← execTimed #["/bin/sh", "-c", "/bin/sleep 10 & echo $!; echo done"] "" 2000
  let gcLines := rGc.stdout.trimAscii.copy.splitOn "\n"
  let gcPid := gcLines.headD ""
  let mut gcGone := false
  if !gcPid.isEmpty && gcPid.all Char.isDigit then
    for _ in 0...<40 do
      let chk ← execTimed #["/bin/sh", "-c", s!"kill -0 {gcPid} 2>/dev/null"] "" 2000
      if chk.exitCode != 0 then
        gcGone := true
        break
      IO.sleep 25
  check "exec does not hang on grandchild holding stdout and kills orphaned pgid on exit"
    (rGc.exitCode == 0 && !rGc.timedOut && rGc.wallNs < 1500000000 && gcGone)

  -- Child stdin is redirected to /dev/null so stdin-reading commands return EOF immediately
  let rStdin ← execTimed #["/bin/cat"] "" 2000
  check "exec redirects child stdin to /dev/null (cat exits immediately on EOF)"
    (rStdin.succeeded && !rStdin.timedOut && rStdin.stdout.isEmpty && rStdin.wallNs < 1000000000)

  -- Relative cwd + relative executable (`./run.sh` inside `sub`)
  IO.FS.withTempDir fun tmp => do
    let sub := (tmp / "sub").toString
    IO.FS.createDirAll ⟨sub⟩
    let script := s!"{sub}/run.sh"
    IO.FS.writeFile ⟨script⟩ "#!/bin/sh\necho rel_ok\n"
    let _ ← execTimed #["/bin/chmod", "+x", script]
    let rRel ← execTimed #["./run.sh"] sub 5000
    check "exec relative executable in cwd" (rRel.exitCode == 0 && rRel.spawnErrno == 0 && rRel.stdout.trimAscii.copy == "rel_ok")

  -- Child environment overrides & unsets (add, override, unset inherited key, unset+set last-wins, invalid keys ignored)
  let rEnv ← execTimed #["/bin/sh", "-c", "printf '%s|%s|%s|%s|%s' \"$MEL_TEST_A\" \"$MEL_TEST_EMPTY\" \"${HOME-UNSET}\" \"$MEL_TEST_B\" \"${PATH:+SET}\""] "" 5000
    #[("MEL_TEST_A", "first"), ("MEL_TEST_EMPTY", ""),
      ("MEL_TEST_B", "ok"), ("MEL_TEST_A", "second"), ("", "bad"), ("MEL_TEST_A=X", "bad2")]
    #["HOME", "MEL_TEST_B", "", "BAD=KEY"]
  let parentStillNone := (← IO.getEnv "MEL_TEST_A").isNone
  let parentHomeStill := (← IO.getEnv "HOME").isSome
  check "execTimed applies/overrides/unsets env cleanly, skips invalid keys, and leaves parent environ untouched"
    (rEnv.succeeded && rEnv.stdout == "second||UNSET|ok|SET" && parentStillNone && parentHomeStill)
  IO.FS.withTempFile fun _h outPath => do
    let rFileEnv ← execTimedToFile #["/bin/sh", "-c", "printf '%s' \"$MEL_FILE_ENV\""] outPath.toString "" 5000 #[("MEL_FILE_ENV", "file_ok")]
    let txt ← IO.FS.readFile outPath
    check "execTimedToFile forwards child env overrides" (rFileEnv.succeeded && txt == "file_ok")

  -- execTimedToFile streams > 4 MiB stdout directly to file without truncation
  IO.FS.withTempFile fun _h outPath => do
    let rBig ← execTimedToFile #["/bin/sh", "-c", "dd if=/dev/zero bs=65536 count=80 2>/dev/null | tr '\\0' 'A'"] outPath.toString "" 10000
    let bytes ← IO.FS.readBinFile outPath
    check "execTimedToFile captures > 4 MiB without truncation" (rBig.exitCode == 0 && !rBig.stdoutTruncated && bytes.size == 5242880)

  -- execTimedToFile reports open errno cleanly without spawning and rejects empty outPath
  let rBadOut ← execTimedToFile #["/bin/echo", "x"] "/nonexistent_mel_dir_999/out.txt" "" 5000
  let rEmptyOut ← execTimedToFile #["/bin/echo", "x"] "" "" 5000
  check "execTimedToFile returns spawnErrno on unwritable or empty output path with empty telemetry"
    (rBadOut.spawnErrno != 0 && rEmptyOut.spawnErrno == 22 &&
     rBadOut.usage.instructions.isNone && rEmptyOut.usage.instructions.isNone &&
     rBadOut.pCoreShareBps.isNone && rEmptyOut.pCoreShareBps.isNone)

  -- Early stdout/stderr close before process exit must still wait cleanly for child exit
  let rEarlyClose ← execTimed #["/bin/sh", "-c", "exec >&- 2>&-; /bin/sleep 0.05"] "" 5000
  check "execTimed waits cleanly after child closes stdout/stderr before exiting"
    (rEarlyClose.succeeded && !rEarlyClose.timedOut && rEarlyClose.wallNs >= 35000000)

  -- MEL_TIMING_FD steady-state READY/DONE timing pipe
  let rNoPipe ← execTimed #["/bin/sh", "-c", "printf '%s' \"${MEL_TIMING_FD-UNSET}\""] "" 5000
    #[("MEL_TIMING_FD", "1")]
  check "execTimed strips spoofed MEL_TIMING_FD when timingPipe=false"
    (rNoPipe.succeeded && rNoPipe.stdout == "UNSET" && rNoPipe.phaseTiming.isNone)

  let rPipeIgnored ← execTimed #["/bin/sh", "-c", "printf '%s' \"$MEL_TIMING_FD\""] "" 5000
    #[("MEL_TIMING_FD", "99")] #[] (timingPipe := true)
  check "execTimed sets MEL_TIMING_FD=3 (overriding user env) and returns phaseTiming=none if unused"
    (rPipeIgnored.succeeded && rPipeIgnored.stdout == "3" && rPipeIgnored.phaseTiming.isNone &&
     rPipeIgnored.effectiveWallNs == rPipeIgnored.wallNs)

  let rDoneOnly ← execTimed #["/bin/sh", "-c", "printf 'DONE\\n' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed ignores DONE without preceding READY"
    (rDoneOnly.succeeded && rDoneOnly.phaseTiming.isNone)

  let rNoNewline ← execTimed #["/bin/sh", "-c", "printf 'READY' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed ignores READY without trailing newline before EOF"
    (rNoNewline.succeeded && rNoNewline.phaseTiming.isNone)

  let rSameWrite ← execTimed #["/bin/sh", "-c", "printf 'READY\\nDONE\\n' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed handles READY+DONE in a single write without underflow"
    (rSameWrite.succeeded && rSameWrite.phaseTiming.map (·.steadyNs) == some 0)

  let rGrandchildCtl ← execTimed #["/bin/sh", "-c", "(/bin/sleep 5) >/dev/null 2>&1 & printf 'READY\\nDONE\\n' >&3; echo ok"] "" 3000 #[] #[] (timingPipe := true)
  check "execTimed does not hang when detached grandchild holds timing fd 3 open"
    (rGrandchildCtl.succeeded && !rGrandchildCtl.timedOut && rGrandchildCtl.wallNs < 1500000000 &&
     rGrandchildCtl.phaseTiming.isSome)

  if let some pyBin ← findInPath "python3" then
    let rNulReady ← execTimed #[pyBin, "-c",
      "import os\nfd = int(os.environ['MEL_TIMING_FD'])\nos.write(fd, b'READY\\x00\\n')\nprint('nul_ok')\n"
    ] "" 5000 #[] #[] (timingPipe := true)
    check "execTimed rejects READY with embedded NUL byte"
      (rNulReady.succeeded && rNulReady.phaseTiming.isNone)

    let rReadyDone ← execTimed #[pyBin, "-c",
      "import os, time\nfd = int(os.environ['MEL_TIMING_FD'])\ntime.sleep(0.12)\nos.write(fd, b'READY\\n')\ntime.sleep(0.06)\nos.write(fd, b'DONE\\n')\ntime.sleep(0.12)\nprint('rd_ok')\n"
    ] "" 10000 #[] #[] (timingPipe := true)
    let rdOk := match rReadyDone.phaseTiming with
      | some pt =>
        pt.startupNs >= 90000000 && pt.steadyNs >= 40000000 && pt.teardownNs >= 90000000 &&
        pt.startupNs + pt.steadyNs + pt.teardownNs == rReadyDone.wallNs &&
        rReadyDone.wallNs >= 250000000 && pt.sawDone
      | none => false
    check "execTimed READY+DONE excludes both startup and teardown on parent monotonic clock"
      (rReadyDone.succeeded && rReadyDone.stdout.trimAscii.copy == "rd_ok" && rdOk)

    let rPartial ← execTimed #[pyBin, "-c",
      "import os, time\nfd = int(os.environ['MEL_TIMING_FD'])\nos.write(fd, b'X'*200 + b'\\n')\nos.write(fd, b'RE')\ntime.sleep(0.05)\nos.write(fd, b'ADY\\r\\n')\ntime.sleep(0.06)\nos.write(fd, b'READY\\n')\nprint('p_ok')\n"
    ] "" 10000 #[] #[] (timingPipe := true)
    let partOk := match rPartial.phaseTiming with
      | some pt => pt.steadyNs >= 40000000 && pt.startupNs >= 40000000 && pt.startupNs + pt.steadyNs == rPartial.wallNs && !pt.sawDone
      | none => false
    check "execTimed handles oversized junk lines, partial CRLF READY writes, duplicate READY, and exit-as-DONE"
      (rPartial.succeeded && rPartial.stdout.trimAscii.copy == "p_ok" && partOk)

  -- Hardware counter helpers (IPC + Apple Silicon P-core share clamping + live check on macOS arm64)
  let mkDummyExec (inst? cyc? pCyc? : Option Nat) : ExecResult := {
    status := .exited 0, timedOut := false, wallNs := 1,
    usage := { userNs := 1, sysNs := 0, peakMemBytes := 0, instructions := inst?, cycles := cyc?, pCoreCycles := pCyc? },
    stdoutTruncated := false, stderrTruncated := false, stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty
  }
  check "ExecResult.ipcX100 and pCoreShareBps handle zero/missing/E-core counters and clamp to 10000 bps" (
    (mkDummyExec (some 2500) (some 1000) (some 950)).ipcX100 == some 250 &&
    (mkDummyExec (some 2500) (some 1000) (some 950)).pCoreShareBps == some 9500 &&
    (mkDummyExec (some 2500) (some 1000) (some 0)).pCoreShareBps == some 0 &&
    (mkDummyExec (some 2500) (some 1000) (some 1200)).pCoreShareBps == some 10000 &&
    (mkDummyExec (some 0) (some 1000) (some 500)).ipcX100 == none &&
    (mkDummyExec (some 2500) (some 0) (some 0)).ipcX100 == none &&
    (mkDummyExec (some 2500) (some 0) (some 0)).pCoreShareBps == none &&
    (mkDummyExec none (some 1000) none).ipcX100 == none &&
    (mkDummyExec (some 2500) (some 1000) none).pCoreShareBps == none)
  let rSpawnFail ← execTimed #["/nonexistent_mel_exec_999"] "" 5000
  check "pre-exec spawn failure omits hardware counters"
    (rSpawnFail.spawnErrno != 0 && rSpawnFail.usage.instructions.isNone && rSpawnFail.usage.cycles.isNone && rSpawnFail.pCoreShareBps.isNone)
  let rUname ← execTimed #["/usr/bin/uname", "-sm"] "" 5000
  if rUname.succeeded && rUname.stdout.trimAscii.copy == "Darwin arm64" then
    let rVmm ← execTimed #["/usr/sbin/sysctl", "-n", "kern.hv_vmm_present"] "" 5000
    let isVm := rVmm.succeeded && rVmm.stdout.trimAscii.copy == "1"
    if !isVm then
      let rPerf ← execTimed #["/usr/sbin/sysctl", "-n", "hw.nperflevels"] "" 5000
      let nLevels := (rPerf.stdout.trimAscii.toNat?).getD 0
      let rCpu ← execTimed #["/bin/sh", "-c", "i=0; while [ $i -lt 200 ]; do i=$((i+1)); done"] "" 5000
      let pOk :=
        if nLevels > 1 then
          rCpu.usage.pCoreInstructions.isSome &&
          (match rCpu.pCoreShareBps with | some p => p <= 10000 | none => false)
        else
          rCpu.pCoreShareBps.isNone
      check "bare-metal macOS Apple Silicon RUSAGE_INFO_V6 populates instructions, cycles, IPC, and P-core share"
        (rCpu.succeeded && rCpu.usage.instructions.isSome && rCpu.usage.cycles.isSome && rCpu.ipcX100.isSome && pOk)

  -- Formatting & P-core skew helper boundary checks (Melpomene.Format)
  check "Format.fmtCountShort and pCoreSkewWarning? handle boundary values cleanly" (
    fmtCountShort 0 == "0" && fmtCountShort 999 == "999" &&
    fmtCountShort 1000 == "1.00K" && fmtCountShort 999994 == "999.99K" &&
    fmtCountShort 999995 == "1.00M" &&
    fmtCountShort 1000000 == "1.00M" && fmtCountShort 1000000000 == "1.00B" &&
    (pCoreSkewWarning? (some 9500) (some 9799)).isNone &&
    (pCoreSkewWarning? (some 9500) (some 9800)).isSome &&
    (pCoreSkewWarning? (some 9000) (some 9299)).isNone &&
    (pCoreSkewWarning? (some 9000) (some 9300)).isSome &&
    (pCoreSkewWarning? (some 9300) (some 9000)).isSome &&
    (pCoreSkewWarning? (some 8999) (some 9000)).isSome &&
    (pCoreSkewWarning? (some 9000) (some 8999)).isSome &&
    (pCoreSkewWarning? (some 5000) none).isSome &&
    (pCoreSkewWarning? none (some 8999)).isSome &&
    (pCoreSkewWarning? (some 9500) none).isNone &&
    (pCoreSkewWarning? none none).isNone)

  -- isExecutable distinguishes executable files from non-executable files and directories
  IO.FS.withTempDir fun d => do
    let nonExec := (d / "noexec").toString
    let execFile := (d / "yesexec").toString
    let subDir := (d / "adir").toString
    IO.FS.writeFile ⟨nonExec⟩ "#!/bin/sh\n"
    IO.FS.writeFile ⟨execFile⟩ "#!/bin/sh\n"
    IO.FS.createDirAll ⟨subDir⟩
    let _ ← execTimed #["/bin/chmod", "0644", nonExec]
    let _ ← execTimed #["/bin/chmod", "0755", execFile]
    check "isExecutable requires non-dir + X_OK"
      (!(← isExecutable nonExec) && !(← isExecutable subDir) && (← isExecutable execFile))

  -- unlinkSymlinkSafeInDir: handles 0555/0000 parents, blocks parent-symlink swap, trailing slash & invalid rel
  IO.FS.withTempDir fun d => do
    let wt := d / "wt"
    let ext := d / "ext"
    IO.FS.createDirAll (wt / ".lake")
    IO.FS.createDirAll (wt / "zero_dir")
    IO.FS.createDirAll ext
    let _ ← execTimed #["ln", "-s", "--", ext.toString, (wt / ".lake" / "packages").toString] "" 5000
    let _ ← execTimed #["ln", "-s", "--", ext.toString, (wt / "zero_dir" / "pkg").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0555", (wt / ".lake").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0000", (wt / "zero_dir").toString] "" 5000
    let okRo ← unlinkSymlinkSafeInDir wt.toString ".lake/packages"
    let goneRo := !(← (wt / ".lake" / "packages").pathExists)
    let okZero ← unlinkSymlinkSafeInDir wt.toString "zero_dir/pkg"
    let goneZero := !(← (wt / "zero_dir" / "pkg").pathExists)
    -- Missing intermediate/leaf returns true; non-symlink leaf returns false
    let okMissingLeaf ← unlinkSymlinkSafeInDir wt.toString ".lake/no_such_link"
    let okMissingPar ← unlinkSymlinkSafeInDir wt.toString "no_such_dir/pkg"
    IO.FS.writeFile (wt / "reg.txt") "x\n"
    let rejRegLeaf ← unlinkSymlinkSafeInDir wt.toString "reg.txt"
    let rejDirLeaf ← unlinkSymlinkSafeInDir wt.toString ".lake"
    -- Parent symlink swap + root symlink + trailing-slash bypass + invalid rel on missing wt_root
    let _ ← execTimed #["ln", "-s", "--", ext.toString, (ext / "packages").toString] "" 5000
    let _ ← execTimed #["ln", "-s", "--", ext.toString, (wt / "swapped").toString] "" 5000
    let _ ← execTimed #["ln", "-s", "--", ext.toString, (d / "root_link").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0555", ext.toString] "" 5000
    try
      let swapRes ← unlinkSymlinkSafeInDir wt.toString "swapped/packages"
      let rootLinkRes ← unlinkSymlinkSafeInDir (d / "root_link").toString "packages"
      let rootSlashRes ← unlinkSymlinkSafeInDir s!"{d}/root_link/" "packages"
      let wtSlashRes ← unlinkSymlinkSafeInDir s!"{wt}/" ".lake/packages"
      let extPkgStill := (← (ext / "packages").symlinkMetadata).type == .symlink
      let extModeStill := (← lstatMode? ext.toString) == some 0o555
      let rejDotDot ← unlinkSymlinkSafeInDir wt.toString "../ext/packages"
      let rejMissingBadRel ← unlinkSymlinkSafeInDir (d / "does_not_exist").toString "../ext/packages"
      let rejAbs ← unlinkSymlinkSafeInDir wt.toString "/tmp/nope"
      let rejDblSlash ← unlinkSymlinkSafeInDir wt.toString ".lake//packages"
      let rejTrailRel ← unlinkSymlinkSafeInDir wt.toString ".lake/packages/"
      let rejDot ← unlinkSymlinkSafeInDir wt.toString "."
      let rejEmpty ← unlinkSymlinkSafeInDir wt.toString ""
      check "unlinkSymlinkSafeInDir handles 0555/0000 parents and blocks swaps, trailing slashes, non-symlinks, & bad rels"
        (okRo && goneRo && okZero && goneZero && okMissingLeaf && okMissingPar &&
         !rejRegLeaf && !rejDirLeaf && !swapRes && !rootLinkRes && !rootSlashRes && !wtSlashRes &&
         extPkgStill && extModeStill && !rejDotDot && !rejMissingBadRel && !rejAbs &&
         !rejDblSlash && !rejTrailRel && !rejDot && !rejEmpty)
    finally
      let _ ← execTimed #["/bin/chmod", "0755", ext.toString] "" 5000

  -- chmodTreeNoFollow: unlocks 0444/0000 dirs & files without modifying external symlink targets (file or dir)
  IO.FS.withTempDir fun d => do
    let wt := d / "wt"
    let extFile := d / "ext_ro.txt"
    let extDir := d / "ext_ro_dir"
    IO.FS.createDirAll (wt / "ro_sub")
    IO.FS.createDirAll (wt / "zero_sub")
    IO.FS.createDirAll extDir
    IO.FS.writeFile (wt / "ro_sub" / "in.txt") "in\n"
    IO.FS.writeFile (wt / "zero_sub" / "z.txt") "z\n"
    IO.FS.writeFile extFile "ext\n"
    let _ ← execTimed #["ln", "-s", "--", extFile.toString, (wt / "ext_file_link").toString] "" 5000
    let _ ← execTimed #["ln", "-s", "--", extDir.toString, (wt / "ext_dir_link").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0444", (wt / "ro_sub" / "in.txt").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0444", (wt / "ro_sub").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0000", (wt / "zero_sub" / "z.txt").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0000", (wt / "zero_sub").toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0444", extFile.toString] "" 5000
    let _ ← execTimed #["/bin/chmod", "0555", extDir.toString] "" 5000
    try
      let okCh ← chmodTreeNoFollow wt.toString
      let rejSlash ← chmodTreeNoFollow s!"{wt}/"
      let inMode := (← lstatMode? (wt / "ro_sub" / "in.txt").toString).map (· &&& 0o600) == some 0o600
      let zMode := (← lstatMode? (wt / "zero_sub" / "z.txt").toString).map (· &&& 0o600) == some 0o600
      let extFileStill := (← lstatMode? extFile.toString) == some 0o444
      let extDirStill := (← lstatMode? extDir.toString) == some 0o555
      check "chmodTreeNoFollow unlocks internal 0444/0000 tree without touching external file/dir symlink targets"
        (okCh && !rejSlash && inMode && zMode && extFileStill && extDirStill)
    finally
      let _ ← execTimed #["/bin/chmod", "0644", extFile.toString] "" 5000
      let _ ← execTimed #["/bin/chmod", "0755", extDir.toString] "" 5000

  -- supportsCowClone reports true on macOS APFS same-volume temp dirs
  if System.Platform.isOSX then
    IO.FS.withTempDir fun d => do
      let src := d / "src"
      let dst := d / "dst"
      IO.FS.createDirAll src
      IO.FS.createDirAll dst
      check "supportsCowClone detects APFS CoW support on macOS" (← supportsCowClone src.toString dst.toString)

  -- Bounded drain_nb(): child + grandchild continuously flooding stdout & stderr must still respect timeout_ms
  if let some pyBin ← findInPath "python3" then
    let tFlood0 ← IO.monoNanosNow
    let rFlood ← execTimed #[pyBin, "-c",
      "import os, sys\nchunk = b'X' * 65536\nwhile True:\n    try:\n        os.write(1, chunk)\n        os.write(2, chunk)\n    except OSError:\n        break\n"
    ] "" 250
    let floodElapsed := (← IO.monoNanosNow) - tFlood0
    check "bounded drain_nb enforces timeout_ms promptly against continuously flooding child"
      (rFlood.timedOut && rFlood.exitCode < 0 && floodElapsed < 3000000000)

    -- Worker stderr retains TAIL (not HEAD) across >64 KiB of warnings so crash tracebacks survive
    match ← workerSpawn #[pyBin, "-c",
      "import sys\nfor i in range(1500):\n    sys.stderr.write(f'warning_line_{i:04d}_' + 'W'*60 + '\\n')\nsys.stderr.write('UNIQUE_TAIL_TRACEBACK_SENTINEL\\n')\nsys.stderr.flush()\nsys.exit(1)\n"
    ] "" #[] #[] with
    | .ok w =>
      let _ ← workerReadLine w 5000
      let (rcW, errW) ← workerClose w 2000
      check "worker stderr retains tail traceback after >64 KiB of warnings"
        (rcW == 1 && errW.contains "UNIQUE_TAIL_TRACEBACK_SENTINEL" && !errW.contains "warning_line_0000_")
    | .error e => throw <| IO.userError s!"worker tail stderr spawn failed: {e}"

    -- Worker reap closes out_fd promptly and exits cleanly even if worker writes to stdout while shutting down
    match ← workerSpawn #[pyBin, "-c",
      "import sys, time\nsys.stdout.write('hi\\n')\nsys.stdout.flush()\ntime.sleep(0.05)\ntry:\n    sys.stdout.write('closing\\n')\n    sys.stdout.flush()\nexcept BrokenPipeError:\n    pass\ntime.sleep(0.05)\nsys.exit(0)\n"
    ] "" #[] #[] with
    | .ok w =>
      let lineRes ← workerReadLine w 5000
      let tClose0 ← IO.monoNanosNow
      let (rcClose, _) ← workerClose w 1500
      let closeElapsed := (← IO.monoNanosNow) - tClose0
      check "workerClose reaps gracefully and promptly after closing out_fd"
        (lineRes == .line "hi" && rcClose == 0 && closeElapsed < 2000000000)
    | .error e => throw <| IO.userError s!"worker close spawn failed: {e}"

    -- Worker timeout does not lose subsequent lines, handles CRLF/partial/EOF-without-NL, and recovers after >4 MiB lineTooLong
    match ← workerSpawn #[pyBin, "-c",
      "import sys, time\ntime.sleep(0.15)\nsys.stdout.write('part1')\nsys.stdout.flush()\ntime.sleep(0.05)\nsys.stdout.write('_part2\\r\\n')\nsys.stdout.write('A' * (4 * 1024 * 1024 + 128) + '\\n')\nsys.stdout.write('after_huge\\n')\nsys.stdout.write('eof_no_nl')\nsys.stdout.flush()\n"
    ] "" #[] #[] with
    | .ok w =>
      let rTo ← workerReadLine w 40
      let r1 ← workerReadLine w 5000
      let rHuge ← workerReadLine w 5000
      let r2 ← workerReadLine w 5000
      let r3 ← workerReadLine w 5000
      let rEof ← workerReadLine w 5000
      let (rcDone, _) ← workerClose w 2000
      check "workerReadLine preserves lines after timeout, handles CRLF/partial/EOF-without-NL, and recovers from >4 MiB lineTooLong"
        (rTo == .timedOut && r1 == .line "part1_part2" && rHuge == .lineTooLong &&
         r2 == .line "after_huge" && r3 == .line "eof_no_nl" && rEof == .eof && rcDone == 0)
    | .error e => throw <| IO.userError s!"worker framing test spawn failed: {e}"

    -- Worker close kills orphaned grandchild holding stderr open instead of hanging
    match ← workerSpawn #["/bin/sh", "-c", "/bin/sleep 10 >&2 & echo $!; exit 0"] "" #[] #[] with
    | .ok w =>
      let rReady ← workerReadLine w 5000
      let gcPid := match rReady with | .line s => s.trimAscii.copy | _ => ""
      let tGc0 ← IO.monoNanosNow
      let (rcGc, _) ← workerClose w 2000
      let gcEl := (← IO.monoNanosNow) - tGc0
      let mut gcDead := false
      if !gcPid.isEmpty && gcPid.all Char.isDigit then
        for _ in 0...<40 do
          let chk ← execTimed #["/bin/sh", "-c", s!"kill -0 {gcPid} 2>/dev/null"] "" 2000
          if chk.exitCode != 0 then
            gcDead := true
            break
          IO.sleep 25
      check "workerClose kills orphaned grandchild holding stderr open promptly"
        (!gcPid.isEmpty && gcPid.all Char.isDigit && rcGc == 0 && gcEl < 2000000000 && gcDead)
    | .error e => throw <| IO.userError s!"worker grandchild test spawn failed: {e}"

    -- Interactive workerWriteLine round-trip, timeoutMs=0 read, workerPid live/post-close,
    -- post-exit EPIPE write failure, and concurrent workerClose single-flight agreement
    match ← workerSpawn #[pyBin, "-c",
      "import sys\nfor line in sys.stdin:\n    s = line.strip()\n    sys.stdout.write('echo:' + s + '\\n')\n    sys.stdout.flush()\n    if s == 'quit':\n        sys.stderr.write('bye_err\\n')\n        sys.stderr.flush()\n        sys.exit(7)\n"
    ] "" #[] #[] with
    | .ok w =>
      let pidLive ← workerPid w
      let w1 ← workerWriteLine w "ping" 5000
      let r1 ← workerReadLine w 0
      let w2 ← workerWriteLine w "quit" 5000
      let r2 ← workerReadLine w 5000
      let rEof ← workerReadLine w 5000
      -- Worker has exited; subsequent write must fail cleanly (EPIPE) without throwing
      let mut wAfterExit := true
      for _ in 0...<5 do
        if !(← workerWriteLine w "after_exit" 1000) then
          wAfterExit := false
          break
        IO.sleep 20
      let closeTaskA ← IO.asTask (prio := .dedicated) (workerClose w 2000)
      let closeTaskB ← IO.asTask (prio := .dedicated) (workerClose w 2000)
      let resA ← IO.ofExcept (← IO.wait closeTaskA)
      let resB ← IO.ofExcept (← IO.wait closeTaskB)
      let pidClosed ← workerPid w
      check "workerWriteLine round-trip, timeoutMs=0 read, workerPid lifecycle, post-exit EPIPE failure, and concurrent workerClose agree"
        (pidLive > 0 && w1 && r1 == .line "echo:ping" && w2 && r2 == .line "echo:quit" &&
         rEof == .eof && !wAfterExit && resA == resB && resA.1 == 7 &&
         resA.2.contains "bye_err" && pidClosed == 0)
    | .error e => throw <| IO.userError s!"worker interactive round-trip spawn failed: {e}"

    -- Small (< 4 KiB) worker stderr message is captured immediately even when a detached setsid
    -- grandchild holds the stderr write end open past workerClose's 200ms drain timeout (no EOF!)
    match ← workerSpawn #[pyBin, "-c",
      "import os, subprocess, sys\nsys.stderr.write('tiny_err_msg\\n'); sys.stderr.flush()\nsubprocess.Popen([sys.executable, '-c', 'import time; time.sleep(0.6)'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=sys.stderr, start_new_session=True)\nsys.stdout.write('ready\\n'); sys.stdout.flush()\n"
    ] "" #[] #[] with
    | .ok w =>
      let rReady ← workerReadLine w 5000
      let (rcGc, errGc) ← workerClose w 2000
      check "workerClose captures < 4 KiB stderr immediately even when a detached setsid grandchild holds stderr open"
        (rReady == .line "ready" && rcGc == 0 && errGc.contains "tiny_err_msg")
    | .error e => throw <| IO.userError s!"worker small-stderr grandchild spawn failed: {e}"

    -- workerSpawn fails immediately on nonexistent executable (including under Apple Silicon taskpolicy)
    let badWorker ← workerSpawn #["/nonexistent_mel_worker_999"] "" #[] #[]
    check "workerSpawn returns error immediately on nonexistent executable" badWorker.toOption.isNone

    -- Worker handles raw non-UTF-8 bytes, embedded NUL (leading & mid-line), immediate lineTooLong without \n,
    -- pipe-backpressure write timeout + fast workerClose, double-close idempotency, and post-close EOF
    match ← workerSpawn #[pyBin, "-c",
      "import sys, time\nsys.stdout.buffer.write(b'\\x00lead\\x00mid\\xffend\\n')\nsys.stdout.buffer.write(b'X' * (4 * 1024 * 1024 + 64))\nsys.stdout.buffer.flush()\ntime.sleep(5)\n"
    ] "" #[] #[] with
    | .ok w =>
      let rBinLine ← workerReadLine w 5000
      let rNoNlHuge ← workerReadLine w 5000
      let (rc1, _) ← workerClose w 0
      let (rc2, _) ← workerClose w 0
      let rAfterClose ← workerReadLine w 500
      let binOk := match rBinLine with
        | .line s => s.contains "lead" && s.contains "mid" && s.contains "end"
        | _ => false
      check "workerReadLine handles leading/mid NUL + non-UTF-8 lossily, emits immediate lineTooLong without \\n, and workerClose is idempotent"
        (binOk && rNoNlHuge == .lineTooLong && rc1 < 0 && rc1 == rc2 && rAfterClose == .eof)
    | .error e => throw <| IO.userError s!"worker binary/overflow test spawn failed: {e}"

    match ← workerSpawn #[pyBin, "-c",
      "import sys, time\nsys.stdout.write('up\\n'); sys.stdout.flush()\ntime.sleep(5)\n"
    ] "" #[] #[] with
    | .ok w =>
      let _ ← workerReadLine w 5000
      let bigPayload := String.ofList (List.replicate (2 * 1024 * 1024) 'Z')
      let wTimedOut := !(← workerWriteLine w bigPayload 80)
      let tC0 ← IO.monoNanosNow
      let (rcWt, _) ← workerClose w 2000
      let cEl := (← IO.monoNanosNow) - tC0
      check "workerWriteLine timeout marks handle broken so workerClose kills promptly without burning graceMs"
        (wTimedOut && rcWt < 0 && cEl < 1000000000)
    | .error e => throw <| IO.userError s!"worker write-timeout test spawn failed: {e}"

  -- execTimed and workerSpawn honor child PATH override/unset and relative cwd
  IO.FS.withTempDir fun pDir => do
    let binDir := pDir / "custom_bin"
    IO.FS.createDirAll binDir
    let customExe := (binDir / "mel_path_probe").toString
    IO.FS.writeFile ⟨customExe⟩ "#!/bin/sh\necho custom_path_ok\n"
    let _ ← execTimed #["/bin/chmod", "+x", customExe] "" 5000
    let rFound ← execTimed #["mel_path_probe"] "" 5000 #[("PATH", binDir.toString)]
    let rUnset ← execTimed #["mel_path_probe"] "" 5000 #[] #["PATH"]
    let wFoundOk ← match ← workerSpawn #["mel_path_probe"] pDir.toString #[("PATH", "custom_bin")] #[] with
      | .ok w =>
        let ln ← workerReadLine w 5000
        let (rc, _) ← workerClose w 2000
        pure (ln == .line "custom_path_ok" && rc == 0)
      | .error _ => pure false
    let wUnsetFail := (← workerSpawn #["mel_path_probe"] pDir.toString #[] #["PATH"]).toOption.isNone
    let wEmptyPathFail := (← workerSpawn #["mel_path_probe"] binDir.toString #[("PATH", "")] #[]).toOption.isNone
    let rEmptyPathFail := (← execTimed #["mel_path_probe"] binDir.toString 5000 #[("PATH", "")]).spawnErrno != 0
    let wRelExeOk ← match ← workerSpawn #["./custom_bin/mel_path_probe"] pDir.toString #[] #[] with
      | .ok w =>
        let ln ← workerReadLine w 5000
        let (rc, _) ← workerClose w 2000
        pure (ln == .line "custom_path_ok" && rc == 0)
      | .error _ => pure false
    let wBadCwdFail := (← workerSpawn #["/bin/sh", "-c", "echo no"] (pDir / "no_such_cwd").toString #[] #[]).toOption.isNone
    check "execTimed and workerSpawn honor child PATH override/unset, refuse empty PATH cwd exec, and validate relative exe/cwd"
      (rFound.succeeded && rFound.stdout.trimAscii.copy == "custom_path_ok" && rUnset.spawnErrno != 0 &&
       rEmptyPathFail && wFoundOk && wUnsetFail && wEmptyPathFail && wRelExeOk && wBadCwdFail)

  -- execTimedToFile timeout kills process group promptly, captures stderr, strips MEL_TIMING_FD
  IO.FS.withTempFile fun _h outPath => do
    let rFileTo ← execTimedToFile #["/bin/sh", "-c", "echo err_before_to >&2; /bin/sleep 5"] outPath.toString "" 120
    let rFileNoTiming ← execTimedToFile #["/bin/sh", "-c", "printf '%s' \"${MEL_TIMING_FD-UNSET}\""] outPath.toString "" 5000 #[("MEL_TIMING_FD", "3")]
    let fileNoTimingTxt ← IO.FS.readFile outPath
    check "execTimedToFile enforces timeout, kills process group, captures stderr, and strips MEL_TIMING_FD"
      (rFileTo.timedOut && rFileTo.exitCode < 0 && rFileTo.wallNs < 2000000000 &&
       rFileTo.stderr.contains "err_before_to" && rFileNoTiming.succeeded && fileNoTimingTxt == "UNSET")

  -- Atomic locked file publication (writeFileAtomicLocked) & advisory flock (withFileLock)
  IO.FS.withTempDir fun d => do
    let dirReal := (← IO.FS.realPath d).toString
    let w1 ← writeFileAtomicLocked dirReal "snap.json" "v1\n".toUTF8 false
    let modeSnap1 ← lstatMode? s!"{dirReal}/snap.json"
    let wDup ← writeFileAtomicLocked dirReal "snap.json" "clobber\n".toUTF8 false
    let txtAfterDup ← IO.FS.readFile (System.FilePath.mk dirReal / "snap.json")
    let wOv ← writeFileAtomicLocked dirReal "snap.json" "v2\n".toUTF8 true
    let txtAfterOv ← IO.FS.readFile (System.FilePath.mk dirReal / "snap.json")
    -- Non-regular targets (symlink, dangling symlink, directory), symlinked parent dir, trailing slash, and bad names are refused
    let _ ← execTimed #["ln", "-s", "--", "/tmp/no_such_atomic_target_999", s!"{dirReal}/dang.json"] "" 5000
    let _ ← execTimed #["ln", "-s", "--", s!"{dirReal}/snap.json", s!"{dirReal}/sym.json"] "" 5000
    IO.FS.createDirAll ⟨s!"{dirReal}/adir"⟩
    let symParent := s!"{dirReal}/sym_parent"
    let _ ← execTimed #["ln", "-s", "--", s!"{dirReal}/adir", symParent] "" 5000
    let wDangNoOv ← writeFileAtomicLocked dirReal "dang.json" "x".toUTF8 false
    let wDangOv ← writeFileAtomicLocked dirReal "dang.json" "x".toUTF8 true
    let wSymOv ← writeFileAtomicLocked dirReal "sym.json" "x".toUTF8 true
    let wDirOv ← writeFileAtomicLocked dirReal "adir" "x".toUTF8 true
    let wSymParent ← writeFileAtomicLocked symParent "x.json" "x".toUTF8 true
    let wTrailSlash ← writeFileAtomicLocked s!"{dirReal}/" "x.json" "x".toUTF8 true
    let wBadName ← writeFileAtomicLocked dirReal "../escape.json" "x".toUTF8 true
    let noLeftoverTmps := !(← (System.FilePath.mk dirReal).readDir).any fun e => e.fileName.endsWith ".tmp"
    let lockPath := s!"{dirReal}/.test.lock"
    let lockRes ← withFileLock lockPath (pure "locked_ok")
    let _ ← execTimed #["ln", "-s", "--", lockPath, s!"{dirReal}/.sym.lock"] "" 5000
    let symLockRes ← withFileLock s!"{dirReal}/.sym.lock" (pure "bad")
    -- withFileLock releases lock even when body throws an IO.Error
    let threwAndReleased ← do
      let threw ← try
        let _ ← withFileLock lockPath (throw (IO.userError "boom") : IO Unit)
        pure false
      catch _ => pure true
      let relock ← tryWithFileLock lockPath (pure true)
      pure (threw && relock.toOption == some (some true))
    -- Cross-process flock mutual exclusion check using Python fcntl.flock(LOCK_EX | LOCK_NB)
    let flockContentionOk ←
      if let some pyBin ← findInPath "python3" then
        let rCont ← withFileLock lockPath do
          let chk ← execTimed #[pyBin, "-c",
            "import fcntl, sys\nf = open(sys.argv[1], 'a')\ntry:\n    fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)\n    print('ACQUIRED')\nexcept BlockingIOError:\n    print('BLOCKED')\n",
            lockPath] "" 5000
          return chk.succeeded && chk.stdout.trimAscii.copy == "BLOCKED"
        pure (rCont.toOption == some true)
      else pure true
    -- acquireSharedFileLock allows concurrent shared readers, blocks tryWithFileLock, and releases cleanly
    let sharedTryLockOk ← do
      match ← acquireSharedFileLock lockPath with
      | .error _ => pure false
      | .ok sh1 =>
        let innerOk ← try
          let sh2Ok ← match ← acquireSharedFileLock lockPath with
            | .ok sh2 =>
              try pure true finally sh2.release
            | .error _ => pure false
          let exBlocked := (← tryWithFileLock lockPath (pure true)).toOption == some none
          pure (sh2Ok && exBlocked)
        finally
          sh1.release
        let exAfterUnlock := (← tryWithFileLock lockPath (pure true)).toOption == some (some true)
        pure (innerOk && exAfterUnlock)
    check "writeFileAtomicLocked enforces atomic no-clobber (EEXIST) & 0600 mode, rejects non-regular/symlinked-dir/bad targets with zero leftover .tmp, and file locks enforce cross-process flock, shared/tryLock contention & exception release"
      (w1 == .ok && modeSnap1 == some 0o600 && wDup == .alreadyExists && txtAfterDup == "v1\n" && wOv == .ok && txtAfterOv == "v2\n" &&
       wDangNoOv == .nonRegularTarget && wDangOv == .nonRegularTarget && wSymOv == .nonRegularTarget &&
       wDirOv == .nonRegularTarget && (match wSymParent with | .ioError _ => true | _ => false) &&
       (match wTrailSlash with | .ioError _ => true | _ => false) &&
       (match wBadName with | .ioError _ => true | _ => false) && noLeftoverTmps &&
       lockRes.toOption == some "locked_ok" && symLockRes.toOption.isNone && threwAndReleased &&
       flockContentionOk && sharedTryLockOk)

  -- wait4 OS rusage counters (minor/major faults, voluntary/involuntary ctx switches) & raise-only minStackBytes
  let rRusage ← execTimed #["/bin/echo", "rusage_ok"]
  let rMissing ← execTimed #["/no/such/binary/mel_rusage_test_999"]
  let rusageOk :=
    rRusage.succeeded &&
    rRusage.usage.minorFaults.isSome && rRusage.usage.minorFaults.getD 0 > 0 &&
    rRusage.usage.majorFaults.isSome &&
    rRusage.usage.volCtxSwitches.isSome &&
    rRusage.usage.involCtxSwitches.isSome &&
    rMissing.usage.minorFaults.isNone && rMissing.usage.majorFaults.isNone &&
    rMissing.usage.volCtxSwitches.isNone && rMissing.usage.involCtxSwitches.isNone
  let stackRaiseOk ←
    if let some pyBin ← findInPath "python3" then
      let probePy := "import resource; s, h = resource.getrlimit(resource.RLIMIT_STACK); print(s, h)"
      let parseLimits (out : String) : Option (Int × Int) :=
        match out.trimAscii.copy.splitOn " " with
        | [s, h] => match s.toInt?, h.toInt? with | some sn, some hn => some (sn, hn) | _, _ => none
        | _      => none
      let rDef0 ← execTimed #[pyBin, "-c", probePy] "" 5000
      let reqBytes : Nat := 32 * 1024 * 1024
      let rRaised ← execTimed #[pyBin, "-c", probePy] "" 5000 #[] #[] false reqBytes
      let rDef1 ← execTimed #[pyBin, "-c", probePy] "" 5000
      match parseLimits rDef0.stdout, parseLimits rRaised.stdout, parseLimits rDef1.stdout with
      | some (s0, h0), some (sR, _), some (s1, _) =>
        let reqI : Int := (reqBytes : Int)
        let target := if h0 < 0 then reqI else min reqI h0
        let raisedOk := sR < 0 || (if s0 < 0 then false else sR >= max s0 target)
        pure (rDef0.succeeded && rRaised.succeeded && rDef1.succeeded && raisedOk && s1 == s0)
      | _, _, _ => pure false
    else pure true
  check "execTimed populates wait4 rusage counters (and none on spawnFailed) and raises child RLIMIT_STACK without mutating parent"
    (rusageOk && stackRaiseOk)


private def testGit : IO Unit := do
  -- Non-git directory returns clean error
  IO.FS.withTempDir fun nonGitDir => do
    match ← withGitRefPair "HEAD" "WORKTREE" nonGitDir.toString (fun _ => pure (.ok ())) with
    | .error _ => check "withGitRefPair rejects non-git directory cleanly" true
    | .ok _    => throw <| IO.userError "expected non-git error"

  -- Full git repo lifecycle (including spaces in path, signing/hooks disabled for portability)
  IO.FS.withTempDir fun rawDir => do
    let repoBase := (← IO.FS.realPath rawDir) / "repo with spaces"
    IO.FS.createDirAll repoBase
    let repoDir := repoBase.toString
    let runGit (args : Array String) : IO String := do
      let r ← execTimed (#["git"] ++ args) repoDir 15000
      if !r.succeeded then throw <| IO.userError s!"git {args} failed: {r.errSummary}"
      return r.stdout.trimAscii.copy
    let countWorktrees : IO Nat := do
      let out ← runGit #["worktree", "list", "--porcelain"]
      return (out.splitOn "\n").countP (·.startsWith "worktree ")

    let _ ← runGit #["init", "--template="]
    let _ ← runGit #["config", "user.email", "test@mel.local"]
    let _ ← runGit #["config", "user.name", "Mel Test"]
    let _ ← runGit #["config", "commit.gpgsign", "false"]
    let _ ← runGit #["config", "tag.gpgsign", "false"]
    let _ ← runGit #["config", "core.hooksPath", "/dev/null"]

    -- Unborn HEAD fails cleanly before creating any worktree
    let unborn ← withGitRefPair "HEAD" "WORKTREE" repoDir (fun _ => pure (.ok ()))
    check "withGitRefPair rejects unborn HEAD cleanly" (unborn.toOption.isNone && (← countWorktrees) == 1)

    IO.FS.createDirAll ⟨s!"{repoDir}/sub dir"⟩
    IO.FS.writeFile ⟨s!"{repoDir}/sub dir/val.txt"⟩ "v1\n"
    let _ ← runGit #["add", "sub dir/val.txt"]
    let _ ← runGit #["commit", "-m", "v1"]
    let _ ← runGit #["tag", "-a", "v1-tag", "-m", "annotated v1"]
    let blobSha ← runGit #["rev-parse", "HEAD:sub dir/val.txt"]

    IO.FS.writeFile ⟨s!"{repoDir}/sub dir/val.txt"⟩ "v2\n"
    let _ ← runGit #["add", "sub dir/val.txt"]
    let _ ← runGit #["commit", "-m", "v2"]
    -- Leave dirty tracked edit + untracked file in WORKTREE
    IO.FS.writeFile ⟨s!"{repoDir}/sub dir/val.txt"⟩ "worktree_dirty\n"
    IO.FS.writeFile ⟨s!"{repoDir}/untracked.txt"⟩ "keep_me\n"

    -- 1. HEAD vs WORKTREE from subdirectory with spaces
    match ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/sub dir" fun pair => do
      let baseTxt ← IO.FS.readFile ⟨s!"{pair.baseCwd}/val.txt"⟩
      let candTxt ← IO.FS.readFile ⟨s!"{pair.candCwd}/val.txt"⟩
      return .ok (pair.baseSha?.isSome && pair.candSha?.isNone && baseTxt == "v2\n" && candTxt == "worktree_dirty\n")
    with
    | .ok ok => check "withGitRefPair isolates HEAD from dirty WORKTREE in subdir with spaces" ok
    | .error e => throw <| IO.userError s!"HEAD vs WORKTREE failed: {e}"
    let untrackedStill := (← IO.FS.readFile ⟨s!"{repoDir}/untracked.txt"⟩) == "keep_me\n"
    let dirtyStill := (← IO.FS.readFile ⟨s!"{repoDir}/sub dir/val.txt"⟩) == "worktree_dirty\n"
    check "withGitRefPair leaves WORKTREE untouched and removes temp worktree"
      (untrackedStill && dirtyStill && (← countWorktrees) == 1)

    -- 2. WORKTREE vs WORKTREE fast path creates zero worktrees; HEAD vs HEAD creates two independent worktrees
    match ← withGitRefPair "WORKTREE" "WORKTREE" repoDir (fun p => pure (.ok (p.baseCwd == p.candCwd && p.baseSha?.isNone))) with
    | .ok ok => check "WORKTREE vs WORKTREE fast path creates zero worktrees" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!"WORKTREE vs WORKTREE failed: {e}"
    match ← withGitRefPair "HEAD" "HEAD" repoDir (fun p => pure (.ok (p.baseCwd != p.candCwd && p.baseSha? == p.candSha?))) with
    | .ok ok => check "HEAD vs HEAD creates two independent detached worktrees and cleans both" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!"HEAD vs HEAD failed: {e}"

    -- 3. Annotated tag ref + cleanup on action error and on 0444 read-only dir inside worktree
    match ← withGitRefPair "v1-tag" "HEAD" s!"{repoDir}/sub dir" fun pair => do
      let bTxt ← IO.FS.readFile ⟨s!"{pair.baseCwd}/val.txt"⟩
      let cTxt ← IO.FS.readFile ⟨s!"{pair.candCwd}/val.txt"⟩
      if bTxt != "v1\n" || cTxt != "v2\n" then return (.error "wrong contents" : Except String Unit)
      let roDir := s!"{pair.baseCwd}/ro_dir"
      IO.FS.createDirAll ⟨roDir⟩
      IO.FS.writeFile ⟨s!"{roDir}/locked.txt"⟩ "ro\n"
      let _ ← execTimed #["chmod", "0444", s!"{roDir}/locked.txt"]
      let _ ← execTimed #["chmod", "0444", roDir]
      return (.error "intentional_abort" : Except String Unit)
    with
    | .error e => check "annotated tag + 0444 read-only dir cleanup on error leaves zero worktrees"
                    (e == "intentional_abort" && (← countWorktrees) == 1)
    | .ok _ => throw <| IO.userError "expected intentional_abort"

    -- 4. Exception thrown by action propagates cleanly and removes temp worktrees
    let threw ← try
      let _ ← withGitRefPair "HEAD" "WORKTREE" repoDir fun _ => do
        throw <| IO.userError "action_boom"
        return (.ok () : Except String Unit)
      pure false
    catch e =>
      pure (toString e |>.contains "action_boom")
    check "withGitRefPair propagates action exception and cleans worktrees" (threw && (← countWorktrees) == 1)

    -- 5. .lake/packages cache sharing (CoW clone on APFS/reflink, symlink fallback) when
    --    lake-manifest.json & lean-toolchain match, preserving caller cache even on worktree writes
    IO.FS.writeFile ⟨s!"{repoDir}/lake-manifest.json"⟩ "{\"version\":\"1\"}\n"
    IO.FS.writeFile ⟨s!"{repoDir}/lean-toolchain"⟩ "leanprover/lean4:v4.38.0-rc2\n"
    let _ ← runGit #["add", "lake-manifest.json", "lean-toolchain"]
    let _ ← runGit #["commit", "-m", "add manifest"]
    IO.FS.createDirAll ⟨s!"{repoDir}/.lake/packages/fake_dep"⟩
    IO.FS.writeFile ⟨s!"{repoDir}/.lake/packages/fake_dep/marker.txt"⟩ "cached\n"
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir fun pair => do
      let pkgPath : System.FilePath := ⟨s!"{pair.baseRoot}/.lake/packages"⟩
      let m ← IO.FS.readFile (pkgPath / "fake_dep" / "marker.txt")
      let isClonedDir := (← pkgPath.symlinkMetadata).type == .dir
      if isClonedDir then
        IO.FS.writeFile (pkgPath / "fake_dep" / "marker.txt") "mutated_in_wt\n"
      return .ok (m == "cached\n" && (!System.Platform.isOSX || isClonedDir))
    with
    | .ok ok =>
      let stillIntact := (← IO.FS.readFile ⟨s!"{repoDir}/.lake/packages/fake_dep/marker.txt"⟩) == "cached\n"
      check "withGitRefPair shares matching .lake/packages (CoW-isolated on macOS) and preserves caller cache"
        (ok && stillIntact && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!".lake/packages cache test failed: {e}"

    -- Mismatched lake-manifest.json does NOT symlink .lake/packages
    IO.FS.writeFile ⟨s!"{repoDir}/lake-manifest.json"⟩ "{\"version\":\"2\"}\n"
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir fun pair => do
      return .ok (!(← System.FilePath.pathExists ⟨s!"{pair.baseRoot}/.lake/packages"⟩))
    with
    | .ok ok => check "withGitRefPair skips .lake/packages symlink when lake-manifest.json differs" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!".lake/packages mismatch test failed: {e}"
    let _ ← runGit #["checkout", "--", "lake-manifest.json"]

    -- Mismatched lean-toolchain does NOT symlink .lake/packages
    IO.FS.writeFile ⟨s!"{repoDir}/lean-toolchain"⟩ "leanprover/lean4:v4.99.0\n"
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir fun pair => do
      return .ok (!(← System.FilePath.pathExists ⟨s!"{pair.baseRoot}/.lake/packages"⟩))
    with
    | .ok ok => check "withGitRefPair skips .lake/packages symlink when lean-toolchain differs" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!"lean-toolchain mismatch test failed: {e}"
    let _ ← runGit #["checkout", "--", "lean-toolchain"]

    -- Read-only wtRoot/.lake still unlinks symlink safely without touching repoRoot/.lake/packages
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir fun pair => do
      let _ ← execTimed #["chmod", "0555", s!"{pair.baseRoot}/.lake"]
      return .ok ()
    with
    | .ok _ =>
      let stillIntact := (← IO.FS.readFile ⟨s!"{repoDir}/.lake/packages/fake_dep/marker.txt"⟩) == "cached\n"
      check "read-only wtRoot/.lake unlinks .lake/packages symlink safely without touching caller cache"
        (stillIntact && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!"read-only .lake cleanup failed: {e}"

    -- 5b. Python .venv sharing (APFS CoW-isolated on macOS) + share_paths + pythonWorktreeEnv
    IO.FS.writeFile ⟨s!"{repoDir}/pyproject.toml"⟩ "[project]\nname = \"demo\"\n"
    IO.FS.writeFile ⟨s!"{repoDir}/uv.lock"⟩ "version = 1\n"
    IO.FS.createDirAll ⟨s!"{repoDir}/src"⟩
    IO.FS.writeFile ⟨s!"{repoDir}/src/mod.py"⟩ "X = 1\n"
    let _ ← runGit #["add", "pyproject.toml", "uv.lock", "src/mod.py"]
    let _ ← runGit #["commit", "-m", "add pyproject"]
    IO.FS.createDirAll ⟨s!"{repoDir}/.venv/bin"⟩
    IO.FS.writeFile ⟨s!"{repoDir}/.venv/bin/marker"⟩ "venv_ok\n"
    IO.FS.createDirAll ⟨s!"{repoDir}/.cache/data"⟩
    IO.FS.writeFile ⟨s!"{repoDir}/.cache/data/fixture.txt"⟩ "cached_fix\n"
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir (sharePaths := [".cache/data"]) fun pair => do
      let venvPath : System.FilePath := ⟨s!"{pair.baseRoot}/.venv"⟩
      let m ← IO.FS.readFile (venvPath / "bin" / "marker")
      let isClonedVenv := (← venvPath.symlinkMetadata).type == .dir
      if isClonedVenv then
        IO.FS.writeFile (venvPath / "bin" / "marker") "mutated_in_wt\n"
      let fixTxt ← IO.FS.readFile ⟨s!"{pair.baseRoot}/.cache/data/fixture.txt"⟩
      let envSrc ← pythonWorktreeEnv pair.baseRoot pair.baseCwd
      let hasSrcFirst := envSrc.any fun (k, v) =>
        k == "PYTHONPATH" && v.startsWith s!"{pair.baseRoot}/src:{pair.baseRoot}"
      IO.FS.writeFile ⟨s!"{pair.baseRoot}/src/__init__.py"⟩ ""
      let envPkg ← pythonWorktreeEnv pair.baseRoot pair.baseCwd
      let skipsSrcPkg := envPkg.any fun (k, v) =>
        k == "PYTHONPATH" && v.startsWith pair.baseRoot && !v.startsWith s!"{pair.baseRoot}/src:"
      return .ok (m == "venv_ok\n" && fixTxt == "cached_fix\n" && (!System.Platform.isOSX || isClonedVenv) && hasSrcFirst && skipsSrcPkg)
    with
    | .ok ok =>
      let stillIntact := (← IO.FS.readFile ⟨s!"{repoDir}/.venv/bin/marker"⟩) == "venv_ok\n"
      let cacheIntact := (← IO.FS.readFile ⟨s!"{repoDir}/.cache/data/fixture.txt"⟩) == "cached_fix\n"
      check "withGitRefPair shares matching .venv (CoW-isolated on macOS) and share_paths, respects PEP-517 src/ vs src/__init__.py, and preserves caller caches"
        (ok && stillIntact && cacheIntact && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!".venv cache test failed: {e}"
    IO.FS.writeFile ⟨s!"{repoDir}/uv.lock"⟩ "version = 2\n"
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir fun pair => do
      return .ok (!(← System.FilePath.pathExists ⟨s!"{pair.baseRoot}/.venv"⟩))
    with
    | .ok ok => check "withGitRefPair skips .venv symlink when uv.lock differs" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!".venv uv.lock mismatch test failed: {e}"
    let _ ← runGit #["checkout", "--", "uv.lock"]

    -- 5c. shareCaches := false disables both .lake/packages and .venv sharing
    match ← withGitRefPair "HEAD" "WORKTREE" repoDir (shareCaches := false) fun pair => do
      let noLake := !(← System.FilePath.pathExists ⟨s!"{pair.baseRoot}/.lake/packages"⟩)
      let noVenv := !(← System.FilePath.pathExists ⟨s!"{pair.baseRoot}/.venv"⟩)
      return .ok (noLake && noVenv)
    with
    | .ok ok => check "withGitRefPair (shareCaches := false) skips .lake/packages and .venv sharing" (ok && (← countWorktrees) == 1)
    | .error e => throw <| IO.userError s!"shareCaches := false test failed: {e}"

    -- 5d. post-checkout hooks are disabled via -c core.hooksPath=/dev/null
    IO.FS.withTempDir fun hooksDir => do
      let sentinel := hooksDir / "hook_ran"
      let hook := hooksDir / "post-checkout"
      IO.FS.writeFile hook s!"#!/bin/sh\necho ran > '{sentinel}'\nexit 1\n"
      let _ ← execTimed #["/bin/chmod", "+x", hook.toString]
      let _ ← runGit #["config", "core.hooksPath", hooksDir.toString]
      let hookRes ← withGitRefPair "HEAD" "WORKTREE" repoDir (fun _ => pure (.ok true))
      let _ ← runGit #["config", "core.hooksPath", "/dev/null"]
      check "withGitRefPair disables post-checkout hooks via core.hooksPath=/dev/null"
        (hookRes.toOption == some true && !(← sentinel.pathExists) && (← countWorktrees) == 1)

    -- 5e. Tracked-symlink escape from nested subdir and parent-symlink swap during finally cleanup
    IO.FS.withTempDir fun extTmp => do
      let extAbs ← IO.FS.realPath extTmp
      let extTarget := extAbs / "escape_dir"
      IO.FS.createDirAll (extTarget / "b")
      -- Commit a tracked symlink `esc_a -> extTarget` (intermediate symlink for `esc_a/b`)
      let _ ← execTimed #["ln", "-s", "--", extTarget.toString, s!"{repoDir}/esc_a"] "" 5000
      let _ ← runGit #["add", "esc_a"]
      let _ ← runGit #["commit", "-m", "tracked symlink esc_a"]
      let symSha ← runGit #["rev-parse", "HEAD"]
      -- Replace `esc_a` in WORKTREE with a real nested directory `esc_a/b` containing a Python manifest + .venv
      IO.FS.removeFile ⟨s!"{repoDir}/esc_a"⟩
      IO.FS.createDirAll ⟨s!"{repoDir}/esc_a/b/.venv"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/esc_a/b/pyproject.toml"⟩ "[project]\nname = \"sub\"\n"
      IO.FS.writeFile (extTarget / "b" / "pyproject.toml") "[project]\nname = \"sub\"\n"
      let escRes ← withGitRefPair symSha "WORKTREE" s!"{repoDir}/esc_a/b" (fun _ => pure (.ok ()))
      let escDirectRes ← withGitRefPair symSha "WORKTREE" s!"{repoDir}/esc_a" (fun _ => pure (.ok ()))
      let noExtVenv := !(← (extTarget / "b" / ".venv").pathExists)
      let noExtLake := !(← (extTarget / "b" / ".lake").pathExists)
      check "withGitRefPair blocks intermediate & direct tracked-symlink escape from subdirs"
        (escRes.toOption.isNone && escDirectRes.toOption.isNone && noExtVenv && noExtLake && (← countWorktrees) == 1)
      -- CoW .venv shebang rewriting + isolated regular-file `sharePaths` copy + parent-symlink swap cleanup
      IO.FS.createDirAll ⟨s!"{repoDir}/swap_sub"⟩
      IO.FS.writeFile ⟨s!"{repoDir}/swap_sub/pyproject.toml"⟩ "[project]\nname = \"swap\"\n"
      IO.FS.writeFile ⟨s!"{repoDir}/swap_sub/lake-manifest.json"⟩ "{\"version\": \"1.1.0\", \"packages\": []}\n"
      let _ ← runGit #["add", "swap_sub/pyproject.toml", "swap_sub/lake-manifest.json"]
      let _ ← runGit #["commit", "-m", "real swap_sub"]
      IO.FS.createDirAll ⟨s!"{repoDir}/swap_sub/.venv/bin"⟩
      IO.FS.createDirAll ⟨s!"{repoDir}/swap_sub/.lake/packages"⟩
      let liveToolPath := s!"{repoDir}/swap_sub/.venv/bin/mytool"
      let liveTrampPath := s!"{repoDir}/swap_sub/.venv/bin/mytramp"
      let longInterpName := "myinterp_0123456789_0123456789_0123456789_0123456789_0123456789_0123456789_0123456789"
      let liveNonPyInterp := s!"{repoDir}/swap_sub/.venv/bin/{longInterpName}"
      let liveNonPyScript := s!"{repoDir}/swap_sub/.venv/bin/mynonpy"
      let liveVenvReal ← IO.FS.realPath ⟨s!"{repoDir}/swap_sub/.venv"⟩
      IO.FS.writeFile ⟨liveToolPath⟩ s!"#!{liveVenvReal}/bin/python\nprint('ok')\n"
      IO.FS.writeFile ⟨liveTrampPath⟩ s!"#!/bin/sh\n'''exec' '{liveVenvReal}/bin/python' \"$0\" \"$@\"\n' '''\nprint('tramp')\n"
      IO.FS.writeFile ⟨liveNonPyInterp⟩ "#!/bin/sh\nsc=\"$1\"; shift\nprintf 'nonpy:%s:%s\\n' \"$(basename \"$sc\")\" \"$*\"\n"
      IO.FS.writeFile ⟨liveNonPyScript⟩ s!"#!{liveVenvReal}/bin/{longInterpName}\n# non-python payload\n"
      let _ ← execTimed #["/bin/chmod", "+x", liveToolPath, liveTrampPath, liveNonPyInterp, liveNonPyScript] "" 5000
      IO.FS.writeFile ⟨s!"{repoDir}/swap_sub/shared_file.txt"⟩ "keep\n"
      let roVenvRes ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/swap_sub" (sharePaths := ["shared_file.txt"]) fun pair => do
        -- Regular `share_paths` file is copied/CoW-cloned (not a writable symlink to live file)
        let wtShared := System.FilePath.mk s!"{pair.baseRoot}/swap_sub/shared_file.txt"
        let sharedNotSym := (← wtShared.symlinkMetadata).type == .file
        IO.FS.writeFile wtShared "mutated_in_wt\n"
        -- `.lake/packages` is shared (CoW-cloned on APFS or symlinked) and read-only parent cleans safely
        let lakeType := (← (System.FilePath.mk s!"{pair.baseRoot}/swap_sub/.lake/packages").symlinkMetadata).type
        let lakeShared := lakeType == .dir || lakeType == .symlink
        -- CoW-cloned `.venv/bin/*` rewrites single-line `#!`, Python `'''exec'`, AND non-Python >125-char POSIX wrappers cleanly
        let wtVenvMeta ← (System.FilePath.mk s!"{pair.baseRoot}/swap_sub/.venv").symlinkMetadata
        let shebangOk ←
          if wtVenvMeta.type == .dir then
            let wtTool := s!"{pair.baseRoot}/swap_sub/.venv/bin/mytool"
            let wtTramp := s!"{pair.baseRoot}/swap_sub/.venv/bin/mytramp"
            let wtNonPy := s!"{pair.baseRoot}/swap_sub/.venv/bin/mynonpy"
            let txt ← IO.FS.readFile ⟨wtTool⟩
            let trampTxt ← IO.FS.readFile ⟨wtTramp⟩
            let nonPyTxt ← IO.FS.readFile ⟨wtNonPy⟩
            let wtVenvReal ← IO.FS.realPath ⟨s!"{pair.baseRoot}/swap_sub/.venv"⟩
            let toolRewritten :=
              (txt.startsWith s!"#!{wtVenvReal}/bin/python\n" ||
               (txt.startsWith "#!/bin/sh\n'''exec' " && txt.contains s!"{wtVenvReal}/bin/python")) &&
              !txt.contains liveVenvReal.toString
            let trampRewritten :=
              trampTxt.contains s!"'{wtVenvReal}/bin/python'" && !trampTxt.contains liveVenvReal.toString
            let nonPyUntouched :=
              nonPyTxt == s!"#!{liveVenvReal}/bin/{longInterpName}\n# non-python payload\n"
            let noDotTarget :=
              (← lstatType? ⟨s!"{pair.baseRoot}/swap_sub/.venv/bin/.mynonpy.mel_target"⟩).isNone
            let binEntries ← (System.FilePath.mk s!"{pair.baseRoot}/swap_sub/.venv/bin").readDir
            let noHiddenDotfiles := !binEntries.any (·.fileName.startsWith ".")
            pure (toolRewritten && trampRewritten && nonPyUntouched && noDotTarget && noHiddenDotfiles &&
                  (← isExecutable wtTool) && (← isExecutable wtTramp) && (← isExecutable wtNonPy))
          else pure true
        let _ ← execTimed #["/bin/chmod", "0555", s!"{pair.baseRoot}/swap_sub/.lake"] "" 5000
        return (.ok (sharedNotSym && lakeShared && shebangOk) : Except String Bool)
      let liveSharedUntouched := (← IO.FS.readFile ⟨s!"{repoDir}/swap_sub/shared_file.txt"⟩) == "keep\n"
      let liveToolUntouched := (← IO.FS.readFile ⟨liveToolPath⟩).startsWith s!"#!{liveVenvReal}/bin/python\n"
      let liveTrampUntouched := (← IO.FS.readFile ⟨liveTrampPath⟩).contains s!"'{liveVenvReal}/bin/python'"
      -- Symlinked `.venv/bin -> extBin` must NEVER be traversed or rewritten in-place!
      let extBin := extAbs / "ext_venv_bin"
      IO.FS.createDirAll extBin
      let extScript := extBin / "keep_tool"
      IO.FS.writeFile extScript s!"#!{liveVenvReal}/bin/python\nprint('external')\n"
      IO.FS.removeDirAll ⟨s!"{repoDir}/swap_sub/.venv/bin"⟩
      let _ ← execTimed #["ln", "-s", "--", extBin.toString, s!"{repoDir}/swap_sub/.venv/bin"] "" 5000
      let _ ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/swap_sub" fun _ => pure (.ok true)
      let extScriptUntouched := (← IO.FS.readFile extScript) == s!"#!{liveVenvReal}/bin/python\nprint('external')\n"
      IO.FS.removeFile ⟨s!"{repoDir}/swap_sub/.venv/bin"⟩
      IO.FS.createDirAll ⟨s!"{repoDir}/swap_sub/.venv/bin"⟩
      check "share_paths copies files safely, CoW .venv rewrites single & multi-line bin/* shebangs, never follows symlinked bin/, and cleans safely"
        (roVenvRes.toOption == some true && liveSharedUntouched && liveToolUntouched &&
         liveTrampUntouched && extScriptUntouched && (← countWorktrees) == 1)
      let extSwap := extAbs / "swap_victim"
      IO.FS.createDirAll (extSwap / ".lake")
      let _ ← execTimed #["ln", "-s", "--", extAbs.toString, (extSwap / ".lake" / "packages").toString] "" 5000
      let _ ← execTimed #["/bin/chmod", "0555", (extSwap / ".lake").toString] "" 5000
      try
        let swapRes ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/swap_sub" fun pair => do
          -- Replace `<wt>/swap_sub` with a symlink pointing to `extSwap` and verify `unlinkSymlinkSafeInDir` refuses to follow it
          IO.FS.removeDirAll ⟨s!"{pair.baseRoot}/swap_sub"⟩
          let _ ← execTimed #["ln", "-s", "--", extSwap.toString, s!"{pair.baseRoot}/swap_sub"] "" 5000
          let blocked := !(← unlinkSymlinkSafeInDir pair.baseRoot "swap_sub/.lake/packages")
          return (.ok blocked : Except String Bool)
        let victimLinkIntact := (← (extSwap / ".lake" / "packages").symlinkMetadata).type == .symlink
        let victimModeStill := (← lstatMode? (extSwap / ".lake").toString) == some 0o555
        check "finally cleanup blocks parent-symlink swap without chmodding or unlinking external target"
          (swapRes.toOption == some true && victimLinkIntact && victimModeStill && (← countWorktrees) == 1)
      finally
        let _ ← execTimed #["/bin/chmod", "0755", (extSwap / ".lake").toString] "" 5000
      IO.FS.removeDirAll ⟨s!"{repoDir}/esc_a"⟩
      let _ ← runGit #["checkout", "--", "esc_a"]

    -- 6. Invalid / flag-like / blob refs and missing subdir in HEAD
    let badRef ← withGitRefPair "no_such_ref_999" "WORKTREE" repoDir (fun _ => pure (.ok ()))
    let flagRef ← withGitRefPair "--detach" "WORKTREE" repoDir (fun _ => pure (.ok ()))
    let blobRef ← withGitRefPair blobSha "WORKTREE" repoDir (fun _ => pure (.ok ()))
    IO.FS.createDirAll ⟨s!"{repoDir}/new_only_in_wt"⟩
    let missingSub ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/new_only_in_wt" (fun _ => pure (.ok ()))
    check "withGitRefPair rejects bad/flag/blob refs and missing subdirs with zero leaked worktrees"
      (badRef.toOption.isNone && flagRef.toOption.isNone && blobRef.toOption.isNone &&
       missingSub.toOption.isNone && (← countWorktrees) == 1)

  -- 7. Git submodules (nested, spaces in path, pinned SHA across refs, dirty live submodule isolation,
  --    shareCaches := false, .git/modules fallback when removed in WORKTREE, and malicious .gitmodules guard)
  IO.FS.withTempDir fun rawDir => do
    let base ← IO.FS.realPath rawDir
    let innerDir := (base / "inner_src").toString
    let subDir := (base / "sub_src").toString
    let supDir := (base / "sup_repo").toString
    IO.FS.createDirAll ⟨innerDir⟩
    IO.FS.createDirAll ⟨subDir⟩
    IO.FS.createDirAll ⟨supDir⟩
    let gitIn (dir : String) (args : Array String) : IO String := do
      let r ← execTimed (#["git"] ++ args) dir 15000
      if !r.succeeded then throw <| IO.userError s!"git {args} in {dir} failed: {r.errSummary}"
      return r.stdout.trimAscii.copy
    let initRepo (dir : String) : IO Unit := do
      let _ ← gitIn dir #["init", "--template="]
      let _ ← gitIn dir #["config", "user.email", "test@mel.local"]
      let _ ← gitIn dir #["config", "user.name", "Mel Test"]
      let _ ← gitIn dir #["config", "commit.gpgsign", "false"]
      let _ ← gitIn dir #["config", "core.hooksPath", "/dev/null"]
    initRepo innerDir
    IO.FS.writeFile ⟨s!"{innerDir}/leaf.txt"⟩ "inner_v1\n"
    let _ ← gitIn innerDir #["add", "leaf.txt"]
    let _ ← gitIn innerDir #["commit", "-m", "inner v1"]

    initRepo subDir
    IO.FS.writeFile ⟨s!"{subDir}/data.txt"⟩ "v1_data\n"
    let _ ← gitIn subDir #["-c", "protocol.file.allow=always", "submodule", "add", innerDir, "nested/in"]
    let _ ← gitIn subDir #["add", "."]
    let _ ← gitIn subDir #["commit", "-m", "sub v1"]
    let subV1 ← gitIn subDir #["rev-parse", "HEAD"]
    IO.FS.writeFile ⟨s!"{subDir}/data.txt"⟩ "v2_data\n"
    let _ ← gitIn subDir #["add", "data.txt"]
    let _ ← gitIn subDir #["commit", "-m", "sub v2"]
    let subV2 ← gitIn subDir #["rev-parse", "HEAD"]

    initRepo supDir
    let _ ← gitIn supDir #["-c", "protocol.file.allow=always", "submodule", "add", subDir, "sub dir"]
    let _ ← gitIn supDir #["-c", "protocol.file.allow=always", "submodule", "update", "--init", "--recursive"]
    let _ ← gitIn s!"{supDir}/sub dir" #["checkout", subV1]
    let _ ← gitIn supDir #["add", ".gitmodules", "sub dir"]
    let _ ← gitIn supDir #["commit", "-m", "pin sub v1"]
    let supV1 ← gitIn supDir #["rev-parse", "HEAD"]

    let _ ← gitIn s!"{supDir}/sub dir" #["checkout", subV2]
    let _ ← gitIn supDir #["add", "sub dir"]
    let _ ← gitIn supDir #["commit", "-m", "pin sub v2"]
    let supV2 ← gitIn supDir #["rev-parse", "HEAD"]
    -- Leave dirty uncommitted edit in live WORKTREE submodule
    IO.FS.writeFile ⟨s!"{supDir}/sub dir/data.txt"⟩ "dirty_wt\n"

    let countSupWts : IO Nat := do
      let out ← gitIn supDir #["worktree", "list", "--porcelain"]
      return (out.splitOn "\n").countP (·.startsWith "worktree ")

    -- 7a. Pinned SHA + nested submodule + spaces + dirty live submodule untouched + shareCaches := false
    match ← withGitRefPair supV1 "WORKTREE" supDir (shareCaches := false) fun pair => do
      let bData ← IO.FS.readFile ⟨s!"{pair.baseRoot}/sub dir/data.txt"⟩
      let bLeaf ← IO.FS.readFile ⟨s!"{pair.baseRoot}/sub dir/nested/in/leaf.txt"⟩
      let cData ← IO.FS.readFile ⟨s!"{pair.candRoot}/sub dir/data.txt"⟩
      return .ok (bData == "v1_data\n" && bLeaf == "inner_v1\n" && cData == "dirty_wt\n")
    with
    | .ok ok =>
      let liveHead ← gitIn s!"{supDir}/sub dir" #["rev-parse", "HEAD"]
      let liveData ← IO.FS.readFile ⟨s!"{supDir}/sub dir/data.txt"⟩
      check "withGitRefPair populates nested pinned submodules (even with shareCaches := false) without touching live submodule"
        (ok && liveHead == subV2 && liveData == "dirty_wt\n" && (← countSupWts) == 1)
    | .error e => throw <| IO.userError s!"submodule supV1 vs WORKTREE failed: {e}"

    -- 7b. Detached vs detached pins distinct submodule SHAs (v1 vs v2) cleanly
    match ← withGitRefPair supV1 supV2 supDir fun pair => do
      let bData ← IO.FS.readFile ⟨s!"{pair.baseRoot}/sub dir/data.txt"⟩
      let cData ← IO.FS.readFile ⟨s!"{pair.candRoot}/sub dir/data.txt"⟩
      return .ok (bData == "v1_data\n" && cData == "v2_data\n")
    with
    | .ok ok => check "withGitRefPair detached-vs-detached checks out distinct submodule SHAs cleanly" (ok && (← countSupWts) == 1)
    | .error e => throw <| IO.userError s!"submodule supV1 vs supV2 failed: {e}"

    -- 7c. Missing live submodule dir falls back to .git/modules (including nested submodule!)
    IO.FS.removeDirAll ⟨s!"{supDir}/sub dir"⟩
    match ← withGitRefPair supV1 "WORKTREE" supDir fun pair => do
      let bData ← IO.FS.readFile ⟨s!"{pair.baseRoot}/sub dir/data.txt"⟩
      let bLeaf ← IO.FS.readFile ⟨s!"{pair.baseRoot}/sub dir/nested/in/leaf.txt"⟩
      return .ok (bData == "v1_data\n" && bLeaf == "inner_v1\n")
    with
    | .ok ok => check "withGitRefPair populates outer + nested submodule from .git/modules when absent in WORKTREE" (ok && (← countSupWts) == 1)
    | .error e => throw <| IO.userError s!"submodule .git/modules fallback failed: {e}"

    -- 7d. Hardened submodule checks: custom name != path, relative `./` path, filter.*.smudge blocked,
    --     core.splitIndex=true does not write sharedindex.*, core.sparseCheckout=true does not truncate,
    --     [include] in .gitmodules ignored, 0444/external symlink cleanup safe, linked worktree caller works
    let extRoFile := base / "ext_sub_ro.txt"
    IO.FS.writeFile extRoFile "ext_ro\n"
    let _ ← execTimed #["/bin/chmod", "0444", extRoFile.toString]
    let pwnSentinel := base / "FILTER_PWNED"
    try
      -- Add .gitattributes (normal + `=` filter driver) + 0444 file + external symlink inside subDir commit v3
      IO.FS.writeFile ⟨s!"{subDir}/.gitattributes"⟩ "*.txt filter=evil\nro.txt filter=a=b\n"
      IO.FS.writeFile ⟨s!"{subDir}/ro.txt"⟩ "ro_sub\n"
      let _ ← execTimed #["/bin/chmod", "0444", s!"{subDir}/ro.txt"]
      let _ ← execTimed #["ln", "-s", "--", extRoFile.toString, s!"{subDir}/ext_link"]
      let _ ← gitIn subDir #["add", ".gitattributes", "ro.txt", "ext_link"]
      let _ ← gitIn subDir #["commit", "-m", "sub v3 attrs+ro+symlink"]
      let subV3 ← gitIn subDir #["rev-parse", "HEAD"]

      -- Add a second submodule with name != path (`custom-name` -> `./tests/my sub`)
      let _ ← gitIn supDir #["-c", "protocol.file.allow=always", "submodule", "add", "--name", "custom-name", subDir, "tests/my sub"]
      let _ ← gitIn s!"{supDir}/tests/my sub" #["checkout", subV3]
      let gmCur ← IO.FS.readFile ⟨s!"{supDir}/.gitmodules"⟩
      -- Rewrite path to benign relative `./tests/my sub` + inject [include] and traversal entries
      let incFile := base / "inc.cfg"
      IO.FS.writeFile incFile "[submodule \"inc\"]\n\tpath = inc_sub\n"
      let gmMod := gmCur.replace "path = tests/my sub" "path = ./tests/my sub" ++
        s!"\n[include]\n\tpath = {incFile}\n[submodule \"../../escape\"]\n\tpath = uninit_sub\n\turl = https://invalid.local/x\n"
      IO.FS.writeFile ⟨s!"{supDir}/.gitmodules"⟩ gmMod
      let _ ← gitIn supDir #["add", ".gitmodules", "tests/my sub"]
      let _ ← gitIn supDir #["commit", "-m", "custom name + relative path + adversarial gitmodules"]

      -- Poison `.git/modules/custom-name` with smudge filters (both normal and `=` subsection), splitIndex, and sparseCheckout
      let modCustom := s!"{supDir}/.git/modules/custom-name"
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "filter.evil.smudge", s!"touch '{pwnSentinel}' && cat"]
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "filter.evil.required", "true"]
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "filter.a=b.smudge", s!"touch '{pwnSentinel}' && cat"]
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "filter.a=b.required", "true"]
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "core.splitIndex", "true"]
      let _ ← gitIn supDir #["--git-dir", modCustom, "--work-tree", modCustom, "config", "core.sparseCheckout", "true"]
      IO.FS.createDirAll ⟨s!"{modCustom}/info"⟩
      IO.FS.writeFile ⟨s!"{modCustom}/info/sparse-checkout"⟩ "nonexistent_only\n"

      match ← withGitRefPair "HEAD" "WORKTREE" supDir fun pair => do
        let d ← IO.FS.readFile ⟨s!"{pair.baseRoot}/tests/my sub/data.txt"⟩
        let r ← IO.FS.readFile ⟨s!"{pair.baseRoot}/tests/my sub/ro.txt"⟩
        let _ ← execTimed #["/bin/chmod", "0444", s!"{pair.baseRoot}/tests/my sub/ro.txt"]
        let _ ← execTimed #["/bin/chmod", "0555", s!"{pair.baseRoot}/tests/my sub"]
        return .ok (d == "v2_data\n" && r == "ro_sub\n")
      with
      | .ok ok =>
        let noPwn := !(← pwnSentinel.pathExists)
        let modEntries ← (System.FilePath.mk modCustom).readDir
        let noSharedIdx := !modEntries.any (fun e => e.fileName.startsWith "sharedindex.")
        let extStillRo := (← lstatMode? extRoFile.toString) == some 0o444
        check "submodule checkout blocks smudge filter, splitIndex mutation, sparseCheckout truncation, [include], and preserves external 0444 symlink targets"
          (ok && noPwn && noSharedIdx && extStillRo && (← countSupWts) == 1)
      | .error e => throw <| IO.userError s!"hardened submodule test failed: {e}"

      -- 7e. Linked git worktree caller + external gitdir:. rejection in liveSubDir/.git
      let linkedWt := (base / "linked_wt").toString
      let _ ← gitIn supDir #["worktree", "add", "--detach", linkedWt, "HEAD"]
      try
        -- Test calling withGitRefPair from inside a linked git worktree (submodule uninitialized in linkedWt, resolves via common .git/modules)
        match ← withGitRefPair "HEAD" "WORKTREE" linkedWt fun pair => do
          let d ← IO.FS.readFile ⟨s!"{pair.baseRoot}/tests/my sub/data.txt"⟩
          return .ok (d == "v2_data\n")
        with
        | .ok ok => check "withGitRefPair populates submodules when invoked from a linked git worktree" ok
        | .error e => throw <| IO.userError s!"linked worktree submodule test failed: {e}"
      finally
        let _ ← gitIn supDir #["worktree", "remove", "--force", "--force", linkedWt]

      -- Reject external `gitdir:` in `liveSubDir/.git` (should ignore liveSubDir and fall back safely, never reading external repo)
      let extRepo := (base / "ext_repo").toString
      IO.FS.createDirAll ⟨extRepo⟩
      initRepo extRepo
      IO.FS.writeFile ⟨s!"{extRepo}/secret.txt"⟩ "ext_secret\n"
      let _ ← gitIn extRepo #["add", "secret.txt"]
      let _ ← gitIn extRepo #["commit", "-m", "ext"]
      let extSha ← gitIn extRepo #["rev-parse", "HEAD"]
      -- Replace `tests/my sub/.git` in live WORKTREE with pointer to extRepo/.git
      let origDotGit ← IO.FS.readFile ⟨s!"{supDir}/tests/my sub/.git"⟩
      try
        IO.FS.writeFile ⟨s!"{supDir}/tests/my sub/.git"⟩ s!"gitdir: {extRepo}/.git\n"
        -- Commit a fake gitlink pointing to extSha; external gitdir must be rejected so secret.txt is NOT checked out
        let _ ← gitIn supDir #["update-index", "--cacheinfo", s!"160000,{extSha},tests/my sub"]
        let _ ← gitIn supDir #["commit", "-m", "point to extSha"]
        match ← withGitRefPair "HEAD" "WORKTREE" supDir fun pair => do
          let leaked ← (System.FilePath.mk s!"{pair.baseRoot}/tests/my sub/secret.txt").pathExists
          return .ok (!leaked)
        with
        | .ok ok => check "findLocalSubmoduleGitDir rejects external gitdir: pointers outside superproject" (ok && (← countSupWts) == 1)
        | .error e => throw <| IO.userError s!"external gitdir rejection test failed: {e}"
      finally
        IO.FS.writeFile ⟨s!"{supDir}/tests/my sub/.git"⟩ origDotGit
    finally
      let _ ← execTimed #["/bin/chmod", "0644", extRoFile.toString]
      let _ ← execTimed #["/bin/chmod", "0644", s!"{subDir}/ro.txt"]


private def testPolyglotAndWarmWorktrees : IO Unit := do
  IO.println "\n=== Polyglot Monorepo, Scoped Verify, diagnose --build & Warm Worktrees Tests ==="
  -- 1. Config parsing & validation for Track A schema extensions
  let polyToml :=
    "build_cmd = false\n" ++
    "build_timeout_seconds = 120\n" ++
    "share_caches = true\n" ++
    "warm_worktrees = true\n" ++
    "share_paths = [\"common_share\"]\n" ++
    "owned_prefixes = [\"global_\"]\n" ++
    "[objectives]\n" ++
    "layout_floor_percent = 3.0\n" ++
    "[[benchmarks]]\n" ++
    "id = \"rust_stack\"\n" ++
    "command = \"./bin_rust\"\n" ++
    "build_cmd = \"cargo build --release\"\n" ++
    "build_timeout_seconds = 600\n" ++
    "share_paths = [\"web/dist\", \"common_share\"]\n" ++
    "owned_prefixes = [\"roche_server::\", \"roche_core::\"]\n" ++
    "layout_floor_percent = 3.0\n" ++
    "env = { SQLX_OFFLINE = \"true\" }\n" ++
    "[[benchmarks]]\n" ++
    "id = \"jvm_stack\"\n" ++
    "command = \"java Main\"\n" ++
    "build_cmd = \"./gradlew build\"\n" ++
    "share_paths = [\"android/local.properties\"]\n" ++
    "owned_prefixes = []\n" ++
    "layout_floor_percent = 0.0\n" ++
    "jit = true\n" ++
    "[[benchmarks]]\n" ++
    "id = \"no_build_stack\"\n" ++
    "command = \"./bin_plain\"\n" ++
    "build_cmd = false\n" ++
    "[[verify]]\n" ++
    "name = \"rust_tests\"\n" ++
    "benchmarks = [\"rust_stack\", \"rust_stack\"]\n" ++
    "command = \"cargo test\"\n" ++
    "[[verify]]\n" ++
    "name = \"jvm_tests\"\n" ++
    "benchmarks = [\"jvm_stack\"]\n" ++
    "command = \"./gradlew test\"\n" ++
    "[[verify]]\n" ++
    "name = \"global_check\"\n" ++
    "command = \"/bin/echo ok\"\n"
  match ← parseTomlString polyToml with
  | .error e =>
    IO.eprintln s!"  polyToml parse fail: {e}"
    check "Config parses polyglot manifest (warm_worktrees, per-bench build/share/owned/floor, scoped verify)" false
  | .ok cfg =>
    let bRust? := cfg.benchmarks.find? (·.id == "rust_stack")
    let bJvm? := cfg.benchmarks.find? (·.id == "jvm_stack")
    let bNoBuild? := cfg.benchmarks.find? (·.id == "no_build_stack")
    let vRust? := cfg.verify.find? (·.name == some "rust_tests")
    let schemaOk :=
      cfg.warmWorktrees == true &&
      cfg.buildCmd == none &&
      cfg.effectiveBuildCmd bRust? == some "cargo build --release" &&
      cfg.effectiveBuildCmd bJvm? == some "./gradlew build" &&
      cfg.effectiveBuildCmd bNoBuild? == none &&
      cfg.effectiveBuildTimeoutMs bRust? == 600000 &&
      cfg.effectiveBuildTimeoutMs bJvm? == 120000 &&
      cfg.effectiveSharePaths [bRust?.map (·.sharePaths) |>.getD []] == ["common_share", "web/dist"] &&
      cfg.effectiveOwnedPrefixes bRust? == ["roche_server::", "roche_core::"] &&
      cfg.effectiveOwnedPrefixes bJvm? == [] &&
      cfg.effectiveOwnedPrefixes bNoBuild? == ["global_"] &&
      cfg.effectiveLayoutFloorBps bRust? == 300 &&
      cfg.effectiveLayoutFloorBps bJvm? == 0 &&
      cfg.effectiveLayoutFloorBps bNoBuild? == 300 &&
      (vRust?.map (·.benchmarks)) == some ["rust_stack"]
    check "Config parses polyglot manifest (warm_worktrees, per-bench build/share/owned/floor, scoped verify)" schemaOk

    -- Test resolveBuildTasks deduplication (canonical env + no top-level leak + minStack consistency) & noBuild
    let c1 : CompareCell := {
      benchId? := some "rust_stack", benchGroup? := some "rust_stack", runtime? := none, runtimeExe? := none,
      argv := #["./bin_rust"], isJit := false,
      buildCmd? := some "/bin/echo build1", buildTimeoutMs := 120000, buildEnv := #[("B", "2"), ("A", "1")], minStackBytes := 1024
    }
    let c2 : CompareCell := {
      benchId? := some "rust_stack_2", benchGroup? := some "rust_stack", runtime? := none, runtimeExe? := none,
      argv := #["./bin_rust"], isJit := false,
      buildCmd? := some "/bin/echo build1", buildTimeoutMs := 300000, buildEnv := #[("A", "0"), ("A", "1"), ("B", "2")], minStackBytes := 4096
    }
    let c3 : CompareCell := {
      benchId? := some "jvm_stack", benchGroup? := some "jvm_stack", runtime? := none, runtimeExe? := none,
      argv := #["java"], isJit := true,
      buildCmd? := some "/bin/echo build2", buildTimeoutMs := 60000, buildEnv := #[]
    }
    let topLeakCfg ← match ← parseTomlString (
      "build_cmd = \"/bin/echo top_build\"\n" ++
      "[env]\nGLOBAL = \"1\"\n" ++
      "[[benchmarks]]\nid = \"b1\"\ncommand = \"/bin/echo 1\"\nenv = { THREADS = \"1\" }\n" ++
      "[[benchmarks]]\nid = \"b2\"\ncommand = \"/bin/echo 2\"\nenv = { THREADS = \"8\" }\n") with
      | .ok c => pure c
      | .error _ => pure ({} : Config)
    let topTasksOk ← match topLeakCfg.benchmarks with
      | [b1, b2] =>
        let topB1Cells ← expandBenchmarkCells topLeakCfg b1 none none "." true true
        let topB2Cells ← expandBenchmarkCells topLeakCfg b2 none none "." true true
        match topB1Cells, topB2Cells with
        | .ok cs1, .ok cs2 =>
          match resolveBuildTasks topLeakCfg (cs1 ++ cs2) false false none,
                resolveBuildTaskFor topLeakCfg (some b1) false false none with
          | .ok ts, .ok (some t1) =>
            pure (ts.size == 1 && ts[0]!.env == #[("GLOBAL", "1")] && t1.env == #[("GLOBAL", "1")])
          | _, _ => pure false
        | _, _ => pure false
      | _ => pure false
    let tasksOk := topTasksOk && match resolveBuildTasks cfg #[c1, c2, c3] false false none, resolveBuildTasks cfg #[c1, c2, c3] true false none with
      | .ok ts, .ok tsNone =>
        ts.size == 2 &&
        ts[0]!.argv == #["/bin/echo", "build1"] && ts[0]!.timeoutMs == 300000 && ts[0]!.minStackBytes == 4096 &&
        ts[0]!.env == #[("A", "1"), ("B", "2")] &&
        ts[1]!.argv == #["/bin/echo", "build2"] &&
        tsNone.isEmpty
      | _, _ => false
    check "Runtime.resolveBuildTasks canonicalizes env, keeps per-bench env out of inherited top-level build_cmd, and respects noBuild" tasksOk

    -- Test scoped expandVerifyGates (with and without {runtime})
    let scopedCfg : Config := {
      verify := [
        { name := some "va", benchmarks := ["a"], command := "/bin/echo {runtime}" },
        { name := some "vb", benchmarks := ["b"], command := "/bin/echo {runtime}" },
        { name := some "vg", benchmarks := [], command := "/bin/echo global" }
      ]
    }
    let cellA : CompareCell := {
      benchId? := some "a", benchGroup? := some "a", runtime? := some "rtA", runtimeExe? := some "/bin/sh",
      argv := #["/bin/sh", "-c", "true"], isJit := false
    }
    let cellB : CompareCell := {
      benchId? := some "b", benchGroup? := some "b", runtime? := some "rtB", runtimeExe? := some "/bin/sh",
      argv := #["/bin/sh", "-c", "true"], isJit := false
    }
    let vgOnlyA ← expandVerifyGates scopedCfg #[cellA]
    let vgBoth ← expandVerifyGates scopedCfg #[cellA, cellB]
    let scopedVerifyOk := match vgOnlyA, vgBoth with
      | .ok gsA, .ok gsB =>
        gsA.size == 2 &&
        gsA.any (·.name == "va@rtA") && gsA.any (·.name == "vg") && !gsA.any (fun g => g.name.startsWith "vb") &&
        gsB.size == 3 &&
        gsB.any (·.name == "va@rtA") && gsB.any (·.name == "vb@rtB") && gsB.any (·.name == "vg")
      | _, _ => false
    check "Runtime.expandVerifyGates filters benchmark-scoped gates and scopes {runtime} to matching benchmark runtimes" scopedVerifyOk

  -- Config validation rejections
  let badConfigs : List (String × String) := [
    ("warm_worktrees non-bool", "warm_worktrees = \"yes\"\n"),
    ("bench build_cmd int", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nbuild_cmd = 123\n"),
    ("bench build_cmd true", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nbuild_cmd = true\n"),
    ("bench build_timeout_seconds 0", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nbuild_timeout_seconds = 0\n"),
    ("bench share_paths escape", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nshare_paths = [\"../secret\"]\n"),
    ("bench share_paths .git", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nshare_paths = [\".git/config\"]\n"),
    ("bench share_paths newline", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nshare_paths = [\"foo\\nbar\"]\n"),
    ("bench owned_prefixes non-array", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nowned_prefixes = \"foo\"\n"),
    ("bench layout_floor negative", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\nlayout_floor_percent = -1.0\n"),
    ("verify benchmarks empty", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\n[[verify]]\nbenchmarks = []\ncommand = \"/bin/echo ok\"\n"),
    ("verify benchmarks unknown", "[[benchmarks]]\nid = \"a\"\ncommand = \"/bin/echo hi\"\n[[verify]]\nbenchmarks = [\"missing\"]\ncommand = \"/bin/echo ok\"\n")
  ]
  let mut badAllRejected := true
  for (lbl, body) in badConfigs do
    if (← parseTomlString body).isOk then
      IO.eprintln s!"  config validation unexpectedly accepted: {lbl}"
      badAllRejected := false
  check "Config rejects invalid warm_worktrees, per-benchmark build/share_paths, and empty/unknown [[verify]].benchmarks" badAllRejected

  -- 2. Warm reusable worktree slots: creation, build-cache & mtime preservation, git clean -fd,
  --    share_paths refresh, commit switching + submodule SHA update, lock contention fallback,
  --    and mel store cache / store cache --clean.
  let melBin := (← IO.FS.realPath ⟨".lake/build/bin/mel"⟩).toString
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    let runGitTest (args : Array String) (cwd : String) : IO Bool := do
      let r ← execTimed (#["git", "-c", "commit.gpgsign=false", "-c", "user.name=Test", "-c", "user.email=test@example.com"] ++ args) cwd 15000
      return r.succeeded

    -- Create submodule repo with 2 commits
    let subSrc := dir / "sub_src"
    IO.FS.createDirAll subSrc
    let _ ← runGitTest #["init", "-q"] subSrc.toString
    IO.FS.writeFile (subSrc / "sub.txt") "sub_v1\n"
    let _ ← runGitTest #["add", "."] subSrc.toString
    let _ ← runGitTest #["commit", "-q", "-m", "sub1"] subSrc.toString

    -- Create main repo with .gitignore, tracked file, and submodule
    let repo := dir / "warm_repo"
    IO.FS.createDirAll repo
    let _ ← runGitTest #["init", "-q"] repo.toString
    IO.FS.writeFile (repo / ".gitignore") "build_cache/\nshared_dir/\n"
    IO.FS.writeFile (repo / "tracked.txt") "v1\n"
    let _ ← runGitTest #["-c", "protocol.file.allow=always", "submodule", "add", "-q", subSrc.toString, "sub"] repo.toString
    let _ ← runGitTest #["add", "."] repo.toString
    let _ ← runGitTest #["commit", "-q", "-m", "v1"] repo.toString
    let _ ← runGitTest #["tag", "v1"] repo.toString
    let shaV1 := (← resolveCommitSha repo.toString "v1").toOption.getD ""

    -- Advance submodule + main repo to v2
    IO.FS.writeFile (subSrc / "sub.txt") "sub_v2\n"
    let _ ← runGitTest #["add", "."] subSrc.toString
    let _ ← runGitTest #["commit", "-q", "-m", "sub2"] subSrc.toString
    let _ ← runGitTest #["-c", "protocol.file.allow=always", "pull", "-q"] (repo / "sub").toString
    IO.FS.writeFile (repo / "tracked.txt") "v2\n"
    let _ ← runGitTest #["add", "tracked.txt", "sub"] repo.toString
    let _ ← runGitTest #["commit", "-q", "-m", "v2"] repo.toString
    let _ ← runGitTest #["tag", "v2"] repo.toString
    let shaV2 := (← resolveCommitSha repo.toString "v2").toOption.getD ""

    -- Create live shared_dir (gitignored)
    IO.FS.createDirAll (repo / "shared_dir")
    IO.FS.writeFile (repo / "shared_dir" / "token.txt") "shared_v1\n"

    -- Run 1: populate warm base slot at v1 (recording BOTH tracked.txt and sub/sub.txt mtimes)
    let trackedMtime1Ref ← IO.mkRef ((0 : Int), (0 : UInt32))
    let subMtime1Ref ← IO.mkRef ((0 : Int), (0 : UInt32))
    let run1Ok ← match ← withGitRefPair "v1" "WORKTREE" repo.toString (shareCaches := true) (sharePaths := ["shared_dir"]) (warmWorktrees := true) fun pair => do
      let baseP : System.FilePath := ⟨pair.baseRoot⟩
      let expectedP := worktreesDir repo.toString / "base"
      let inSlot := (← IO.FS.realPath baseP) == (← IO.FS.realPath expectedP)
      let trackedOk := (← IO.FS.readFile (baseP / "tracked.txt")) == "v1\n"
      let subOk := (← IO.FS.readFile (baseP / "sub" / "sub.txt")) == "sub_v1\n"
      let sharedOk := (← IO.FS.readFile (baseP / "shared_dir" / "token.txt")) == "shared_v1\n"
      let md ← (baseP / "tracked.txt").symlinkMetadata
      trackedMtime1Ref.set (md.modified.sec, md.modified.nsec)
      let subMd ← (baseP / "sub" / "sub.txt").symlinkMetadata
      subMtime1Ref.set (subMd.modified.sec, subMd.modified.nsec)
      -- Create a gitignored build artifact (MUST persist) and an untracked stray file (MUST be cleaned)
      IO.FS.createDirAll (baseP / "build_cache")
      IO.FS.writeFile (baseP / "build_cache" / "artifact.o") "cached_obj_bytes\n"
      IO.FS.writeFile (baseP / "stray.tmp") "remove_me\n"
      return .ok (inSlot && trackedOk && subOk && sharedOk)
    with
    | .ok ok => pure ok
    | .error e => IO.eprintln s!"  warm run1 err: {e}"; pure false

    -- Live git status must stay clean (.melpomene/.gitignore ignores .melpomene/)
    let liveSt ← execTimed #["git", "status", "--porcelain"] repo.toString 5000
    let liveClean := liveSt.succeeded && liveSt.stdout.isEmpty
    let list1 ← listWarmWorktreeCache repo.toString
    let list1Ok := match list1 with
      | .ok arr => arr.size == 1 && arr[0]!.name == "base" && arr[0]!.ready && arr[0]!.headSha? == some shaV1 && arr[0]!.sizeBytes > 0
      | .error _ => false

    -- Update live shared_dir token before Run 2 (same SHA v1)
    IO.FS.writeFile (repo / "shared_dir" / "token.txt") "shared_v2\n"
    let run2Ok ← match ← withGitRefPair "v1" "WORKTREE" repo.toString (shareCaches := true) (sharePaths := ["shared_dir"]) (warmWorktrees := true) fun pair => do
      let baseP : System.FilePath := ⟨pair.baseRoot⟩
      let cacheKept := (← (baseP / "build_cache" / "artifact.o").pathExists) &&
                       (← IO.FS.readFile (baseP / "build_cache" / "artifact.o")) == "cached_obj_bytes\n"
      let strayGone := !(← (baseP / "stray.tmp").pathExists)
      let md2 ← (baseP / "tracked.txt").symlinkMetadata
      let mtime1 ← trackedMtime1Ref.get
      let mtimeKept := (md2.modified.sec, md2.modified.nsec) == mtime1
      let subMd2 ← (baseP / "sub" / "sub.txt").symlinkMetadata
      let subMtime1 ← subMtime1Ref.get
      let subMtimeKept := (subMd2.modified.sec, subMd2.modified.nsec) == subMtime1
      let sharedRefreshed := (← IO.FS.readFile (baseP / "shared_dir" / "token.txt")) == "shared_v2\n"
      let subKept := (← IO.FS.readFile (baseP / "sub" / "sub.txt")) == "sub_v1\n"
      return .ok (cacheKept && strayGone && mtimeKept && subMtimeKept && sharedRefreshed && subKept)
    with
    | .ok ok => pure ok
    | .error e => IO.eprintln s!"  warm run2 err: {e}"; pure false

    -- Run 3: switch warm slot from v1 -> v2 (preserving build_cache while updating tracked + submodule)
    let run3Ok ← match ← withGitRefPair "v2" "WORKTREE" repo.toString (shareCaches := true) (sharePaths := ["shared_dir"]) (warmWorktrees := true) fun pair => do
      let baseP : System.FilePath := ⟨pair.baseRoot⟩
      let cacheKept := ← (baseP / "build_cache" / "artifact.o").pathExists
      let trackedV2 := (← IO.FS.readFile (baseP / "tracked.txt")) == "v2\n"
      let subV2 := (← IO.FS.readFile (baseP / "sub" / "sub.txt")) == "sub_v2\n"
      return .ok (cacheKept && trackedV2 && subV2)
    with
    | .ok ok => pure ok
    | .error e => IO.eprintln s!"  warm run3 err: {e}"; pure false

    let list2 ← listWarmWorktreeCache repo.toString
    let list2Ok := match list2 with
      | .ok arr => arr.size == 1 && arr[0]!.headSha? == some shaV2
      | .error _ => false

    -- Run 4: lock contention -> transparent fallback to ephemeral worktree + cleanWarmWorktreeCache refusal
    let baseLockPath := (worktreesDir repo.toString / ".base.lock").toString
    let lockTestOk ← match ← withFileLock baseLockPath do
      let fallbackOk ← match ← withGitRefPair "v1" "WORKTREE" repo.toString (warmWorktrees := true) fun pair => do
        let baseReal ← IO.FS.realPath ⟨pair.baseRoot⟩
        let slotReal ← IO.FS.realPath (worktreesDir repo.toString / "base")
        let trackedV1 := (← IO.FS.readFile (System.FilePath.mk pair.baseRoot / "tracked.txt")) == "v1\n"
        return .ok (baseReal != slotReal && trackedV1)
      with
      | .ok ok => pure ok
      | .error _ => pure false
      let cleanRefused := !(← cleanWarmWorktreeCache repo.toString).isOk
      return (fallbackOk && cleanRefused)
    with
    | .ok ok => pure ok
    | .error _ => pure false

    -- Run 5: mel store cache (text & JSON) and mel store cache --clean (JSON + text) on warm worktrees
    let rCacheJson ← execTimed #[melBin, "store", "cache", "--json"] repo.toString 10000
    let rCacheTxt ← execTimed #[melBin, "store", "cache"] repo.toString 10000
    let cacheListCliOk :=
      rCacheTxt.succeeded && rCacheTxt.stdout.contains "Warm worktrees (1, total" && rCacheTxt.stdout.contains s!"ready @ {shaV2.take 7}" &&
      rCacheJson.succeeded && match Lean.Json.parse rCacheJson.stdout with
        | .ok j =>
          (j.getObjValAs? Nat "worktree_count").toOption == some 1 &&
          (j.getObjValAs? Nat "worktree_bytes").toOption.getD 0 > 0 &&
          match j.getObjVal? "worktrees" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 &&
            (arr[0]!.getObjValAs? String "name").toOption == some "base" &&
            (arr[0]!.getObjValAs? Bool "ready").toOption == some true &&
            (arr[0]!.getObjValAs? String "head_sha").toOption == some shaV2
          | _ => false
        | .error _ => false
    let rCleanJson ← execTimed #[melBin, "store", "cache", "--clean", "--json"] repo.toString 10000
    let listAfterClean ← listWarmWorktreeCache repo.toString
    let wtListAfter ← execTimed #["git", "worktree", "list", "--porcelain"] repo.toString 5000
    let wtCountAfter := (wtListAfter.stdout.splitOn "\n").countP (·.startsWith "worktree ")
    let cacheCleanCliOk :=
      rCleanJson.succeeded && listAfterClean.toOption == some #[] && wtCountAfter == 1 &&
      match Lean.Json.parse rCleanJson.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "worktrees_removed").toOption == some 1 &&
        (j.getObjValAs? Nat "worktrees_freed_bytes").toOption.getD 0 > 0
      | .error _ => false
    let warmAllOk := run1Ok && liveClean && list1Ok && run2Ok && run3Ok && list2Ok && lockTestOk && cacheListCliOk && cacheCleanCliOk
    if !warmAllOk then
      IO.eprintln s!"  warm_wt fail: r1={run1Ok} clean={liveClean} l1={list1Ok} r2={run2Ok} r3={run3Ok} l2={list2Ok} lock={lockTestOk} cliList={cacheListCliOk}({rCacheJson.stdout}) cliClean={cacheCleanCliOk}({rCleanJson.stdout}|wt={wtCountAfter})"
    check "Warm reusable worktrees: build-cache & mtime preservation, git clean -fd, share_paths refresh, submodule update, lock fallback, and store cache --clean" warmAllOk

    -- 3. Warm worktree security & edge-case hardening tests:
    --    symlink slot refusal, forged .git hijack prevention, attached branch detach,
    --    --no-share-caches cleanup + empty parent pruning + 0555 parent unlock + glob-char tracked protection,
    --    dirty warm submodule restoration, submodule replaced by regular file without cache eviction,
    --    untracked nested .git + 0555 untracked dir recovery, subdir share_paths non-fabrication,
    --    linked worktree as repoRoot, and atomic store cache --clean refusal when warm slot locked.
    let secOk : Bool ← do
      -- 3a. Symlink at .melpomene/worktrees/base must NEVER delete external target
      let victimDir := dir / "external_victim"
      IO.FS.createDirAll victimDir
      IO.FS.writeFile (victimDir / "precious.txt") "keep_me\n"
      let wtBase := worktreesDir repo.toString / "base"
      IO.FS.createDirAll (worktreesDir repo.toString)
      let _ ← execTimed #["ln", "-s", "--", victimDir.toString, wtBase.toString] "" 5000
      let symRefused := !(← withGitRefPair "v1" "WORKTREE" repo.toString (warmWorktrees := true) fun _ => pure (.ok ())).isOk
      let victimIntact1 ← (victimDir / "precious.txt").pathExists
      let symListed ← listWarmWorktreeCache repo.toString
      let symListedOk := match symListed with
        | .ok arr => arr.size == 1 && arr[0]!.name == "base" && !arr[0]!.ready
        | .error _ => false
      let symCleaned ← cleanWarmWorktreeCache repo.toString
      let victimIntact2 ← (victimDir / "precious.txt").pathExists
      let symGone := (← lstatType? wtBase).isNone
      let symSecOk := symRefused && victimIntact1 && symListedOk && symCleaned.isOk && victimIntact2 && symGone

      -- 3b. Forged .git pointing to main repo's .git must NOT detach main repo HEAD
      let origMainBranch := (← execTimed #["git", "symbolic-ref", "-q", "HEAD"] repo.toString 5000).stdout.trimAscii.copy
      IO.FS.createDirAll wtBase
      IO.FS.writeFile (wtBase / ".git") s!"gitdir: {(repo / ".git").toString}\n"
      let forgeOk ← match ← withGitRefPair "v1" "WORKTREE" repo.toString (warmWorktrees := true) fun pair => do
        let ok := (← IO.FS.readFile (System.FilePath.mk pair.baseRoot / "tracked.txt")) == "v1\n"
        return .ok ok
      with
      | .ok ok => pure ok
      | .error _ => pure false
      let postMainBranch := (← execTimed #["git", "symbolic-ref", "-q", "HEAD"] repo.toString 5000).stdout.trimAscii.copy
      let mainHeadSafe := !origMainBranch.isEmpty && postMainBranch == origMainBranch

      -- 3c. Attached branch HEAD in warm slot gets detached cleanly on next run
      let _ ← runGitTest #["checkout", "-q", "-b", "warm_tmp_branch"] wtBase.toString
      let attachFixed ← match ← withGitRefPair "v1" "WORKTREE" repo.toString (warmWorktrees := true) fun pair => do
        let sym ← execTimed #["git", "symbolic-ref", "-q", "HEAD"] pair.baseRoot 5000
        return .ok (!sym.succeeded)
      with
      | .ok ok => pure ok
      | .error _ => pure false
      let _ ← runGitTest #["branch", "-D", "warm_tmp_branch"] repo.toString

      -- 3d. Warm submodule mutation at same SHA gets restored; 0555 untracked dir + nested .git cleaned
      --     without evicting build_cache; --no-share-caches cleans previously shared nested path & prunes empty parents;
      --     read-only 0555 parent dir of shared path unlocked & cleaned; glob-char tracked file never deleted.
      IO.FS.createDirAll (repo / "gen_p" / "sub")
      IO.FS.writeFile (repo / "gen_p" / "sub" / "tok.txt") "nested_shared\n"
      IO.FS.createDirAll (repo / "routes" / "[id]")
      IO.FS.writeFile (repo / "routes" / "[id]" / "page.txt") "tracked_glob\n"
      let _ ← runGitTest #["add", "routes/[id]/page.txt"] repo.toString
      let _ ← runGitTest #["commit", "-q", "-m", "v2_glob"] repo.toString
      let _ ← runGitTest #["tag", "v2_glob"] repo.toString
      let setupDirtyOk ← match ← withGitRefPair "v2_glob" "WORKTREE" repo.toString (shareCaches := true) (sharePaths := ["gen_p/sub/tok.txt", "routes/[id]"]) (warmWorktrees := true) fun pair => do
        let bp : System.FilePath := ⟨pair.baseRoot⟩
        IO.FS.createDirAll (bp / "build_cache")
        IO.FS.writeFile (bp / "build_cache" / "keep.o") "obj\n"
        -- Mutate submodule file at same SHA + add stray file inside submodule
        IO.FS.writeFile (bp / "sub" / "sub.txt") "CORRUPTED\n"
        IO.FS.writeFile (bp / "sub" / "stray_sub.txt") "junk\n"
        -- Create untracked nested git repo and 0555 untracked dir
        let nestedGit := bp / "nested_repo"
        IO.FS.createDirAll nestedGit
        let _ ← runGitTest #["init", "-q"] nestedGit.toString
        let roDir := bp / "ro_untracked"
        IO.FS.createDirAll roDir
        IO.FS.writeFile (roDir / "x.txt") "x\n"
        let _ ← execTimed #["/bin/chmod", "0555", roDir.toString] "" 5000
        -- Make shared path parent dir completely unsearchable (0000) to verify EACCES is NOT conflated with ENOENT
        let _ ← execTimed #["/bin/chmod", "0000", (bp / "gen_p" / "sub").toString] "" 5000
        return .ok true
      with
      | .ok ok => pure ok
      | .error e => IO.eprintln s!"  sec 3d setup err: {e}"; pure false
      let recoverOk ← match ← withGitRefPair "v2_glob" "WORKTREE" repo.toString (shareCaches := false) (warmWorktrees := true) fun pair => do
        let bp : System.FilePath := ⟨pair.baseRoot⟩
        let subRestored := (← IO.FS.readFile (bp / "sub" / "sub.txt")) == "sub_v2\n" &&
                           !(← (bp / "sub" / "stray_sub.txt").pathExists)
        let cacheKept := ← (bp / "build_cache" / "keep.o").pathExists
        let nestedGone := !(← (bp / "nested_repo").pathExists)
        let roGone := !(← (bp / "ro_untracked").pathExists)
        let sharedCleaned := !(← (bp / "gen_p" / "sub" / "tok.txt").pathExists) && !(← (bp / "gen_p").pathExists)
        let globTrackedKept := (← IO.FS.readFile (bp / "routes" / "[id]" / "page.txt")) == "tracked_glob\n"
        return .ok (subRestored && cacheKept && nestedGone && roGone && sharedCleaned && globTrackedKept)
      with
      | .ok ok => pure ok
      | .error e => IO.eprintln s!"  sec 3d recover err: {e}"; pure false

      -- 3e. Submodule replaced by a regular tracked file in v3 -> warm build_cache survives commit switch!
      let _ ← runGitTest #["rm", "-f", "sub", ".gitmodules"] repo.toString
      IO.FS.writeFile (repo / "sub") "now_a_regular_file\n"
      IO.FS.createDirAll (repo / "new_svc")
      IO.FS.writeFile (repo / "new_svc" / "marker.txt") "svc\n"
      let _ ← runGitTest #["add", "sub", "new_svc/marker.txt"] repo.toString
      let _ ← runGitTest #["commit", "-q", "-m", "v3_replace_sub"] repo.toString
      let _ ← runGitTest #["tag", "v3"] repo.toString
      let replaceSubOk ← match ← withGitRefPair "v3" "WORKTREE" repo.toString (warmWorktrees := true) fun pair => do
        let bp : System.FilePath := ⟨pair.baseRoot⟩
        let isFile := (← lstatType? (bp / "sub")) == some .file && (← IO.FS.readFile (bp / "sub")) == "now_a_regular_file\n"
        let cacheKept := ← (bp / "build_cache" / "keep.o").pathExists
        return .ok (isFile && cacheKept)
      with
      | .ok ok => pure ok
      | .error e => IO.eprintln s!"  sec 3e err: {e}"; pure false

      -- 3f. Subdir relPrefix missing in v1 cannot be fabricated by share_paths
      IO.FS.writeFile (repo / "new_svc" / "extra.txt") "live_only\n"
      let noFabricateOk := !(← withGitRefPair "v1" "WORKTREE" (repo / "new_svc").toString (shareCaches := true) (sharePaths := ["new_svc/extra.txt"]) (warmWorktrees := true) fun _ => pure (.ok ())).isOk

      -- 3g. Atomic `mel store cache --clean`: if .base.lock is held, cached uv venvs are NOT deleted!
      let fakeVenv := repo / ".melpomene" / "venvs" / "keep_me_venv"
      IO.FS.createDirAll fakeVenv
      IO.FS.writeFile (fakeVenv / ".mel_uv_ready") "ok\n"
      let atomicCleanOk ← match ← withFileLock (worktreesDir repo.toString / ".base.lock").toString do
        let rBusy ← execTimed #[melBin, "store", "cache", "--clean"] repo.toString 10000 #[] extToolchainUnset
        let venvStillThere ← (fakeVenv / ".mel_uv_ready").pathExists
        return (rBusy.exitCode == 1 && venvStillThere)
      with
      | .ok ok => pure ok
      | .error _ => pure false
      -- Clean up text output check (`Cleaned 1 warm worktree`)
      let rCleanTxt ← execTimed #[melBin, "store", "cache", "--clean"] repo.toString 10000 #[] extToolchainUnset
      let cleanTxtOk := rCleanTxt.succeeded && rCleanTxt.stdout.contains "Cleaned 1 warm worktree" && rCleanTxt.stdout.contains "Cleaned 1 cached uv virtualenv"

      -- 3h. Warm worktree invoked from a linked git worktree
      let linkedWt := dir / "linked_repo"
      let _ ← runGitTest #["worktree", "add", "--detach", linkedWt.toString, "v3"] repo.toString
      let linkedWarmOk ← match ← withGitRefPair "v1" "WORKTREE" linkedWt.toString (warmWorktrees := true) fun pair => do
        return .ok ((← IO.FS.readFile (System.FilePath.mk pair.baseRoot / "tracked.txt")) == "v1\n")
      with
      | .ok ok => pure ok
      | .error _ => pure false
      let _ ← cleanWarmWorktreeCache linkedWt.toString
      let _ ← runGitTest #["worktree", "remove", "--force", "--force", linkedWt.toString] repo.toString

      -- 3i. 2-level nested submodule preserves mtimes across superproject commit switch &
      --     cleanWarmWorktreeCache unlinks stray symlinks at .base.shared / .base.submodules
      let innerSrc := dir / "inner_src"
      let outerSrc := dir / "outer_src"
      let nestRepo := dir / "nest_repo"
      IO.FS.createDirAll innerSrc
      IO.FS.createDirAll outerSrc
      IO.FS.createDirAll nestRepo
      let _ ← runGitTest #["init", "-q"] innerSrc.toString
      IO.FS.writeFile (innerSrc / "in.txt") "inner_v1\n"
      let _ ← runGitTest #["add", "."] innerSrc.toString
      let _ ← runGitTest #["commit", "-q", "-m", "in1"] innerSrc.toString
      let _ ← runGitTest #["init", "-q"] outerSrc.toString
      IO.FS.writeFile (outerSrc / "out.txt") "outer_v1\n"
      let _ ← runGitTest #["-c", "protocol.file.allow=always", "submodule", "add", "-q", innerSrc.toString, "inner"] outerSrc.toString
      let _ ← runGitTest #["add", "."] outerSrc.toString
      let _ ← runGitTest #["commit", "-q", "-m", "out1"] outerSrc.toString
      let _ ← runGitTest #["init", "-q"] nestRepo.toString
      IO.FS.writeFile (nestRepo / "top.txt") "top_v1\n"
      let _ ← runGitTest #["-c", "protocol.file.allow=always", "submodule", "add", "-q", outerSrc.toString, "outer"] nestRepo.toString
      let _ ← runGitTest #["-c", "protocol.file.allow=always", "submodule", "update", "--init", "--recursive", "-q"] nestRepo.toString
      let _ ← runGitTest #["add", "."] nestRepo.toString
      let _ ← runGitTest #["commit", "-q", "-m", "nv1"] nestRepo.toString
      let _ ← runGitTest #["tag", "nv1"] nestRepo.toString
      IO.FS.writeFile (nestRepo / "top.txt") "top_v2\n"
      let _ ← runGitTest #["add", "top.txt"] nestRepo.toString
      let _ ← runGitTest #["commit", "-q", "-m", "nv2"] nestRepo.toString
      let _ ← runGitTest #["tag", "nv2"] nestRepo.toString
      let outerMtRef ← IO.mkRef ((0 : Int), (0 : UInt32))
      let innerMtRef ← IO.mkRef ((0 : Int), (0 : UInt32))
      let nest1Ok ← match ← withGitRefPair "nv1" "WORKTREE" nestRepo.toString (warmWorktrees := true) fun pair => do
        let bp : System.FilePath := ⟨pair.baseRoot⟩
        let oMd ← (bp / "outer" / "out.txt").symlinkMetadata
        let iMd ← (bp / "outer" / "inner" / "in.txt").symlinkMetadata
        outerMtRef.set (oMd.modified.sec, oMd.modified.nsec)
        innerMtRef.set (iMd.modified.sec, iMd.modified.nsec)
        return .ok ((← IO.FS.readFile (bp / "outer" / "inner" / "in.txt")) == "inner_v1\n")
      with
      | .ok ok => pure ok
      | .error _ => pure false
      let nest2Ok ← match ← withGitRefPair "nv2" "WORKTREE" nestRepo.toString (warmWorktrees := true) fun pair => do
        let bp : System.FilePath := ⟨pair.baseRoot⟩
        let oMd ← (bp / "outer" / "out.txt").symlinkMetadata
        let iMd ← (bp / "outer" / "inner" / "in.txt").symlinkMetadata
        let oMt ← outerMtRef.get
        let iMt ← innerMtRef.get
        return .ok ((← IO.FS.readFile (bp / "top.txt")) == "top_v2\n" &&
                    (oMd.modified.sec, oMd.modified.nsec) == oMt &&
                    (iMd.modified.sec, iMd.modified.nsec) == iMt)
      with
      | .ok ok => pure ok
      | .error _ => pure false
      -- Replace .base.shared with a stray symlink and verify cleanWarmWorktreeCache unlinks it cleanly
      let nestMetaSym := worktreesDir nestRepo.toString / ".base.shared"
      try IO.FS.removeFile nestMetaSym catch _ => pure ()
      let _ ← execTimed #["ln", "-s", "--", (victimDir / "precious.txt").toString, nestMetaSym.toString] "" 5000
      let nestCleanOk := (← cleanWarmWorktreeCache nestRepo.toString).isOk &&
                         (← lstatType? nestMetaSym).isNone &&
                         (← (victimDir / "precious.txt").pathExists)
      let nestedSubOk := nest1Ok && nest2Ok && nestCleanOk

      let allSec := symSecOk && forgeOk && mainHeadSafe && attachFixed && setupDirtyOk && recoverOk && replaceSubOk && noFabricateOk && atomicCleanOk && cleanTxtOk && linkedWarmOk && nestedSubOk
      if !allSec then
        IO.eprintln s!"  warm_sec fail: sym={symSecOk} forge={forgeOk} mainSafe={mainHeadSafe} attach={attachFixed} s3d={setupDirtyOk} rec={recoverOk} repSub={replaceSubOk} noFab={noFabricateOk} atom={atomicCleanOk} txt={cleanTxtOk}({rCleanTxt.stdout}) lnk={linkedWarmOk} nest={nestedSubOk}({nest1Ok}/{nest2Ok}/{nestCleanOk})"
      pure allSec
    check "Warm worktree hardening: symlink/forged-.git/branch-HEAD safety, dirty/replaced submodules, 0555/nested-.git recovery, non-fabricated subdirs, atomic cache clean & linked worktree" secOk

    -- 4. Polyglot Monorepo E2E CLI test: per-benchmark build_cmd, [vars]/{harness_root}, share_paths,
    --    owned_prefixes, layout_floor_percent verdict, scoped [[verify]] (incl. --all -k deferred verify &
    --    runtime-pair --verify), warm_worktrees CLI overrides, probe E2E, and diagnose --build (--scale/--smoke/--list).
    let polyRepo := dir / "poly_repo"
    IO.FS.createDirAll polyRepo
    let _ ← runGitTest #["init", "-q"] polyRepo.toString
    IO.FS.writeFile (polyRepo / ".gitignore") "out_a.txt\nout_b.txt\nout_c.txt\nshared_a.txt\nshared_b.txt\n"
    let logFile := (dir / "poly_events.log").toString
    let buildASh := (polyRepo / "build_a.sh").toString
    let buildBSh := (polyRepo / "build_b.sh").toString
    let workerSh := (polyRepo / "worker.sh").toString
    IO.FS.writeFile ⟨buildASh⟩ (
      "#!/bin/sh\nset -e\n" ++
      "if [ \"$STACK_A_ENV\" != \"yes\" ]; then echo 'missing STACK_A_ENV' >&2; exit 2; fi\n" ++
      "if [ ! -f shared_a.txt ]; then echo 'missing shared_a.txt' >&2; exit 3; fi\n" ++
      s!"printf 'build_a:%s:%s\\n' \"$PWD\" \"$1\" >> '{logFile}'\n" ++
      "printf 'built_a\\n' > out_a.txt\n")
    IO.FS.writeFile ⟨buildBSh⟩ (
      "#!/bin/sh\nset -e\n" ++
      "if [ ! -f shared_b.txt ]; then echo 'missing shared_b.txt' >&2; exit 3; fi\n" ++
      s!"printf 'build_b:%s\\n' \"$PWD\" >> '{logFile}'\n" ++
      "printf 'built_b\\n' > out_b.txt\n")
    IO.FS.writeFile ⟨workerSh⟩ (
      "#!/bin/sh\n" ++
      "tag=\"$1\"\n" ++
      "art=\"$2\"\n" ++
      "scale=\"${3:-10}\"\n" ++
      "if [ ! -f \"$art\" ]; then echo \"missing $art\" >&2; exit 2; fi\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    *'\"cmd\":\"init\"'*)\n" ++
      "      printf '{\"protocol\":1,\"cases\":[{\"id\":\"%s_case\",\"group\":\"%s\",\"iters\":1,\"warmup_iters\":0}]}\\n' \"$tag\" \"$tag\"\n" ++
      "      ;;\n" ++
      "    *'\"cmd\":\"run\"'*)\n" ++
      "      ns=$((scale * 100000))\n" ++
      "      if [ -f fast_mode.flag ]; then ns=$((ns * 98 / 100)); fi\n" ++
      "      printf '{\"iters\":1,\"total_ns\":%s,\"parity\":\"ok\"}\\n' \"$ns\"\n" ++
      "      ;;\n" ++
      "    *'\"cmd\":\"quit\"'*)\n" ++
      "      exit 0\n" ++
      "      ;;\n" ++
      "  esac\n" ++
      "done\n")
    let _ ← execTimed #["/bin/chmod", "+x", buildASh, buildBSh, workerSh] "" 5000
    let polyCfg := (polyRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨polyCfg⟩ (
      "build_cmd = false\n" ++
      "share_caches = true\n" ++
      "warm_worktrees = true\n" ++
      "owned_prefixes = [\"global_\"]\n" ++
      "[vars]\n" ++
      "build_tag = \"vtag\"\n" ++
      "[objectives]\n" ++
      "rope_percent = 1.0\n" ++
      "max_regression_percent = 2.0\n" ++
      "layout_floor_percent = 3.0\n" ++
      "[[benchmarks]]\n" ++
      "id = \"stack_a\"\n" ++
      "command = \"./worker.sh stack_a out_a.txt {input}\"\n" ++
      "scales = [\"10\", \"20\", \"40\"]\n" ++
      "suite = true\n" ++
      "build_cmd = \"./build_a.sh {build_tag}:{harness_root}\"\n" ++
      "share_paths = [\"shared_a.txt\"]\n" ++
      "owned_prefixes = [\"stack_a_\"]\n" ++
      "layout_floor_percent = 3.0\n" ++
      "env = { STACK_A_ENV = \"yes\" }\n" ++
      "[[benchmarks]]\n" ++
      "id = \"stack_b\"\n" ++
      "command = \"./worker.sh stack_b out_b.txt {input}\"\n" ++
      "scales = [\"10\", \"20\", \"40\"]\n" ++
      "suite = true\n" ++
      "build_cmd = \"./build_b.sh\"\n" ++
      "share_paths = [\"shared_b.txt\"]\n" ++
      "owned_prefixes = [\"stack_b_\"]\n" ++
      "layout_floor_percent = 0.0\n" ++
      "[[benchmarks]]\n" ++
      "id = \"stack_nobuild\"\n" ++
      "command = \"/bin/echo ok\"\n" ++
      "build_cmd = false\n" ++
      "[[verify]]\n" ++
      "name = \"verify_a\"\n" ++
      "benchmarks = [\"stack_a\"]\n" ++
      s!"command = \"/bin/sh -c 'printf verify_a\\\\n >> {logFile}'\"\n" ++
      "[[verify]]\n" ++
      "name = \"verify_b\"\n" ++
      "benchmarks = [\"stack_b\"]\n" ++
      s!"command = \"/bin/sh -c 'printf verify_b\\\\n >> {logFile}'\"\n" ++
      "[[verify]]\n" ++
      "name = \"verify_global\"\n" ++
      s!"command = \"/bin/sh -c 'printf verify_global\\\\n >> {logFile}'\"\n")
    let _ ← runGitTest #["add", "."] polyRepo.toString
    let _ ← runGitTest #["commit", "-q", "-m", "poly"] polyRepo.toString
    IO.FS.writeFile (polyRepo / "shared_a.txt") "a\n"
    IO.FS.writeFile (polyRepo / "shared_b.txt") "b\n"
    -- Turn on a deterministic 2.0% speedup in WORKTREE (`98/100`):
    --   stack_a has layout_floor_percent = 3.0 -> PROVISIONAL_WIN (below 3% floor)
    --   stack_b has layout_floor_percent = 0.0 -> DOMINANT_WIN (0% floor)
    IO.FS.writeFile (polyRepo / "fast_mode.flag") "1\n"

    -- 4a. compare --bench stack_a: only build_a (with [vars] + canonical {harness_root}), only shared_a.txt,
    --     only verify_a + verify_global, creates warm slot, AND 2% win hits 3.0% layout floor -> PROVISIONAL_WIN
    let rPolyA ← execTimed #[melBin, "compare", "--bench", "stack_a", "--blocks", "8", "--min-win-blocks", "8", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let logA ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    let polyWt1 ← listWarmWorktreeCache polyRepo.toString
    let baseHasSharedB ← (worktreesDir polyRepo.toString / "base" / "shared_b.txt").pathExists
    let verdictA := (Lean.Json.parse rPolyA.stdout).toOption.bind fun j => (j.getObjValAs? String "verdict").toOption
    let polyAOk :=
      rPolyA.succeeded &&
      verdictA == some "PROVISIONAL_WIN" &&
      logA.contains "build_a:" && logA.contains "vtag:/" && !logA.contains "build_b:" &&
      logA.contains "verify_a" && logA.contains "verify_global" && !logA.contains "verify_b" &&
      !baseHasSharedB &&
      (polyWt1.toOption.map Array.size) == some 1

    -- 4b. compare --bench stack_b: only build_b, only shared_b.txt (shared_a cleaned), only verify_b + verify_global,
    --     AND 2% win with layout_floor_percent = 0.0 -> DOMINANT_WIN! CLI --layout-floor 5.0 overrides to PROVISIONAL_WIN!
    IO.FS.writeFile ⟨logFile⟩ ""
    let rPolyB ← execTimed #[melBin, "compare", "--bench", "stack_b", "--blocks", "8", "--min-win-blocks", "8", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let rPolyBFloorOv ← execTimed #[melBin, "compare", "--bench", "stack_b", "--blocks", "8", "--min-win-blocks", "8", "--layout-floor", "5.0", "--no-verify", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let logB ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    let baseHasSharedA ← (worktreesDir polyRepo.toString / "base" / "shared_a.txt").pathExists
    let verdictB := (Lean.Json.parse rPolyB.stdout).toOption.bind fun j => (j.getObjValAs? String "verdict").toOption
    let verdictBOv := (Lean.Json.parse rPolyBFloorOv.stdout).toOption.bind fun j => (j.getObjValAs? String "verdict").toOption
    let polyBOk :=
      rPolyB.succeeded && verdictB == some "DOMINANT_WIN" &&
      rPolyBFloorOv.succeeded && verdictBOv == some "PROVISIONAL_WIN" &&
      logB.contains "build_b:" && !logB.contains "build_a:" &&
      logB.contains "verify_b" && logB.contains "verify_global" && !logB.contains "verify_a" &&
      !baseHasSharedA

    -- 4c. compare --all -k stack_a_case: deferred verify expansion drops stack_b's verify gate (even if its tool is missing)
    --     AND probe E2E with --no-warm-worktrees / --warm-worktrees
    let altCfgMissingTool := (polyRepo / "alt_defer.toml").toString
    IO.FS.writeFile ⟨altCfgMissingTool⟩ (
      (← IO.FS.readFile ⟨polyCfg⟩) ++
      "[[verify]]\nname = \"missing_b_tool\"\nbenchmarks = [\"stack_b\"]\ncommand = \"no_such_tool_99999\"\n")
    IO.FS.writeFile ⟨logFile⟩ ""
    let rPolyAllK ← execTimed #[melBin, "compare", "--config", altCfgMissingTool, "--all", "-k", "stack_a_case", "--blocks", "4", "--min-win-blocks", "4", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let logAllK ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    -- Also test deferred verify fails closed when a {runtime} verify gate applies to surviving runtime-less stack_a!
    let altCfgRtVerify := (polyRepo / "alt_rt_verify.toml").toString
    IO.FS.writeFile ⟨altCfgRtVerify⟩ (
      (← IO.FS.readFile ⟨polyCfg⟩) ++
      "[[verify]]\nname = \"rt_needed\"\ncommand = \"{runtime} --version\"\n")
    let rPolyAllKRtFail ← execTimed #[melBin, "compare", "--config", altCfgRtVerify, "--all", "-k", "stack_a_case", "--blocks", "4", "--min-win-blocks", "4"]
      polyRepo.toString 30000 #[] extToolchainUnset
    -- Test --no-warm-worktrees does not create warm slot after clean, and --warm-worktrees overrides warm_worktrees = false
    let _ ← cleanWarmWorktreeCache polyRepo.toString
    let rProbeNoWarm ← execTimed #[melBin, "probe", "--bench", "stack_a", "--no-warm-worktrees", "--reps", "1", "--profiler", "none", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let wtAfterNoWarm ← listWarmWorktreeCache polyRepo.toString
    let altColdCfg := (polyRepo / "alt_cold.toml").toString
    IO.FS.writeFile ⟨altColdCfg⟩ ((← IO.FS.readFile ⟨polyCfg⟩).replace "warm_worktrees = true" "warm_worktrees = false")
    let rProbeForceWarm ← execTimed #[melBin, "probe", "--config", altColdCfg, "--bench", "stack_a", "--warm-worktrees", "--reps", "1", "--profiler", "none", "--json"]
      polyRepo.toString 30000 #[] extToolchainUnset
    let wtAfterForceWarm ← listWarmWorktreeCache polyRepo.toString
    let polyAllKOk :=
      rPolyAllK.succeeded &&
      logAllK.contains "verify_a" && logAllK.contains "verify_global" && !logAllK.contains "verify_b" &&
      rPolyAllKRtFail.exitCode == 1 && rPolyAllKRtFail.stderr.contains "{runtime}" &&
      rProbeNoWarm.succeeded && wtAfterNoWarm.toOption == some #[] &&
      rProbeForceWarm.succeeded && (wtAfterForceWarm.toOption.map Array.size) == some 1

    -- 4d. diagnose --build (--smoke, --list, --scale, canonical {harness_root}, fail-closed when build_cmd = false),
    --     per-benchmark owned_prefixes on --profile (with explicit builds), local runtime-pair scoped --verify, & conflicts
    IO.FS.writeFile ⟨logFile⟩ ""
    try IO.FS.removeFile (polyRepo / "out_a.txt") catch _ => pure ()
    let rDiagNoBuild ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--smoke"] polyRepo.toString 15000 #[] extToolchainUnset
    let rDiagBuildSmoke ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--build", "--smoke", "--json"] polyRepo.toString 15000 #[] extToolchainUnset
    let diagBuildLog ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    let diagHarnessAbs := diagBuildLog.contains s!"vtag:{polyRepo.toString}"
    try IO.FS.removeFile (polyRepo / "out_a.txt") catch _ => pure ()
    let rDiagBuildList ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--build", "--list", "--json"] polyRepo.toString 15000 #[] extToolchainUnset
    try IO.FS.removeFile (polyRepo / "out_a.txt") catch _ => pure ()
    let rDiagBuildScale ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--build", "--scale", "--reps", "1", "--json"] polyRepo.toString 20000 #[] extToolchainUnset
    let rDiagBuildDisabled ← execTimed #[melBin, "diagnose", "--bench", "stack_nobuild", "--build"] polyRepo.toString 10000 #[] extToolchainUnset
    let foldedPath := (dir / "poly.folded").toString
    IO.FS.writeFile ⟨foldedPath⟩ "stack_a_hot;leaf 70\nstack_b_hot;leaf 30\n"
    let rOwnA ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--build", "--reps", "1", "--profile", foldedPath, "--json"] polyRepo.toString 15000 #[] extToolchainUnset
    let rOwnB ← execTimed #[melBin, "diagnose", "--bench", "stack_b", "--build", "--reps", "1", "--profile", foldedPath, "--json"] polyRepo.toString 15000 #[] extToolchainUnset
    let rBuildProfConflict ← execTimed #[melBin, "diagnose", "--build", "--profile", foldedPath] polyRepo.toString 15000 #[] extToolchainUnset
    let rProfArgsConflict ← execTimed #[melBin, "diagnose", "--bench", "stack_a", "--profile", foldedPath, "--", "--extra-arg"] polyRepo.toString 15000 #[] extToolchainUnset
    let rWarmConflict ← execTimed #[melBin, "compare", "--warm-worktrees", "--no-warm-worktrees"] polyRepo.toString 10000 #[] extToolchainUnset
    let rWarmCmdConflict ← execTimed #[melBin, "probe", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo b", "--warm-worktrees"] polyRepo.toString 10000 #[] extToolchainUnset
    let rWarmRtConflict ← execTimed #[melBin, "compare", "--base-runtime", "/bin/sh", "--cand-runtime", "/bin/sh", "--warm-worktrees"] polyRepo.toString 10000 #[] extToolchainUnset
    let rWarmProfConflict ← execTimed #[melBin, "probe", "--profile-base", foldedPath, "--profile-cand", foldedPath, "--warm-worktrees"] polyRepo.toString 10000 #[] extToolchainUnset
    -- Local runtime-pair `--verify` with benchmark-scoped `[[verify]]`
    let rtPairCfg := (polyRepo / "rt_pair_scoped.toml").toString
    IO.FS.writeFile ⟨rtPairCfg⟩ (
      "build_cmd = false\n[objectives]\nrope_percent = 500\nmax_regression_percent = 500\n" ++
      "[[benchmarks]]\nid = \"rt_a\"\ncommand = \"{runtime} -c 'echo a'\"\n" ++
      "[[benchmarks]]\nid = \"rt_b\"\ncommand = \"{runtime} -c 'echo b'\"\n" ++
      s!"[[verify]]\nname = \"v_rt_a\"\nbenchmarks = [\"rt_a\"]\ncommand = \"/bin/sh -c 'printf v_rt_a\\\\n >> {logFile}'\"\n" ++
      s!"[[verify]]\nname = \"v_rt_b\"\nbenchmarks = [\"rt_b\"]\ncommand = \"/bin/sh -c 'printf v_rt_b\\\\n >> {logFile}'\"\n")
    IO.FS.writeFile ⟨logFile⟩ ""
    let rRtPairVerify ← execTimed #[melBin, "compare", "--config", rtPairCfg, "--bench", "rt_a", "--base-runtime", "/bin/sh", "--cand-runtime", "/bin/sh", "--blocks", "4", "--min-win-blocks", "4", "--verify", "--json"]
      polyRepo.toString 20000 #[] extToolchainUnset
    let logRtPair ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    let rtPairVerifyOk := rRtPairVerify.succeeded && logRtPair.contains "v_rt_a" && !logRtPair.contains "v_rt_b"
    let hasOwnedSym (r : ExecResult) (want avoid : String) : Bool :=
      r.succeeded && match Lean.Json.parse r.stdout with
        | .ok j =>
          match j.getObjVal? "owned_targets" with
          | .ok arr =>
            let s := arr.compress
            s.contains want && !s.contains avoid
          | .error _ => false
        | .error _ => false
    let ownAOk := hasOwnedSym rOwnA "stack_a_hot" "stack_b_hot"
    let ownBOk := hasOwnedSym rOwnB "stack_b_hot" "stack_a_hot"
    let diagBuildOk :=
      rDiagNoBuild.exitCode == 1 &&
      rDiagBuildSmoke.succeeded && rDiagBuildSmoke.stdout.contains "\"smoke\": true" && diagHarnessAbs &&
      rDiagBuildList.succeeded && rDiagBuildList.stdout.contains "stack_a_case" &&
      rDiagBuildScale.succeeded && rDiagBuildScale.stdout.contains "\"scale\": true" &&
      rDiagBuildDisabled.exitCode == 1 && rDiagBuildDisabled.stderr.contains "no build_cmd" &&
      ownAOk && ownBOk && rtPairVerifyOk &&
      rBuildProfConflict.exitCode == 1 && rProfArgsConflict.exitCode == 1 &&
      rWarmConflict.exitCode == 1 && rWarmCmdConflict.exitCode == 1 &&
      rWarmRtConflict.exitCode == 1 && rWarmProfConflict.exitCode == 1
    let polyOk := polyAOk && polyBOk && polyAllKOk && diagBuildOk
    if !polyOk then
      IO.eprintln s!"  poly_e2e fail: A={polyAOk}(v={verdictA}|{rPolyA.exitCode}|{rPolyA.stderr}|{logA}) B={polyBOk}(v={verdictB}|ov={verdictBOv}|{rPolyB.exitCode}|{logB}|hasA={baseHasSharedA}) allK={polyAllKOk}({rPolyAllK.exitCode}|rtFail={rPolyAllKRtFail.exitCode}|noW={rProbeNoWarm.exitCode}|fW={rProbeForceWarm.exitCode}) diag={diagBuildOk}(nb={rDiagNoBuild.exitCode} sm={rDiagBuildSmoke.exitCode}|abs={diagHarnessAbs} ls={rDiagBuildList.exitCode} sc={rDiagBuildScale.exitCode}|{rDiagBuildScale.stderr} dis={rDiagBuildDisabled.exitCode} oA={ownAOk} oB={ownBOk} rtV={rtPairVerifyOk} c1={rBuildProfConflict.exitCode} c2={rProfArgsConflict.exitCode} c3={rWarmConflict.exitCode} c4={rWarmCmdConflict.exitCode} c5={rWarmRtConflict.exitCode} c6={rWarmProfConflict.exitCode})"
    check "Polyglot monorepo E2E: per-benchmark build/share/owned/layout_floor verdicts, [vars]/{harness_root}, deferred scoped [[verify]], runtime-pair --verify, probe/warm flags & diagnose --build" polyOk

private def testExecGitRuntimeRegressions : IO Unit := do
  let pyBin := (← findInPath "python3").getD "python3"
  let melBin := (← IO.FS.realPath ⟨".lake/build/bin/mel"⟩).toString

  -- 1. rewriteClonedVenvShebangs: quotes, spaces, >125B, existing '''exec' styles, PEP 263 (\x0c, >512B),
  --    docstring+__future__, interpreter flags, /usr/bin/env, python3-config exclusion, zero hidden dotfiles
  IO.FS.withTempDir fun rawTmp => do
    let tmpAbs ← IO.FS.realPath rawTmp
    let liveVenv := tmpAbs / "live's venv"
    let wtVenv := tmpAbs / "wt's space dir 0123456789_0123456789_0123456789_0123456789_0123456789_0123456789_0123456789_0123456789_0123456789" / "venv"
    IO.FS.createDirAll (liveVenv / "bin")
    IO.FS.createDirAll (wtVenv / "bin")
    let liveReal ← IO.FS.realPath liveVenv
    let wtReal ← IO.FS.realPath wtVenv
    -- Provide a runnable python wrapper inside wtVenv/bin so rewritten scripts execute end-to-end
    let wtPy := wtReal / "bin" / "python"
    IO.FS.writeFile wtPy s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", wtPy.toString] "" 5000
    let liveSqBs := liveReal.toString.replace "'" "'\\''"
    let liveSqDq := liveReal.toString.replace "'" "'\"'\"'"
    let wtSqDq := wtReal.toString.replace "'" "'\"'\"'"
    let sLong := wtVenv / "bin" / "s_long_py"
    let sFlags := wtVenv / "bin" / "s_flags_py"
    let sEnv := wtVenv / "bin" / "s_env_py"
    let sTrampBs := wtVenv / "bin" / "s_tramp_bs"
    let sTrampDq := wtVenv / "bin" / "s_tramp_dq"
    let sTrampDouble := wtVenv / "bin" / "s_tramp_double"
    let sCoding := wtVenv / "bin" / "s_coding"
    let sCodingFf := wtVenv / "bin" / "s_coding_ff"
    let sCodingLong := wtVenv / "bin" / "s_coding_long"
    let sFuture := wtVenv / "bin" / "s_future"
    let sPyCfg := wtVenv / "bin" / "s_py3_config"
    let longPad := String.ofList (List.replicate 520 'x')
    let longCodingLine := s!"# {longPad} coding: utf-8"
    let futureOrig := s!"#!{liveReal}/bin/python\n\"\"\"Module doc.\"\"\"\nfrom __future__ import annotations\nprint('fut')\n"
    let pyCfgOrig := s!"#!{liveReal}/bin/python3-config\n# non-python tool\n"
    IO.FS.writeFile sLong s!"#!{liveReal}/bin/python\nimport sys\nprint('ARG0=' + sys.argv[0])\n"
    IO.FS.writeFile sFlags s!"#!{liveReal}/bin/python -O -W \"ignore::UserWarning\"\nimport sys\nprint(f'OPT=\{sys.flags.optimize}:\{sys.argv[0]}')\n"
    IO.FS.writeFile sEnv s!"#!/usr/bin/env {liveReal}/bin/python\nimport sys\nprint('ENV=' + sys.argv[0])\n"
    IO.FS.writeFile sTrampBs s!"#!/bin/sh\n'''exec' '{liveSqBs}/bin/python' \"$0\" \"$@\"\n' '''\nprint('bs')\n"
    IO.FS.writeFile sTrampDq s!"#!/bin/sh\n'''exec' '{liveSqDq}/bin/python' \"$0\" \"$@\"\n' '''\nprint('dq')\n"
    IO.FS.writeFile sTrampDouble s!"#!/bin/sh\n'''exec' \"{liveReal}/bin/python\" \"$0\" \"$@\"\n' '''\nprint('dbl')\n"
    IO.FS.writeFile sCoding s!"#!{liveReal}/bin/python\n# -*- coding: utf-8 -*-\nprint('utf8')\n"
    IO.FS.writeFile sCodingFf s!"#!{liveReal}/bin/python\n\x0c# coding: latin-1\nprint('ff')\n"
    IO.FS.writeFile sCodingLong s!"#!{liveReal}/bin/python\n{longCodingLine}\nprint('long')\n"
    IO.FS.writeFile sFuture futureOrig
    IO.FS.writeFile sPyCfg pyCfgOrig
    let allScripts := #[sLong, sFlags, sEnv, sTrampBs, sTrampDq, sTrampDouble, sCoding, sCodingFf, sCodingLong, sFuture, sPyCfg]
    let _ ← execTimed (#["/bin/chmod", "+x"] ++ allScripts.map System.FilePath.toString) "" 5000

    rewriteClonedVenvShebangs liveVenv liveReal wtVenv

    let binEntries ← (wtVenv / "bin").readDir
    let noDotfiles := !binEntries.any (·.fileName.startsWith ".")
    let expectedQuotedInterp := s!"'{wtSqDq}/bin/python'"
    let longTxt ← IO.FS.readFile sLong
    let flagsTxt ← IO.FS.readFile sFlags
    let envTxt ← IO.FS.readFile sEnv
    let trampBsTxt ← IO.FS.readFile sTrampBs
    let trampDqTxt ← IO.FS.readFile sTrampDq
    let trampDoubleTxt ← IO.FS.readFile sTrampDouble
    let codingTxt ← IO.FS.readFile sCoding
    let codingFfTxt ← IO.FS.readFile sCodingFf
    let codingLongTxt ← IO.FS.readFile sCodingLong
    let futureTxt ← IO.FS.readFile sFuture
    let pyCfgTxt ← IO.FS.readFile sPyCfg
    let rLong ← execTimed #[sLong.toString] "" 5000
    let rFlags ← execTimed #[sFlags.toString] "" 5000
    let rEnv ← execTimed #[sEnv.toString] "" 5000
    let rTrampBs ← execTimed #[sTrampBs.toString] "" 5000
    let rTrampDq ← execTimed #[sTrampDq.toString] "" 5000
    let rTrampDouble ← execTimed #[sTrampDouble.toString] "" 5000
    let codingLines := codingTxt.splitOn "\n"
    let codingFfLines := codingFfTxt.splitOn "\n"
    let codingLongLines := codingLongTxt.splitOn "\n"
    let shebangRegOk :=
      noDotfiles &&
      longTxt.startsWith s!"#!/bin/sh\n'''exec' {expectedQuotedInterp} \"$0\" \"$@\"\n' '''\n" &&
      rLong.succeeded && rLong.stdout.trimAscii.copy == s!"ARG0={sLong}" &&
      flagsTxt.contains s!"'''exec' {expectedQuotedInterp} '-O' '-W' 'ignore::UserWarning' \"$0\" \"$@\"" &&
      rFlags.succeeded && rFlags.stdout.trimAscii.copy == s!"OPT=1:{sFlags}" &&
      envTxt.startsWith s!"#!/bin/sh\n'''exec' {expectedQuotedInterp} \"$0\" \"$@\"\n' '''\n" &&
      rEnv.succeeded && rEnv.stdout.trimAscii.copy == s!"ENV={sEnv}" &&
      trampBsTxt.contains expectedQuotedInterp && !trampBsTxt.contains liveReal.toString &&
      rTrampBs.succeeded && rTrampBs.stdout.trimAscii.copy == "bs" &&
      trampDqTxt.contains expectedQuotedInterp && !trampDqTxt.contains liveReal.toString &&
      rTrampDq.succeeded && rTrampDq.stdout.trimAscii.copy == "dq" &&
      trampDoubleTxt.contains expectedQuotedInterp && !trampDoubleTxt.contains liveReal.toString &&
      rTrampDouble.succeeded && rTrampDouble.stdout.trimAscii.copy == "dbl" &&
      codingLines[0]? == some "#!/bin/sh" &&
      codingLines[1]? == some "# -*- coding: utf-8 -*-" &&
      (codingLines[2]?.map (·.startsWith s!"'''exec' {expectedQuotedInterp}") |>.getD false) &&
      codingFfLines[0]? == some "#!/bin/sh" &&
      codingFfLines[1]? == some "# coding: latin-1" &&
      (codingFfLines[2]?.map (·.startsWith s!"'''exec' {expectedQuotedInterp}") |>.getD false) &&
      (codingLongLines[1]?.map (·.startsWith s!"'''exec' {expectedQuotedInterp}") |>.getD false) &&
      codingLongTxt.contains longCodingLine &&
      futureTxt == futureOrig &&
      pyCfgTxt == pyCfgOrig
    check "rewriteClonedVenvShebangs handles quotes/spaces/>125B, existing '''exec' quoting styles, PEP 263 (\\x0c, >512B), docstring+__future__, flags, env, and python3-config with zero dotfiles"
      shebangRegOk

    -- 2. Warm worktree .warm_state.json fail-closed checks + @rel/path not scraped as build output
    let wtStateDir := tmpAbs / "warm_state_unit"
    IO.FS.createDirAll wtStateDir
    let validSt : WarmSlotState := {
      version := warmSlotStateVersion
      sharedPaths := #[".venv", "data/input"]
      submodules := #[("sub/mod", "0123456789abcdef0123456789abcdef01234567")]
      epochKey := "ep1"
      builds := #[{ taskKey := "t1", expectedExes := #["./bin/app"] }]
    }
    let writeOk := (← writeWarmSlotState wtStateDir "base" validSt).isOk
    let roundtripOk := (← readWarmSlotState wtStateDir "base") == some validSt
    let stateFile := wtStateDir / warmSlotStateFile "base"
    let slotInfo : WarmSlotBuildInfo := {
      wtDir := wtStateDir.toString, slotName := "base",
      sha := "0123456789abcdef0123456789abcdef01234567",
      shareFingerprint := "fp0",
      submoduleStamps := #[]
    }
    -- Corrupt JSON fails closed
    IO.FS.writeFile stateFile "{corrupt json"
    let corruptReadNone := (← readWarmSlotState wtStateDir "base").isNone
    let corruptWriteErr := !(← writeWarmBuildState slotInfo "ep2" #[]).isOk
    -- Missing file fails closed
    IO.FS.removeFile stateFile
    let missingReadNone := (← readWarmSlotState wtStateDir "base").isNone
    let missingWriteErr := !(← writeWarmBuildState slotInfo "ep2" #[]).isOk
    -- Wrong schema version fails closed
    IO.FS.writeFile stateFile "{\"version\":99,\"shared_paths\":[],\"submodules\":[],\"epoch_key\":\"\",\"builds\":[]}\n"
    let badVerNone := (← readWarmSlotState wtStateDir "base").isNone
    -- Invalid shared_paths (.., .git) fail closed
    let mut badSharedAllNone := true
    for badSp in #["../escape", "a/../../b", ".git", "foo/.git/bar", "a\\b"] do
      let payload := Lean.Json.mkObj [
        ("version", Lean.toJson warmSlotStateVersion),
        ("shared_paths", Lean.Json.arr #[Lean.Json.str badSp]),
        ("submodules", Lean.Json.arr #[]),
        ("epoch_key", Lean.Json.str ""),
        ("builds", Lean.Json.arr #[])
      ]
      IO.FS.writeFile stateFile (payload.compress ++ "\n")
      if (← readWarmSlotState wtStateDir "base").isSome then
        badSharedAllNone := false
    -- Symlinked .base.warm_state.json fails closed without touching target
    let symTarget := tmpAbs / "warm_sym_target.txt"
    IO.FS.writeFile symTarget "precious\n"
    IO.FS.removeFile stateFile
    let _ ← execTimed #["ln", "-s", "--", symTarget.toString, stateFile.toString] "" 5000
    let symReadNone := (← readWarmSlotState wtStateDir "base").isNone
    let symWriteErr := !(← writeWarmSlotState wtStateDir "base" validSt).isOk
    let symTargetIntact := (← IO.FS.readFile symTarget) == "precious\n"
    -- Real warm worktree repo with symlinked .base.warm_state.json fails closed on withGitRefPair
    let symWarmRepo := tmpAbs / "sym_warm_repo"
    initTempGitRepo symWarmRepo
    IO.FS.writeFile (symWarmRepo / "a.txt") "v1\n"
    let _ ← runGitIn symWarmRepo.toString #["add", "."]
    let _ ← runGitIn symWarmRepo.toString #["commit", "-q", "-m", "v1"]
    IO.FS.createDirAll (worktreesDir symWarmRepo.toString)
    let repoSymState := worktreesDir symWarmRepo.toString / warmSlotStateFile "base"
    let _ ← execTimed #["ln", "-s", "--", symTarget.toString, repoSymState.toString] "" 5000
    let symPairErr := !(← withGitRefPair "HEAD" "WORKTREE" symWarmRepo.toString
      (fun _ => pure (.ok true)) (warmWorktrees := true)).isOk
    let symTargetStillIntact := (← IO.FS.readFile symTarget) == "precious\n"
    -- `@rel/path` arg on benchmark command is NOT scraped as expected build output
    let atCfg : Config := { buildCmd := some "make" }
    let cellAtPy : CompareCell := {
      benchId? := some "b_py", runtime? := none, runtimeExe? := none,
      argv := #["python3", "run.py", "@rel/args.txt"], isJit := false,
      buildCmd? := some "make"
    }
    let cellAtBin : CompareCell := {
      benchId? := some "b_bin", runtime? := none, runtimeExe? := none,
      argv := #["./bin/runner", "@rel/args.txt", "data/in.txt"], isJit := false,
      buildCmd? := some "make"
    }
    let atTasksOk :=
      (match resolveBuildTasks atCfg #[cellAtPy] false false with
       | .ok #[t] => t.expectedExes.isEmpty
       | _        => false) &&
      (match resolveBuildTasks atCfg #[cellAtBin] false false with
       | .ok #[t] => t.expectedExes == #["./bin/runner"]
       | _        => false)
    check "Warm worktree .warm_state.json fails closed on corrupt/missing/wrong-version/invalid-shared_paths/symlink and @rel/path args are never scraped as build outputs"
      (writeOk && roundtripOk && corruptReadNone && corruptWriteErr && missingReadNone && missingWriteErr &&
       badVerNone && badSharedAllNone && symReadNone && symWriteErr && symTargetIntact &&
       symPairErr && symTargetStillIntact && atTasksOk)

    -- 3. Structured deferred UV templates (no sentinel strings, literal "{runtime}" not re-expanded,
    --    CompareCell.appendArgs preserved, deferred [[verify]] with {runtime} only in env)
    let uvCfgToml :=
      "build_cmd = false\n" ++
      "[vars]\n" ++
      "lit_rt = \"{runtime}\"\n" ++
      "[runtimes.py314]\n" ++
      "python = \"3.14\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"def_uv\"\n" ++
      "command = \"{runtime} run.py --var {lit_rt} --in {input}\"\n" ++
      "scales = [\"{runtime}\"]\n" ++
      "runtimes = [\"py314\"]\n" ++
      "[[verify]]\n" ++
      "name = \"env_only_rt\"\n" ++
      "command = \"/bin/sh -c 'echo ok'\"\n" ++
      "env = { MY_PY = \"{runtime}\", LIT = \"{lit_rt}\" }\n"
    let deferUvOk ← match ← parseTomlString uvCfgToml "defer_uv.toml" with
      | .error _ => pure false
      | .ok cfg0 =>
        match ← cfg0.expandPlaceholders tmpAbs.toString with
        | .error _ => pure false
        | .ok cfg =>
          match cfg.benchmarks.head? with
          | none => pure false
          | some b =>
            match ← expandBenchmarkCells cfg b none none tmpAbs.toString true (deferUvProvision := true) with
            | .error _ => pure false
            | .ok cells =>
              match cells[0]? with
              | none => pure false
              | some c0 =>
                let noSentinel :=
                  !c0.argv.any (·.contains "__MEL_UV_DEFERRED__") &&
                  !(c0.argvTemplate?.any fun tpl =>
                    tpl.rawTokens.any (·.contains "__MEL_UV_DEFERRED__") ||
                    tpl.bindings.any (fun (_, v) => v.contains "__MEL_UV_DEFERRED__"))
                let c1 := c0.appendArgs #["--suite-arg", "hello"]
                let matCellOk :=
                  c0.runtimeExe?.isNone && c0.uvSpec?.isSome && c0.argvTemplate?.isSome && noSentinel &&
                  match c1.argvTemplate?.bind fun tpl => (tpl.materialize "/opt/uv/bin/python").toOption with
                  | some argv =>
                    argv == #["/opt/uv/bin/python", "run.py", "--var", "{runtime}", "--in", "{runtime}",
                              "--suite-arg", "hello"]
                  | none => false
                let matVerifyOk ← match ← expandVerifyGates cfg #[c1] tmpAbs.toString false with
                  | .error _ => pure false
                  | .ok gates =>
                    match gates[0]? with
                    | none => pure false
                    | some g =>
                      let preOk := g.runtimeExe?.isNone && g.uvSpec?.isSome && g.template?.isSome
                      match g.materializeWithExe "/opt/uv/bin/python" with
                      | .ok gMat =>
                        pure (preOk &&
                              gMat.runtimeExe? == some "/opt/uv/bin/python" &&
                              gMat.argv == #["/bin/sh", "-c", "echo ok"] &&
                              gMat.env.contains ("MY_PY", "/opt/uv/bin/python") &&
                              gMat.env.contains ("LIT", "{runtime}"))
                      | .error _ => pure false
                pure (matCellOk && matVerifyOk)
    check "Structured deferred UV templates omit sentinel strings, preserve literal '{runtime}' vars/inputs and appendArgs, and materialize env-only [[verify]] gates"
      deferUvOk

    -- 4. Runtime.hasPythonShebang comprehensive coverage
    let shDir := tmpAbs / "shebang_probe"
    IO.FS.createDirAll shDir
    let mkShebangFile (name : String) (bytes : ByteArray) : IO String := do
      let p := shDir / name
      IO.FS.writeBinFile p bytes
      let _ ← execTimed #["/bin/chmod", "+x", p.toString] "" 5000
      return p.toString
    let fDirect ← mkShebangFile "direct_py" "#!/usr/bin/python3\nprint(1)\n".toUTF8
    let fEnvSQ ← mkShebangFile "env_s_dq" "#!/usr/bin/env -S \"FOO=1 python3 -u\"\nprint(1)\n".toUTF8
    let fEnvSSpace ← mkShebangFile "env_s_sp" "#!/usr/bin/env -S '/path/with space/bin/python3' -u\nprint(1)\n".toUTF8
    let fEnvU ← mkShebangFile "env_u" "#!/usr/bin/env -u FOO python3\nprint(1)\n".toUTF8
    let fEnvDash ← mkShebangFile "env_dash" "#!/usr/bin/env - python3\nprint(1)\n".toUTF8
    let longSeg := String.ofList (List.replicate 260 'a')
    let fLongTramp ← mkShebangFile "long_tramp" s!"#!/bin/sh\n'''exec' '/opt/{longSeg}/bin/python3' \"$0\" \"$@\"\n' '''\nprint(1)\n".toUTF8
    let _ ← mkShebangFile "rel_custom_py" "#!/usr/bin/env python3\nprint(1)\n".toUTF8
    let fNulBin ← mkShebangFile "nul_bin" ("#!/usr/bin/python3".toUTF8 ++ ByteArray.mk #[0x00, 0x01, 0x02, 0x0a])
    let fPyCfg ← mkShebangFile "py3_cfg" "#!/usr/bin/python3-config\necho no\n".toUTF8
    let fEnvPyCfg ← mkShebangFile "env_py3_cfg" "#!/usr/bin/env python3-config\necho no\n".toUTF8
    let fPypyCfg ← mkShebangFile "pypy3_cfg" "#!/usr/bin/pypy3-config\necho no\n".toUTF8
    let fPlainSh ← mkShebangFile "plain_sh" "#!/bin/sh\necho hi\n".toUTF8
    let hasPyOk :=
      (← hasPythonShebang #[fDirect]) &&
      (← hasPythonShebang #[fEnvSQ]) &&
      (← hasPythonShebang #[fEnvSSpace]) &&
      (← hasPythonShebang #[fEnvU]) &&
      (← hasPythonShebang #[fEnvDash]) &&
      (← hasPythonShebang #[fLongTramp]) &&
      (← hasPythonShebang #["./rel_custom_py"] shDir.toString) &&
      !(← hasPythonShebang #[fNulBin]) &&
      !(← hasPythonShebang #[fPyCfg]) &&
      !(← hasPythonShebang #[fEnvPyCfg]) &&
      !(← hasPythonShebang #[fPypyCfg]) &&
      !(← hasPythonShebang #[fPlainSh])
    check "Runtime.hasPythonShebang detects direct/env(-S,-u,-)/long '''exec'/cwd scripts and rejects NUL binaries, *-config tools, and plain /bin/sh"
      hasPyOk

    -- 5. Store.captureGitSnapshotMeta: empty dir, non-git dir, detached HEAD, dirty worktree,
    --    and poisoned GIT_DIR / GIT_WORK_TREE pointing at another repo
    let emptyDir := tmpAbs / "meta_empty"
    let nonGitDir := tmpAbs / "meta_nongit"
    let targetRepo := tmpAbs / "meta_target"
    let poisonRepo := tmpAbs / "meta_poison"
    IO.FS.createDirAll emptyDir
    IO.FS.createDirAll nonGitDir
    IO.FS.writeFile (nonGitDir / "plain.txt") "not a repo\n"
    initTempGitRepo targetRepo
    IO.FS.writeFile (targetRepo / "a.txt") "v1\n"
    let _ ← runGitIn targetRepo.toString #["add", "."]
    let _ ← runGitIn targetRepo.toString #["commit", "-q", "-m", "t1"]
    let targetSha ← runGitIn targetRepo.toString #["rev-parse", "HEAD"]
    initTempGitRepo poisonRepo
    IO.FS.writeFile (poisonRepo / "p.txt") "p1\n"
    let _ ← runGitIn poisonRepo.toString #["add", "."]
    let _ ← runGitIn poisonRepo.toString #["commit", "-q", "-m", "p1"]
    let poisonSha ← runGitIn poisonRepo.toString #["rev-parse", "HEAD"]

    let metaEmpty ← captureGitSnapshotMeta emptyDir.toString
    let metaNonGit ← captureGitSnapshotMeta nonGitDir.toString
    let metaClean ← captureGitSnapshotMeta targetRepo.toString
    let _ ← runGitIn targetRepo.toString #["checkout", "-q", "--detach", "HEAD"]
    let metaDetached ← captureGitSnapshotMeta targetRepo.toString
    -- Dirty poison repo, keep target clean, run mel diagnose --save under poisoned GIT_DIR/GIT_WORK_TREE
    IO.FS.writeFile (poisonRepo / "p.txt") "p1_dirty\n"
    let poisonEnv : Array (String × String) := #[
      ("GIT_DIR", (poisonRepo / ".git").toString),
      ("GIT_WORK_TREE", poisonRepo.toString)
    ]
    let rPoisonClean ← execClean #[melBin, "diagnose", "--cmd", "/bin/echo ok", "--reps", "1",
      "--profiler", "none", "--save", "poison_clean", "--overwrite", "--json"]
      targetRepo.toString 30000 poisonEnv
    let cleanSnapRaw ← if rPoisonClean.succeeded then
        IO.FS.readFile (targetRepo / ".melpomene" / "baselines" / "poison_clean.json")
      else pure ""
    let cleanSnapOk := match parseSavedBaseline cleanSnapRaw with
      | .ok s => s.gitSha? == some targetSha && s.gitSha? != some poisonSha && s.gitDirty? == some false
      | .error _ => false
    -- Dirty target repo, clean poison repo, verify both direct captureGitSnapshotMeta and poisoned CLI save
    IO.FS.writeFile (targetRepo / "a.txt") "v1_dirty\n"
    IO.FS.writeFile (poisonRepo / "p.txt") "p1\n"
    let metaDirty ← captureGitSnapshotMeta targetRepo.toString
    let rPoisonDirty ← execClean #[melBin, "diagnose", "--cmd", "/bin/echo ok", "--reps", "1",
      "--profiler", "none", "--save", "poison_dirty", "--overwrite", "--json"]
      targetRepo.toString 30000 poisonEnv
    let dirtySnapRaw ← if rPoisonDirty.succeeded then
        IO.FS.readFile (targetRepo / ".melpomene" / "baselines" / "poison_dirty.json")
      else pure ""
    let dirtySnapOk := match parseSavedBaseline dirtySnapRaw with
      | .ok s => s.gitSha? == some targetSha && s.gitSha? != some poisonSha && s.gitDirty? == some true
      | .error _ => false
    check "Store.captureGitSnapshotMeta handles empty/non-git/detached/dirty dirs and ignores poisoned GIT_DIR/GIT_WORK_TREE"
      (metaEmpty == (none, none) &&
       metaNonGit == (none, none) &&
       metaClean == (some targetSha, some false) &&
       metaDetached == (some targetSha, some false) &&
       metaDirty == (some targetSha, some true) &&
       rPoisonClean.succeeded && cleanSnapOk &&
       rPoisonDirty.succeeded && dirtySnapOk)

def runExecTests : IO Unit := do
  testExec
  testGit
  testPolyglotAndWarmWorktrees
  testExecGitRuntimeRegressions

end Test.Exec
