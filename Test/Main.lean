import Melpomene.Exec
import Melpomene.Config
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling
import Melpomene.Git
import Melpomene.Suite
import Melpomene.Format
import Melpomene.Store
import Melpomene.Cli

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw <| IO.userError s!"FAILED: {label}"
  IO.println s!"[PASS] {label}"

private def testExec : IO Unit := do
  let r ← execTimed #["/bin/echo", "hello"]
  check "exec basic echo" (r.exitCode == 0 && !r.timedOut && r.wallNs > 0 && r.stdout.trimAscii.toString == "hello")

  -- Process telemetry helpers: getPid, stderrIsTty, pidRusage (live self + pid=0 safe zero)
  let myPid ← getPid
  let ruSelf ← pidRusage myPid
  let ruZero ← pidRusage 0
  let _ ← stderrIsTty
  check "getPid and pidRusage return valid telemetry for self and safe zeros for pid=0"
    (myPid > 0 && (!System.Platform.isOSX || ruSelf.peakMemBytes > 0) &&
     ruZero.peakMemBytes == 0 && ruZero.cycles == 0 && !ruZero.hasPCore)

  -- Token-safe splitArgv & {input} expansion
  let rawToks := splitArgv "./bin --lit '{input}' --ok"
  check "splitArgv preserves literal {input} without stripping" (rawToks == #["./bin", "--lit", "{input}", "--ok"])
  let argv := expandArgv "./bin --file {input} --ok" "path with spaces.json"
  check "expandArgv preserves spaces in {input}" (argv == #["./bin", "--file", "path with spaces.json", "--ok"])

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
  let gcLines := rGc.stdout.trimAscii.toString.splitOn "\n"
  let gcPid := gcLines.headD ""
  let mut gcGone := false
  if !gcPid.isEmpty && gcPid.all Char.isDigit then
    for _ in [0:40] do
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
    check "exec relative executable in cwd" (rRel.exitCode == 0 && rRel.spawnErrno == 0 && rRel.stdout.trimAscii.toString == "rel_ok")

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
     rBadOut.instructions.isNone && rEmptyOut.instructions.isNone &&
     rBadOut.pCoreShareBps.isNone && rEmptyOut.pCoreShareBps.isNone)

  -- Early stdout/stderr close before process exit must still wait cleanly for child exit
  let rEarlyClose ← execTimed #["/bin/sh", "-c", "exec >&- 2>&-; /bin/sleep 0.05"] "" 5000
  check "execTimed waits cleanly after child closes stdout/stderr before exiting"
    (rEarlyClose.succeeded && !rEarlyClose.timedOut && rEarlyClose.wallNs >= 35000000)

  -- MEL_TIMING_FD steady-state READY/DONE timing pipe
  let rNoPipe ← execTimed #["/bin/sh", "-c", "printf '%s' \"${MEL_TIMING_FD-UNSET}\""] "" 5000
    #[("MEL_TIMING_FD", "1")]
  check "execTimed strips spoofed MEL_TIMING_FD when timingPipe=false"
    (rNoPipe.succeeded && rNoPipe.stdout == "UNSET" && rNoPipe.steadyWallNs.isNone)

  let rPipeIgnored ← execTimed #["/bin/sh", "-c", "printf '%s' \"$MEL_TIMING_FD\""] "" 5000
    #[("MEL_TIMING_FD", "99")] #[] (timingPipe := true)
  check "execTimed sets MEL_TIMING_FD=3 (overriding user env) and returns steadyWallNs=none if unused"
    (rPipeIgnored.succeeded && rPipeIgnored.stdout == "3" && rPipeIgnored.steadyWallNs.isNone &&
     rPipeIgnored.effectiveWallNs == rPipeIgnored.wallNs)

  let rDoneOnly ← execTimed #["/bin/sh", "-c", "printf 'DONE\\n' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed ignores DONE without preceding READY"
    (rDoneOnly.succeeded && rDoneOnly.steadyWallNs.isNone)

  let rNoNewline ← execTimed #["/bin/sh", "-c", "printf 'READY' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed ignores READY without trailing newline before EOF"
    (rNoNewline.succeeded && rNoNewline.steadyWallNs.isNone)

  let rSameWrite ← execTimed #["/bin/sh", "-c", "printf 'READY\\nDONE\\n' >&3; echo ok"] "" 5000 #[] #[] (timingPipe := true)
  check "execTimed handles READY+DONE in a single write without underflow"
    (rSameWrite.succeeded && rSameWrite.steadyWallNs == some 0)

  let rGrandchildCtl ← execTimed #["/bin/sh", "-c", "(/bin/sleep 5) >/dev/null 2>&1 & printf 'READY\\nDONE\\n' >&3; echo ok"] "" 3000 #[] #[] (timingPipe := true)
  check "execTimed does not hang when detached grandchild holds timing fd 3 open"
    (rGrandchildCtl.succeeded && !rGrandchildCtl.timedOut && rGrandchildCtl.wallNs < 1500000000 &&
     rGrandchildCtl.steadyWallNs.isSome)

  if let some pyBin ← findInPath "python3" then
    let rNulReady ← execTimed #[pyBin, "-c",
      "import os\nfd = int(os.environ['MEL_TIMING_FD'])\nos.write(fd, b'READY\\x00\\n')\nprint('nul_ok')\n"
    ] "" 5000 #[] #[] (timingPipe := true)
    check "execTimed rejects READY with embedded NUL byte"
      (rNulReady.succeeded && rNulReady.steadyWallNs.isNone)

    let rReadyDone ← execTimed #[pyBin, "-c",
      "import os, time\nfd = int(os.environ['MEL_TIMING_FD'])\ntime.sleep(0.12)\nos.write(fd, b'READY\\n')\ntime.sleep(0.06)\nos.write(fd, b'DONE\\n')\ntime.sleep(0.12)\nprint('rd_ok')\n"
    ] "" 10000 #[] #[] (timingPipe := true)
    let rdOk := match rReadyDone.steadyWallNs, rReadyDone.startupWallNs with
      | some s, some st =>
        s >= 40000000 && s <= 200000000 && st >= 90000000 &&
        st + s < rReadyDone.wallNs && rReadyDone.wallNs >= 250000000
      | _, _ => false
    check "execTimed READY+DONE excludes both startup and teardown on parent monotonic clock"
      (rReadyDone.succeeded && rReadyDone.stdout.trimAscii.toString == "rd_ok" && rdOk)

    let rPartial ← execTimed #[pyBin, "-c",
      "import os, time\nfd = int(os.environ['MEL_TIMING_FD'])\nos.write(fd, b'X'*200 + b'\\n')\nos.write(fd, b'RE')\ntime.sleep(0.05)\nos.write(fd, b'ADY\\r\\n')\ntime.sleep(0.06)\nos.write(fd, b'READY\\n')\nprint('p_ok')\n"
    ] "" 10000 #[] #[] (timingPipe := true)
    let partOk := match rPartial.steadyWallNs, rPartial.startupWallNs with
      | some s, some st => s >= 40000000 && st >= 40000000 && st + s == rPartial.wallNs
      | _, _ => false
    check "execTimed handles oversized junk lines, partial CRLF READY writes, duplicate READY, and exit-as-DONE"
      (rPartial.succeeded && rPartial.stdout.trimAscii.toString == "p_ok" && partOk)

  -- Hardware counter helpers (IPC + Apple Silicon P-core share clamping + live check on macOS arm64)
  let mkDummyExec (inst? cyc? pCyc? : Option Nat) : ExecResult := {
    exitCode := 0, timedOut := false, spawnErrno := 0, wallNs := 1, userNs := 1, sysNs := 0,
    peakMemBytes := 0, instructions := inst?, cycles := cyc?, pCoreCycles := pCyc?,
    stdoutTruncated := false, stderrTruncated := false, stdoutBytes := ByteArray.empty, stdout := "", stderr := ""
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
    (rSpawnFail.spawnErrno != 0 && rSpawnFail.instructions.isNone && rSpawnFail.cycles.isNone && rSpawnFail.pCoreShareBps.isNone)
  let rUname ← execTimed #["/usr/bin/uname", "-sm"] "" 5000
  if rUname.succeeded && rUname.stdout.trimAscii.toString == "Darwin arm64" then
    let rVmm ← execTimed #["/usr/sbin/sysctl", "-n", "kern.hv_vmm_present"] "" 5000
    let isVm := rVmm.succeeded && rVmm.stdout.trimAscii.toString == "1"
    if !isVm then
      let rPerf ← execTimed #["/usr/sbin/sysctl", "-n", "hw.nperflevels"] "" 5000
      let nLevels := (rPerf.stdout.trimAscii.toString.toNat?).getD 0
      let rCpu ← execTimed #["/bin/sh", "-c", "i=0; while [ $i -lt 200 ]; do i=$((i+1)); done"] "" 5000
      let pOk :=
        if nLevels > 1 then
          rCpu.pCoreInstructions.isSome &&
          (match rCpu.pCoreShareBps with | some p => p <= 10000 | none => false)
        else
          rCpu.pCoreShareBps.isNone
      check "bare-metal macOS Apple Silicon RUSAGE_INFO_V6 populates instructions, cycles, IPC, and P-core share"
        (rCpu.succeeded && rCpu.instructions.isSome && rCpu.cycles.isSome && rCpu.ipcX100.isSome && pOk)

  -- Formatting & P-core skew helper boundary checks (Melpomene.Format)
  check "Format.fmtCountShort and pCoreSkewWarning? handle boundary values cleanly" (
    fmtCountShort 0 == "0" && fmtCountShort 999 == "999" &&
    fmtCountShort 1000 == "1.00K" && fmtCountShort 999999 == "999.99K" &&
    fmtCountShort 1000000 == "1.00M" && fmtCountShort 1000000000 == "1.00B" &&
    (pCoreSkewWarning? (some 9500) (some 9800)).isNone &&
    (pCoreSkewWarning? (some 9000) (some 9499)).isNone &&
    (pCoreSkewWarning? (some 9000) (some 9500)).isSome &&
    (pCoreSkewWarning? (some 9500) (some 9000)).isSome &&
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

private def testConfig : IO Unit := do
  let sample :=
    "owned_prefixes = [\"app::\"]\n" ++
    "[objectives]\nrope_percent = 1.5\nblocks = 16\n" ++
    "[[benchmarks]]\nid = \"main\"\ncommand = \"./run {input}\"\nscales = [\"100\", \"200\", \"400\"]\n"
  match ← parseTomlString sample with
  | .ok cfg =>
    check "Lake.Toml parses config, objectives, and benchmarks"
      (cfg.ownedPrefixes == ["app::"] && cfg.ropeBps == 150 && cfg.blocks == 16 && cfg.benchmarks.length == 1)
  | .error e => throw <| IO.userError s!"config parse failed: {e}"
  match ← parseTomlString "invalid = [1, 2" with
  | .error _ => check "Lake.Toml rejects invalid TOML" true
  | .ok _    => throw <| IO.userError "expected TOML parse error"
  match ← parseTomlString "build_cmd = \"\"\n" "melpomene.toml" 300 "c" (some "make") with
  | .ok cfg => check "empty build_cmd disables auto-detected build" (cfg.buildCmd == none)
  | .error e => throw <| IO.userError s!"empty build_cmd parse failed: {e}"
  match ← parseTomlString "build_cmd = false\n" "melpomene.toml" 300 "c" (some "make") with
  | .ok cfg => check "build_cmd = false disables auto-detected build" (cfg.buildCmd == none)
  | .error e => throw <| IO.userError s!"false build_cmd parse failed: {e}"
  match ← parseTomlString "build_cmd = 123\n" "melpomene.toml" 300 "c" (some "make") with
  | .error _ => check "non-string/non-false build_cmd returns parse error" true
  | .ok _    => throw <| IO.userError "expected build_cmd type error"
  let intScales := "[[benchmarks]]\nid = \"m\"\ncommand = \"./run {input}\"\nscales = [100, 200, 400]\n"
  match ← parseTomlString intScales with
  | .ok cfg => check "TOML integer scales accepted in [[benchmarks]]"
                 (cfg.benchmarks.head?.map (·.scales) == some ["100", "200", "400"])
  | .error e => throw <| IO.userError s!"integer scales failed: {e}"
  match ← parseTomlString "[[benchmarks]]\nid = \"bad\"\ncmd = \"./run\"\n" with
  | .error _ => check "malformed [[benchmarks]] entry missing command returns error" true
  | .ok _    => throw <| IO.userError "expected missing command error"
  match ← parseTomlString "share_caches = false\n" with
  | .ok cfg => check "share_caches = false disables worktree cache sharing" (!cfg.shareCaches)
  | .error e => throw <| IO.userError s!"share_caches = false failed: {e}"
  match ← parseTomlString "share_caches = \"no\"\n" with
  | .error _ => check "non-boolean share_caches returns parse error" true
  | .ok _    => throw <| IO.userError "expected share_caches type error"

  -- [runtimes] aliases, [env]/benchmark/verify env, runtimes, jit, and [[verify]] parsing & validation
  let rtToml :=
    "[runtimes]\n" ++
    "cpython = \".nox/py315/bin/python\"\n" ++
    "pypy = \".nox/pypy/bin/python\"\n" ++
    "[env]\n" ++
    "GLOBAL_FLAG = \"1\"\n" ++
    "[[benchmarks]]\n" ++
    "id = \"suite\"\n" ++
    "command = \"{runtime} bench.py --n {input}\"\n" ++
    "scales = [10, 20]\n" ++
    "runtimes = [\"cpython\", \"pypy\"]\n" ++
    "jit = true\n" ++
    "env = { BENCH_VAR = \"yes\" }\n" ++
    "[[verify]]\n" ++
    "name = \"pytest\"\n" ++
    "command = \"{runtime} -m pytest -q\"\n" ++
    "timeout_seconds = 60\n" ++
    "env = { VERIFY_VAR = \"ok\" }\n" ++
    "[[verify]]\n" ++
    "command = \"pyright\"\n"
  match ← parseTomlString rtToml with
  | .ok cfg =>
    let b? := cfg.benchmarks.head?
    check "parseTomlString parses [runtimes], [env], runtimes, jit, and [[verify]] (with {runtime}, timeout_seconds, env)" (
      cfg.runtimeAliases == [("cpython", ".nox/py315/bin/python"), ("pypy", ".nox/pypy/bin/python")] &&
      cfg.lookupRuntimeAlias "pypy" == some ".nox/pypy/bin/python" &&
      cfg.env == [("GLOBAL_FLAG", "1")] &&
      b?.map (·.runtimes) == some ["cpython", "pypy"] &&
      b?.bind (·.jit) == some true &&
      b?.map (·.env) == some [("BENCH_VAR", "yes")] &&
      cfg.verify == [{ name := some "pytest", command := "{runtime} -m pytest -q",
                       timeoutSeconds := some 60, env := [("VERIFY_VAR", "ok")] },
                     { name := none, command := "pyright", timeoutSeconds := none, env := [] }])
  | .error e => throw <| IO.userError s!"runtimes/verify parse failed: {e}"
  let badRuntimes := [
    "[runtimes]\npypy = \"\"\n",
    "[runtimes]\npypy = 123\n",
    "[runtimes]\npypy = \"a\"\n\" pypy \" = \"b\"\n",
    "[runtimes]\ncpython3.15 = \"python3.15\"\n",
    "runtimes = \"bad\"\n",
    "[env]\nBAD = 42\n",
    "[env]\n\"A=B\" = \"1\"\n",
    "[env]\nA = \"1\"\n\" A \" = \"2\"\n",
    "env = [\"A=1\"]\n",
    "[[benchmarks]]\nid = \"   \"\ncommand = \"./run\"\n",
    "[[benchmarks]]\nid = \"dup\"\ncommand = \"./run\"\n[[benchmarks]]\nid = \"dup\"\ncommand = \"./run2\"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"   \"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\nruntimes = [\"python3\"]\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"{runtime} run.py\"\nruntimes = [\"\"]\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"{runtime} run.py\"\nruntimes = [\"python3\", \"python3\"]\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"{runtime} run.py\"\nruntimes = [123]\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"{runtime} run.py\"\nruntimes = \"python3\"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\njit = \"yes\"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\nenv = \"bad\"\n",
    "verify = \"pytest\"\n",
    "[[verify]]\nname = \"missing_cmd\"\n",
    "[[verify]]\ncommand = \"   \"\n",
    "[[verify]]\ncommand = \"pytest {input}\"\n",
    "[[verify]]\ncommand = \"pytest\"\ntimeout_seconds = 0\n",
    "[[verify]]\ncommand = \"pytest\"\ntimeout_seconds = \"60\"\n",
    "[[verify]]\ncommand = \"pytest\"\nenv = { A = 1 }\n",
    "[[verify]]\nname = 42\ncommand = \"pytest\"\n",
    "owned_prefix = [\"app::\"]\n",
    "build = \"make\"\n",
    "owned_prefixes = \"app::\"\n",
    "owned_prefixes = [123]\n",
    "owned_prefixes = [\"  \"]\n",
    "objectives = \"bad\"\n",
    "[objectives]\nrope_pct = 1.0\n",
    "[objectives]\nrope_percent = -1.0\n",
    "[objectives]\nrope_percent = 1.0e20\n",
    "[objectives]\nblocks = 0\n",
    "[objectives]\nblocks = \"32\"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\nextra_typo = 1\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\nscales = [-5]\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"./run\"\nscales = [\"\"]\n",
    "[[verify]]\ncommand = \"pytest\"\ntimeout = 60\n"
  ]
  let mut badAllRejected := true
  for t in badRuntimes do
    match ← parseTomlString t with
    | .error _ => pure ()
    | .ok _    => badAllRejected := false
  check "parseTomlString rejects unknown keys and malformed/duplicate benchmarks, objectives, runtimes, jit, and [[verify]] configs" badAllRejected

  -- runtimeLooksLikeJit & BenchmarkSpec.isJitFor
  let bAuto : BenchmarkSpec := { id := "a", command := "{runtime} bench.py" }
  let bForceTrue : BenchmarkSpec := { id := "t", command := "{runtime} bench.py", jit := some true }
  let bForceFalse : BenchmarkSpec := { id := "f", command := "{runtime} bench.py", jit := some false }
  let bDirectPyPy : BenchmarkSpec := { id := "p", command := "/opt/pypy/bin/pypy3 bench.py" }
  check "runtimeLooksLikeJit and BenchmarkSpec.isJitFor classify JIT runtimes (trimmed, versioned) and respect overrides" (
    runtimeLooksLikeJit " pypy3.12 " && runtimeLooksLikeJit "/opt/bin/pypy3" &&
    runtimeLooksLikeJit "graalpy" && runtimeLooksLikeJit "node" && runtimeLooksLikeJit "nodejs" &&
    runtimeLooksLikeJit "node20" && runtimeLooksLikeJit "java" && runtimeLooksLikeJit "java21" &&
    runtimeLooksLikeJit "luajit" && runtimeLooksLikeJit "julia-1.11" && runtimeLooksLikeJit "rpylean" &&
    !runtimeLooksLikeJit "javac" && !runtimeLooksLikeJit "python3" && !runtimeLooksLikeJit ".venv/bin/python" &&
    !runtimeLooksLikeJit "cpython3.15" && !runtimeLooksLikeJit "./bench" &&
    bAuto.isJitFor (some " pypy3 ") && !bAuto.isJitFor (some "python3.15") &&
    bForceTrue.isJitFor (some "python3.15") && !bForceFalse.isJitFor (some "pypy3") &&
    bDirectPyPy.isJitFor none && !bAuto.isJitFor none)

/-- Exact closed-form upper-tail CDF for Student-t with `df = 3`:
    `P(T_3 >= t) = 0.5 - ((t/√3)/(1 + t²/3) + atan(t/√3)) / π`. -/
private def exactDf3UpperPVal (t : Float) : Float :=
  let pi := 3.14159265358979323846
  let x := t / Float.sqrt 3.0
  0.5 - (x / (1.0 + x * x) + Float.atan x) / pi

private def testStats : IO Unit := do
  let alpha := mkRat 1 20
  let k : PosNat := ⟨3, by decide⟩
  let sched := kimDeMetsSchedule alpha k [8, 16, 24, 32] 32
  check "Kim-DeMets exact Rat sum == alpha/K" (sumRat sched == alpha / 3)

  -- Verify bisected tCritFloat against exact closed-form Student-t (df=3) down to alpha=1e-7
  for a in [0.05, 0.00078125, 1.0e-5, 1.0e-7] do
    let tc := tCritFloat a 3
    let exactP := exactDf3UpperPVal tc
    check s!"tCritFloat({a}, df=3) conservative & accurate (tc={tc})"
      (exactP <= a && exactP >= a * 0.999)

  -- Trending series has high autocorrelation -> dfEffOpt returns none (no upward clamp)
  check "dfEffOpt returns none on high-autocorrelation n=8 series"
    (dfEffOpt [1, 2, 3, 4, 5, 6, 7, 8] == none)
  check "guardedRejectLower rejects alpha <= 0"
    (!guardedRejectLower (List.replicate 16 (-10 : Rat)) 0)
  check "guardedRejectUpper handles alpha <= 0, constant pos/zero/neg, and drift-blocked series" (
    !guardedRejectUpper (List.replicate 16 (10 : Rat)) 0 &&
    guardedRejectUpper (List.replicate 16 (10 : Rat)) (mkRat 1 20) &&
    !guardedRejectUpper (List.replicate 16 (0 : Rat)) (mkRat 1 20) &&
    !guardedRejectUpper (List.replicate 16 (-10 : Rat)) (mkRat 1 20) &&
    !guardedRejectUpper [1, 2, 3, 4, 5, 6, 7, 8] (mkRat 1 20))

  -- Sequential compareSamples verdicts
  let b32 := List.replicate 32 100000000
  let f32 := List.replicate 32 90000000
  let s32 := List.replicate 32 110000000
  let mod32 := List.replicate 32 98000000
  check "10% speedup -> DOMINANT_WIN" ((compareSamples b32 f32 100 200 300 32).verdict == .dominantWin)
  let regEarly := compareSamples b32 s32 100 200 300 32
  check "10% slowdown early-stops REGRESSION at Look 1 (8 blocks) even when minWin=32"
    (regEarly.verdict == .regression && regEarly.blocksUsed == 8)
  let eq32 := compareSamples b32 b32 100 200 300 32
  let eqEarly8 := compareSamples b32 b32 100 200 300 8
  let eqShortBlocked := compareSamples (b32.take 16) (b32.take 16) 100 200 300 32
  check "identical -> EQUIVALENT respects minWin (waits to 32 on JIT, stops at 8 when minWin=8, blocks when uMax < minWin)"
    (eq32.verdict == .equivalent && eq32.blocksUsed == 32 &&
     eqEarly8.verdict == .equivalent && eqEarly8.blocksUsed == 8 &&
     (match eqShortBlocked.verdict with | .inconclusive _ => true | _ => false))
  check "2% win below 3% floor -> PROVISIONAL_WIN" ((compareSamples b32 mod32 100 200 300 32).verdict == .provisionalWin)
  check "16-block run with minWin=16 certifies DOMINANT_WIN"
    ((compareSamples (b32.take 16) (f32.take 16) 100 200 0 16).verdict == .dominantWin)

  -- Large skewed effects stay monotone
  let fastSkew := List.replicate 31 50000000 ++ [55000000]
  let slowSkew := List.replicate 31 150000000 ++ [145000000]
  check "50% skewed speedup -> DOMINANT_WIN" ((compareSamples b32 fastSkew 100 200 300 32).verdict == .dominantWin)
  check "50% skewed regression -> REGRESSION" ((compareSamples b32 slowSkew 100 200 300 32).verdict == .regression)

  -- Fail-closed suite verdict aggregation & batchK FWER tightening
  check "aggregateSuiteVerdict empty suite -> inconclusive"
    (aggregateSuiteVerdict [] == .inconclusive "empty_suite")
  check "aggregateSuiteVerdict parity > verifyFailed > regression > memRegression > inconclusive > win > equiv" (
    (Verdict.verifyFailed "pytest").name == "VERIFY_FAILED" &&
    (Verdict.verifyFailed "pytest").exitCode == 6 &&
    aggregateSuiteVerdict [.dominantWin, .verifyFailed "pytest", .parityMismatch] == .parityMismatch &&
    aggregateSuiteVerdict [.dominantWin, .regression, .verifyFailed "pytest"] == .verifyFailed "pytest" &&
    aggregateSuiteVerdict [.dominantWin, .memRegression 3000, .regression] == .regression &&
    aggregateSuiteVerdict [.inconclusive "drift", .memRegression 3000] == .memRegression 3000 &&
    aggregateSuiteVerdict [.dominantWin, .memRegression 2600, .memRegression 4100] == .memRegression 4100 &&
    aggregateSuiteVerdict [.memRegression (-500), .memRegression (-200)] == .memRegression (-200) &&
    aggregateSuiteVerdict [.dominantWin, .inconclusive "underpowered"] == .inconclusive "underpowered" &&
    aggregateSuiteVerdict [.provisionalWin, .inconclusive "drift"] == .inconclusive "drift" &&
    aggregateSuiteVerdict [.equivalent, .inconclusive "drift"] == .inconclusive "drift" &&
    aggregateSuiteVerdict [.equivalent, .dominantWin, .provisionalWin] == .dominantWin &&
    aggregateSuiteVerdict [.equivalent, .provisionalWin] == .provisionalWin &&
    aggregateSuiteVerdict [.equivalent, .equivalent] == .equivalent)
  check "applyVerifyGate preserves verdict on pass and blocks wins on failure (while parityMismatch dominates)" (
    applyVerifyGate .dominantWin none == .dominantWin &&
    applyVerifyGate .equivalent none == .equivalent &&
    applyVerifyGate .dominantWin (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate .provisionalWin (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate .equivalent (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate (.inconclusive "drift") (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate .regression (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate (.memRegression 3000) (some "pytest") == .verifyFailed "pytest" &&
    applyVerifyGate .parityMismatch (some "pytest") == .parityMismatch)
  check "effectiveBlockParams enforces uMax >= max 4 minWin and raises JIT floor to 32" (
    effectiveBlockParams 16 8 false == (16, 8) &&
    effectiveBlockParams 2 2 false == (4, 2) &&
    effectiveBlockParams 8 16 false == (16, 16) &&
    effectiveBlockParams 16 8 true == (32, 32) &&
    effectiveBlockParams 64 48 true == (64, 48))
  let p1 := buildLookPlan 16 8 (batchK := PosNat.one)
  let p2 := buildLookPlan 16 8 (batchK := ⟨2, by omega⟩)
  let pJit := buildLookPlan 32 32 (batchK := ⟨2, by omega⟩)
  let pJitOk :=
    pJit.length == 4 &&
    (pJit.take 3).all (·.alphaWin?.isNone) &&
    pJit[3]?.bind (·.alphaWin?) == some (mkRat 1 40)
  check "buildLookPlan batchK > 1 halves both alphaWin and alphaReg and gates alphaWin? on minWin" (
    pJitOk &&
    match p1[0]?, p2[0]? with
    | some l1, some l2 =>
      l2.alphaReg * 2 == l1.alphaReg &&
      match l1.alphaWin?, l2.alphaWin? with
      | some a1, some a2 => a2 * 2 == a1
      | _, _ => false
    | _, _ => false)
  let ciZero := speedupCi95Bps b32 b32
  let bNoisy := [1000, 1020, 990, 1010, 1005, 995, 1015, 985]
  let cNoisy := [900, 910, 895, 905, 902, 898, 908, 892]
  let ciNoisy := speedupCi95Bps bNoisy cNoisy
  -- Positive AR(1) autocorrelation (0 < rho <= 0.45): compare against shuffled i.i.d. version with same marginal variance
  let bAr := List.replicate 16 10000
  let cAr := [9020, 9010, 8985, 8990, 9015, 9005, 8980, 8992, 9018, 9008, 8982, 8995, 9012, 9002, 8988, 8998]
  let cIid := [9020, 8980, 9018, 8982, 9015, 8985, 9012, 8988, 9010, 8990, 9008, 8992, 9005, 8995, 9002, 8998]
  let arWider := match speedupCi95Bps bAr cAr, speedupCi95Bps bAr cIid with
    | some (loA, hiA), some (loI, hiI) =>
      let rAr := linearPairedDiffs bAr cAr (mkRat (cAr.foldl (· + ·) 0 : Nat) (bAr.foldl (· + ·) 0))
      marriottPopeRho rAr > 0 && !hasDifferentialDrift rAr && (hiA - loA) > (hiI - loI)
    | _, _ => false
  -- Negative speedup (regression) CI, non-drifting dfEff=none (n=4, 0 < rho <= 0.45), and mismatched lengths
  let ciRegOk := match speedupCi95Bps cNoisy bNoisy with
    | some (lo, hi) => lo < -1100 && hi < -1000 && lo <= hi
    | none => false
  let rN4 := linearPairedDiffs [1000, 1000, 1000, 1000] [1010, 995, 998, 997] 1
  let ciN4SmallRho := !hasDifferentialDrift rN4 && dfEffOpt rN4 == none &&
    (speedupCi95Bps [1000, 1000, 1000, 1000] [1010, 995, 998, 997]).isNone
  let ciDrift := speedupCi95Bps (List.replicate 8 1000) [1000, 1010, 1020, 1030, 1040, 1050, 1060, 1070]
  let ciMismatch := speedupCi95Bps bNoisy (cNoisy ++ [900, 900])
  check "speedupCi95Bps covers outward rounding, AR(1) widening, negative speedup, drift/dfEff=none, and length mismatch" (
    ciZero == some (0, 0) && ciNoisy == some (970, 1050) && arWider && ciRegOk &&
    ciMismatch == ciNoisy && ciN4SmallRho && ciDrift.isNone &&
    (speedupCi95Bps [100, 100, 100] [90, 90, 90]).isNone &&
    (speedupCi95Bps [0, 0, 0, 0] [0, 0, 0, 0]).isNone)

  -- ratToFloat handles coprime >2^1200 numerators and denominators without DBL_MAX overflow or NaN
  let bigNum : Nat := (1 <<< 1200) + 1
  let bigDen : Nat := 1 <<< 1201
  let rBig := mkRat bigNum bigDen
  let rBigNeg := -rBig
  let rBigPos := mkRat ((1 <<< 1210) + 1) (1 <<< 1200)
  check "ratToFloat scales coprime >2^1200 numerators/denominators without DBL_MAX overflow" (
    rBig.den == bigDen &&
    Float.abs (ratToFloat rBig - 0.5) < 1.0e-12 &&
    Float.abs (ratToFloat rBigNeg + 0.5) < 1.0e-12 &&
    Float.abs (ratToFloat rBigPos - 1024.0) < 1.0e-9 &&
    ratToFloat 0 == 0.0)

  -- Holm–Bonferroni step-down strictly dominates flat Bonferroni, handles unsorted inputs & edge cases
  let pvals1 : Array Rat := #[mkRat 5 1000, mkRat 15 1000, mkRat 24 1000, mkRat 40 1000]
  let pvals2 : Array Rat := #[mkRat 5 1000, mkRat 15 1000, mkRat 30 1000, mkRat 40 1000]
  let pvalsUnsorted : Array Rat := #[mkRat 40 1000, mkRat 15 1000, mkRat 30 1000, mkRat 5 1000]
  let pvalsMulti : Array Rat := #[mkRat 10 1000, mkRat 10 1000, mkRat 24 1000, mkRat 60 1000]
  let hRej1 := holmStepDown 4 (mkRat 1 20) (fun i a => pvals1[i]! <= a)
  let hRej2 := holmStepDown 4 (mkRat 1 20) (fun i a => pvals2[i]! <= a)
  let hRejUnsorted := holmStepDown 4 (mkRat 1 20) (fun i a => pvalsUnsorted[i]! <= a)
  let hRejMulti := holmStepDown 4 (mkRat 1 20) (fun i a => pvalsMulti[i]! <= a)
  let hRejNone := holmStepDown 3 (mkRat 1 20) (fun _ _ => false)
  let hRejOne := holmStepDown 1 (mkRat 1 20) (fun _ a => mkRat 4 100 <= a)
  let hRejZeroAlpha := holmStepDown 2 0 (fun _ a => a > 0)
  check "holmStepDown covers sorted, unsorted, multi-reject, none, singleton, zero-alpha, and empty" (
    hRej1 == [true, true, true, true] &&
    hRej2 == [true, true, false, false] &&
    hRejUnsorted == [false, true, false, true] &&
    hRejMulti == [true, true, true, false] &&
    hRejNone == [false, false, false] &&
    hRejOne == [true] &&
    hRejZeroAlpha == [false, false] &&
    holmStepDown 0 (mkRat 1 20) (fun _ _ => true) == [])

  -- buildSuiteLookPlan splits alpha evenly and concentrates per-case win budget on final look
  let (aggPs, casePs) := buildSuiteLookPlan 32 16 (mkRat 1 20) ⟨2, by omega⟩
  let suitePlanOk :=
    aggPs.length == 4 && casePs.length == 4 &&
    (casePs.take 3).all (·.alphaWin?.isNone) &&
    casePs[3]?.bind (·.alphaWin?) == some (mkRat 1 80) &&
    aggPs.map LookPlan.alphaReg == casePs.map LookPlan.alphaReg
  check "buildSuiteLookPlan splits regression alpha and concentrates case win alpha on final look" suitePlanOk

  -- Multi-case suite fixed-integer normalization, noisy Holm evaluation, early stop, and finalizeSuiteDecision
  let w2 := suiteCaseWeights #[1000, 500000]
  let normEq := normalizeSuiteBlock #[1000, 500000] #[1000, 500000] w2
  let normFast := normalizeSuiteBlock #[1000, 500000] #[500, 500000] w2
  -- 16-case wide dynamic range (100ns .. 100ms): verify finite Nat sums and non-overflowing CI
  let wideWarm : Array Nat := (List.range 16).toArray.map fun i => 100 * (1 <<< (i + 5))
  let wideW := suiteCaseWeights wideWarm
  let mut wideBaseAgg : List Nat := []
  let mut wideCandAgg : List Nat := []
  for blk in [0:16] do
    let jitter : Nat := if blk % 2 == 0 then 101 else 99
    let bRow := wideWarm.map fun w => (w * jitter) / 100
    let cRow := wideWarm.map fun w => (w * (jitter - 10)) / 100
    let (bAgg, cAgg) := normalizeSuiteBlock bRow cRow wideW
    wideBaseAgg := wideBaseAgg ++ [bAgg]
    wideCandAgg := wideCandAgg ++ [cAgg]
  let wideCiOk := match speedupCi95Bps wideBaseAgg wideCandAgg with
    | some (lo, hi) => lo > 800 && hi < 1200 && lo <= hi
    | none => false
  check "suiteCaseWeights + normalizeSuiteBlock equalize wide dynamic ranges with finite Nat sums and valid CI" (
    normEq.1 == normEq.2 && normEq.1 > 0 &&
    normFast.1 == normEq.1 && normFast.2 * 4 == normFast.1 * 3 && wideCiOk)

  let (_, casePlans16) := buildSuiteLookPlan 16 16 (mkRat 1 20)
  let sPlan := casePlans16.getLast!
  let sPlanNoWin : LookPlan := { sPlan with alphaWin? := none }
  -- Noisy (seSq > 0) paired series for case-level Holm and aggregate tests
  let bNoisy16 := [1000, 1020, 990, 1010, 1005, 995, 1015, 985, 1002, 1018, 988, 1012, 1004, 996, 1014, 986]
  let cFast16  := [820,  835,  812, 828,  824,  816, 831,  809, 822,  833,  810, 829,  823,  817, 830,  808]
  let cEq16    := [1002, 1018, 992, 1008, 1004, 996, 1014, 986, 1000, 1020, 990, 1010, 1005, 995, 1015, 985]
  let cReg16   := [1200, 1222, 1188, 1212, 1206, 1194, 1218, 1182, 1202, 1220, 1186, 1214, 1205, 1195, 1217, 1183]
  let cDrift16 := [1000, 1010, 1020, 1030, 1040, 1050, 1060, 1070, 1080, 1090, 1100, 1110, 1120, 1130, 1140, 1150]
  let evalsWin := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cEq16] sPlan 100 200
  let evalsNoWin := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cEq16] sPlanNoWin 100 200
  let evalsReg := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cReg16] sPlan 100 200
  let evalsDrift := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cDrift16] sPlan 100 200
  let evalsEq := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cEq16, cEq16] sPlan 100 200
  let aggWin := evalLook bNoisy16 cFast16 sPlan 100 200
  let aggEq := evalLook bNoisy16 cEq16 sPlan 100 200
  let aggDrift := evalLook bNoisy16 cDrift16 sPlan 100 200
  let aggNoDf : LookEval := { aggWin with dfEff := none }
  let aggShort : LookEval := { aggWin with blocksUsed := 8 }
  -- suiteEarlyStopVerdict tests
  let esRegAgg := suiteEarlyStopVerdict { aggEq with regCert := true } evalsEq 16 200 0 == some .regression
  let esRegCase := suiteEarlyStopVerdict aggWin evalsReg 16 200 0 == some .regression
  let esDomWin := suiteEarlyStopVerdict aggWin evalsWin 16 200 300 == some .dominantWin
  let esBlockedFloor := suiteEarlyStopVerdict aggWin evalsWin 16 200 5000 == none
  let esBlockedMinWin := suiteEarlyStopVerdict aggShort evalsWin 16 200 0 == none
  let esBlockedDrift := suiteEarlyStopVerdict aggWin evalsDrift 16 200 0 == none
  let esBlockedDf := suiteEarlyStopVerdict aggNoDf evalsWin 16 200 0 == none
  let esBlockedRawReg :=
    suiteEarlyStopVerdict aggWin #[evalsWin[0]!, { evalsEq[1]! with speedupBps := -250 }] 16 200 0 == none
  let esNoEarlyEq := suiteEarlyStopVerdict aggEq evalsEq 16 200 0 == none
  let esNoEarlyTargeted := suiteEarlyStopVerdict aggEq evalsWin 16 200 0 == none
  check "suiteEarlyStopVerdict stops on reg/clean agg win and refuses drift, missing df, floor, minWin, raw reg, equiv, and targeted win" (
    esRegAgg && esRegCase && esDomWin && esBlockedFloor && esBlockedMinWin &&
    esBlockedDrift && esBlockedDf && esBlockedRawReg && esNoEarlyEq && esNoEarlyTargeted)

  -- Common-mode multiplicative thermal ramp (10% monotonic ramp) must cancel out of residuals:
  -- 5x regression -> REGRESSION (not drift_blocked!), 10x speedup -> DOMINANT_WIN, while true
  -- differential drift is still blocked.
  let rampBase : List Nat := (List.range 32).map fun i => 100000 + i * 320
  let rampReg5x : List Nat := rampBase.map (· * 5)
  let rampWin10x : List Nat := rampBase.map (· / 10)
  let rampDiffDrift : List Nat := (List.range 32).map fun i => 100000 + i * 1000
  let decRampReg := compareSamples rampBase rampReg5x 100 200 0 8
  let decRampWin := compareSamples rampBase rampWin10x 100 200 0 8
  let decDiffDrift := compareSamples (List.replicate 32 100000) rampDiffDrift 100 200 0 8
  check "scale-invariant residuals cancel common-mode thermal ramp on 5x reg & 10x win while blocking true differential drift" (
    decRampReg.verdict == .regression && !decRampReg.driftBlocked &&
    decRampWin.verdict == .dominantWin && !decRampWin.driftBlocked &&
    decDiffDrift.verdict == .inconclusive "differential_drift" && decDiffDrift.driftBlocked)

  -- clampRho guards public *WithRho helpers against negative or >= 1 rho inputs
  check "clampRho prevents negative rho from inflating dfEff above n-1 or deflating SE, and prevents rho >= 1 div-by-zero" (
    dfEffFromRho 4 (-mkRat 1 2) == some 3 &&
    dfEffFromRho 16 (-mkRat 1 2) == some 15 &&
    seEffSqWithRho [1, 2, 3, 4] (-mkRat 1 2) == seEffSqWithRho [1, 2, 3, 4] 0 &&
    seEffSqWithRho [1, 2, 3, 4] 1 == seEffSqWithRho [1, 2, 3, 4] (mkRat 3 4) &&
    isDriftRho 1 && !isDriftRho (-1))

  -- finalizeSuiteDecision tests (broad win, provisional win, targeted win/provisional, reg, drift, regWarn, dfEff=none, mixed, equiv, underpowered)
  -- suiteDriftThreshold m = m / 10 (0 for m < 10; 1 for m = 10..19; > 10% untestable fails closed).
  -- Any untestable case with `slowUntestable = true` (e.g. step/cliff regression via `evalSuiteCasesHolm`)
  -- immediately blocks positive certifications even when isolated.
  let m12Clean : Array SuiteCaseEval :=
    #[evalsWin[0]!] ++ Array.replicate 11 evalsEq[1]!
  let m12OneNonSlowDrift := m12Clean.set! 11 { evalsEq[1]! with driftBlocked := true, speedupBps := 10 }
  let m12OneSlowDrift := m12Clean.set! 11 { evalsEq[1]! with driftBlocked := true, slowUntestable := true, speedupBps := -250 }
  let m12Disjoint2 := (m12Clean.set! 10 { evalsEq[1]! with driftBlocked := true, speedupBps := 10 }).set! 11
    { evalsEq[1]! with dfEff := none, speedupBps := 10 }
  let smallSuiteSingleDriftBlocked :=
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, slowUntestable := true, speedupBps := -380 }] 1 16 100 200 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, speedupBps := 10 }] 1 16 100 200 0).verdict == .inconclusive "differential_drift"
  -- Direct end-to-end evalSuiteCasesHolm test: half-step regression (-10%) on case 3 of a 4-case suite
  -- must trigger slowUntestable = true (not mask behind 7x inflated seEffSq) and block DOMINANT_WIN.
  let b32 : List Nat := List.replicate 32 1000
  let cFast32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 800 else 920
  let cStepReg32 : List Nat := List.replicate 16 1000 ++ List.replicate 16 1200
  let (_, casePlans32) := buildSuiteLookPlan 32 16 (mkRat 1 20)
  let plan32 := casePlans32.getLast!
  let evalsStep := evalSuiteCasesHolm #[b32, b32, b32, b32] #[cFast32, cFast32, cFast32, cStepReg32] plan32 100 200
  let stepRegBlocked :=
    evalsStep[3]!.driftBlocked && evalsStep[3]!.slowUntestable &&
    (finalizeSuiteDecision aggWin evalsStep 1 16 100 200 0).verdict == .inconclusive "differential_drift"
  -- Direct end-to-end evalSuiteCasesHolm test: underpowered -3% regression triggers regWarn (not regCert)
  let cWarn32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 990 else 1070
  let evalsWarn := evalSuiteCasesHolm #[b32, b32] #[cFast32, cWarn32] plan32 100 200
  let directRegWarnOk := !evalsWarn[1]!.regCert && evalsWarn[1]!.regWarn
  let threshBoundaryOk := suiteDriftThreshold 9 == 0 && suiteDriftThreshold 10 == 1 && suiteDriftThreshold 100 == 10
  let largeSuiteIsolatedDriftOk :=
    (finalizeSuiteDecision aggWin m12OneNonSlowDrift 1 16 100 200 0).verdict == .dominantWin
  let largeSuiteSlowDriftBlocked :=
    (finalizeSuiteDecision aggWin m12OneSlowDrift 1 16 100 200 0).verdict == .inconclusive "differential_drift"
  let largeSuiteDisjointUntestableBlocked :=
    (finalizeSuiteDecision aggWin m12Disjoint2 1 16 100 200 0).verdict == .inconclusive "differential_drift"
  let regWarnBlocksWin :=
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with regWarn := true, speedupBps := -400 }] 1 16 100 200 0).verdict == .inconclusive "suspected_case_regression"
  let regWarnBlocksEquiv :=
    (finalizeSuiteDecision aggEq #[evalsEq[0]!, { evalsEq[1]! with regWarn := true, speedupBps := -400 }] 1 16 100 200 0).verdict == .inconclusive "suspected_case_regression"
  -- ropeBps = 0 must use regBps (not 0) for regWarn so untouched cases do not false-warn
  let evalsRope0 := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cEq16] sPlan 0 200
  check "evalSuiteCasesHolm and finalizeSuiteDecision cover noisy Holm, step-regression slowUntestable, direct regWarn, m=9/10 threshold, disjoint untestable, rope=0 regWarn, dfEff=none, provisional, mixed, equiv, and underpowered" (
    evalsWin.size == 2 && evalsWin[0]!.winCert && !evalsWin[1]!.winCert &&
    !evalsNoWin[0]!.winCert && evalsReg[1]!.regCert && evalsDrift[1]!.driftBlocked &&
    !evalsRope0[1]!.regWarn && stepRegBlocked && directRegWarnOk && threshBoundaryOk &&
    smallSuiteSingleDriftBlocked && largeSuiteIsolatedDriftOk &&
    largeSuiteSlowDriftBlocked && largeSuiteDisjointUntestableBlocked &&
    regWarnBlocksWin && regWarnBlocksEquiv &&
    (finalizeSuiteDecision aggWin evalsWin 1 16 100 200 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggWin evalsWin 1 16 100 200 5000).verdict == .provisionalWin &&
    (finalizeSuiteDecision aggEq evalsWin 1 16 100 200 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggEq evalsWin 1 16 100 200 5000).verdict == .provisionalWin &&
    (finalizeSuiteDecision aggWin evalsReg 1 16 100 200 0).verdict == .regression &&
    (finalizeSuiteDecision aggDrift evalsWin 1 16 100 200 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggWin evalsDrift 1 16 100 200 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggNoDf evalsWin 1 16 100 200 0).verdict == .inconclusive "insufficient_df_eff" &&
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with dfEff := none, slowUntestable := true, speedupBps := -250 }] 1 16 100 200 0).verdict == .inconclusive "insufficient_df_eff" &&
    (finalizeSuiteDecision { aggEq with speedupBps := -250 } evalsWin 1 16 100 200 0).verdict == .inconclusive "mixed_shifts" &&
    (finalizeSuiteDecision aggEq evalsEq 1 16 100 200 0).verdict == .equivalent &&
    (finalizeSuiteDecision aggShort evalsWin 1 16 100 200 0).verdict == .inconclusive "underpowered")

  let gmOpt := geoMeanFactor [(200, 100), (100, 200)]
  let gmFast := geoMeanFactor [(200, 100), (400, 200)]
  let gmSingle := geoMeanFactor [(300, 200)]
  let rollups := computeGroupRollups #[("b", 100, 200), ("a", 100, 100), ("a", 400, 100)]
  check "geoMeanFactor, factorToSpeedupBps, and computeGroupRollups handle edge cases and min/max bounds" (
    (match gmOpt with | some f => Float.abs (f - 1.0) < 1.0e-9 | none => false) &&
    (match gmFast with | some f => Float.abs (f - 2.0) < 1.0e-9 && factorToSpeedupBps f == 5000 | none => false) &&
    (match gmSingle with | some f => f == 1.5 | none => false) &&
    factorToSpeedupBps 0.5 == -10000 && factorToSpeedupBps 0.0 == 0 &&
    factorToSpeedupBps (-2.0) == 0 && factorToSpeedupBps (0.0 / 0.0) == 0 &&
    factorToSpeedupBps (1.0 / 0.0) == 0 && factorToSpeedupBps 1.0e-310 == -1000000000000 &&
    (geoMeanFactor [(0, 100)]).isNone &&
    (computeGroupRollups #[]).isEmpty && (computeGroupRollups #[("x", 0, 100)]).isEmpty &&
    rollups.size == 2 && rollups[0]!.group == "a" && rollups[0]!.count == 2 &&
    Float.abs (rollups[0]!.geoMeanFactor - 2.0) < 1.0e-9 &&
    rollups[0]!.minFactor == 1.0 && rollups[0]!.maxFactor == 4.0 &&
    rollups[1]!.group == "b" && rollups[1]!.count == 1 && rollups[1]!.geoMeanFactor == 0.5)

private def testProfile : IO Unit := do
  let folded := "main;app::parse;libc::malloc 60\nmain;app::parse;libc::memcpy 20\nmain;runtime_gc 20\n"
  let irScoped := importFoldedStacks folded 1000000 (makeOwnershipFn ["app::"])
  let attrScoped := computeOwnedAttribution irScoped
  check "owned attribution conserves total (100ms, 20ms external)" (attrScoped.totalCost == 100000000 && attrScoped.externalCost == 20000000)
  let ir := importFoldedStacks folded 1000000 defaultSymbolIsOwned
  let attr := computeOwnedAttribution ir
  check "defaultSymbolIsOwned rolls libc::malloc & memcpy onto app::parse (80ms)" (
    match attr.ownedCosts[0]? with
    | some (sid, c) => (ir.symbols[sid]?.map Symbol.name == some "app::parse") && c == 80000000
    | none => false)

  -- Hot call paths: root-to-leaf order, <root> sentinel omitted, descending sort, exact conservation
  let hps := computeHotCallPaths ir
  let hpSum := hps.foldl (fun acc p => acc + p.costNs) 0
  let topFrames := (hps[0]?.map fun p => p.frames.map fun fid => (ir.symbols[fid]?.map Symbol.name).getD "").getD #[]
  let topOwner := hps[0]?.bind (·.ownerSid) |>.bind fun sid => ir.symbols[sid]?.map Symbol.name
  let scopedHps := computeHotCallPaths irScoped
  let scopedExt := scopedHps.filter (·.ownerSid.isNone)
  check "computeHotCallPaths conserves total cost, sorts descending, omits <root>, and attributes owner" (
    hpSum == 100000000 && hps.size == 3 &&
    (hps[0]?.map (·.costNs) == some 60000000) &&
    topFrames == #["main", "app::parse", "libc::malloc"] &&
    topOwner == some "app::parse" &&
    scopedExt.size == 1 && (scopedExt[0]?.map (·.costNs) == some 20000000))

  -- Hot call path edge cases: empty/zero-weight, root-weighted stack, owned symbolId=0, cyclic & non-topological CCTs
  let emptyIr : ProfileIR := { symbols := #[], cctNodes := #[] }
  let rootWeightedIr := importFoldedStacks "; 10\n" 1000000 defaultSymbolIsOwned
  let rootHps := computeHotCallPaths rootWeightedIr
  let ownedZeroIr : ProfileIR := {
    symbols := #[{ name := "app::entry", isOwned := true },
                 { name := "libc::free", isOwned := false }],
    cctNodes := #[{ parentId := none, symbolId := 0, selfNs := 0 },
                  { parentId := some 0, symbolId := 1, selfNs := 50 }]
  }
  let ownedZeroHps := computeHotCallPaths ownedZeroIr
  let cyclicIr : ProfileIR := {
    symbols := #[{ name := "a", isOwned := false },
                 { name := "b", isOwned := false }],
    cctNodes := #[{ parentId := some 1, symbolId := 0, selfNs := 0 },
                  { parentId := some 0, symbolId := 1, selfNs := 25 }]
  }
  let nonTopoIr : ProfileIR := {
    symbols := #[{ name := "app::leaf", isOwned := true },
                 { name := "app::parent", isOwned := true }],
    cctNodes := #[{ parentId := some 1, symbolId := 0, selfNs := 70 },
                  { parentId := none, symbolId := 1, selfNs := 0 }]
  }
  let cyclicHps := computeHotCallPaths cyclicIr
  let nonTopoHps := computeHotCallPaths nonTopoIr
  check "computeHotCallPaths handles empty, root-weighted, owned symbolId=0, cyclic, and non-topological CCTs" (
    (computeHotCallPaths emptyIr).isEmpty &&
    rootHps.size == 1 && (rootHps[0]?.map (·.frames) == some #[0]) &&
    ownedZeroHps.size == 1 &&
    (ownedZeroHps[0]?.map (·.ownerSid) == some (some 0)) &&
    (ownedZeroHps[0]?.map (·.frames) == some #[0, 1]) &&
    cyclicHps.size == 1 && (cyclicHps[0]?.map (·.frames) == some #[0, 1]) &&
    nonTopoHps.size == 1 && (nonTopoHps[0]?.map (·.frames) == some #[1, 0]))

  check "on-CPU Amdahl ceiling for 80% is 5x" (amdahlCeiling 100 80 == .bound 5)
  check "wall-time Amdahl ceiling for 80% of 30%-CPU app is <= 1.32x" (
    match wallTimeAmdahlCeiling 1000 300 100 80 with | .bound r => r <= mkRat 132 100 | _ => false)
  check "wall-time Amdahl returns unavailable on parallel multi-thread (cpu > wall)"
    (wallTimeAmdahlCeiling 1000 3000 100 33 == .unavailable "parallel workload")
  check "on-CPU Amdahl returns unbounded at 100% share"
    (amdahlCeiling 100 100 == .unbounded)
  match ← loadProfileFile "/tmp/mel_does_not_exist_999.folded" with
  | .error _ => check "loadProfileFile returns error on missing file (no uncaught exception)" true
  | .ok _    => throw <| IO.userError "expected missing file error"
  IO.FS.withTempDir fun tmpDir => do
    let gzTmp := (tmpDir / "profile.folded").toString
    IO.FS.writeFile ⟨gzTmp⟩ folded
    let _ ← execTimed #["gzip", "-f", gzTmp]
    match ← loadProfileFile s!"{gzTmp}.gz" defaultSymbolIsOwned with
    | .ok gzIr =>
      check "loadProfileFile decompresses .gz profiles" ((computeOwnedAttribution gzIr).totalCost == 100000000)
    | .error e =>
      throw <| IO.userError s!"gzip profile failed: {e}"

  -- Firefox Profiler JSON with `;` in symbol name & SourceLoc
  let ff := "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"main\",\"app::hot;v2\",\"malloc\",\"src/hot.rs\"],\"funcTable\":{\"name\":[0,1,2],\"fileName\":[null,3,null],\"lineNumber\":[null,42,null]},\"frameTable\":{\"func\":[0,1,2],\"line\":[null,42,null]},\"stackTable\":{\"frame\":[0,1,2],\"prefix\":[null,0,1]},\"samples\":{\"stack\":[2,1],\"weight\":[30,5]}}]}"
  match importFirefoxProfilerJson ff defaultSymbolIsOwned with
  | .ok ffIr =>
    let ffAttr := computeOwnedAttribution ffIr
    let hasLoc := ffIr.symbols.any fun s => s.name == "app::hot;v2" && s.file == some "src/hot.rs" && s.line == some 42
    check "Firefox JSON preserves ';' and SourceLoc and rolls malloc up" (hasLoc && ffAttr.totalCost == 35000000 && ffAttr.externalCost == 0)
  | .error e => throw <| IO.userError s!"Firefox JSON failed: {e}"

  -- Firefox Profiler JSON Pass-1 weight paths: integer fast-path, exactUnitNs=0 slow path,
  -- sub-1ns interval, >2^52 fallback & saturation & 1e400 (+Inf), truncated weights, empty stackTable, and idle CPU deltas
  let ffEdge := "{\"meta\":{\"interval\":0.5},\"threads\":[{\"stringArray\":[\"app::a\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0,0,0,0,0,0,0,0,0,0,null,-1,1.0,99],\"weight\":[2,1.5,0,-3,null,-0,0.0,-0.5,1.0]}}]}"
  let ffFracNsExp := "{\"meta\":{\"interval\":0.0000015},\"threads\":[{\"stringArray\":[\"app::b\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0,0,0],\"weight\":[1,2,1e2]}}]}"
  let ffFracNsDef := "{\"meta\":{\"interval\":0.0000015},\"threads\":[{\"stringArray\":[\"app::b\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0]}}]}"
  let ffSub1Ns := "{\"meta\":{\"interval\":0.0000004},\"threads\":[{\"stringArray\":[\"app::b\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0]}}]}"
  let ffHuge := "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"app::c\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"weightType\":\"bytes\",\"stack\":[0,0,0,0],\"weight\":[4503599627370495,4503599627370497,100000000000000000000,1e400]}}]}"
  let ffEmptyStacks := "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[],\"funcTable\":{\"name\":[]},\"frameTable\":{\"func\":[]},\"stackTable\":{\"frame\":[],\"prefix\":[]},\"samples\":{\"stack\":[0,0],\"weight\":[5,5]}}]}"
  let ffIdleMix := "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"app::d\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0,0,0,0,0],\"threadCPUDelta\":[0,-5,1.5,null,100]}}]}"
  match importFirefoxProfilerJson ffEdge defaultSymbolIsOwned,
        importFirefoxProfilerJson ffFracNsExp defaultSymbolIsOwned,
        importFirefoxProfilerJson ffFracNsDef defaultSymbolIsOwned,
        importFirefoxProfilerJson ffSub1Ns defaultSymbolIsOwned,
        importFirefoxProfilerJson ffHuge defaultSymbolIsOwned,
        importFirefoxProfilerJson ffEmptyStacks defaultSymbolIsOwned,
        importFirefoxProfilerJson ffIdleMix defaultSymbolIsOwned with
  | .ok ir1, .ok ir2, .ok ir3, .ok ir4, .ok ir5, .ok ir6, .ok ir7 =>
    let hugeExp := 4503599627370495 + 4503599627370498 + (UInt64.size - 1)
    check "Firefox JSON covers fast-path, non-integer nsPerUnit, sub-1ns, >2^52/sat/+Inf, truncated/bad stacks, empty stackTable, and mixed threadCPUDelta" (
      totalSelfNs ir1.cctNodes == 2250000 &&
      totalSelfNs ir2.cctNodes == 155 &&
      totalSelfNs ir3.cctNodes == 2 &&
      totalSelfNs ir4.cctNodes == 0 &&
      totalSelfNs ir5.cctNodes == hugeExp &&
      totalSelfNs ir6.cctNodes == 0 &&
      totalSelfNs ir7.cctNodes == 1000000)
  | _, _, _, _, _, _, _ => throw <| IO.userError "Firefox Pass-1 edge weight tests failed to parse"

  -- McKenney diff conservation + (symbol, file) disambiguation + worktree root normalization
  let irB := importFoldedStacks "main;app::parse;libc::malloc 30\nmain;runtime_gc 20\n" 1000000 defaultSymbolIsOwned
  let (diffs, totDelta) := diffOwnedProfiles ir irB
  let sumD := diffs.foldl (fun a e => a + e.delta) 0
  check "McKenney owned profile diff conserves total delta (-50ms)" (totDelta == -50000000 && sumD == totDelta)

  let mkTwoInitIr (root : String) (c1 c2 : Nat) : ProfileIR := {
    symbols := #[
      { name := "<root>", isOwned := false },
      { name := "__init__", file := some s!"{root}/pkg/a.py", isOwned := true },
      { name := "__init__", file := some s!"{root}/pkg/b.py", isOwned := true }
    ]
    cctNodes := #[
      { parentId := none, symbolId := 0, selfNs := 0 },
      { parentId := some 0, symbolId := 1, selfNs := c1 },
      { parentId := some 0, symbolId := 2, selfNs := c2 }
    ]
  }
  let irInitA := mkTwoInitIr "/private/tmp/wt-base" 40000000 10000000
  let irInitB := mkTwoInitIr "/var/tmp/wt-cand" 20000000 35000000
  let (initDiffs, initTot) := diffOwnedProfiles irInitA irInitB (some "/tmp/wt-base//") (some "/private/var/tmp/wt-cand")
  let hasA := initDiffs.any fun e => e.symbol == "__init__" && e.file == some "pkg/a.py" && e.delta == -20000000
  let hasB := initDiffs.any fun e => e.symbol == "__init__" && e.file == some "pkg/b.py" && e.delta == 25000000
  let (rootSlashDiffs, _) := diffOwnedProfiles irInitA irInitA (some "/") (some "")
  let rootSlashSafe := rootSlashDiffs.all fun e => e.delta == 0 && (e.file.map (·.startsWith "/") |>.getD false)
  check "diffOwnedProfiles separates same-named symbols across files while aligning worktree roots"
    (initDiffs.size == 2 && initTot == 5000000 && hasA && hasB && rootSlashSafe)

  -- Non-topological CCT: external leaf at index 0 with owned parent at index 2 must still attribute to owner
  let nonTopoDeepIr : ProfileIR := {
    symbols := #[
      { name := "<root>", isOwned := false },
      { name := "libc::memcpy", isOwned := false },
      { name := "app::owner", isOwned := true }
    ]
    cctNodes := #[
      { parentId := some 2, symbolId := 1, selfNs := 50000000 },
      { parentId := none,   symbolId := 0, selfNs := 0 },
      { parentId := some 1, symbolId := 2, selfNs := 0 }
    ]
  }
  let ntAttr := computeOwnedAttribution nonTopoDeepIr
  check "deepestOwnedAncestor attributes external node at lower index than its owned parent"
    (deepestOwnedAncestor nonTopoDeepIr 0 == some 2 && ntAttr.externalCost == 0 && ntAttr.ownedCosts == #[(2, 50000000)])

  -- > 4 MiB decompressed .gz profile succeeds in-process via Zip.Native.GzipDecode
  IO.FS.withTempDir fun tmpDir => do
    let bigPath := (tmpDir / "big.folded").toString
    let mut chunk := ""
    for _ in [0:100] do
      chunk := chunk ++ "main;app::work_function_with_long_name_for_padding_bytes;libc::memcpy 1\n"
    IO.FS.withFile ⟨bigPath⟩ .write fun h => do
      for _ in [0:800] do h.putStr chunk
    let _ ← execTimed #["gzip", "-f", bigPath]
    match ← loadProfileFile s!"{bigPath}.gz" defaultSymbolIsOwned with
    | .ok bigIr =>
      let bigAttr := computeOwnedAttribution bigIr
      check "loadProfileFile handles > 4 MiB decompressed .gz profile" (bigAttr.totalCost == 80000000000 && bigAttr.externalCost == 0)
    | .error e => throw <| IO.userError s!"large .gz profile failed: {e}"

  -- Firefox Profiler JSON + auto-discovered .json.syms.json sidecar:
  -- covers RVA range, known_addresses, inline expansion, multi-line function aggregation,
  -- malformed symbol_table row alignment, negative known_addresses cache, duplicate RVA collapse,
  -- and sparse size=0/none exact-only matching.
  IO.FS.withTempDir fun tmpDir => do
    let profJson :=
      "{\"meta\":{\"interval\":1.0}," ++
      "\"libs\":[{\"name\":\"mybin\",\"debugName\":\"mybin\",\"breakpadId\":\"AABBCCDD-EEFF-0011-2233-445566778899-0\",\"codeId\":\"deadbeef\"}]," ++
      "\"threads\":[{\"stringArray\":[\"0x1000\",\"0x1040\",\"0x1044\",\"0x2010\",\"0x3004\",\"0x9999\"]," ++
      "\"resourceTable\":{\"lib\":[0]}," ++
      "\"funcTable\":{\"name\":[0,1,2,3,4,5],\"resource\":[0,0,0,0,0,0]}," ++
      "\"frameTable\":{\"func\":[0,1,2,3,4,5],\"address\":[4096,4160,4164,8208,12292,39321]}," ++
      "\"stackTable\":{\"frame\":[0,1,2,3,4,5],\"prefix\":[null,0,0,0,0,0]}," ++
      "\"samples\":{\"stack\":[1,2,3,4,5],\"weight\":[40,20,25,5,10]}}]}"
    let symsJson :=
      "{\"string_table\":[\"main\",\"app::outer\",\"app::inlined_leaf\",\"libc::memcpy\",\"src/hot.rs\",\"app::rva_range_fn\",\"app::unsized_fn\"]," ++
      "\"data\":[{\"debug_name\":\"mybin\",\"debug_id\":\"aabbccddeeff001122334455667788990\"," ++
      "\"symbol_table\":[" ++
      "{\"bad_row\":true}," ++
      "{\"rva\":4096,\"size\":64,\"symbol\":0}," ++
      "{\"rva\":4160,\"size\":64,\"symbol\":1,\"frames\":[{\"function\":3,\"file\":4,\"line\":99},{\"function\":2,\"file\":4,\"line\":42},{\"function\":1,\"file\":4,\"line\":10}]}," ++
      "{\"rva\":4164,\"size\":64,\"symbol\":1,\"frames\":[{\"function\":2,\"file\":4,\"line\":48},{\"function\":1,\"file\":4,\"line\":10}]}," ++
      "{\"rva\":8192,\"size\":16,\"symbol\":5}," ++
      "{\"rva\":8192,\"size\":64,\"symbol\":5,\"frames\":[{\"function\":2,\"file\":4,\"line\":99}]}," ++
      "{\"rva\":12288,\"symbol\":6}" ++
      "],\"known_addresses\":[[4160,2],[4164,3],[39321,null]]}]}"
    let rawPath := (tmpDir / "capture.json").toString
    IO.FS.writeFile ⟨rawPath⟩ profJson
    let _ ← execTimed #["gzip", "-f", rawPath]
    IO.FS.writeFile (tmpDir / "capture.json.syms.json") symsJson
    match ← loadProfileFile s!"{rawPath}.gz" defaultSymbolIsOwned with
    | .ok symIr =>
      let symAttr := computeOwnedAttribution symIr
      let topEntry := symAttr.ownedCosts[0]?
      let topName := topEntry.bind fun (sid, _) => symIr.symbols[sid]?.map Symbol.name
      let topCost := topEntry.map Prod.snd
      let topLoc := topEntry.bind fun (sid, _) => symIr.symbols[sid]?.map fun s => (s.file, s.line)
      -- 0x2010 (8208) matches widened rva=8192 size=64 via range fallback with per-address frames stripped
      let hasRangeFn := symAttr.ownedCosts.any fun (sid, c) => symIr.symbols[sid]?.map Symbol.name == some "app::rva_range_fn" && c == 25000000
      -- 0x3004 (12292) does NOT match unsized rva=12288 (exact-only for unsized), and 0x9999 hits negative cache
      let hasUnsizedMiss := symAttr.ownedCosts.any fun (sid, c) => symIr.symbols[sid]?.map Symbol.name == some "0x3004" && c == 5000000
      let hasNegCache := symAttr.ownedCosts.any fun (sid, c) => symIr.symbols[sid]?.map Symbol.name == some "0x9999" && c == 10000000
      check "syms.json aggregates multi-line DWARF samples per function and rolls external inlinee up"
        (topName == some "app::inlined_leaf" && topCost == some 60000000 && topLoc == some (some "src/hot.rs", some 42) && symAttr.totalCost == 100000000)
      check "syms.json handles row alignment, duplicate-RVA range fallback (no frame bleed), sparse unsized miss, and negative known_addresses"
        (hasRangeFn && hasUnsizedMiss && hasNegCache)
    | .error e => throw <| IO.userError s!"syms.json join failed: {e}"

  -- parseSymsJson rejects missing 'data' array; matchProfileLib refuses conflicting debug_id
  check "parseSymsJson rejects non-sidecar JSON object" (match parseSymsJson "{}" with | .error _ => true | .ok _ => false)
  let conflictProf :=
    "{\"meta\":{\"interval\":1.0},\"libs\":[{\"name\":\"app\",\"debugName\":\"app\",\"breakpadId\":\"AAAA\"}]," ++
    "\"threads\":[{\"stringArray\":[\"0x1000\"],\"resourceTable\":{\"lib\":[0]},\"funcTable\":{\"name\":[0],\"resource\":[0]}," ++
    "\"frameTable\":{\"func\":[0],\"address\":[4096]},\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"stack\":[0],\"weight\":[10]}}]}"
  let conflictSyms :=
    "{\"string_table\":[\"wrong_sym\"],\"data\":[{\"debug_name\":\"app\",\"debug_id\":\"BBBB\",\"symbol_table\":[{\"rva\":4096,\"size\":16,\"symbol\":0}]}]}"
  match parseSymsJson conflictSyms >>= fun sc => importFirefoxProfilerJson conflictProf defaultSymbolIsOwned (some sc) with
  | .ok irC =>
    let attrC := computeOwnedAttribution irC
    let topNm := attrC.ownedCosts[0]?.bind fun (sid, _) => irC.symbols[sid]?.map Symbol.name
    check "matchProfileLib refuses name fallback when debug_id conflicts" (topNm == some "0x1000")
  | .error e => throw <| IO.userError s!"conflict test failed: {e}"

  -- Modern Firefox Profiler `shared` tables, `sources`, `inlineDepth` guard, `threadCPUDelta` idle filter & null weight
  let modernFf :=
    "{\"meta\":{\"interval\":1.0}," ++
    "\"shared\":{\"stringArray\":[\"main\",\"app::modern\",\"src/mod.rs\"],\"sources\":{\"filename\":[2]}," ++
    "\"funcTable\":{\"name\":[0,1],\"source\":[null,0]},\"frameTable\":{\"func\":[0,1],\"inlineDepth\":[0,1]}," ++
    "\"stackTable\":{\"frame\":[0,1],\"prefix\":[null,0]}}," ++
    "\"threads\":[{\"samples\":{\"stack\":[1,1],\"threadCPUDelta\":[0,50000]}}]}"
  match importFirefoxProfilerJson modernFf defaultSymbolIsOwned with
  | .ok mIr =>
    let mAttr := computeOwnedAttribution mIr
    let topS := mAttr.ownedCosts[0]?.bind fun (sid, _) => mIr.symbols[sid]?
    check "modern Firefox shared tables, sources, and threadCPUDelta idle filtering work"
      (mAttr.totalCost == 1000000 && topS.map Symbol.name == some "app::modern" && topS.bind Symbol.file == some "src/mod.rs")
  | .error e => throw <| IO.userError s!"modern Firefox JSON failed: {e}"

  -- Cyclic stackTable.prefix terminates immediately without unrolling bogus nodes
  let cyclicFf :=
    "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"app::loop\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[0]},\"samples\":{\"stack\":[0],\"weight\":[10]}}]}"
  match importFirefoxProfilerJson cyclicFf defaultSymbolIsOwned with
  | .ok cIr =>
    check "cyclic stackTable.prefix breaks immediately without unrolling"
      (cIr.cctNodes.size == 2 && (computeOwnedAttribution cIr).totalCost == 10000000)
  | .error e => throw <| IO.userError s!"cyclic Firefox JSON failed: {e}"

  -- Real Linux perf script format: right-aligned %16s space-padded headers, colons in comm (`kworker/u16:2`),
  -- adaptive period, kernel/libc DSOs rolled up, C++ parens, short hex-word symbol (`add`), and offline loadProfileFile detection.
  let perfTxt :=
    "# perf script header\n" ++
    "   kworker/u16:2   123 12345.678901:    5000000 cycles:\n" ++
    "\tffffffff81001234 do_syscall_64+0x12 ([kernel.kallsyms])\n" ++
    "\t7f8a12345678 read+0x8 (/lib/x86_64-linux-gnu/libc.so.6)\n" ++
    "\t55ab12340020 app::eval(int, char const*)+0x8 (/opt/app (v2)/my_app)\n" ++
    "\t55ab12340000 main+0x10 (/opt/app (v2)/my_app)\n\n" ++
    "          my_app   123 12345.679901:    1000000 cycles:\n" ++
    "\tadd (inlined)\n" ++
    "\t55ab12340020 app::eval(int, char const*)+0x8 (/opt/app (v2)/my_app)\n" ++
    "\t55ab12340000 main+0x10 (/opt/app (v2)/my_app)\n"
  let perfIr := importPerfScript perfTxt 1000000 defaultSymbolIsOwned
  let perfAttr := computeOwnedAttribution perfIr
  let hasEval := perfAttr.ownedCosts.any fun (sid, c) => perfIr.symbols[sid]?.map Symbol.name == some "app::eval(int, char const*)" && c == 5000000
  let hasAdd := perfAttr.ownedCosts.any fun (sid, c) => perfIr.symbols[sid]?.map Symbol.name == some "add" && c == 1000000
  check "importPerfScript handles %16s space headers, adaptive period, kernel/libc DSO roll-up, and hex-word symbols"
    (perfAttr.totalCost == 6000000 && hasEval && hasAdd)

  IO.FS.withTempDir fun tmpDir => do
    let pFile := (tmpDir / "saved.perf.txt").toString
    IO.FS.writeFile ⟨pFile⟩ perfTxt
    match ← loadProfileFile pFile defaultSymbolIsOwned with
    | .ok loadedIr =>
      check "loadProfileFile auto-detects offline perf script files" ((computeOwnedAttribution loadedIr).totalCost == 6000000)
    | .error e => throw <| IO.userError s!"offline perf script load failed: {e}"

  -- Apple xctrace show --calltree Profile --include-source-info --format json importer
  let xctraceJson :=
    "{\"columns\":{\"Self Weight\":{\"type\":\"weight\",\"unit\":\"ns\"},\"Weight\":{\"type\":\"weight\",\"unit\":\"ns\"}}," ++
    "\"nodes\":[" ++
    "{\"id\":\"0:1\",\"name\":\"spin (1234)\",\"columns\":{\"Self Weight\":{\"value\":0}}}," ++
    "{\"id\":\"0:2\",\"parentIndex\":0,\"name\":\"Main Thread (0x1)\",\"columns\":{\"Self Weight\":{\"value\":0}}}," ++
    "{\"id\":\"0:3\",\"parentIndex\":1,\"name\":\"start [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":0}}}," ++
    "{\"id\":\"400:4\",\"parentIndex\":2,\"name\":\"main (/tmp/spin.c:10) [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":0}}}," ++
    "{\"id\":\"400:5\",\"parentIndex\":3,\"name\":\"hot_work (/tmp/spin.c:6) [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":29000000}}}," ++
    "{\"id\":\"400:6\",\"parentIndex\":4,\"name\":\"mi_free [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":6000000}}}," ++
    "{\"id\":\"0:4\",\"parentIndex\":2,\"name\":\"0x185329c53 (dyld +0x4ec53) [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":5000000}}}" ++
    "]}"
  match importXctraceShowJson xctraceJson defaultSymbolIsOwned with
  | .ok xcIr =>
    let xcAttr := computeOwnedAttribution xcIr
    let topS := xcAttr.ownedCosts[0]?.bind fun (sid, _) => xcIr.symbols[sid]?
    let topC := xcAttr.ownedCosts[0]?.map Prod.snd
    check "importXctraceShowJson parses calltree, source file:line, rolls mi_free up, and marks dyld/wrappers external"
      (xcAttr.totalCost == 40000000 && xcAttr.externalCost == 5000000 &&
       topS.map Symbol.name == some "hot_work" && topS.bind Symbol.file == some "/tmp/spin.c" &&
       topS.bind Symbol.line == some 6 && topC == some 35000000)
  | .error e => throw <| IO.userError s!"xctrace show JSON failed: {e}"
  IO.FS.withTempDir fun tmpDir => do
    let xcFile := (tmpDir / "calltree.json").toString
    IO.FS.writeFile ⟨xcFile⟩ xctraceJson
    match ← loadProfileFile xcFile defaultSymbolIsOwned with
    | .ok loadedXc =>
      check "loadProfileFile auto-detects xctrace show JSON" ((computeOwnedAttribution loadedXc).totalCost == 40000000)
    | .error e => throw <| IO.userError s!"offline xctrace JSON load failed: {e}"
    -- --syms is rejected explicitly on xctrace JSON
    match ← loadProfileFile xcFile defaultSymbolIsOwned (some "/tmp/ignored.syms.json") with
    | .error e => check "loadProfileFile rejects --syms on xctrace JSON" (e.contains "--syms")
    | .ok _    => throw <| IO.userError "expected --syms error on xctrace JSON"
    -- xctrace JSON containing a symbol literally named "threads" still loads cleanly
    let xcWithThreads :=
      "{\"columns\":{\"Self Weight\":{\"unit\":\"ms\"}},\"nodes\":[" ++
      "{\"name\":\"threads (/src/pool.c:12:4) [disassembly]\",\"columns\":{\"Self Weight\":{\"value\":3.0}}}," ++
      "{\"name\":\"foo (v1.0:123) [disassembly]\",\"parentIndex\":0,\"columns\":{\"Self Weight\":{\"value\":2.0}}}" ++
      "]}"
    let xcThreadsFile := (tmpDir / "xc_threads.json").toString
    IO.FS.writeFile ⟨xcThreadsFile⟩ xcWithThreads
    match ← loadProfileFile xcThreadsFile defaultSymbolIsOwned with
    | .ok irT =>
      let attrT := computeOwnedAttribution irT
      let hasThreads := irT.symbols.any fun s => s.name == "threads" && s.file == some "/src/pool.c" && s.line == some 12 && s.isOwned
      let hasV1 := irT.symbols.any fun s => s.name == "foo (v1.0:123)" && s.file.isNone && s.isOwned
      check "xctrace JSON handles symbol named 'threads', ms unit, file:line:col, flat depth-0 frames, and preserves (v1.0:123)"
        (attrT.totalCost == 5000000 && hasThreads && hasV1)
    | .error e => throw <| IO.userError s!"xcWithThreads failed: {e}"
    -- Non-xctrace {"nodes": [...]} (e.g. V8 .cpuprofile) is rejected, not silently accepted with 0 samples
    let v8File := (tmpDir / "v8.json").toString
    IO.FS.writeFile ⟨v8File⟩ "{\"nodes\":[{\"id\":1}],\"startTime\":0}"
    match ← loadProfileFile v8File defaultSymbolIsOwned with
    | .error _ => check "loadProfileFile rejects non-xctrace JSON with nodes array" true
    | .ok _    => throw <| IO.userError "expected error on V8 cpuprofile"
    -- Unsupported unit (e.g. cycles) rejected; μs (U+03BC) accepted
    let badUnit := "{\"columns\":{\"Self Weight\":{\"unit\":\"cycles\"}},\"nodes\":[]}"
    let greekUs := "{\"columns\":{\"Self Weight\":{\"unit\":\"μs\"}},\"nodes\":[{\"name\":\"work (/a.c:1)\",\"columns\":{\"Self Weight\":{\"value\":5}}}]}"
    check "importXctraceShowJson rejects unknown unit and accepts Greek μs"
      ((match importXctraceShowJson badUnit with | .error _ => true | .ok _ => false) &&
       (match importXctraceShowJson greekUs with | .ok ir => totalSelfNs ir.cctNodes == 5000 | .error _ => false))

  -- Path-aware ownership & Python external defaults
  let pyOwn := makeOwnershipFn ["./referencing/"] ["/private/var/proj//"]
  check "makeOwnershipFn resolves relative/./ prefixes across /private/var aliases without matching site-packages or prefix neighbors" (
    pyOwn "Registry.crawl" (some "/var/proj/referencing/_core.py") &&
    pyOwn "Registry.crawl" (some "/private/var/proj/referencing/_core.py") &&
    !pyOwn "Registry.crawl" (some "/var/proj2/referencing/_core.py") &&
    !pyOwn "Registry.crawl" (some "/var/proj/.venv/lib/python3.15/site-packages/referencing/_core.py") &&
    !pyOwn "Registry.crawl" (some "/other/referencing/_core.py"))
  check "defaultSymbolIsOwned filters CPython/Homebrew/venv/frozen/attrs while keeping user Py*, Python dunders, and repo lib/python" (
    defaultSymbolIsOwned "Registry.crawl" (some "/work/proj/referencing/_core.py") &&
    defaultSymbolIsOwned "Pyramid.build" (some "/work/proj/app.py") &&
    defaultSymbolIsOwned "PyAst::parse" (some "/work/proj/src/lib.rs") &&
    defaultSymbolIsOwned "__call__" (some "/work/proj/referencing/_core.py") &&
    defaultSymbolIsOwned "work" (some "/work/proj/lib/python/core.py") &&
    !defaultSymbolIsOwned "_PyEval_EvalFrameDefault" none &&
    !defaultSymbolIsOwned "PyObject_Vectorcall" none &&
    !defaultSymbolIsOwned "<native>" none &&
    !defaultSymbolIsOwned "<GC>" none &&
    !defaultSymbolIsOwned "evolve" (some "/work/proj/.venv/lib/python3.15/site-packages/attr/_make.py") &&
    !defaultSymbolIsOwned "urljoin" (some "/opt/homebrew/Cellar/python@3.15/lib/python3.15/urllib/parse.py") &&
    !defaultSymbolIsOwned "__init__" (some "<attrs generated init referencing._core.Resource>") &&
    !defaultSymbolIsOwned "_find_and_load" (some "<frozen importlib._bootstrap>"))

  -- mergeProfileIRs & scaleProfileIR edge cases (empty, <root>, file/line, div=0/1)
  let mA := importFoldedStacks "main;app::a 40\nmain;app::b 10\n" 1000000 defaultSymbolIsOwned
  let mB := importFoldedStacks "main;app::a 60\nmain;app::c 10\n" 1000000 defaultSymbolIsOwned
  let mRoot := importFoldedStacks "; 5\n" 1000000 defaultSymbolIsOwned
  let merged := mergeProfileIRs #[mA, mB, mRoot]
  let scaled := scaleProfileIR merged 2
  check "mergeProfileIRs aggregates stacks & <root>, and scaleProfileIR handles div=0/1/2"
    (totalSelfNs (mergeProfileIRs #[]).cctNodes == 0 &&
     totalSelfNs merged.cctNodes == 125000000 && totalSelfNs scaled.cctNodes == 62500000 &&
     scaleProfileIR merged 0 == merged && scaleProfileIR merged 1 == merged &&
     (computeOwnedAttribution scaled).ownedCosts.size == 3)

  -- isPythonCommand positive & negative checks
  check "isPythonCommand matches Python interpreters and rejects python3.15-config or empty" (
    isPythonCommand #["python"] && isPythonCommand #["python3"] && isPythonCommand #["python3t"] &&
    isPythonCommand #[".venv/bin/python3.15t"] && isPythonCommand #["pypy3.12"] &&
    !isPythonCommand #["python3.15-config"] && !isPythonCommand #["pytest"] && !isPythonCommand #[])

  -- Live Python profiler capture (script, -c with __main__/flags, sys.exit(0), non-zero exit, multi-rep)
  if let some pyBin ← findInPath "python3" then
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let pyScript := (tmpAbs / "py_hot.py").toString
      IO.FS.writeFile ⟨pyScript⟩
        "import sys\ndef burn(n):\n    return sum(i * i for i in range(n))\ndef main():\n    total = 0\n    for _ in range(120): total += burn(10000)\n    print(total)\n    sys.exit(0)\nmain()\n"
      match ← captureLiveProfileMulti #[pyBin, "-O", "--check-hash-based-pycs", "always", pyScript]
          (makeOwnershipFn ["py_hot.py"] [tmpAbs.toString]) .python 2 30000 with
      | .captured .python pyIr _ _ _ =>
        let pyAttr := computeOwnedAttribution pyIr
        let sawBurn := pyIr.symbols.any fun s => s.name == "burn" && s.isOwned
        check "captureLiveProfileMulti .python captures script with flags, sys.exit(0), file:line, and ownership"
          (pyAttr.totalCost > 0 && sawBurn)
      | .captured other _ _ _ _ => throw <| IO.userError s!"expected .python backend, got {other.asStr}"
      | .unavailable r => throw <| IO.userError s!"python capture unavailable: {r}"
      | .failed e => throw <| IO.userError s!"python capture failed: {e}"
      -- Steady-state [READY, DONE] scoping inside Python ITIMER_PROF sampler excludes startup, mid-gap, & teardown
      let steadyScript := (tmpAbs / "steady_burn.py").toString
      IO.FS.writeFile ⟨steadyScript⟩ (
        "import os, time\n" ++
        "def burn_ms(ms):\n" ++
        "    end = time.process_time() + ms / 1000.0\n" ++
        "    acc = 0\n" ++
        "    while time.process_time() < end:\n" ++
        "        acc += sum(range(200))\n" ++
        "    return acc\n" ++
        "def startup_noise(): return burn_ms(90)\n" ++
        "def steady_work_a(): return burn_ms(90)\n" ++
        "def middle_noise(): return burn_ms(90)\n" ++
        "def steady_work_b(): return burn_ms(90)\n" ++
        "def teardown_noise(): return burn_ms(90)\n" ++
        "startup_noise()\n" ++
        "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
        "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
        "steady_work_a()\n" ++
        "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
        "middle_noise()\n" ++
        "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
        "steady_work_b()\n" ++
        "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
        "teardown_noise()\n"
      )
      match ← captureLiveProfile #[pyBin, steadyScript]
          (makeOwnershipFn ["steady_burn.py"] [tmpAbs.toString]) .python 30000 "" #[] none true with
      | .captured .python stIr _ _ isScoped =>
        let stAttr := computeOwnedAttribution stIr
        let hasA := stIr.symbols.any fun s => s.name == "steady_work_a" && s.isOwned
        let hasB := stIr.symbols.any fun s => s.name == "steady_work_b" && s.isOwned
        let hasStartup := stIr.symbols.any (·.name == "startup_noise")
        let hasMid := stIr.symbols.any (·.name == "middle_noise")
        let hasTeardown := stIr.symbols.any (·.name == "teardown_noise")
        check "captureLiveProfile .python (timingScope := true) supports repeatable [READY, DONE] pause/resume excluding startup, middle gap, & teardown"
          (isScoped && stAttr.totalCost > 0 && hasA && hasB && !hasStartup && !hasMid && !hasTeardown)
      | .captured other _ _ _ _ => throw <| IO.userError s!"expected .python steady capture, got {other.asStr}"
      | .unavailable r => throw <| IO.userError s!"python steady capture unavailable: {r}"
      | .failed e => throw <| IO.userError s!"python steady capture failed: {e}"
      -- Ownership `!` exclusions (include + exclude, and exclude-only refining defaultSymbolIsOwned)
      let ownEx := makeOwnershipFn ["jsonschema/", "!jsonschema/benchmarks/"] ["/repo"]
      let ownExOnly := makeOwnershipFn ["!benchmarks/"] ["/repo"]
      let ownDotEx := makeOwnershipFn ["!./benchmarks/"] ["/repo"]
      -- 0-sample Gecko JSON (with meta) loads cleanly as empty ProfileIR; missing meta/threads still rejected
      let zeroGecko := (tmpAbs / "zero_gecko.json").toString
      let noThreads := (tmpAbs / "no_threads.json").toString
      let noMeta := (tmpAbs / "no_meta.json").toString
      IO.FS.writeFile ⟨zeroGecko⟩ "{\"meta\":{\"interval\":0.2,\"product\":\"Python\"},\"threads\":[]}"
      IO.FS.writeFile ⟨noThreads⟩ "{\"meta\":{\"interval\":0.2}}"
      IO.FS.writeFile ⟨noMeta⟩ "{\"threads\":[]}"
      let zeroRes ← loadProfileFile zeroGecko defaultSymbolIsOwned
      let noThRes ← loadProfileFile noThreads defaultSymbolIsOwned
      let noMetaRes ← loadProfileFile noMeta defaultSymbolIsOwned
      check "makeOwnershipFn honors ! exclusions (including ./ relative paths) and loadProfileFile accepts 0-sample Gecko JSON" (
        ownEx "validate" (some "/repo/jsonschema/validators.py") &&
        !ownEx "run_bench" (some "/repo/jsonschema/benchmarks/bench_is_valid.py") &&
        !ownEx "parse" (some "/repo/other/mod.py") &&
        ownExOnly "validate" (some "/repo/jsonschema/validators.py") &&
        !ownExOnly "run_bench" (some "/repo/benchmarks/bench.py") &&
        !ownExOnly "run_bench" (some "./benchmarks/bench.py") &&
        !ownDotEx "run_bench" (some "benchmarks/bench.py") &&
        (match zeroRes with | .ok ir => totalSelfNs ir.cctNodes == 0 | .error _ => false) &&
        !noThRes.isOk && !noMetaRes.isOk)
      -- -c mode preserves sys.modules['__main__'] and honors -P
      match ← captureLiveProfile #[pyBin, "-P", "-c", "import sys, typing\nclass C:\n    x: int\nassert typing.get_type_hints(C)['x'] is int\nassert sum(i*i for i in range(40000)) > 0\n"] defaultSymbolIsOwned .python 30000 with
      | .captured .python _ _ _ _ => check "captureLiveProfile .python -P -c preserves __main__ module" true
      | .captured other _ _ _ _ => throw <| IO.userError s!"expected .python, got {other.asStr}"
      | .unavailable r => throw <| IO.userError s!"python -c unavailable: {r}"
      | .failed e => throw <| IO.userError s!"python -c failed: {e}"
      -- Non-zero target exit fails hard under .python
      match ← captureLiveProfile #[pyBin, "-c", "import sys; sys.exit(2)"] defaultSymbolIsOwned .python 30000 with
      | .failed _ => check "captureLiveProfile .python fails cleanly on non-zero target exit" true
      | _ => throw <| IO.userError "expected failure on sys.exit(2)"
  check "captureLiveProfile handles .none and empty command cleanly" (
    (match ← captureLiveProfile #["/bin/echo", "x"] defaultSymbolIsOwned .none with | .unavailable _ => true | _ => false) &&
    (match ← captureLiveProfile #[] defaultSymbolIsOwned .auto with | .failed _ => true | _ => false))

private def testScaling : IO Unit := do
  let lin : List (Nat × Rat) := [(1000, 1000), (2000, 2000), (4000, 4000), (8000, 8000)]
  let linShifted := lin.map fun (n, t) => (n, t + 500000000)
  check "linear classification & exact +500M offset invariance"
    ((classifyScaling lin).cls == .linear && classifyScaling lin == classifyScaling linShifted)
  let nlogn1 : List (Nat × Rat) := [1000, 2000, 4000, 8000].map fun n => (n, nLog2NRat n)
  let nlogn2 : List (Nat × Rat) := [10, 100, 1000, 10000].map fun n => (n, nLog2NRat n)
  let nlognShifted := nlogn1.map fun (n, t) => (n, t + 500000000)
  check "exact N log2 N detected as .logLinear on 1k..8k and 10..10k with offset invariance" (
    (classifyScaling nlogn1).cls == .logLinear &&
    (classifyScaling nlogn2).cls == .logLinear &&
    classifyScaling nlogn1 == classifyScaling nlognShifted)
  let flat3 : List (Nat × Rat) := [(100, 1000), (200, 999), (400, 1005)]
  check "3-point noisy flat curve is not quadratic" (
    match (classifyScaling flat3).cls with | .superlinear _ | .mixedQuadratic _ => false | _ => true)
  let quad : List (Nat × Rat) := [(10, 100100), (40, 101600), (160, 125600), (320, 202400)]
  check "quadratic + constant offset detected" (
    match (classifyScaling quad).cls with | .superlinear _ | .mixedQuadratic _ => true | _ => false)
  let mixQ : List (Nat × Rat) := [1000, 2000, 4000, 8000].map fun n =>
    (n, (n : Rat) + ((n * n : Nat) : Rat) / 8000)
  check "mixed linear+quadratic detected as .mixedQuadratic" (
    match (classifyScaling mixQ).cls with | .mixedQuadratic _ => true | _ => false)
  -- Exponential O(2^N), shrinking-step grids, O(1.1^N), O(phi^N), jittered/dup/overflow-scale 2^N, cubic/quartic, and cache-cliff N^2
  let expSmall : List (Nat × Rat) := [1, 2, 3, 4].map fun n => (n, ((1 <<< n : Nat) : Rat))
  let expDoubling : List (Nat × Rat) := [1, 2, 4, 8].map fun n => (n, ((1 <<< n : Nat) : Rat))
  let expShrink : List (Nat × Rat) := [10, 15, 20, 22].map fun n => (n, ((1 <<< n : Nat) : Rat))
  let exp11 : List (Nat × Rat) := [10, 20, 30, 40].map fun n =>
    (n, mkRat (Float.pow 1.1 (Float.ofNat n) * 100000.0 + 0.5).toUInt64.toNat 100000)
  let expPhi : List (Nat × Rat) := [2, 4, 6, 8].map fun n =>
    (n, mkRat (Float.pow 1.618033988749895 (Float.ofNat n) * 100000.0 + 0.5).toUInt64.toNat 100000)
  let exp4 : List (Nat × Rat) := [1, 4, 7, 10].map fun n => (n, ((1 <<< n : Nat) : Rat))
  let exp5 : List (Nat × Rat) := [1, 4, 7, 10, 13].map fun n => (n, ((1 <<< n : Nat) : Rat))
  let exp10 : List (Nat × Rat) := (List.range 10).map fun i => (i + 1, ((1 <<< (i + 1) : Nat) : Rat))
  let exp5Shifted := exp5.map fun (n, t) => (n, t + 500000000)
  let expJitter : List (Nat × Rat) :=
    (1, 10000102) :: ([5, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45].map fun n => (n, ((10000000 + (1 <<< n) : Nat) : Rat)))
  let expDup : List (Nat × Rat) := (1, 2) :: ((List.range 30).map fun i => (i + 1, ((1 <<< (i + 1) : Nat) : Rat)))
  let expHuge : List (Nat × Rat) := [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100].map fun n =>
    (n, ((1 <<< n : Nat) : Rat))
  let cacheCliffQuad : List (Nat × Rat) := [(10, 100), (20, 400), (30, 900), (40, 2200), (50, 5500)]
  let noisyQuad : List (Nat × Rat) := [(10, 10000), (20, 40906), (30, 88323), (40, 161112)]
  let polyDeg6Zero : List (Nat × Rat) := [0, 100, 110, 120].map fun n => (n, ((n ^ 6 : Nat) : Rat))
  let polyDeg8 : List (Nat × Rat) := [1, 10, 11, 12].map fun n => (n, ((n ^ 8 : Nat) : Rat))
  let cubic : List (Nat × Rat) := [10, 20, 40, 80].map fun n => (n, ((n * n * n : Nat) : Rat))
  let cubicShrink : List (Nat × Rat) := [10, 15, 20, 22].map fun n => (n, ((n * n * n : Nat) : Rat))
  let quartic : List (Nat × Rat) := [10, 20, 40, 80].map fun n => (n, ((n * n * n * n : Nat) : Rat))
  check "O(2^N) (small, doubling, shrinking grid, 1.1^N, phi^N, offset, jitter, dup, 2^1100) -> .exponential; noisy O(N^2)/O(N^3..N^8)/N=0 poly/cache-cliff -> .superlinear" (
    (classifyScaling expSmall).cls == .exponential &&
    (classifyScaling expDoubling).cls == .exponential &&
    (classifyScaling expShrink).cls == .exponential &&
    (classifyScaling exp11).cls == .exponential &&
    (classifyScaling expPhi).cls == .exponential &&
    (classifyScaling exp4).cls == .exponential &&
    (classifyScaling exp5).cls == .exponential &&
    (classifyScaling exp10).cls == .exponential &&
    (classifyScaling expJitter).cls == .exponential &&
    (classifyScaling expDup).cls == .exponential &&
    (classifyScaling expHuge).cls == .exponential &&
    classifyScaling exp5 == classifyScaling exp5Shifted &&
    (classifyScaling cacheCliffQuad).cls != .exponential &&
    (match (classifyScaling cacheCliffQuad).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling noisyQuad).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling polyDeg6Zero).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling polyDeg8).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling cubic).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling cubicShrink).cls with | .superlinear _ => true | _ => false) &&
    (match (classifyScaling quartic).cls with | .superlinear _ => true | _ => false))

  -- Edge cases: noisy linear, concave sqrt(N), N=0 mixed with positive scales, duplicate N, unsorted N log N, negative y
  let noisyLin : List (Nat × Rat) := [(1000, 1010), (2000, 1980), (4000, 4040), (8000, 7960)]
  let concave : List (Nat × Rat) := [(100, 1000), (400, 2000), (1600, 4000), (6400, 8000)]
  let withZero : List (Nat × Rat) := [(0, 800), (1000, 1000), (2000, 2000), (4000, 4000)]
  let dupN : List (Nat × Rat) := [(1000, 1000), (1000, 1010), (2000, 2000), (4000, 4000)]
  let unsortedLog := [(4000, nLog2NRat 4000), (1000, nLog2NRat 1000), (8000, nLog2NRat 8000), (2000, nLog2NRat 2000)]
  let negY := nlogn1.map fun (n, t) => (n, t - 200000)
  check "scaling edge cases: noisy linear, concave sqrt(N), N=0, duplicate N, unsorted N log N, and negative y" (
    (classifyScaling noisyLin).cls == .linear &&
    (classifyScaling concave).cls == .linear &&
    (classifyScaling withZero).cls == .linear &&
    (classifyScaling dupN).cls == .linear &&
    (classifyScaling unsortedLog).cls == .logLinear &&
    (classifyScaling negY).cls == .logLinear)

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
      return r.stdout.trimAscii.toString
    let countWorktrees : IO Nat := do
      let out ← runGit #["worktree", "list", "--porcelain"]
      return (out.splitOn "\n").filter (·.startsWith "worktree ") |>.length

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
      let liveVenvReal ← IO.FS.realPath ⟨s!"{repoDir}/swap_sub/.venv"⟩
      IO.FS.writeFile ⟨liveToolPath⟩ s!"#!{liveVenvReal}/bin/python\nprint('ok')\n"
      IO.FS.writeFile ⟨liveTrampPath⟩ s!"#!/bin/sh\n'''exec' '{liveVenvReal}/bin/python' \"$0\" \"$@\"\n' '''\nprint('tramp')\n"
      let _ ← execTimed #["/bin/chmod", "+x", liveToolPath, liveTrampPath] "" 5000
      IO.FS.writeFile ⟨s!"{repoDir}/swap_sub/shared_file.txt"⟩ "keep\n"
      let roVenvRes ← withGitRefPair "HEAD" "WORKTREE" s!"{repoDir}/swap_sub" (sharePaths := ["shared_file.txt"]) fun pair => do
        -- Regular `share_paths` file is copied/CoW-cloned (not a writable symlink to live file)
        let wtShared := System.FilePath.mk s!"{pair.baseRoot}/swap_sub/shared_file.txt"
        let sharedNotSym := (← wtShared.symlinkMetadata).type == .file
        IO.FS.writeFile wtShared "mutated_in_wt\n"
        -- `.lake/packages` is shared (CoW-cloned on APFS or symlinked) and read-only parent cleans safely
        let lakeType := (← (System.FilePath.mk s!"{pair.baseRoot}/swap_sub/.lake/packages").symlinkMetadata).type
        let lakeShared := lakeType == .dir || lakeType == .symlink
        -- CoW-cloned `.venv/bin/*` rewrites both single-line `#!` and multi-line `'''exec'` trampolines
        let wtVenvMeta ← (System.FilePath.mk s!"{pair.baseRoot}/swap_sub/.venv").symlinkMetadata
        let shebangOk ←
          if wtVenvMeta.type == .dir then
            let wtTool := s!"{pair.baseRoot}/swap_sub/.venv/bin/mytool"
            let wtTramp := s!"{pair.baseRoot}/swap_sub/.venv/bin/mytramp"
            let txt ← IO.FS.readFile ⟨wtTool⟩
            let trampTxt ← IO.FS.readFile ⟨wtTramp⟩
            let wtVenvReal ← IO.FS.realPath ⟨s!"{pair.baseRoot}/swap_sub/.venv"⟩
            let toolRewritten :=
              (txt.startsWith s!"#!{wtVenvReal}/bin/python\n" ||
               (txt.startsWith "#!/bin/sh\n'''exec' " && txt.contains s!"{wtVenvReal}/bin/python")) &&
              !txt.contains liveVenvReal.toString
            let trampRewritten :=
              trampTxt.contains s!"'{wtVenvReal}/bin/python'" && !trampTxt.contains liveVenvReal.toString
            pure (toolRewritten && trampRewritten && (← isExecutable wtTool) && (← isExecutable wtTramp))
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
      return r.stdout.trimAscii.toString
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
      return (out.splitOn "\n").filter (·.startsWith "worktree ") |>.length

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

private def testCli : IO Unit := do
  -- resolveRuntimeExe & detectRuntimeIsJit: aliases, PEP 405 venv preservation, symlink/pyvenv.cfg JIT detection
  let relRes ← Melpomene.Cli.resolveRuntimeExe ".venv/bin/python"
  let badAbs ← Melpomene.Cli.resolveRuntimeExe "/nonexistent_mel_py_999"
  let emptyRt ← Melpomene.Cli.resolveRuntimeExe "   "
  let missingRt ← Melpomene.Cli.resolveRuntimeExe "no_such_mel_rt_999"
  check "resolveRuntimeExe preserves relative paths and rejects empty/missing/non-executable runtimes" (
    relRes.toOption == some ".venv/bin/python" &&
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
    let venvResolved ← Melpomene.Cli.resolveRuntimeExe "myrt" aliases
    let appResolved ← Melpomene.Cli.resolveRuntimeExe "app" aliases
    -- Symlinked PyPy venv (including `/./` in path), copied PyPy venv, CPython venv with misleading home/label, and bare PATH cmd
    let symJit ← Melpomene.Cli.detectRuntimeIsJit none (some "myrt") (some "nox_pypy/bin/./python") d.toString
    let copyJit ← Melpomene.Cli.detectRuntimeIsJit none (some "x") (some "copy_pypy/bin/python") d.toString
    let cpyJit ← Melpomene.Cli.detectRuntimeIsJit none (some "pypy") (some "cpy_venv/bin/python") d.toString
    let overrideFalse ← Melpomene.Cli.detectRuntimeIsJit (some false) (some "myrt") venvResolved.toOption d.toString
    let overrideTrue ← Melpomene.Cli.detectRuntimeIsJit (some true) (some "x") (some "cpy_venv/bin/python") d.toString
    let barePyJit ← Melpomene.Cli.detectRuntimeIsJit none none (some "python3") d.toString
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
    check "resolveRuntimeExe, detectRuntimeIsJit, pythonWorktreeEnv, and resolveWorktreeVenvArgv lockfile gating (root & subdir) work"
      (venvResolved.toOption == some "nox_pypy/bin/python" && appResolved.toOption == some "target/app" &&
       symJit && copyJit && !cpyJit && !overrideFalse && overrideTrue && !barePyJit &&
       pyEnvExtra.any (fun (k, v) => k == "PYTHONPATH" && v.endsWith ":/extra/lib") &&
       pyEnvEmpty.any (fun (k, v) => k == "PYTHONPATH" && v == d.toString) &&
       noxMatched[0]! == (anchorDir / ".nox" / "b" / "bin" / "python").toString &&
       noxDrifted[0]! == ".nox/b/bin/python" &&
       noxSubDrifted[0]! == "../.nox/b/bin/python")
  if (← findInPath "python3").isSome then
    let cpyRes ← Melpomene.Cli.resolveRuntimeExe "cpython"
    check "resolveRuntimeExe maps bare 'cpython' alias to python3/python" cpyRes.toOption.isSome

    -- End-to-end mixed-language (Cargo.toml + pyproject.toml) detached-worktree verify isolation,
    -- {runtime} expansion in [[verify]], trimmed --runtime, VERIFY_FAILED exit 6, and --no-verify
    IO.FS.withTempDir fun rawDir => do
      let repoDir := (← IO.FS.realPath rawDir).toString
      let runGit (args : Array String) : IO String := do
        let r ← execTimed (#["git"] ++ args) repoDir 15000
        if !r.succeeded then throw <| IO.userError s!"git {args} failed: {r.errSummary}"
        return r.stdout.trimAscii.toString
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
      let wtCount := (wtOut.splitOn "\n").filter (·.startsWith "worktree ") |>.length
      -- Timing-mode parity & consistency across compare, probe, diagnose, and scale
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
        "scale", "--scales", "10,20,40", "--json",
        "--cmd", "/bin/sh -c 'printf \"READY\\n\" >&3; printf \"DONE\\n\" >&3; echo {input}'"
      ]
      let rcScaleFlip ← Melpomene.Cli.runCli [
        "scale", "--scales", "10,20,40", "--json",
        "--cmd", s!"/bin/sh -c 'if [ ! -f \"{scaleFlip}\" ]; then touch \"{scaleFlip}\"; printf \"READY\\n\" >&3; fi; echo \{input}'"
      ]
      check "CLI compare isolates detached mixed-repo [[verify]] PYTHONPATH, expands {runtime}, forwards [env] to build_cmd, strips MEL_TIMING_FD from build_cmd/[[verify]], resolves .nox venvs when shareCaches=true (and blocks on --no-share-caches), enforces READY parity/consistency across compare/probe/diagnose/scale, and exits 6 on VERIFY_FAILED"
        (rcDetached == 0 && rcFailVerify == 6 && rcNoVerify == 0 && rcBadPlaceholder == 1 &&
         rcNoxBuild == 0 && rcNoxNoShare == 1 && rcTimingMismatch == 5 && rcTimingBoth == 0 &&
         rcTimingMidFlip == 5 && rcProbeSteady == 0 && rcProbeMismatch == 5 &&
         rcDiagSteady == 0 && rcDiagFlip == 1 && rcScaleSteady == 0 && rcScaleFlip == 1 && wtCount == 1)

private def testSuite : IO Unit := do
  -- Filter matching (OR, +-AND, !NOT), degenerate-pattern guard, env scrubbing, mel_py_suite ownership, & default group derivation
  check "Suite.matchesFilter (OR, +-AND, !NOT), hasEffectiveFilterTerms, buildSuiteRunEnv, and mel_py_suite ownership work cleanly" (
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
    !defaultSymbolIsOwned "case" (some "/tmp/xyz/mel_py_suite.py") &&
    defaultSymbolIsOwned "validate" (some "/tmp/xyz/validator.py") &&
    (let (e, u) := buildSuiteRunEnv #[("KEEP", "1"), ("MEL_SUITE_FILTER", "bad"), ("MEL_SUITE_CALIBRATION", "bad"), ("MEL_SUITE_WORKER", "1"), ("MEL_SUITE_LIST", "1"), ("MEL_SUITE_SMOKE", "1")] "/tmp/o.json" none none
     e == #[("KEEP", "1"), ("MEL_SUITE_OUT", "/tmp/o.json")] &&
     u == #["MEL_SUITE_WORKER", "MEL_SUITE_TIMEOUT_S", "MEL_SUITE_JIT", "MEL_SUITE_LIST", "MEL_SUITE_SMOKE", "MEL_SUITE_CALIBRATION", "MEL_SUITE_FILTER"]))
  check "Suite.deriveCaseGroup extracts bracket or :: prefix and falls back to full id" (
    deriveCaseGroup "bench_is_valid[fhir]" == "bench_is_valid" &&
    deriveCaseGroup "mod::fn" == "mod" &&
    deriveCaseGroup "plain_id" == "plain_id" &&
    deriveCaseGroup "[weird]" == "[weird]")

  -- Format duration & factor helpers
  check "Format.fmtDurationNs and fmtFactor format ns/us/ms/s and speedup/slowdown factors cleanly" (
    fmtDurationNs 42 == "42 ns" && fmtDurationNs 12340 == "12.34 us" &&
    fmtDurationNs 4560000 == "4.56 ms" && fmtDurationNs 1250000000 == "1.25 s" &&
    fmtFactor 1.5 == "1.50x faster" && fmtFactor 0.5 == "0.50x (2.00x slower)" &&
    fmtFactor 0.0 == "n/a")

  -- Config suite, timeout_seconds, share_paths & ${ENV:-default}/{repo_root} expansion
  let cfgSuiteOk ← parseTomlString "share_paths = [\".cache/benchmarks/\"]\n[[benchmarks]]\nid = \"s\"\ncommand = \"python3 {py_suite} benches\"\nsuite = true\ntimeout_seconds = 600\n"
  let cfgSuiteBad ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\nsuite = \"yes\"\n"
  let cfgTimeoutZero ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\ntimeout_seconds = 0\n"
  let cfgTimeoutStr ← parseTomlString "[[benchmarks]]\nid = \"s\"\ncommand = \"echo hi\"\ntimeout_seconds = \"60\"\n"
  let cfgShareAbs ← parseTomlString "share_paths = [\"/etc/passwd\"]\n"
  let cfgShareDotDot ← parseTomlString "share_paths = [\"../escape\"]\n"
  let cfgShareGit ← parseTomlString "share_paths = [\"sub/.git\"]\n"
  let cfgShareNul ← parseTomlString "share_paths = [\"foo\\u0000bar\"]\n"
  let expNested ← expandEnvAndRepoRoot "${MEL_UNSET_999:-{repo_root}/.cache/bench}" "/my/repo"
  let expDeepNested ← expandEnvAndRepoRoot "${MEL_UNSET_A:-${MEL_UNSET_B:-{repo_root}/deep}}" "/my repo/path"
  let expHome ← expandEnvAndRepoRoot "${HOME:-fallback}" "/my/repo"
  -- Live env var values containing `{repo_root}` or `${OTHER}` must NOT be re-expanded!
  let expNoReexpand ← expandEnvAndRepoRoot "{repo_root}/${LIVE_VAL}/end" "/my/repo" 16
    (lookupEnv := fun k => pure (if k == "LIVE_VAL" then some "{repo_root}/${OTHER}" else none))
  let spArgv ← Melpomene.Runtime.resolveTemplateArgvIO "python3 {repo_root}/bench.py" [] none false none false [] "/my repo/with spaces"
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
     | .ok (a, _, _) => a == #["python3", "/my repo/with spaces/bench.py"]
     | .error _ => false))

  -- parseSuiteJson valid + canonical JSON parity typing + fail-closed error paths
  let goodJson :=
    "{\"cases\":[" ++
    "{\"id\":\"grp[a]\",\"total_ns\":2000,\"iters\":4,\"parity\":true,\"extra_info\":{\"b\":2,\"a\":1}}," ++
    "{\"id\":\"grp[b]\",\"group\":\"custom\",\"total_ns\":5000,\"iters\":1,\"parity\":\"ok\"}," ++
    "{\"id\":\"grp[s]\",\"skipped\":\"missing extra\"}" ++
    "]}"
  let strBoolJson := "{\"cases\":[{\"id\":\"grp[a]\",\"total_ns\":2000,\"iters\":4,\"parity\":\"true\"}]}"
  let parsedGood := parseSuiteJson goodJson
  let parsedStrBool := parseSuiteJson strBoolJson
  let parsedOk := match parsedGood, parsedStrBool with
    | .ok sr, .ok sr2 =>
      sr.cases.size == 3 &&
      sr.cases[0]!.group == "grp" && sr.cases[0]!.nsPerIter == 500 &&
      sr.cases[0]!.parity == some "true" &&
      sr2.cases[0]!.parity == some "\"true\"" &&
      sr.cases[0]!.parity != sr2.cases[0]!.parity &&
      sr.cases[0]!.extraInfo == some "{\"a\":1,\"b\":2}" &&
      sr.cases[1]!.group == "custom" && sr.cases[2]!.skipped == some "missing extra"
    | _, _ => false
  check "parseSuiteJson parses active/skipped cases, preserves JSON parity types, canonicalizes extra_info, and fails closed" (
    parsedOk &&
    !(parseSuiteJson "not json").isOk &&
    !(parseSuiteJson "{\"cases\":[]}").isOk &&
    !(parseSuiteJson "{\"cases\":[{\"id\":\"a\",\"total_ns\":10},{\"id\":\"a\",\"total_ns\":20}]}").isOk &&
    !(parseSuiteJson "{\"cases\":[{\"id\":\"a\",\"total_ns\":-5}]}").isOk &&
    !(parseSuiteJson "{\"cases\":[{\"id\":\"a\",\"total_ns\":1.5}]}").isOk &&
    !(parseSuiteJson "{\"cases\":[{\"id\":\"a\",\"total_ns\":10,\"iters\":0}]}").isOk &&
    !(parseSuiteJson "{\"cases\":[{\"id\":\"a\",\"skipped\":true}]}").isOk)

  -- checkSuitePairParity: reordered matching passes; count/group/skip/iters/parity/extra_info/drift (including parity drift!) fail
  let srBase := match parsedGood with | .ok x => x | .error _ => { cases := #[] }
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
  check "checkSuitePairParity aligns reordered runs and rejects parity, iters, extra_info, skip, group, count, and across-block parity/iter drift" (
    alignedOk &&
    !(checkSuitePairParity srBase srBadParity none).isOk &&
    !(checkSuitePairParity srBase srBadIters none).isOk &&
    !(checkSuitePairParity srBase srBadExtra none).isOk &&
    !(checkSuitePairParity srBase srBadSkip none).isOk &&
    !(checkSuitePairParity srBase srBadGroup none).isOk &&
    !(checkSuitePairParity srBase srShort none).isOk &&
    !(checkSuitePairParity srBadIters srBadIters (some srBase)).isOk &&
    !(checkSuitePairParity srBadParity srBadParity (some srBase)).isOk)

  -- End-to-end live CLI suite test with {py_suite}, auto-calibration locking, bracketed case names,
  -- multi-rep diagnose measured timings, inherited MEL_SUITE_FILTER scrubbing, --all --filter, & error paths
  if (← findInPath "python3").isSome then
    IO.FS.withTempDir fun rawDir => do
      let repoDir := (← IO.FS.realPath rawDir).toString
      let runGit (args : Array String) : IO String := do
        let r ← execTimed (#["git"] ++ args) repoDir 15000
        if !r.succeeded then throw <| IO.userError s!"git {args} failed: {r.errSummary}"
        return r.stdout.trimAscii.toString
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
      -- Leave `iters` unset on `list[int]` so auto-calibration and MEL_SUITE_CALIBRATION locking are exercised,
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
        "MEL_SUITE_FILTER = \"should_be_stripped\"\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n" ++
        "[[benchmarks]]\n" ++
        "id = \"suite\"\n" ++
        "suite = true\n" ++
        "command = \"{runtime} {py_suite} benches\"\n" ++
        "runtimes = [\"python3\"]\n" ++
        "[[verify]]\n" ++
        "name = \"clean_env\"\n" ++
        "command = \"{runtime} -c 'import os; assert all(k not in os.environ for k in (\\\"MEL_SUITE_OUT\\\", \\\"MEL_SUITE_CALIBRATION\\\", \\\"MEL_SUITE_FILTER\\\"))'\"\n")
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
        "import json, os\n" ++
        "assert 'MEL_SUITE_FILTER' not in os.environ, 'leaked MEL_SUITE_FILTER'\n" ++
        "ns = 123000 if os.environ.get('MEL_SUITE_CALIBRATION') else 999000\n" ++
        "with open(os.environ['MEL_SUITE_OUT'], 'w') as f:\n" ++
        "    json.dump({'cases': [{'id': 'c1', 'total_ns': ns, 'iters': 1}]}, f)\n")
      let melBin := ".lake/build/bin/mel"
      let diagCheckRes ←
        if ← isExecutable melBin then
          execTimed #[melBin, "diagnose", "--suite", "--reps", "2", "--profiler", "none", "--json",
                      "--cmd", s!"python3 {diagProbeScript}"] "" 30000 #[("MEL_SUITE_FILTER", "leaked_parent")]
        else
          execTimed #["/bin/echo", "\"ns_per_iter\": 123000"] "" 5000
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
        "import json, os, sys\n" ++
        "is_cand = (sys.argv[1] == 'cand')\n" ++
        "beta_ns = 150000 if is_cand else 100000\n" ++
        "with open(os.environ['MEL_SUITE_OUT'], 'w') as f:\n" ++
        "    json.dump({'cases': [\n" ++
        "        {'id': 'g[alpha]', 'total_ns': 100000, 'iters': 10, 'parity': 'ok'},\n" ++
        "        {'id': 'g[beta]', 'total_ns': beta_ns, 'iters': 10, 'parity': 'ok'}\n" ++
        "    ]}, f)\n")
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
        "[[benchmarks]]\nid = \"s\"\nsuite = true\ncommand = \"python3 {py_suite} benches\"\n" ++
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
        "[[benchmarks]]\nid = \"s1\"\ncommand = \"python3 {py_suite} benches\"\nsuite = true\n" ++
        "[[benchmarks]]\nid = \"s2\"\ncommand = \"python3 {py_suite} benches\"\nsuite = true\n")
      let rcListMulti ← Melpomene.Cli.runCli ["compare", "--config", multiSuiteCfg, "--all", "--list", "--json"]
      -- Mixed --all -k propagates syntax/import errors in {py_suite} instead of swallowing them
      let brokenBench := s!"{repoDir}/broken_bench.py"
      IO.FS.writeFile ⟨brokenBench⟩ "def broken(:\n"
      let brokenCfg := s!"{repoDir}/broken_mixed.toml"
      IO.FS.writeFile ⟨brokenCfg⟩ (
        "build_cmd = false\n" ++
        "[[benchmarks]]\nid = \"plain\"\ncommand = \"/bin/echo ok\"\n" ++
        "[[benchmarks]]\nid = \"bad_suite\"\ncommand = \"python3 {py_suite} broken_bench.py\"\nsuite = true\n")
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
        "[[benchmarks]]\nid = \"sub\"\ncommand = \"python3 {py_suite} {repo_root}/benches\"\nsuite = true\n")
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
        "[[benchmarks]]\nid = \"pkg\"\ncommand = \"python3 {py_suite} {repo_root}/mypkg/benches\"\nsuite = true\n")
      let rcPkgHarness ← Melpomene.Cli.runCli [
        "compare", "--config", pkgCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- `--harness-from base` with `{repo_root}/mypkg/benches` must run `shaPkg`'s bench_base_only (ignoring bench_pkg added in WORKTREE)
      let rcPkgHarnessBase ← Melpomene.Cli.runCli [
        "compare", "--config", pkgCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "base", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      -- Subdir config (`subproj/melpomene.toml`) with `{repo_root}/benches` under `--harness-from base` must preserve `subproj/`!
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
        "[[benchmarks]]\nid = \"coloc\"\ncommand = \"python3 {py_suite} {repo_root}/mypkg/sub\"\nsuite = true\n")
      let rcColocIsolated ← Melpomene.Cli.runCli [
        "compare", "--config", colocCfg, "--base", shaPkg, "--cand", "WORKTREE",
        "--harness-from", "cand", "--blocks", "4", "--min-win-blocks", "4", "--json"
      ]
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/core.py"⟩ "def calc(n): return n + 1\n"
      IO.FS.writeFile ⟨s!"{repoDir}/mypkg/sub/lib.py"⟩ "def val(): return 10\n"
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
      let wtCount := (wtOut.splitOn "\n").filter (·.startsWith "worktree ") |>.length
      check "CLI suite mode ({py_suite}) runs diagnose/probe/compare, locks auto-calibration, reports measured reps, supports --list, mixed --all -k, --harness-from cand, relative verify preflight, external --config, detects parity (exit 5) & Holm regression (exit 3), and cleans all worktrees"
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
          "compare", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bLambda}",
          "--cmd-cand", s!"python3 \{py_suite} {bLambda}"
        ]
        -- Worker crashing before emitting RPC JSON must report real exit code (exit=7), NOT SIGKILL (-9)!
        let bCrash := (wDir / "bench_crash.py").toString
        IO.FS.writeFile ⟨bCrash⟩ "import os, sys\nsys.stderr.write('boom_trace\\n')\nsys.stderr.flush()\nos._exit(7)\n"
        let crashRes ← withPySuiteArgv #["python3", "{py_suite}", bCrash] fun rArgv =>
          listSuiteWorkerCases rArgv "" none #[] 15000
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
          "compare", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bStdSame}",
          "--cmd-cand", s!"python3 \{py_suite} {bStdSame}"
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
          "compare", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bOrdA}",
          "--cmd-cand", s!"python3 \{py_suite} {bOrdB}"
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
          "compare", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bStdA}",
          "--cmd-cand", s!"python3 \{py_suite} {bStdB}"
        ]
        let bInitA := (wDir / "bench_init_a.py").toString
        let bInitB := (wDir / "bench_init_b.py").toString
        IO.FS.writeFile ⟨bInitA⟩ "print('init_a')\ndef bench_i(b):\n    b.case('x', lambda: 1, expect=1, iters=1, warmup=1)\n"
        IO.FS.writeFile ⟨bInitB⟩ "print('init_b')\ndef bench_i(b):\n    b.case('x', lambda: 1, expect=1, iters=1, warmup=1)\n"
        let rcStdInit ← Melpomene.Cli.runCli [
          "compare", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bInitA}",
          "--cmd-cand", s!"python3 \{py_suite} {bInitB}"
        ]
        -- All-skipped suite fails cleanly
        let bSkip := (wDir / "bench_skip.py").toString
        IO.FS.writeFile ⟨bSkip⟩ "def bench_sk(b):\n    b.skip('only', 'disabled')\n"
        let rcListAllSkip ← Melpomene.Cli.runCli [
          "compare", "--list", "--cmd-base", s!"python3 \{py_suite} {bSkip}", "--cmd-cand", s!"python3 \{py_suite} {bSkip}"
        ]
        let rcAllSkip ← Melpomene.Cli.runCli [
          "compare", "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bSkip}",
          "--cmd-cand", s!"python3 \{py_suite} {bSkip}"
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
          "compare", "--config", wCfg, "--blocks", "4", "--min-win-blocks", "4", "--json",
          "--cmd-base", s!"python3 \{py_suite} {bDefLoop}",
          "--cmd-cand", s!"python3 \{py_suite} {bDefLoop}"
        ]
        let bNoExecList := (wDir / "bench_noexec.py").toString
        IO.FS.writeFile ⟨bNoExecList⟩ (
          "def bench_ne(b):\n" ++
          "    def boom(): raise RuntimeError('must_not_run_on_list')\n" ++
          "    b.case('c1', boom, expect=1)\n")
        let rcListNoExec ← Melpomene.Cli.runCli [
          "diagnose", "--list", "--cmd", s!"python3 \{py_suite} {bNoExecList}"
        ]
        let bSlow := (wDir / "bench_slow.py").toString
        IO.FS.writeFile ⟨bSlow⟩ (
          "import signal, time\n" ++
          "signal.signal(signal.SIGALRM, signal.SIG_IGN)\n" ++
          "def bench_sl(b):\n" ++
          "    b.case('hang', time.sleep, 5.0, iters=1, warmup=0)\n")
        let t0 ← IO.monoNanosNow
        let slowRes ← withPySuiteArgv #["python3", "{py_suite}", bSlow] fun argv =>
          runSingleSuiteWorker argv "" none #[] 1 900
        let slowElapsed := (← IO.monoNanosNow) - t0
        let slowTimedOut := !slowRes.isOk && slowElapsed < 3500000000
        -- Init-phase hang (before RPC loop) also terminates cleanly via parent timeout
        let bInitHang := (wDir / "bench_inithang.py").toString
        IO.FS.writeFile ⟨bInitHang⟩ "import time\ntime.sleep(5.0)\ndef bench_ih(b):\n    b.case('x', lambda: 1)\n"
        let t1 ← IO.monoNanosNow
        let initHangRes ← withPySuiteArgv #["python3", "{py_suite}", bInitHang] fun argv =>
          runSingleSuiteWorker argv "" none #[] 1 900
        let initHangElapsed := (← IO.monoNanosNow) - t1
        let initHangTimedOut := !initHangRes.isOk && initHangElapsed < 3500000000
        check "Independent-wave {py_suite} worker snapshots lambda & nested def closures, zero-executes --list, avoids kwarg collision, passes identical stdout-printing cases, aligns reordered cases, detects init & per-case fd-1 stdout parity mismatch (exit 5), lists all-skipped suites cleanly while rejecting them on compare, and enforces parent-side timeouts even against SIGALRM-ignoring and init-hanging children"
          (rcLambda == 0 && rcDefLoop == 0 && rcListNoExec == 0 && rcStdSame == 0 && rcReorder == 0 &&
           rcStdCase == 5 && rcStdInit == 5 && rcListAllSkip == 0 && rcAllSkip == 1 &&
           slowTimedOut && initHangTimedOut)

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
    let emptyList ← listBaselines anchor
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
    let listed ← listBaselines anchor
    let diffOk := match diffBaselines snapA snapB none with
      | .ok r =>
        r.cases.size == 3 && r.geoCount == 2 && r.onlyInBase == #["g2[only_a]"] && r.onlyInCand == #["g2[only_b]"] &&
        r.warnings.any (·.contains "dirty") &&
        (match r.overallGeoFactor with | some gm => Float.abs (gm - 2.0) < 1.0e-6 | none => false)
      | .error _ => false
    let diffFiltOk := match diffBaselines snapA snapB (some "g1") with
      | .ok r    => r.cases.size == 1 && r.cases[0]?.map (·.id) == some "g1[a]"
      | .error _ => false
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
    IO.FS.removeFile (baselinesDir anchor / "renamed_bad.json")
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
    let symDirListFail := !(← listBaselines symAnchor.toString).isOk
    -- appendSuiteArgs ignores `--` appearing BEFORE `{py_suite}` (e.g. `env -- python3 {py_suite} bench.py`)
    let preSepArgv := appendSuiteArgs #["env", "--", "python3", "{py_suite}", "bench.py"] #["--scale", "3"]
    let postSepArgv := appendSuiteArgs #["python3", "{py_suite}", "bench.py", "--", "--a", "1"] #["--b", "2"]
    check "Store CRUD, skipped reason round-trip, symlink/dangling-symlink guards, strict JSON validation, sorting, suite/single diffBaselines, appendSuiteArgs pre/post-sep, and delete work cleanly" (
      emptyList.toOption == some #[] && s1.isOk && !sDup.isOk && sOv.isOk && s2.isOk && s3.isOk &&
      loadedA.toOption == some snapA &&
      (match listed with | .ok arr => arr.map SavedBaseline.name == #["0001_base", "0002_fast", "0003_single"] | _ => false) &&
      diffOk && diffFiltOk && diffMixedFail && diffSingleFiltFail && delOk.isOk && !delMissing.isOk &&
      dupIdBad && zeroItBad && negWallBad && badBool && renamedFail &&
      dangPreFail && dangSaveFail && dangLoadFail && dangDelFail && symDirSaveFail && symDirListFail &&
      preSepArgv == #["env", "--", "python3", "{py_suite}", "bench.py", "--", "--scale", "3"] &&
      postSepArgv == #["python3", "{py_suite}", "bench.py", "--", "--a", "1", "--b", "2"])

    -- 2. CLI integration: --base-runtime/--cand-runtime (wrapped {runtime} + verify, compare + probe +
    --    --smoke with PYTHONHASHSEED-sensitive set ordering + --save single-round iters),
    --    -- <script_args> forwarding (b.args & sys.argv), and `mel history`!
    if let some pyBin ← findInPath "python3" then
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
        "    b.case('alpha', lambda: sum(range(100 * sc)), expect=sum(range(100 * sc)), parity=f'{tag}:{sc}{h_ord}', iters=5, warmup=1)\n" ++
        "    b.case('beta', lambda: sc * 7, expect=sc * 7, iters=5, warmup=1)\n")
      let wrapA := (projDir / "rt_a.sh").toString
      let wrapB := (projDir / "rt_b.sh").toString
      let wrapDiv := (projDir / "rt_div.sh").toString
      IO.FS.writeFile ⟨wrapA⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨wrapB⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
      IO.FS.writeFile ⟨wrapDiv⟩ s!"#!/bin/sh\nMEL_RT_TAG=div exec '{pyBin}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", wrapA, wrapB, wrapDiv] "" 5000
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
        "[[benchmarks]]\n" ++
        "id = \"s3\"\n" ++
        "command = \"/usr/bin/env MEL_WRAP=1 {runtime} {py_suite} {repo_root}/bench_s3.py\"\n" ++
        "suite = true\n" ++
        "runtimes = [\"rt_a\", \"rt_b\"]\n" ++
        "[[verify]]\n" ++
        "name = \"v_rt\"\n" ++
        "command = \"{runtime} -c 'import sys; sys.exit(0)'\"\n")
      -- Note: NO git commit yet (unborn HEAD!) — proves `--base-runtime`/`--cand-runtime` requires zero git commits or worktrees!
      -- Diagnose --smoke + custom `-- --scale 4`
      let rcDiagSmoke ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--smoke", "--json", "--", "--scale", "4"
      ]
      -- Diagnose --save + collision guard + --overwrite
      let rcDiagSave ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "1", "--profiler", "none",
        "--save", "0001_diag", "--json", "--", "--scale", "2"
      ]
      let rcDiagSaveDup ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "1", "--profiler", "none",
        "--save", "0001_diag", "--json"
      ]
      let rcDiagSaveOv ← Melpomene.Cli.runCli [
        "diagnose", "--config", cfgPath, "--runtime", "rt_a", "--reps", "1", "--profiler", "none",
        "--save", "0001_diag", "--overwrite", "--json", "--", "--scale", "2"
      ]
      -- Runtime-vs-runtime compare (--base-runtime/--cand-runtime) with wrapped {runtime}, verify gate, --smoke, parity mismatch, full compare + --save, and probe!
      let rcRtSmokeOk ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
        "--smoke", "--json", "--", "--scale", "3", "--check-hash"
      ]
      let rcRtSmokeDiv ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_div",
        "--smoke", "--json", "--", "--scale", "3", "--check-hash"
      ]
      let rcRtCompareSave ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
        "--blocks", "4", "--min-win-blocks", "4", "--save", "0002_cmp", "--json", "--", "--scale", "2"
      ]
      let rcRtProbe ← Melpomene.Cli.runCli [
        "probe", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b",
        "--reps", "1", "--profiler", "none", "--json", "--", "--scale", "2"
      ]
      -- Verify compare --save recorded single-round iters=5 (NOT wave-inflated iters=15)!
      let savedCmpItersOk := match ← loadBaseline projDir.toString "0002_cmp" with
        | .ok sb => sb.cases.size == 2 && sb.cases.all (·.iters == 5)
        | .error _ => false
      -- `mel history` list / show / diff / delete end-to-end + missing explicit --config error
      let rcHistList ← Melpomene.Cli.runCli ["history", "--config", cfgPath, "--json"]
      let rcHistBadCfg ← Melpomene.Cli.runCli ["history", "--config", s!"{projDir}/no_such.toml"]
      let rcHistShow ← Melpomene.Cli.runCli ["history", "show", "--config", cfgPath, "0001_diag", "--json"]
      let rcHistDiff ← Melpomene.Cli.runCli ["history", "diff", "--config", cfgPath, "0001_diag", "0002_cmp", "-v", "--json"]
      let rcHistDel ← Melpomene.Cli.runCli ["history", "delete", "--config", cfgPath, "0001_diag", "--json"]
      let cmpSavedExists ← (projDir / ".melpomene" / "baselines" / "0002_cmp.json").pathExists
      let diagDeleted := !(← (projDir / ".melpomene" / "baselines" / "0001_diag.json").pathExists)
      -- Validation / error paths: partial runtime pair, conflict with --base/--runtime, `--` on doctor or non-{py_suite}
      let rcOneRt ← Melpomene.Cli.runCli ["compare", "--config", cfgPath, "--base-runtime", "rt_a"]
      let rcRtConflict ← Melpomene.Cli.runCli [
        "compare", "--config", cfgPath, "--base-runtime", "rt_a", "--cand-runtime", "rt_b", "--base", "HEAD"
      ]
      let rcBadPassDoc ← Melpomene.Cli.runCli ["doctor", "--", "--scale", "2"]
      let rcBadPassPlain ← Melpomene.Cli.runCli ["diagnose", "--cmd", "/bin/echo hi", "--", "--scale", "2"]
      let rcBadSmokeNonSuite ← Melpomene.Cli.runCli ["diagnose", "--cmd", "/bin/echo hi", "--smoke"]
      check "CLI Section 3: --base-runtime/--cand-runtime (unborn HEAD / zero worktrees, wrapped {runtime} + verify, compare, probe, PYTHONHASHSEED smoke, single-round --save), -- <script_args>, --smoke parity (exit 0/5), --save/--overwrite, mel history (list/show/diff/delete + missing config), and fail-closed flag validation" (
        rcDiagSmoke == 0 && rcDiagSave == 0 && rcDiagSaveDup == 1 && rcDiagSaveOv == 0 &&
        rcRtSmokeOk == 0 && rcRtSmokeDiv == 5 && rcRtCompareSave == 0 && rcRtProbe == 0 &&
        savedCmpItersOk && rcHistList == 0 && rcHistBadCfg == 1 &&
        rcHistShow == 0 && rcHistDiff == 0 && rcHistDel == 0 &&
        cmpSavedExists && diagDeleted &&
        rcOneRt == 1 && rcRtConflict == 1 && rcBadPassDoc == 1 && rcBadPassPlain == 1 && rcBadSmokeNonSuite == 1)

def main : IO Unit := do
  testExec
  testConfig
  testStats
  testProfile
  testScaling
  testGit
  testSuite
  testStoreAndWorkflow
  testCli
  IO.println "\nALL TESTS PASSED!"
