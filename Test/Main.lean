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
import MelSuite

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor

/-- Dynamic-linker env vars set by `lake test` (`DYLD_LIBRARY_PATH` / `LD_LIBRARY_PATH` pointing
    at Lean's bundled `libLLVM` / `libuv`) that must be stripped when invoking external toolchains
    (`rustc`, `go`, `node`, or `mel` subprocesses) so Lean's shared libs never hijack them. -/
private def extToolchainUnset : Array String := #[
  "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"
]

private def execClean (argv : Array String) (cwd : String := "") (timeoutMs : Nat := 120000)
    (env : Array (String × String) := #[]) : IO ExecResult :=
  execTimed argv cwd timeoutMs env extToolchainUnset

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw <| IO.userError s!"FAILED: {label}"
  IO.println s!"[PASS] {label}"

private def adapterPath (rel : String) : IO String := do
  return (← IO.FS.realPath ⟨"adapters/" ++ rel⟩).toString

/-- Test-only helper returning POSIX permission bits (`st_mode & 0o7777`) via `stat` (no symlink follow). -/
private def lstatMode? (path : String) : IO (Option UInt32) := do
  if path.isEmpty || path.contains '\x00' then return none
  let argv :=
    if System.Platform.isOSX then #["/usr/bin/stat", "-f", "%Lp", "--", path]
    else #["stat", "-c", "%a", "--", path]
  let r ← execTimed argv "" 5000
  if !r.succeeded then return none
  let s := r.stdout.trimAscii.copy
  if s.isEmpty then return none
  let mut acc : UInt32 := 0
  for c in s.toList do
    if c < '0' || c > '7' then return none
    acc := acc * 8 + UInt32.ofNat (c.toNat - '0'.toNat)
  return some (acc &&& 0o7777)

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

  -- runtimeLooksLikeJit
  check "runtimeLooksLikeJit classifies JIT runtimes (trimmed, versioned)" (
    runtimeLooksLikeJit " pypy3.12 " && runtimeLooksLikeJit "/opt/bin/pypy3" &&
    runtimeLooksLikeJit "graalpy" && runtimeLooksLikeJit "node" && runtimeLooksLikeJit "nodejs" &&
    runtimeLooksLikeJit "node20" && runtimeLooksLikeJit "java" && runtimeLooksLikeJit "java21" &&
    runtimeLooksLikeJit "luajit" && runtimeLooksLikeJit "julia-1.11" && !runtimeLooksLikeJit "rpylean" &&
    !runtimeLooksLikeJit "javac" && !runtimeLooksLikeJit "python3" && !runtimeLooksLikeJit ".venv/bin/python" &&
    !runtimeLooksLikeJit "cpython3.15" && !runtimeLooksLikeJit "./bench")

  -- uv runtime auto-provisioning syntax: inline `uv:<python>` (rejecting bracketed `[extras]`) and `[runtimes.<name>]` tables
  let uvInlineOk :=
    (parseInlineUvRuntimeSpec "python3").toOption == some none &&
    (parseInlineUvRuntimeSpec "uv:3.15").toOption == some (some { python := "3.15" }) &&
    (parseInlineUvRuntimeSpec "uv:3.15t").toOption == some (some { python := "3.15t" }) &&
    (parseInlineUvRuntimeSpec "uv:3.15+gil").toOption == some (some { python := "3.15+gil" }) &&
    (parseInlineUvRuntimeSpec "uv:pypy3.12").toOption == some (some { python := "pypy3.12" }) &&
    !(parseInlineUvRuntimeSpec "uv:").isOk &&
    !(parseInlineUvRuntimeSpec "uv:3.15[]").isOk &&
    !(parseInlineUvRuntimeSpec "uv:3.15[format]").isOk &&
    !(parseInlineUvRuntimeSpec "uv:3.15[*]").isOk &&
    !(parseInlineUvRuntimeSpec "uv:-bad").isOk &&
    !(parseInlineUvRuntimeSpec "uv:[format]").isOk
  let uvToml :=
    "[runtimes]\n" ++
    "plain = \"python3\"\n" ++
    "inline_py = \"uv:3.15\"\n" ++
    "[runtimes.cp_all]\n" ++
    "python = \"3.15+gil\"\n" ++
    "python_preference = \"only-system\"\n" ++
    "all_extras = true\n" ++
    "groups = [\"bench\"]\n" ++
    "packages = [\"pytest\"]\n" ++
    "no_dev = true\n" ++
    "no_default_groups = true\n" ++
    "offline = true\n" ++
    "[runtimes.pypy_fmt]\n" ++
    "python = \"pypy3.12\"\n" ++
    "extras = [\"format\"]\n" ++
    "jit = true\n"
  let uvParsedOk ← match ← parseTomlString uvToml with
    | .ok c =>
      pure ((c.runtimeAliases.find? (·.1 == "plain") |>.map Prod.snd) == some "python3" &&
            c.lookupUvRuntime "inline_py" == some { python := "3.15" } &&
            c.lookupUvRuntime "cp_all" == some {
              python := "3.15+gil", pythonPreference := some "only-system",
              allExtras := true, groups := ["bench"], packages := ["pytest"],
              noDev := true, noDefaultGroups := true, offline := true
            } &&
            c.lookupUvRuntime "pypy_fmt" == some { python := "pypy3.12", extras := ["format"], jit := some true } &&
            ({ python := "3.15", extras := ["format"], groups := ["test"] } : UvRuntimeSpec).summary == "uv:3.15+extras(format)+groups(test)" &&
            ({ python := "3.15", allExtras := true } : UvRuntimeSpec).summary == "uv:3.15+all-extras")
    | .error _ => pure false
  let badUvTomls := [
    "[runtimes]\nbad = \"uv:3.15[format]\"\n",
    "[runtimes.bad]\nextras = [\"format\"]\n",
    "[runtimes.bad]\npython = \"3.15\"\nall_extras = true\nextras = [\"format\"]\n",
    "[runtimes.bad]\npython = \"3.15\"\nno_project = true\nextras = [\"format\"]\n",
    "[runtimes.bad]\npython = \"3.15\"\nno_project = true\nno_default_groups = true\n",
    "[runtimes.bad]\npython = \"3.15\"\npython_preference = \"bogus\"\n",
    "[runtimes.bad]\npython = \"-bad\"\n",
    "[runtimes.bad]\npython = \"3.15 bad\"\n",
    "[runtimes.bad]\npython = \"3.15\"\npackages = [\"--evil\"]\n",
    "[runtimes.bad]\npython = \"3.15\"\nunknown_key = true\n"
  ]
  let mut badUvRejected := true
  for t in badUvTomls do
    if (← parseTomlString t).isOk then badUvRejected := false
  -- Post-expansion validation in Config.expandPlaceholders rejects unset/empty or `-`-prefixed CLI flag injection
  let expUnsetPyFail ← match ← parseTomlString "[runtimes.u]\npython = \"${MEL_UNSET_PY_999}\"\n" with
    | .ok c => pure (!(← c.expandPlaceholders "/repo" "test.toml" (fun _ => pure none)).isOk)
    | .error _ => pure false
  let expFlagPyFail ← match ← parseTomlString "[runtimes.u]\npython = \"${MEL_EVIL_PY}\"\n" with
    | .ok c => pure (!(← c.expandPlaceholders "/repo" "test.toml" (fun k => pure (if k == "MEL_EVIL_PY" then some "--system" else none))).isOk)
    | .error _ => pure false
  let expFlagPkgFail ← match ← parseTomlString "[runtimes.u]\npython = \"3.15\"\npackages = [\"${MEL_EVIL_PKG}\"]\n" with
    | .ok c => pure (!(← c.expandPlaceholders "/repo" "test.toml" (fun k => pure (if k == "MEL_EVIL_PKG" then some "--index-url=http://bad" else none))).isOk)
    | .error _ => pure false
  let expEmptyAliasFail ← match ← parseTomlString "[runtimes]\na = \"${MEL_UNSET_RT}\"\n" with
    | .ok c => pure (!(← c.expandPlaceholders "/repo" "test.toml" (fun _ => pure none)).isOk)
    | .error _ => pure false
  let expInlineUvPromoted ← match ← parseTomlString "[uv]\nextras = [\"default_ex\"]\n[runtimes]\na = \"${MEL_UV_SPEC}\"\nb = \"uv:${MEL_PY_VER}\"\n[runtimes.d]\npython = \"${MEL_PY_VER}\"\npython_preference = \"${MEL_PY_PREF}\"\nextras = [\"${MEL_EX}\"]\ngroups = [\"${MEL_GRP}\"]\n" with
    | .ok c =>
      let envFn (k : String) : BaseIO (Option String) := pure <| match k with
        | "MEL_UV_SPEC" => some "uv:3.15+gil"
        | "MEL_PY_VER"  => some "3.15"
        | "MEL_PY_PREF" => some "only-system"
        | "MEL_EX"      => some "fmt"
        | "MEL_GRP"     => some "test"
        | _             => none
      match ← c.expandPlaceholders "/repo" "test.toml" envFn with
      | .ok c2 =>
        pure (c2.lookupUvRuntime "a" == some { python := "3.15+gil", extras := ["default_ex"] } &&
              !c2.runtimeAliases.any (·.1 == "a") &&
              c2.lookupUvRuntime "b" == some { python := "3.15", extras := ["default_ex"] } &&
              c2.lookupUvRuntime "d" == some { python := "3.15", pythonPreference := some "only-system", extras := ["fmt"], groups := ["test"] })
      | .error _ => pure false
    | .error _ => pure false
  let expBadPrefFail ← match ← parseTomlString "[runtimes.d]\npython = \"3.15\"\npython_preference = \"${MEL_BAD_PREF}\"\n" with
    | .ok c => pure (!(← c.expandPlaceholders "/repo" "test.toml" (fun _ => pure (some "bogus"))).isOk)
    | .error _ => pure false
  check "parseInlineUvRuntimeSpec, [runtimes.<name>] tables (incl. python_preference/no_default_groups/offline), and post-expansion validation reject bracketed/malformed/injected configs"
    (uvInlineOk && uvParsedOk && badUvRejected && expUnsetPyFail && expFlagPyFail && expFlagPkgFail && expEmptyAliasFail && expInlineUvPromoted && expBadPrefFail)

  -- All shipped examples/*.toml manifests must parse cleanly with loadConfig!
  let exampleFiles := [
    "examples/jsonschema.toml",
    "examples/referencing.toml",
    "examples/rpylean.toml",
    "examples/rust-criterion.toml",
    "examples/melpomene-self.toml"
  ]
  let mut allExamplesOk := true
  for ef in exampleFiles do
    if ← System.FilePath.pathExists ⟨ef⟩ then
      match ← loadConfig (some ef) "." with
      | .ok cfg =>
        if cfg.benchmarks.isEmpty then allExamplesOk := false
        if ef == "examples/rpylean.toml" then
          let mut totalCells : Nat := 0
          let mut defaultCells : Nat := 0
          for b in cfg.benchmarks do
            match ← Melpomene.Runtime.expandBenchmarkCells cfg b none none "." true (deferUvProvision := true) with
            | .ok cs =>
              totalCells := totalCells + cs.size
              if b.default then defaultCells := defaultCells + cs.size
              for c in cs do
                if c.argv.any (fun t => t.contains "${" || t.contains "{lka" || t.contains "{input}" || t.contains "{runtime}" || t.contains "{repo_root}") then
                  allExamplesOk := false
            | .error _ => allExamplesOk := false
          let checkSt? := cfg.benchmarks.find? (·.id == "check_st")
          let mathlib? := cfg.benchmarks.find? (·.id == "mathlib")
          let limits? := cfg.benchmarks.find? (·.id == "limits_check")
          let cow? := cfg.benchmarks.find? (·.id == "jit_perf_cow")
          let checkStMet := checkSt?.bind (·.metric)
          let jitPerfMet := (cfg.benchmarks.find? (·.id == "jit_perf")).bind (·.metric)
          let checkParMet := (cfg.benchmarks.find? (·.id == "check_parallel")).bind (·.metric)
          let nojitOk := cfg.lookupCmdRuntime "rpylean_nojit" ==
            some { exe := "./rpylean-c", args := ["--jit", "off"], jit := some false }
          let verifyRtExeOk := cfg.verify.any fun v =>
            v.env.any fun (k, val) => k == "RPYLEAN_BIN" && val == "{runtime_exe}"
          let matCheckOk :=
            (checkSt?.map (cfg.hasMultiCellMatrix ·) == some true) &&
            (mathlib?.map (cfg.hasMultiCellMatrix ·) == some false)
          if cfg.buildTimeoutSeconds != some 900 || cfg.minStackMb != some 64 ||
             !cfg.warmWorktrees || totalCells != 28 || defaultCells != 16 ||
             (cfg.defaultBenchmarks.map (·.id)) != ["check_st", "check_parallel", "jit_perf"] ||
             (mathlib?.map (·.default) != some false) ||
             (limits?.map (·.default) != some false) ||
             (cow?.map (·.default) != some false) ||
             !nojitOk || !verifyRtExeOk || !matCheckOk ||
             !cfg.vars.any (·.1 == "lka_tests") || cfg.env.any (·.1 == "LKA_TESTS") ||
             cfg.sharePaths != [".env"] ||
             !cfg.benchmarks.all (fun b => b.blocks == some 8) ||
             checkStMet != some .instructions || jitPerfMet != some .instructions ||
             checkParMet != some .wall ||
             !cfg.ownedPrefixes.contains "pypy_g_*" then
            allExamplesOk := false
        if ef == "examples/jsonschema.toml" then
          let matCellsOk := match cfg.benchmarks.head? with
            | some b =>
              match expandBenchmarkMatrix cfg b none none with
              | .ok pts =>
                pts.map (fun p => (p.displayId, p.runtime?, p.extras?)) ==
                  #[("validate", some "cpython", some { extras := [] }),
                    ("validate[extras=format]", some "cpython", some { extras := ["format"] }),
                    ("validate", some "cpython-ft", some { extras := [] }),
                    ("validate[extras=format]", some "cpython-ft", some { extras := ["format"] }),
                    ("validate", some "pypy", some { extras := [] }),
                    ("validate[extras=format]", some "pypy", some { extras := ["format"] })]
              | .error _ => false
            | none => false
          if cfg.uvDefaults.groups != ["test", "bench"] ||
             cfg.lookupUvRuntime "cpython" != some { python := "3.15", groups := ["test", "bench"] } ||
             cfg.lookupUvRuntime "cpython-ft" != some { python := "3.15t", groups := ["test", "bench"] } ||
             cfg.lookupUvRuntime "pypy" != some { python := "pypy3.12", groups := ["test", "bench"] } ||
             !matCellsOk ||
             !(cfg.verify.any fun v => (v.command.splitOn "virtue").length > 1) then
            allExamplesOk := false
      | .error e =>
        IO.eprintln s!"example config '{ef}' failed to parse: {e}"
        allExamplesOk := false
    else
      allExamplesOk := false
  check "all examples/*.toml manifests parse cleanly via loadConfig (including jsonschema.toml [uv] defaults + 3x2 orthogonal runtime x extras matrix + virtue)" allExamplesOk

  -- [uv] defaults inheritance/overrides, orthogonal UvRuntimeSpec.applyExtrasOverride, and [matrix] / [benchmarks.matrix] Cartesian products + exclude
  let matToml :=
    "[uv]\n" ++
    "groups = [\"test\"]\n" ++
    "python_preference = \"only-system\"\n" ++
    "offline = true\n" ++
    "[runtimes]\n" ++
    "cpython = \"uv:3.15\"\n" ++
    "cpython-ft = \"uv:3.15t\"\n" ++
    "pypy = \"uv:pypy3.12\"\n" ++
    "[runtimes.bare]\n" ++
    "python = \"3.15\"\n" ++
    "no_project = true\n" ++
    "[matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "extras = [[], [\"format\"]]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"inherited\"\n" ++
    "command = \"{runtime} bench.py\"\n" ++
    "[[benchmarks]]\n" ++
    "id = \"custom\"\n" ++
    "command = \"{runtime} bench.py --mode {mode}\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"cpython-ft\", \"pypy\"]\n" ++
    "extras = [[], [\"format\"], \"*\"]\n" ++
    "mode = [\"fast\", \"strict\"]\n" ++
    "args = [\"\", \"--check\"]\n" ++
    "exclude = [\n" ++
    "  { runtime = \"pypy\", extras = [\"format\"] },\n" ++
    "  { runtime = \"pypy\", extras = \"*\" },\n" ++
    "  { mode = \"strict\", args = \"--check\" }\n" ++
    "]\n" ++
    "[benchmarks.matrix.env]\n" ++
    "OPT = [\"0\", \"2\"]\n"
  let matParsedOk ← match ← parseTomlString matToml with
    | .ok cfg =>
      let inhOk := match cfg.benchmarks[0]? with
        | some b =>
          match expandBenchmarkMatrix cfg b none none with
          | .ok pts =>
            pts.map (fun p => (p.displayId, p.runtime?, p.extras?)) ==
              #[("inherited", some "cpython", some { extras := [] }),
                ("inherited[extras=format]", some "cpython", some { extras := ["format"] }),
                ("inherited", some "pypy", some { extras := [] }),
                ("inherited[extras=format]", some "pypy", some { extras := ["format"] })]
          | .error _ => false
        | none => false
      let custOk := match cfg.benchmarks[1]? with
        | some b =>
          match expandBenchmarkMatrix cfg b none none with
          | .ok pts =>
            -- Total before exclude: 3 rt * 3 extras * 2 mode * 2 args * 2 env = 72
            -- pypy + format (8) and pypy + * (8) -> 56; mode=strict + args=--check on remaining 7 (rt,ex) * 2 env = 14 -> 42
            let singleRtExOk := match expandBenchmarkMatrix cfg b none (some "cpython") (some { extras := ["format"] }) with
              | .ok sp =>
                -- 1 rt * 1 ex * (2 mode * 2 args - 1 excluded) * 2 env = 6
                sp.size == 6 && sp.all (fun p => p.runtime? == some "cpython" && p.extras? == some { extras := ["format"] })
              | .error _ => false
            -- `--runtime pypy` without `--extra` still excludes pypy+format and pypy+* (only extras=[] remains -> 6 cells!)
            let pypyOnlyRtOk := match expandBenchmarkMatrix cfg b none (some "pypy") none with
              | .ok sp => sp.size == 6 && sp.all (fun p => p.runtime? == some "pypy" && p.extras? == some { extras := [] })
              | .error _ => false
            -- Explicit `--runtime pypy --extra format` overrides the `{ runtime="pypy", extras=["format"] }` rule (6 cells!)
            let pypyExplicitExOk := match expandBenchmarkMatrix cfg b none (some "pypy") (some { extras := ["format"] }) with
              | .ok sp => sp.size == 6 && sp.all (fun p => p.runtime? == some "pypy" && p.extras? == some { extras := ["format"] })
              | .error _ => false
            pts.size == 42 &&
            !(pts.any fun p => p.runtime? == some "pypy" && (p.extras? == some { extras := ["format"] } || p.extras? == some { allExtras := true })) &&
            !(pts.any fun p => p.varSubsts.contains ("mode", "strict") && p.extraArgs == "--check") &&
            singleRtExOk && pypyOnlyRtOk && pypyExplicitExOk
          | .error _ => false
        | none => false
      let bareOk := cfg.lookupUvRuntime "bare" == some {
        python := "3.15", pythonPreference := some "only-system", noProject := true, offline := true
      }
      pure (inhOk && custOk && bareOk)
    | .error e => IO.eprintln s!"matrix parse failed: {e}"; pure false
  -- Compound exclude rules under orthogonal `--runtime` and `--extra` / `--no-extras`,
  -- plus explicit `extras = []` clearing `[uv] extras = ["format"]`!
  let compoundAndClearOk ← match ← parseTomlString (
    "[uv]\nextras = [\"format\"]\n" ++
    "[runtimes]\nuvpy = \"uv:3.15\"\n" ++
    "[[benchmarks]]\nid = \"c\"\ncommand = \"{runtime} bench.py\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"uv:3.15\", \"pypy\", \"uvpy\"]\n" ++
    "extras = [[], [\"format\"], [\"dev\"]]\n" ++
    "args = [\"--fast\", \"--slow\"]\n" ++
    "exclude = [\n" ++
    "  { runtime = \"pypy\", extras = [\"dev\"] },\n" ++
    "  { runtime = \"pypy\", extras = [], args = \"--slow\" },\n" ++
    "  { runtime = \"uvpy\", extras = [\"format\"], args = \"--slow\" }\n" ++
    "]\n"
  ) with
    | .ok cfg =>
      match cfg.benchmarks[0]? with
      | some b =>
        let fullOk := match expandBenchmarkMatrix cfg b none none with
          | .ok pts =>
            pts.any (fun p => p.runtime? == some "uv:3.15" && p.extras? == some { extras := [] } && p.displayId.contains "extras=none") &&
            pts.any (fun p => p.runtime? == some "uv:3.15" && p.extras? == some { extras := ["dev"] } && p.displayId.contains "extras=dev")
          | .error _ => false
        -- `--runtime pypy --no-extras` triggers `{ runtime="pypy", extras=[], args="--slow" }` -> only `--fast`
        let rtPypyNoExOk := match expandBenchmarkMatrix cfg b none (some "pypy") (some { extras := [] }) with
          | .ok pts => pts.size == 1 && pts[0]!.extraArgs == "--fast"
          | .error _ => false
        -- `--runtime pypy --extra dev` overrides `{ runtime="pypy", extras=["dev"] }` -> both `--fast` and `--slow`
        let rtPypyDevOk := match expandBenchmarkMatrix cfg b none (some "pypy") (some { extras := ["dev"] }) with
          | .ok pts => pts.size == 2
          | .error _ => false
        -- `--runtime uvpy --extra format` triggers `{ runtime="uvpy", extras=["format"], args="--slow" }` -> only `--fast`
        let rtUvpyFmtOk := match expandBenchmarkMatrix cfg b none (some "uvpy") (some { extras := ["format"] }) with
          | .ok pts => pts.size == 1 && pts[0]!.extraArgs == "--fast"
          | .error _ => false
        pure (fullOk && rtPypyNoExOk && rtPypyDevOk && rtUvpyFmtOk)
      | none => pure false
    | .error _ => pure false
  -- Explicit `--runtime pypy --input huge` MUST override `exclude = [{ runtime = "pypy", input = "huge" }]`
  let inputExcludeOverrideOk ← match ← parseTomlString (
    "[[benchmarks]]\nid = \"inp_ex\"\ncommand = \"{runtime} bench.py {input}\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "input = [\"small\", \"huge\"]\n" ++
    "exclude = [{ runtime = \"pypy\", input = \"huge\" }]\n"
  ) with
    | .ok cfg =>
      match cfg.benchmarks[0]? with
      | some b =>
        let pypyOnly := match expandBenchmarkMatrix cfg b none (some "pypy") none with
          | .ok pts => pts.size == 1 && pts[0]!.inputOverride? == some "small"
          | .error _ => false
        let pypyHuge := match expandBenchmarkMatrix cfg b (some "huge") (some "pypy") none with
          | .ok pts => pts.size == 1 && pts[0]!.inputOverride? == some "huge"
          | .error _ => false
        pure (pypyOnly && pypyHuge)
      | none => pure false
    | .error _ => pure false
  check "Config ruleForcedByCli allows explicit --runtime + --input to override matrix.exclude while keeping --runtime-only exclusion active" inputExcludeOverrideOk
  let bigMatRejected ← match ← parseTomlString (
    "[[benchmarks]]\nid = \"big\"\ncommand = \"echo {a} {b} {c}\"\n" ++
    "[benchmarks.matrix]\na = [\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\"]\n" ++
    "b = [\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\"]\nc = [\"1\",\"2\",\"3\",\"4\",\"5\"]\n"
  ) with
    | .ok cfg =>
      match cfg.benchmarks[0]? with
      | some b => pure (!(expandBenchmarkMatrix cfg b none none).isOk)
      | none   => pure false
    | .error _ => pure false
  let applyExtrasOk :=
    let base : UvRuntimeSpec := { python := "3.15", extras := ["default_ex"] }
    let bare : UvRuntimeSpec := { python := "3.15", noProject := true }
    (base.applyExtrasOverride { extras := ["dev", "format"] }).toOption == some { python := "3.15", extras := ["dev", "format"] } &&
    (base.applyExtrasOverride { extras := [] }).toOption == some { python := "3.15", extras := [] } &&
    (base.applyExtrasOverride { allExtras := true }).toOption == some { python := "3.15", extras := [], allExtras := true } &&
    (bare.applyExtrasOverride { extras := [] }).toOption == some bare &&
    !(bare.applyExtrasOverride { extras := ["format"] }).isOk &&
    !(bare.applyExtrasOverride { allExtras := true }).isOk
  -- Explicit `all_extras = false` on `[runtimes.<name>]` MUST NOT wipe inherited `[uv] extras`!
  let allExtrasFalsePreservesOk ← match ← parseTomlString (
    "[uv]\nextras = [\"format\"]\n" ++
    "[runtimes.cp]\npython = \"3.15\"\nall_extras = false\n"
  ) with
    | .ok c  => pure (c.lookupUvRuntime "cp" == some { python := "3.15", extras := ["format"], allExtras := false })
    | .error _ => pure false
  let badMatTomls := [
    "[benchmarks.matrix]\n",
    "[matrix]\nextras = [[], [\"fmt\"]]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\nruntimes = [\"py\"]\n[benchmarks.matrix]\nruntime = [\"py\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"echo hi\"\n[benchmarks.matrix]\nextras = [[], [\"fmt\"]]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntimes = [\"py\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"cpython[dev]\"]\nextras = [[], [\"format\"]]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\nruntimes = [\"uv:3.15[format]\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nunused_var = [\"1\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{repo_root}/x\"\n[benchmarks.matrix]\nrepo_root = [\"a\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{harness_root}/x\"\n[benchmarks.matrix]\nharness_root = [\"a\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nexclude = [{ runtimes = \"py\" }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nexclude = [{ runtime = \"pypy3\" }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nextras = [[], [\"fmt\"]]\nexclude = [{ extras = [\"typo\"] }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nargs = [\"--fast\"]\nexclude = [{ args = \"--bogus\" }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x {mode}\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nmode = [\"fast\"]\nexclude = [{ mode = \"typo\" }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nexclude = [{ args = \"--slow\" }]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\nexclude = [{ env = { A = \"999\" } }]\n[benchmarks.matrix.env]\nA = [\"1\"]\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"{runtime} x\"\n[benchmarks.matrix]\nruntime = [\"py\"]\n[benchmarks.matrix.env]\n\"A\" = [\"1\"]\n\" A \" = [\"2\"]\n"
  ]
  let mut badMatRejected := true
  for t in badMatTomls do
    if (← parseTomlString t).isOk then badMatRejected := false
  check "[uv] defaults (inheritance + all_extras=false + no_project override), orthogonal applyExtrasOverride, compound exclude under --runtime/--extra, and [matrix]/[benchmarks.matrix] validation work cleanly"
    (matParsedOk && compoundAndClearOk && bigMatRejected && applyExtrasOk && allExtrasFalsePreservesOk && badMatRejected)

  -- min_stack_mb (top-level, [[benchmarks]], [[verify]]) and metric ([objectives], [[benchmarks]])
  let stackMetricOk ← match ← parseTomlString (
    "min_stack_mb = 32\n" ++
    "[objectives]\nmetric = \"instructions\"\n" ++
    "[[benchmarks]]\nid = \"a\"\ncommand = \"echo a\"\n" ++
    "[[benchmarks]]\nid = \"b\"\ncommand = \"echo b\"\nmin_stack_mb = 64\nmetric = \"minor-faults\"\n" ++
    "[[benchmarks]]\nid = \"s\"\ncommand = \"echo s\"\nsuite = true\n" ++
    "[[verify]]\nname = \"v\"\ncommand = \"true\"\nmin_stack_mb = 48\n"
  ) with
    | .ok cfg =>
      let bA := cfg.benchmarks[0]?
      let bB := cfg.benchmarks[1]?
      let bS := cfg.benchmarks[2]?
      let v0 := cfg.verify[0]?
      pure (
        cfg.minStackMb == some 32 && cfg.metric == .instructions &&
        cfg.effectiveMinStackBytes bA none == 32 * 1024 * 1024 &&
        cfg.effectiveMinStackBytes bB none == 64 * 1024 * 1024 &&
        cfg.effectiveMinStackBytes bB (some 16) == 16 * 1024 * 1024 &&
        cfg.effectiveMetric bA none == .instructions &&
        cfg.effectiveMetric bB none == .minorFaults &&
        cfg.effectiveMetric bB (some .cycles) == .cycles &&
        -- Suite benchmarks default to `.wall` rather than inheriting `[objectives] metric`,
        -- while explicit CLI `--metric` on a suite propagates so compare fails closed!
        cfg.effectiveMetric bS none == .wall &&
        cfg.effectiveMetric bS (some .instructions) == .instructions &&
        cfg.effectiveMetric none none (isSuite := true) == .wall &&
        cfg.effectiveMetric none (some .instructions) (isSuite := true) == .instructions &&
        (v0.bind (·.minStackMb)) == some 48 &&
        (v0.map (cfg.effectiveVerifyMinStackBytes · none)) == some (48 * 1024 * 1024) &&
        (v0.map (cfg.effectiveVerifyMinStackBytes · (some 16))) == some (16 * 1024 * 1024))
    | .error _ => pure false
  let badStackMetricTomls := [
    "min_stack_mb = 0\n",
    "min_stack_mb = \"64\"\n",
    "[objectives]\nmetric = \"bogus\"\n",
    "[objectives]\nmetric = 42\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"echo a\"\nmin_stack_mb = 0\n",
    "[[benchmarks]]\nid = \"a\"\ncommand = \"echo a\"\nmetric = \"unknown\"\n",
    "[[benchmarks]]\nid = \"s\"\ncommand = \"echo s\"\nsuite = true\nmetric = \"instructions\"\n",
    "[[verify]]\ncommand = \"true\"\nmin_stack_mb = 0\n"
  ]
  let mut badStackMetricRejected := true
  for t in badStackMetricTomls do
    if (← parseTomlString t).isOk then badStackMetricRejected := false
  check "Config parses min_stack_mb and CompareMetric with CLI > bench > top-level precedence and rejects invalid values or suite+non-wall metric"
    (stackMetricOk && badStackMetricRejected)

  -- build_timeout_seconds, [vars] sequential expansion, single-pass expandBracedPlaceholders,
  -- injection safety, and symmetric expandBenchmarkMatrixPair
  let buildToOk ← match ← parseTomlString "build_timeout_seconds = 900\n" with
    | .ok cfg => pure (cfg.buildTimeoutSeconds == some 900 && cfg.effectiveBuildTimeoutMs == 900000)
    | .error _ => pure false
  let buildToDefOk ← match ← parseTomlString "build_cmd = false\n" with
    | .ok cfg => pure (cfg.buildTimeoutSeconds.isNone && cfg.effectiveBuildTimeoutMs == 300000)
    | .error _ => pure false
  let badBuildTo := ["build_timeout_seconds = 0\n", "build_timeout_seconds = \"900\"\n", "build_timeout_seconds = false\n"]
  let mut badBuildToRejected := true
  for t in badBuildTo do
    if (← parseTomlString t).isOk then badBuildToRejected := false
  let mockLookup (k : String) : BaseIO (Option String) := pure <| match k with
    | "SP_DIR"    => some "/opt/my data"
    | "LIVE_INJ"  => some "{input}/{runtime}/{repo_root}/{z_base}/${OTHER}"
    | "HARN_INJ"  => some "{harness_root}"
    | "NUL_VAR"   => some "bad\x00val"
    | _           => none
  -- Sequential `[vars]` declaration order (`z_base` before `a_sub`), propagation into `[env]`,
  -- `[runtimes]`, `[uv]`, `[matrix]`, `build_cmd`, `[[benchmarks]]`, `[[verify]]`, shell `${x}`
  -- preservation, and zero placeholder re-expansion from live env values!
  let varsToml :=
    "build_cmd = \"/bin/echo {a_sub}\"\n" ++
    "[vars]\n" ++
    "z_base = \"${UNSET_Z:-{repo_root}/my data}\"\n" ++
    "a_sub = \"${UNSET_A:-{z_base}/sub}\"\n" ++
    "inj = \"${LIVE_INJ}\"\n" ++
    "x = \"SHOULD_NOT_CLOBBER_SHELL\"\n" ++
    "py_pref = \"only-system\"\n" ++
    "[uv]\n" ++
    "python_preference = \"{py_pref}\"\n" ++
    "[runtimes]\n" ++
    "mybin = \"{z_base}/bin/tool\"\n" ++
    "[env]\n" ++
    "EXPORTED = \"{a_sub}/env\"\n" ++
    "[[benchmarks]]\n" ++
    "id = \"b1\"\n" ++
    "command = \"/bin/echo {a_sub}/{input} {inj}\"\n" ++
    "scales = [\"s1\"]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"sh_dbl\"\n" ++
    "command = '/bin/sh -c \"x=1; echo ${x} {z_base}\"'\n" ++
    "[[benchmarks]]\n" ++
    "id = \"no_inp_inj\"\n" ++
    "command = \"/bin/echo {inj}\"\n" ++
    "[[verify]]\n" ++
    "name = \"v1\"\n" ++
    "command = \"/bin/echo {a_sub}\"\n"
  let varsOk ← match ← parseTomlString varsToml with
    | .error _ => pure false
    | .ok rawCfg =>
      match ← rawCfg.expandPlaceholders "/my repo" "test.toml" mockLookup with
      | .error _ => pure false
      | .ok cfg =>
        match cfg.benchmarks with
        | [b1, bSh, bNoInp] =>
          let bBuild := Melpomene.Runtime.resolveBuildArgv cfg false
          let rB1 ← Melpomene.Runtime.resolveTemplateArgvWithUvIO b1.command b1.scales none true none false cfg.runtimeAliases [] cfg.repoRoot (vars := cfg.vars)
          let rSh ← Melpomene.Runtime.resolveTemplateArgvWithUvIO bSh.command [] none true none false cfg.runtimeAliases [] cfg.repoRoot (vars := cfg.vars)
          let rNoInp ← Melpomene.Runtime.resolveTemplateArgvWithUvIO bNoInp.command [] none true none false cfg.runtimeAliases [] cfg.repoRoot (vars := cfg.vars)
          let rVer ← Melpomene.Runtime.expandVerifyGates cfg #[] "." false none
          let vCmdOk := match rVer with
            | .ok #[g0] => g0.argv == #["/bin/echo", "/my repo/my data/sub"] &&
                           g0.command == "/bin/echo /my repo/my data/sub"
            | _ => false
          pure (cfg.uvDefaults.pythonPreference == some "only-system" &&
                (cfg.runtimeAliases.find? (·.1 == "mybin") |>.map Prod.snd) == some "/my repo/my data/bin/tool" &&
                cfg.env == [("EXPORTED", "/my repo/my data/sub/env")] &&
                bBuild.toOption == some (some #["/bin/echo", "/my repo/my data/sub"]) &&
                rB1.toOption.map (·.1) == some #["/bin/echo", "/my repo/my data/sub/s1", "{input}/{runtime}/{repo_root}/{z_base}/${OTHER}"] &&
                rSh.toOption.map (·.1) == some #["/bin/sh", "-c", "x=1; echo ${x} /my repo/my data"] &&
                rNoInp.toOption.map (·.1) == some #["/bin/echo", "{input}/{runtime}/{repo_root}/{z_base}/${OTHER}"] &&
                vCmdOk)
        | _ => pure false
  let badVarsTomls := [
    "[vars]\nruntime = \"x\"\n",
    "[vars]\ninput = \"x\"\n",
    "[vars]\nrepo_root = \"x\"\n",
    "[vars]\nharness_root = \"x\"\n",
    "[vars]\nextras = \"x\"\n",
    "[vars]\n1bad = \"x\"\n",
    "[vars]\na-b = \"x\"\n"
  ]
  let mut badVarsRejected := true
  for t in badVarsTomls do
    if (← parseTomlString t).isOk then badVarsRejected := false
  let badVarsExpOk ← do
    let rNul ← match ← parseTomlString "[vars]\nbad = \"${NUL_VAR}\"\n" with
      | .ok c => c.expandPlaceholders "/r" "t.toml" mockLookup
      | .error e => pure (.error e)
    let rHarn ← match ← parseTomlString "[vars]\nbad = \"${HARN_INJ}\"\n" with
      | .ok c => c.expandPlaceholders "/r" "t.toml" mockLookup
      | .error e => pure (.error e)
    let rMatHarn ← match ← parseTomlString "[[benchmarks]]\nid = \"m\"\ncommand = \"/bin/echo {x}\"\n[benchmarks.matrix]\nx = [\"${HARN_INJ}\"]\n" with
      | .ok c => c.expandPlaceholders "/r" "t.toml" mockLookup
      | .error e => pure (.error e)
    pure (!rNul.isOk && !rHarn.isOk && !rMatHarn.isOk)
  -- Symmetric `expandBenchmarkMatrixPair` checks: extras axis preserved for uv×uv, symmetric
  -- exclusions in both directions, fail-closed on `--bench` (`allowEmpty=false`), symmetric
  -- empty skip on `--all` (`allowEmpty=true`), compound CLI `--input` rules, empty `args = ""`,
  -- and no stale `b.env` contamination!
  let matPairToml :=
    "[runtimes]\n" ++
    "cpython = \"uv:3.15\"\n" ++
    "pypy = \"uv:pypy3.12\"\n" ++
    "[[benchmarks]]\n" ++
    "id = \"ex_uv\"\n" ++
    "command = \"{runtime} -c 'print(1)'\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "extras = [[], [\"format\"]]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"ex_excl\"\n" ++
    "command = \"{runtime} -c 'print(1)'\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "extras = [[], [\"format\"]]\n" ++
    "exclude = [{ runtime = \"pypy\", extras = [\"format\"] }]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"only_x\"\n" ++
    "command = \"{runtime} {input}\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "input = [\"x\"]\n" ++
    "exclude = [{ runtime = \"pypy\", input = \"x\" }]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"cmp_arg\"\n" ++
    "command = \"{runtime} {input}\"\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "input = [\"big\"]\n" ++
    "args = [\"\", \"--foo\"]\n" ++
    "exclude = [{ runtime = \"pypy\", input = \"big\", args = \"--foo\" }, { runtime = \"pypy\", args = \"\" }]\n" ++
    "[[benchmarks]]\n" ++
    "id = \"env_ov\"\n" ++
    "command = \"{runtime} -c 'print(1)'\"\n" ++
    "env = { MODE = \"a\" }\n" ++
    "[benchmarks.matrix]\n" ++
    "runtime = [\"cpython\", \"pypy\"]\n" ++
    "env = { MODE = [\"a\", \"b\"] }\n" ++
    "exclude = [{ runtime = \"pypy\", env = { MODE = \"a\" } }]\n"
  let matPairOk ← match ← parseTomlString matPairToml with
    | .error _ => pure false
    | .ok cfg =>
      match cfg.benchmarks with
      | [bUv, bExcl, bOnlyX, bCmpArg, bEnvOv] =>
        let pUv := expandBenchmarkMatrixPair cfg bUv "cpython" "pypy" none none none false false
        let pEx1 := expandBenchmarkMatrixPair cfg bExcl "cpython" "pypy" none none none false false
        let pEx2 := expandBenchmarkMatrixPair cfg bExcl "pypy" "cpython" none none none false false
        let pOxBench1 := expandBenchmarkMatrixPair cfg bOnlyX "cpython" "pypy" none none none true false
        let pOxBench2 := expandBenchmarkMatrixPair cfg bOnlyX "pypy" "cpython" none none none true false
        let pOxAll1 := expandBenchmarkMatrixPair cfg bOnlyX "cpython" "pypy" none none none true true
        let pOxAll2 := expandBenchmarkMatrixPair cfg bOnlyX "pypy" "cpython" none none none true true
        let pOxForced := expandBenchmarkMatrixPair cfg bOnlyX "cpython" "pypy" (some "x") none none true false
        -- Even with `--input big`, `{ runtime = "pypy", input = "big", args = "--foo" }` AND
        -- `{ runtime = "pypy", args = "" }` BOTH still apply because `args` was NOT forced -> 0 cells!
        let pCmp1 := expandBenchmarkMatrixPair cfg bCmpArg "cpython" "pypy" (some "big") none none true false
        let pCmp2 := expandBenchmarkMatrixPair cfg bCmpArg "pypy" "cpython" (some "big") none none true false
        -- Stale `b.env = { MODE = "a" }` must NOT exclude `envRow = [("MODE", "b")]`!
        let pEnv1 := expandBenchmarkMatrixPair cfg bEnvOv "cpython" "pypy" none none none true false
        let pEnv2 := expandBenchmarkMatrixPair cfg bEnvOv "pypy" "cpython" none none none true false
        pure (
          pUv.toOption.map (·.map (·.displayId)) == some #["ex_uv", "ex_uv[extras=format]"] &&
          pEx1.toOption.map (·.map (·.displayId)) == some #["ex_excl"] &&
          pEx2.toOption.map (·.map (·.displayId)) == some #["ex_excl"] &&
          !pOxBench1.isOk && !pOxBench2.isOk &&
          pOxAll1.toOption == some #[] && pOxAll2.toOption == some #[] &&
          pOxForced.toOption.map Array.size == some 1 &&
          !pCmp1.isOk && !pCmp2.isOk &&
          pEnv1.toOption.map (·.map (·.displayId)) == some #["env_ov[MODE=b]"] &&
          pEnv2.toOption.map (·.map (·.displayId)) == some #["env_ov[MODE=b]"])
      | _ => pure false
  check "Config parses build_timeout_seconds & [vars] (sequential, injection-safe, shell ${...} untouched, VerifyOutcome aligned) and expandBenchmarkMatrixPair is symmetric & fail-closed"
    (buildToOk && buildToDefOk && badBuildToRejected && varsOk && badVarsRejected && badVarsExpOk && matPairOk)

  -- Per-benchmark `[[benchmarks]].blocks` parsing, validation, and `Config.effectiveBlocks` precedence
  let benchBlocksToml :=
    "[objectives]\nblocks = 32\n" ++
    "[[benchmarks]]\nid = \"fast\"\ncommand = \"echo ok\"\nblocks = 8\n" ++
    "[[benchmarks]]\nid = \"def\"\ncommand = \"echo ok\"\n"
  let benchBlocksOk ← match ← parseTomlString benchBlocksToml with
    | .ok cfg =>
      match cfg.benchmarks with
      | [bFast, bDef] =>
        pure (
          bFast.blocks == some 8 &&
          bDef.blocks == none &&
          cfg.effectiveBlocks (some bFast) (some 12) == (12, true) &&
          cfg.effectiveBlocks (some bFast) none == (8, true) &&
          cfg.effectiveBlocks (some bDef) none == (32, false) &&
          cfg.effectiveBlocks none none == (32, false) &&
          cfg.effectiveBlocks none (some 6) == (6, true))
      | _ => pure false
    | .error _ => pure false
  let badBenchBlocksZero ← parseTomlString "[[benchmarks]]\nid = \"a\"\ncommand = \"echo ok\"\nblocks = 0\n"
  let badBenchBlocksNeg  ← parseTomlString "[[benchmarks]]\nid = \"a\"\ncommand = \"echo ok\"\nblocks = -1\n"
  let badBenchBlocksStr  ← parseTomlString "[[benchmarks]]\nid = \"a\"\ncommand = \"echo ok\"\nblocks = \"8\"\n"
  check "Config parses [[benchmarks]].blocks, enforces effectiveBlocks precedence/isExplicit, and rejects invalid blocks (0, -1, string)"
    (benchBlocksOk && !badBenchBlocksZero.isOk && !badBenchBlocksNeg.isOk && !badBenchBlocksStr.isOk)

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
    applyMemoryGate (.inconclusive "differential_drift") 100 150 2500 == .memRegression 5000 &&
    applyMemoryGate (.inconclusive "e_core_skew") 100 150 2500 == .memRegression 5000 &&
    applyMemoryGate .dominantWin 100 150 2500 == .memRegression 5000 &&
    applyMemoryGate .regression 100 150 2500 == .regression &&
    applyMemoryGate .parityMismatch 100 150 2500 == .parityMismatch &&
    applyMemoryGate (.inconclusive "differential_drift") 100 120 2500 == .inconclusive "differential_drift" &&
    applyVerifyGate .parityMismatch (some "pytest") == .parityMismatch)
  check "effectiveBlockParams enforces uMax >= max 4 minWin and raises JIT floor to 32" (
    effectiveBlockParams 16 8 false == (16, 8) &&
    effectiveBlockParams 2 2 false == (4, 2) &&
    effectiveBlockParams 8 16 false == (16, 16) &&
    effectiveBlockParams 16 8 true == (32, 32) &&
    effectiveBlockParams 64 48 true == (64, 48))
  check "effectiveBlockParamsWithOverrides honors explicit uMax/minWin overrides on JIT while preserving safe defaults" (
    -- Default JIT (false, false) matches effectiveBlockParams (32, 32)
    effectiveBlockParamsWithOverrides 16 8 true false false == (32, 32) &&
    effectiveBlockParamsWithOverrides 16 8 true false false == effectiveBlockParams 16 8 true &&
    effectiveBlockParamsWithOverrides 64 48 true false false == effectiveBlockParams 64 48 true &&
    -- Explicit uMax on JIT
    effectiveBlockParamsWithOverrides 8 8 true true false == (8, 8) &&
    effectiveBlockParamsWithOverrides 64 16 true true false == (64, 32) &&
    effectiveBlockParamsWithOverrides 2 2 true true false == (4, 4) &&
    -- Explicit minWin on JIT
    effectiveBlockParamsWithOverrides 16 8 true true true == (16, 8) &&
    effectiveBlockParamsWithOverrides 32 8 true false true == (32, 8) &&
    -- Non-JIT
    effectiveBlockParamsWithOverrides 8 8 false true false == (8, 8) &&
    effectiveBlockParamsWithOverrides 2 2 false true false == (4, 2) &&
    effectiveBlockParamsWithOverrides 8 16 false false true == (16, 16))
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
  let ciZero := deltaCi95Bps b32 b32
  let bNoisy := [1000, 1020, 990, 1010, 1005, 995, 1015, 985]
  let cNoisy := [900, 910, 895, 905, 902, 898, 908, 892]
  let ciNoisy := deltaCi95Bps bNoisy cNoisy
  -- Positive AR(1) autocorrelation (0 < rho <= 0.45): compare against shuffled i.i.d. version with same marginal variance
  let bAr := List.replicate 16 10000
  let cAr := [9020, 9010, 8985, 8990, 9015, 9005, 8980, 8992, 9018, 9008, 8982, 8995, 9012, 9002, 8988, 8998]
  let cIid := [9020, 8980, 9018, 8982, 9015, 8985, 9012, 8988, 9010, 8990, 9008, 8992, 9005, 8995, 9002, 8998]
  let arWider := match deltaCi95Bps bAr cAr, deltaCi95Bps bAr cIid with
    | some (loA, hiA), some (loI, hiI) =>
      let rAr := linearPairedDiffs bAr cAr (mkRat (cAr.foldl (· + ·) 0 : Nat) (bAr.foldl (· + ·) 0))
      marriottPopeRho rAr > 0 && !hasDifferentialDrift rAr && (hiA - loA) > (hiI - loI)
    | _, _ => false
  -- Positive delta (regression) CI, non-drifting dfEff=none (n=4, 0 < rho <= 0.45), and mismatched lengths
  let ciRegOk := match deltaCi95Bps cNoisy bNoisy with
    | some (lo, hi) => lo > 1000 && hi > 1100 && lo <= hi
    | none => false
  let rN4 := linearPairedDiffs [1000, 1000, 1000, 1000] [1010, 995, 998, 997] 1
  let ciN4SmallRho := !hasDifferentialDrift rN4 && dfEffOpt rN4 == none &&
    (deltaCi95Bps [1000, 1000, 1000, 1000] [1010, 995, 998, 997]).isNone
  let ciDrift := deltaCi95Bps (List.replicate 8 1000) [1000, 1010, 1020, 1030, 1040, 1050, 1060, 1070]
  let ciMismatch := deltaCi95Bps bNoisy (cNoisy ++ [900, 900])
  check "deltaCi95Bps covers outward rounding, AR(1) widening, positive regression delta, drift/dfEff=none, and length mismatch" (
    ciZero == some (0, 0) && ciNoisy == some (-1050, -970) && arWider && ciRegOk &&
    ciMismatch == ciNoisy && ciN4SmallRho && ciDrift.isNone &&
    (deltaCi95Bps [100, 100, 100] [90, 90, 90]).isNone &&
    (deltaCi95Bps [0, 0, 0, 0] [0, 0, 0, 0]).isNone)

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
  for blk in 0...<16 do
    let jitter : Nat := if blk % 2 == 0 then 101 else 99
    let bRow := wideWarm.map fun w => (w * jitter) / 100
    let cRow := wideWarm.map fun w => (w * (jitter - 10)) / 100
    let (bAgg, cAgg) := normalizeSuiteBlock bRow cRow wideW
    wideBaseAgg := wideBaseAgg ++ [bAgg]
    wideCandAgg := wideCandAgg ++ [cAgg]
  let wideCiOk := match deltaCi95Bps wideBaseAgg wideCandAgg with
    | some (lo, hi) => lo > -1200 && hi < -800 && lo <= hi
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
    suiteEarlyStopVerdict aggWin #[evalsWin[0]!, { evalsEq[1]! with deltaBps := 250, deltaCeilBps := 250 }] 16 200 0 == none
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

  -- finalizeSuiteDecision tests (broad win, provisional win, targeted win/provisional, reg, drift, regWarn, regBps guard, dfEff=none, mixed, equiv, underpowered)
  -- suiteDriftThreshold m = m / 3 (0 for m < 3; 1 for m = 3..5; 3 for m = 9..11; > 1/3 untestable fails closed).
  -- Any untestable case with `slowUntestable = true` (e.g. step/cliff regression via `evalSuiteCasesHolm`)
  -- immediately blocks positive certifications even when isolated.
  let m12Clean : Array SuiteCaseEval :=
    #[evalsWin[0]!] ++ Array.replicate 11 evalsEq[1]!
  let m12OneNonSlowDrift := m12Clean.set! 11 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }
  let m12OneSlowDrift := m12Clean.set! 11 { evalsEq[1]! with driftBlocked := true, slowUntestable := true, deltaBps := 250, deltaCeilBps := 250 }
  let m12Disjoint5 :=
    ((((m12Clean.set! 7 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 })
      |>.set! 8 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 })
      |>.set! 9 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 })
      |>.set! 10 { evalsEq[1]! with dfEff := none, deltaBps := -10, deltaCeilBps := -10 })
      |>.set! 11 { evalsEq[1]! with dfEff := none, deltaBps := -10, deltaCeilBps := -10 }
  let smallSuiteSingleDriftBlocked :=
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, slowUntestable := true, deltaBps := 380, deltaCeilBps := 380 }] 1 16 100 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }] 1 16 100 0).verdict == .inconclusive "differential_drift"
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
    (finalizeSuiteDecision aggWin evalsStep 1 16 100 0).verdict == .inconclusive "differential_drift"
  -- Direct end-to-end evalSuiteCasesHolm test: underpowered -3% regression triggers regWarn (not regCert),
  -- while a noisy H0 -2.5% dip on a 40-case suite (high CV, not significant vs 1+regBps or 0.05/40)
  -- does NOT trigger regWarn and does NOT false-block EQUIVALENT / DOMINANT_WIN!
  let cWarn32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 990 else 1070
  let evalsWarn := evalSuiteCasesHolm #[b32, b32] #[cFast32, cWarn32] plan32 100 200
  let directRegWarnOk := !evalsWarn[1]!.regCert && evalsWarn[1]!.regWarn
  -- 40-case noisy suite (ALL 40 cases have real alternating noise, NOT 39 constants!):
  -- case 0 has noisy -2.5% sample dip (mean 1025, +/-15% noise -> t_0 ~ 0.9 < t_crit(0.05/40)),
  -- cases 1..39 have +/-10%..14% zero-mean noise -> NONE may fire regWarn (no H0 blowup!).
  -- In c40Real6, case 0 has genuine -6% shift (mean 1060, +/-7% noise -> t_0 ~ 4.8 > 3.29) -> MUST fire regWarn!
  let cNoisyDip32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 875 else 1175
  let cTrue6Pct32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 990 else 1130
  let mkNoisyH0 (idx : Nat) : List Nat :=
    let amp := 90 + (idx % 5) * 15
    (List.range 32).map fun i => if (i + idx) % 2 == 0 then 1000 - amp else 1000 + amp
  let b40 : Array (List Nat) := Array.replicate 40 b32
  let c40Noisy : Array (List Nat) := (#[cNoisyDip32] ++ (Array.range 39).map mkNoisyH0)
  let c40Real6 : Array (List Nat) := (#[cTrue6Pct32] ++ (Array.range 39).map mkNoisyH0)
  let evals40Noisy := evalSuiteCasesHolm b40 c40Noisy plan32 100 200
  let evals40Real6 := evalSuiteCasesHolm b40 c40Real6 plan32 100 200
  -- Also check no cliff between regBps = 0 and regBps = 1 on noisy H0 dip AND harmless in-ROPE -0.8% shift!
  let evals40Reg0 := evalSuiteCasesHolm b40 c40Noisy plan32 100 0
  let evals40Reg1 := evalSuiteCasesHolm b40 c40Noisy plan32 100 1
  let cInRope32 : List Nat := (List.range 32).map fun i => if i % 2 == 0 then 990 else 1026
  let evals40InRope := evalSuiteCasesHolm b40 (Array.replicate 40 cInRope32) plan32 100 200
  let calibratedTier2Ok :=
    evals40Noisy[0]!.deltaBps > 200 && !(evals40Noisy.any (·.regWarn)) &&
    !(evals40Reg0.any (·.regWarn)) && !(evals40Reg1.any (·.regWarn)) &&
    !(evals40InRope.any (·.regWarn)) &&
    (finalizeSuiteDecision aggEq evals40Noisy 1 16 100 0).verdict == .equivalent &&
    evals40Real6[0]!.regWarn &&
    (finalizeSuiteDecision aggWin evals40Real6 1 16 100 0).verdict == .inconclusive "suspected_case_regression"
  let m3OneDrift := #[evalsWin[0]!, evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }]
  let m3TwoDrift := #[evalsWin[0]!, { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }, { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }]
  let m12TwoDrift := (Array.replicate 12 evalsWin[0]!)
    |>.set! 10 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }
    |>.set! 11 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }
  let m12ThreeDrift := m12TwoDrift.set! 9 { evalsEq[1]! with driftBlocked := true, deltaBps := -10, deltaCeilBps := -10 }
  let threshBoundaryOk :=
    suiteDriftThreshold 2 == 0 && suiteDriftThreshold 3 == 1 &&
    suiteDriftThreshold 9 == 1 && suiteDriftThreshold 10 == 2 &&
    suiteDriftThreshold 12 == 2 && suiteDriftThreshold 16 == 2 &&
    suiteDriftThreshold 17 == 3 && suiteDriftThreshold 100 == 14 &&
    (finalizeSuiteDecision aggWin m3OneDrift 1 16 100 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggWin m3TwoDrift 1 16 100 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggWin m12TwoDrift 1 16 100 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggWin m12ThreeDrift 1 16 100 0).verdict == .inconclusive "differential_drift"
  let largeSuiteIsolatedDriftOk :=
    (finalizeSuiteDecision aggWin m12OneNonSlowDrift 1 16 100 0).verdict == .dominantWin
  let largeSuiteSlowDriftBlocked :=
    (finalizeSuiteDecision aggWin m12OneSlowDrift 1 16 100 0).verdict == .inconclusive "differential_drift"
  let largeSuiteDisjointUntestableBlocked :=
    (finalizeSuiteDecision aggWin m12Disjoint5 1 16 100 0).verdict == .inconclusive "differential_drift"
  let regWarnBlocksWin :=
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with regWarn := true, deltaBps := 400, deltaCeilBps := 400 }] 1 16 100 0).verdict == .inconclusive "suspected_case_regression"
  let regWarnBlocksEquiv :=
    (finalizeSuiteDecision aggEq #[evalsEq[0]!, { evalsEq[1]! with regWarn := true, deltaBps := 400, deltaCeilBps := 400 }] 1 16 100 0).verdict == .inconclusive "suspected_case_regression"
  -- ropeBps = 0 must use regBps (not 0) for regWarn so untouched cases do not false-warn
  let evalsRope0 := evalSuiteCasesHolm #[bNoisy16, bNoisy16] #[cFast16, cEq16] sPlan 0 200
  check "evalSuiteCasesHolm and finalizeSuiteDecision cover noisy Holm, step-regression slowUntestable, calibrated Tier-2 regWarn (40-case H0 vs -6% shift), smooth m/3 threshold, disjoint untestable, rope=0 regWarn, dfEff=none, provisional, mixed, equiv, and underpowered" (
    evalsWin.size == 2 && evalsWin[0]!.winCert && !evalsWin[1]!.winCert &&
    !evalsNoWin[0]!.winCert && evalsReg[1]!.regCert && evalsDrift[1]!.driftBlocked &&
    !evalsRope0[1]!.regWarn && stepRegBlocked && directRegWarnOk && calibratedTier2Ok && threshBoundaryOk &&
    smallSuiteSingleDriftBlocked && largeSuiteIsolatedDriftOk &&
    largeSuiteSlowDriftBlocked && largeSuiteDisjointUntestableBlocked &&
    regWarnBlocksWin && regWarnBlocksEquiv &&
    (finalizeSuiteDecision aggWin evalsWin 1 16 100 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggWin evalsWin 1 16 100 5000).verdict == .provisionalWin &&
    (finalizeSuiteDecision aggEq evalsWin 1 16 100 0).verdict == .dominantWin &&
    (finalizeSuiteDecision aggEq evalsWin 1 16 100 5000).verdict == .provisionalWin &&
    (finalizeSuiteDecision aggWin evalsReg 1 16 100 0).verdict == .regression &&
    (finalizeSuiteDecision aggDrift evalsWin 1 16 100 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggWin evalsDrift 1 16 100 0).verdict == .inconclusive "differential_drift" &&
    (finalizeSuiteDecision aggNoDf evalsWin 1 16 100 0).verdict == .inconclusive "insufficient_df_eff" &&
    (finalizeSuiteDecision aggWin #[evalsWin[0]!, { evalsEq[1]! with dfEff := none, slowUntestable := true, deltaBps := 250, deltaCeilBps := 250 }] 1 16 100 0).verdict == .inconclusive "insufficient_df_eff" &&
    (finalizeSuiteDecision { aggEq with deltaBps := 250, deltaCeilBps := 250 } evalsWin 1 16 100 0).verdict == .inconclusive "mixed_shifts" &&
    (finalizeSuiteDecision aggEq evalsEq 1 16 100 0).verdict == .equivalent &&
    (finalizeSuiteDecision aggShort evalsWin 1 16 100 0).verdict == .inconclusive "underpowered")

  -- Persistent asymmetric E-core skew gating (300 bps threshold) & isBetterPCorePair asymmetry/none safety
  check "applyECoreGate (300 bps threshold) and isBetterPCorePair protect against persistent skew and never let skewed or missing telemetry overwrite valid/symmetric pairs" (
    eCoreSkewThresholdBps == 300 &&
    hasPersistentECoreSkew (some 9800) (some 6500) &&
    hasPersistentECoreSkew (some 9800) (some 9500) &&
    !hasPersistentECoreSkew (some 9800) (some 9501) &&
    !hasPersistentECoreSkew (some 0) (some 0) &&
    !hasPersistentECoreSkew (some 5000) (some 4800) &&
    !hasPersistentECoreSkew none (some 6000) &&
    !Melpomene.Cli.isBetterPCorePair (some 7500) (some 7500) (some 7600) (some 10000) &&
    Melpomene.Cli.isBetterPCorePair (some 7500) (some 9900) (some 7500) (some 7500) &&
    Melpomene.Cli.isBetterPCorePair (some 7500) (some 7500) (some 9800) (some 9900) &&
    !Melpomene.Cli.isBetterPCorePair (some 7000) (some 7000) none none &&
    !Melpomene.Cli.isBetterPCorePair (some 7000) (some 9500) (some 9900) none &&
    Melpomene.Cli.isBetterPCorePair none none (some 9000) (some 9000) &&
    applyECoreGate .dominantWin (some 9800) (some 9500) == .inconclusive "e_core_skew" &&
    applyECoreGate .dominantWin (some 9500) (some 9800) == .inconclusive "e_core_skew" &&
    applyECoreGate .provisionalWin (some 9800) (some 6500) == .inconclusive "e_core_skew" &&
    applyECoreGate .equivalent (some 9800) (some 6500) == .inconclusive "e_core_skew" &&
    applyECoreGate .regression (some 9800) (some 6500) == .inconclusive "e_core_skew" &&
    applyECoreGate .regression (some 6500) (some 9800) == .regression &&
    applyECoreGate (.inconclusive "differential_drift") (some 9800) (some 6500) == .inconclusive "differential_drift" &&
    applyECoreGate .parityMismatch (some 9800) (some 6500) == .parityMismatch &&
    applyECoreGate (.verifyFailed "pytest") (some 9800) (some 6500) == .verifyFailed "pytest" &&
    applyECoreGate (.memRegression 3000) (some 9800) (some 6500) == .memRegression 3000 &&
    applyECoreGate .dominantWin (some 9800) (some 9600) == .dominantWin)

  -- Per-case E-core wave dip detection, (0%, 0%) retry inversion prevention, missing-telemetry rejection,
  -- single-case save gating (findWorstLowPCoreCase), and paired probe per-case skew/low-share summary!
  let cClean := some (10000000, 10000000)
  let c75    := some (10000000, 7500000)
  let c0     := some (10000000, 0)
  let cTiny  := some (500000, 0)
  let c85    := some (10000000, 8500000)
  let (probeSkew1, probeLow1) := Melpomene.Cli.summarizeProbeCasePCore #["a", "b"] #[cClean, cClean] #[cClean, c75]
  let (probeSkew2, probeLow2) := Melpomene.Cli.summarizeProbeCasePCore #["a", "b"] #[cClean, c85] #[cClean, c85]
  check "Per-case P-core waveCaseDipCount, shouldAcceptRetryWave, findWorstLowPCoreCase, and summarizeProbeCasePCore prevent (0%,0%) retry inversion and catch single-case E-core hits" (
    -- Inside an active P-core wave (97.5%), a (0%, 0%) case IS a dip; in true LPM (wavePCoreActive=false), it is NOT.
    Melpomene.Cli.waveCaseDipCount #[cClean, c0] #[cClean, c0] true == 1 &&
    Melpomene.Cli.waveCaseDipCount #[c0, c0] #[c0, c0] false == 0 &&
    -- Retry inversion check: dropping a (75%, 75%) wave to (0%, 0%) MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 7500) (some 7500) #[c75] #[c75] (some 0) (some 0) #[c0] #[c0] &&
    -- Trading a 75% case dip for a 0% case dip (even if whole-wave mean rises) MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 8900) (some 8900) #[cClean, c75] #[cClean, c75] (some 9500) (some 9500) #[cClean, c0] #[cClean, c0] &&
    -- Worsening whole-wave skew (4% -> 19%) even while clearing a case dip MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 9600) (some 9200) #[cClean, c75] #[cClean, c75] (some 9900) (some 8000) #[cClean, cClean] #[cClean, cClean] &&
    -- Eliminating severe whole-wave skew ((76%, 100%) -> (75%, 75%)) MUST be accepted (never vetoed by 1% lower m2)!
    Melpomene.Cli.shouldAcceptRetryWave (some 7600) (some 10000) #[some (10000000, 7600000)] #[cClean] (some 7500) (some 7500) #[c75] #[c75] &&
    -- Introducing per-case skew on a 2-case suite (replacing symmetric (75%, 75%) with skewed (76%, 100%)) MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 9875) (some 9875) #[cClean, c75] #[cClean, c75] (some 9880) (some 10000) #[cClean, some (10000000, 7600000)] #[cClean, cClean] &&
    -- Collapsing a skewed case (75%, 100%) to symmetric (0%, 0%) inside an active wave MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 9875) (some 10000) #[cClean, c75] #[cClean, cClean] (some 9500) (some 9500) #[cClean, c0] #[cClean, c0] &&
    -- Missing per-case or whole-wave telemetry on retry MUST be rejected!
    !Melpomene.Cli.shouldAcceptRetryWave (some 9750) (some 9750) #[cClean, c75] #[cClean, c75] (some 9900) (some 9900) #[cClean, none] #[cClean, none] &&
    !Melpomene.Cli.shouldAcceptRetryWave (some 9750) (some 9750) #[cClean, c75] #[cClean, c75] none none #[cClean, cClean] #[cClean, cClean] &&
    -- Cleaning a (0%, 0%) case dip inside a 97.5% wave to (100%, 100%) MUST be accepted!
    Melpomene.Cli.shouldAcceptRetryWave (some 9750) (some 9750) #[cClean, c0] #[cClean, c0] (some 10000) (some 10000) #[cClean, cClean] #[cClean, cClean] &&
    -- Single-case save gate: ignores < 2M cycles, catches < 90% >= 2M cycles and picks worst case
    Melpomene.Cli.findWorstLowPCoreCase #["tiny", "ok", "bad85", "bad75"] #[cTiny, cClean, c85, c75] 2000000 == some ("bad75", 7500) &&
    Melpomene.Cli.findWorstLowPCoreCase #["tiny", "ok"] #[cTiny, cClean] 2000000 == none &&
    -- Paired probe summary catches asymmetric skew AND symmetric single-case < 90%
    probeSkew1 == #[("b", 10000, 7500)] &&
    probeSkew2.isEmpty && probeLow2 == some ("b", 8500, "baseline"))

  -- ratioJackknifeDiffs common-mode stall immunity: 2x speedup/slowdown under 50x common-mode stalls
  let stallBase : List Nat := (List.range 16).map fun i => if i == 3 || i == 11 then 5000000 else 100000
  let stallWin2x : List Nat := stallBase.map (· / 2)
  let stallReg2x : List Nat := stallBase.map (· * 2)
  let decStallWin := compareSamples stallBase stallWin2x 100 200 0 16
  let decStallReg := compareSamples stallBase stallReg2x 100 200 0 16
  let rightSkewNull : List Rat := List.replicate 15 (-1 : Rat) ++ [15]
  let jEffSkew := johnsonLowerMean rightSkewNull 4 (seEffSqWithRho rightSkewNull 0)
  check "ratioJackknifeDiffs cancels 50x common-mode stalls on 2x shifts and johnsonLowerMean is strictly conservative on right-skewed nulls" (
    sampleVarRat (ratioJackknifeDiffs stallBase stallWin2x 1) == 0 &&
    decStallWin.verdict == .dominantWin && decStallReg.verdict == .regression &&
    jEffSkew > meanRat rightSkewNull && jEffSkew > 0)

  -- Exact-rational ceiling gates (zero 0.5 bps rounding slack), finalizeDecision layoutFloorBps &
  -- P-core-advantaged regression preservation, and earlyStopVerdict !speedCert guard on equivalent
  let b10k := List.replicate 16 100000
  -- 299.6 bps faster (-299.6 bps): relDeltaBps rounds to -300, but relDeltaCeilBps is -299 (> -300)
  -- so a 300 bps layout floor MUST NOT certify DOMINANT_WIN (must yield PROVISIONAL_WIN!).
  let cJustUnderFloor := List.replicate 16 97004
  let decUnderFloor := compareSamples b10k cJustUnderFloor 100 200 300 16
  -- Exact 300 bps faster (-300.0 bps): relDeltaCeilBps = -300 <= -300 -> DOMINANT_WIN.
  let cExactFloor := List.replicate 16 97000
  let decExactFloor := compareSamples b10k cExactFloor 100 200 300 16
  -- 200.4 bps slower (+200.4 bps) with noise so regCert=false: relDeltaBps rounds to 200,
  -- but relDeltaCeilBps = 201 > 200, so raw-case veto still blocks early DOMINANT_WIN!
  let cJustOverReg := (List.range 16).map fun i => if i % 2 == 0 then 97004 else 107004
  let evJustOverReg := evalLook b10k cJustOverReg (buildLookPlan 16 16).getLast! 100 200
  let evalsJustOverReg := evalSuiteCasesHolm #[b10k, b10k] #[cFast16.map (· * 100), cJustOverReg] sPlan 100 200
  let regAndWinEv : LookEval := { aggEq with regCert := true, speedCert := true, equivCert := true }
  let winAndEquivEv : LookEval := { aggEq with speedCert := true, equivCert := true, blocksUsed := 16 }
  check "exact deltaCeilBps eliminates 0.5 bps threshold slack; finalizeDecision honors layoutFloorBps and preserves REGRESSION; earlyStopVerdict guards equivalent with !speedCert" (
    relDeltaBps 100000 97004 == -300 && relDeltaCeilBps 100000 97004 == -299 &&
    decUnderFloor.verdict == .provisionalWin && decExactFloor.verdict == .dominantWin &&
    relDeltaBps 100000 102004 == 200 && relDeltaCeilBps 100000 102004 == 201 &&
    evJustOverReg.deltaBps == 200 && evJustOverReg.deltaCeilBps == 201 &&
    !evalsJustOverReg[1]!.regCert &&
    -- Exact ceiling catches +200.4 bps in suiteEarlyStopVerdict raw case veto AND mixed_shifts
    suiteEarlyStopVerdict aggWin #[evalsWin[0]!, evalsJustOverReg[1]!] 16 200 0 == none &&
    (finalizeSuiteDecision { aggEq with deltaBps := 100, deltaCeilBps := 101 } evalsWin 1 16 100 0).verdict == .inconclusive "mixed_shifts" &&
    -- finalizeDecision preserves REGRESSION over speedCert/equivCert and honors layoutFloorBps
    (finalizeDecision regAndWinEv 1 16 0).verdict == .regression &&
    (finalizeDecision { aggWin with deltaBps := -300, deltaCeilBps := -299 } 1 16 300).verdict == .provisionalWin &&
    (finalizeDecision { aggWin with deltaBps := -300, deltaCeilBps := -300 } 1 16 300).verdict == .dominantWin &&
    -- earlyStopVerdict never returns .equivalent when speedCert is also true
    earlyStopVerdict winAndEquivEv 16 5000 == none &&
    -- speedupRatio returns 0.0 (never fabricated 1.0) on zero timings
    speedupRatio 0 100 == 0.0 && speedupRatio 100 0 == 0.0 && speedupRatio 0 0 == 0.0)

  let gmOpt := geoMeanFactor [(200, 100), (100, 200)]
  let gmFast := geoMeanFactor [(200, 100), (400, 200)]
  let gmSingle := geoMeanFactor [(300, 200)]
  let rollups := computeGroupRollups #[("b", 100, 200), ("a", 100, 100), ("a", 400, 100)]
  check "geoMeanFactor, factorToDeltaBps, relDeltaBps, and computeGroupRollups handle edge cases and min/max bounds" (
    (match gmOpt with | some f => Float.abs (f - 1.0) < 1.0e-9 | none => false) &&
    (match gmFast with | some f => Float.abs (f - 2.0) < 1.0e-9 && factorToDeltaBps f == -5000 | none => false) &&
    (match gmSingle with | some f => f == 1.5 | none => false) &&
    factorToDeltaBps 0.5 == 10000 && factorToDeltaBps 0.0 == 0 &&
    factorToDeltaBps (-2.0) == 0 && factorToDeltaBps (0.0 / 0.0) == 0 &&
    factorToDeltaBps (1.0 / 0.0) == 0 && factorToDeltaBps 1.0e-310 == 1000000000000 &&
    relDeltaBps 300 100 == -6667 && factorToDeltaBps 3.0 == -6667 &&
    relDeltaBps 100 300 == 20000 && factorToDeltaBps (1.0 / 3.0) == 20000 &&
    relDeltaBps 100000 99999 == 0 && relDeltaBps 100000 100001 == 0 &&
    relDeltaBps 0 100 == 0 &&
    (geoMeanFactor [(0, 100)]).isNone &&
    (computeGroupRollups #[]).isEmpty && (computeGroupRollups #[("x", 0, 100)]).isEmpty &&
    rollups.size == 2 && rollups[0]!.group == "a" && rollups[0]!.count == 2 &&
    Float.abs (rollups[0]!.geoMeanFactor - 2.0) < 1.0e-9 &&
    rollups[0]!.minFactor == 1.0 && rollups[0]!.maxFactor == 4.0 &&
    rollups[1]!.group == "b" && rollups[1]!.count == 1 && rollups[1]!.geoMeanFactor == 0.5)

  -- CompareMetric parsing, metric-aware E-core gate, and asymmetric involuntary ctx switch warning
  let metricOk :=
    CompareMetric.parse? "wall" == some .wall &&
    CompareMetric.parse? "time" == some .wall &&
    CompareMetric.parse? "instructions" == some .instructions &&
    CompareMetric.parse? "inst" == some .instructions &&
    CompareMetric.parse? "cycles" == some .cycles &&
    CompareMetric.parse? "cyc" == some .cycles &&
    CompareMetric.parse? "user" == some .user &&
    CompareMetric.parse? "user-cpu" == some .user &&
    CompareMetric.parse? "minor-faults" == some .minorFaults &&
    CompareMetric.parse? "minor_faults" == some .minorFaults &&
    CompareMetric.parse? "reclaims" == some .minorFaults &&
    CompareMetric.parse? "bogus" == none &&
    CompareMetric.wall.isDuration && CompareMetric.user.isDuration &&
    !CompareMetric.instructions.isDuration && !CompareMetric.cycles.isDuration && !CompareMetric.minorFaults.isDuration &&
    CompareMetric.wall.isECoreSensitive && CompareMetric.cycles.isECoreSensitive && CompareMetric.user.isECoreSensitive &&
    !CompareMetric.instructions.isECoreSensitive && !CompareMetric.minorFaults.isECoreSensitive &&
    -- E-core skew gates wall/cycles/user wins but preserves ISA/OS-invariant instructions & minor-faults
    applyECoreGateForMetric .wall .dominantWin (some 7000) (some 10000) == .inconclusive "e_core_skew" &&
    applyECoreGateForMetric .cycles .dominantWin (some 7000) (some 10000) == .inconclusive "e_core_skew" &&
    applyECoreGateForMetric .user .dominantWin (some 7000) (some 10000) == .inconclusive "e_core_skew" &&
    applyECoreGateForMetric .instructions .dominantWin (some 7000) (some 10000) == .dominantWin &&
    applyECoreGateForMetric .minorFaults .dominantWin (some 7000) (some 10000) == .dominantWin &&
    applyECoreGateForMetric .instructions .regression (some 10000) (some 7000) == .regression &&
    -- Asymmetric involuntary context-switch boundary checks (peak >= 50 and ratio >= 3x)
    !hasAsymmetricInvolCtxSwitches (some 49) (some 0) &&
    hasAsymmetricInvolCtxSwitches (some 50) (some 0) &&
    hasAsymmetricInvolCtxSwitches (some 0) (some 50) &&
    !hasAsymmetricInvolCtxSwitches (some 100) (some 100) &&
    !hasAsymmetricInvolCtxSwitches (some 100) (some 299) &&
    hasAsymmetricInvolCtxSwitches (some 100) (some 300) &&
    hasAsymmetricInvolCtxSwitches (some 12) (some 185) &&
    hasAsymmetricInvolCtxSwitches (some 185) (some 12) &&
    !hasAsymmetricInvolCtxSwitches none (some 200) &&
    (Melpomene.Format.involCtxSkewWarning? (some 12) (some 185)).isSome &&
    (Melpomene.Format.involCtxSkewWarning? (some 100) (some 120)).isNone &&
    (Melpomene.Format.involCtxSkewWarning? none (some 200)).isNone &&
    Melpomene.Format.fmtFactorForMetric .wall 2.0 == "2.00x faster" &&
    Melpomene.Format.fmtFactorForMetric .instructions 2.0 == "2.00x fewer" &&
    Melpomene.Format.fmtFactorForMetric .minorFaults 0.5 == "2.00x more" &&
    Melpomene.Format.fmtMetricVal .instructions 1500000 == "1.50M" &&
    Melpomene.Format.fmtMetricVal .user 2500000 == "2.50 ms" &&
    (Melpomene.Format.fmtSingleRusageLine? (some 420) (some 0) (some 15) (some 2)) == some "420 minor faults, 0 major | 15 vol, 2 invol ctx switches"
  check "CompareMetric parsing, metric-aware E-core gating, asymmetric invol-ctx-switch detection, and metric-aware formatting work cleanly" metricOk

  -- Missing child PMU counter detection and taskScopedPmuWarning?
  let pmuChildOk :=
    !hasMissingChildPmuCounters 200000000 none &&
    !hasMissingChildPmuCounters 49999999 (some 1000000) &&
    !hasMissingChildPmuCounters 200000000 (some 0) &&
    !hasMissingChildPmuCounters 100000000 (some 300000000) &&
    !hasMissingChildPmuCounters 50000000 (some 25000000) &&
    hasMissingChildPmuCounters 50000000 (some 24999999) &&
    hasMissingChildPmuCounters 200000000 (some 20000000) &&
    (Melpomene.Format.taskScopedPmuWarning? .instructions (some 200000000) (some 100000000) (some 20000000) (some 300000000)).isSome &&
    (Melpomene.Format.taskScopedPmuWarning? .instructions (some 100000000) (some 200000000) (some 300000000) (some 20000000)).isSome &&
    (Melpomene.Format.taskScopedPmuWarning? .cycles (some 200000000) (some 200000000) (some 20000000) (some 20000000)).isSome &&
    (Melpomene.Format.taskScopedPmuWarning? .instructions (some 100000000) (some 100000000) (some 300000000) (some 300000000)).isNone &&
    (Melpomene.Format.taskScopedPmuWarning? .wall (some 200000000) (some 200000000) (some 20000000) (some 20000000)).isNone &&
    (Melpomene.Format.taskScopedPmuWarning? .user (some 200000000) (some 200000000) (some 20000000) (some 20000000)).isNone &&
    (Melpomene.Format.taskScopedPmuWarning? .minorFaults (some 200000000) (some 200000000) (some 20000000) (some 20000000)).isNone
  check "hasMissingChildPmuCounters and Format.taskScopedPmuWarning? detect forked-child PMU gaps only for instructions/cycles" pmuChildOk

/-- Shared C benchmark source for live native steady-state `[READY, DONE]` scoping tests
    (`xctrace` single-window and `samply` repeatable 2-window). -/
private def steadyStateBenchCSource (twoWindows : Bool) : String :=
  let common :=
    "#include <stdint.h>\n" ++
    "#include <stdio.h>\n" ++
    "#include <stdlib.h>\n" ++
    "#include <time.h>\n" ++
    "#include <unistd.h>\n" ++
    "static volatile uint64_t g_sink = 0;\n" ++
    "static uint64_t now_ns(void) {\n" ++
    "    struct timespec ts;\n" ++
    "    clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
    "    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n" ++
    "}\n" ++
    "#define BURN_NS(dur_ns, mul, init) do { \\\n" ++
    "    uint64_t end = now_ns() + (dur_ns); \\\n" ++
    "    uint64_t acc = (init); \\\n" ++
    "    while (now_ns() < end) { \\\n" ++
    "        for (int i = 0; i < 4000; i++) acc = acc * (mul) + (uint64_t)i; \\\n" ++
    "    } \\\n" ++
    "    g_sink ^= acc; \\\n" ++
    "} while (0)\n"
  if twoWindows then
    common ++
    "__attribute__((noinline)) void phase_startup(void)  { BURN_NS(180000000ULL, 33ULL, 1); }\n" ++
    "__attribute__((noinline)) void phase_steady_a(void) { BURN_NS(220000000ULL, 65599ULL, 2); }\n" ++
    "__attribute__((noinline)) void phase_middle(void)   { BURN_NS(180000000ULL, 131ULL, 3); }\n" ++
    "__attribute__((noinline)) void phase_steady_b(void) { BURN_NS(220000000ULL, 257ULL, 4); }\n" ++
    "__attribute__((noinline)) void phase_teardown(void) { BURN_NS(180000000ULL, 521ULL, 5); }\n" ++
    "int main(void) {\n" ++
    "    const char *fd_s = getenv(\"MEL_TIMING_FD\");\n" ++
    "    int fd = fd_s ? atoi(fd_s) : -1;\n" ++
    "    phase_startup();\n" ++
    "    usleep(90000);\n" ++
    "    if (fd >= 0) (void)write(fd, \"READY\\n\", 6);\n" ++
    "    phase_steady_a();\n" ++
    "    if (fd >= 0) (void)write(fd, \"DONE\\n\", 5);\n" ++
    "    usleep(90000);\n" ++
    "    phase_middle();\n" ++
    "    usleep(90000);\n" ++
    "    if (fd >= 0) (void)write(fd, \"READY\\n\", 6);\n" ++
    "    phase_steady_b();\n" ++
    "    if (fd >= 0) (void)write(fd, \"DONE\\n\", 5);\n" ++
    "    usleep(90000);\n" ++
    "    phase_teardown();\n" ++
    "    printf(\"%llu\\n\", (unsigned long long)g_sink);\n" ++
    "    return 0;\n" ++
    "}\n"
  else
    common ++
    "__attribute__((noinline)) void phase_startup(void)  { BURN_NS(220000000ULL, 33ULL, 1); }\n" ++
    "__attribute__((noinline)) void phase_steady(void)   { BURN_NS(260000000ULL, 65599ULL, 2); }\n" ++
    "__attribute__((noinline)) void phase_teardown(void) { BURN_NS(220000000ULL, 131ULL, 3); }\n" ++
    "int main(void) {\n" ++
    "    const char *fd_s = getenv(\"MEL_TIMING_FD\");\n" ++
    "    int fd = fd_s ? atoi(fd_s) : -1;\n" ++
    "    phase_startup();\n" ++
    "    usleep(90000);\n" ++
    "    if (fd >= 0) (void)write(fd, \"READY\\n\", 6);\n" ++
    "    phase_steady();\n" ++
    "    if (fd >= 0) (void)write(fd, \"DONE\\n\", 5);\n" ++
    "    usleep(90000);\n" ++
    "    phase_teardown();\n" ++
    "    printf(\"%llu\\n\", (unsigned long long)g_sink);\n" ++
    "    return 0;\n" ++
    "}\n"

private def testProfileTimingAndJvm : IO Unit := do
  -- 1. ISO-8601 / RFC 3339 & exact integer JSON timestamp parsing
  let isoOk :=
    parseIso8601EpochNs? "1970-01-01T00:00:00Z" == some 0 &&
    parseIso8601EpochNs? "1970-01-01t00:00:00z" == some 0 &&
    parseIso8601EpochNs? "1970-01-01T05:30:00+05:30" == some 0 &&
    parseIso8601EpochNs? "1970-01-01T05:30:00+0530" == some 0 &&
    parseIso8601EpochNs? "1969-12-31T19:00:00-05:00" == some 0 &&
    parseIso8601EpochNs? "1969-12-31T19:00:00-0500" == some 0 &&
    parseIso8601EpochNs? "2026-12-30T09:51:58.893291917-05:00" ==
      parseIso8601EpochNs? "2026-12-30T14:51:58.893291917Z" &&
    parseIso8601EpochNs? "1970-01-01T00:00:00.5Z" == some 500000000 &&
    parseIso8601EpochNs? "1970-01-01T00:00:00.123Z" == some 123000000 &&
    parseIso8601EpochNs? "1970-01-01T00:00:00.123456Z" == some 123456000 &&
    parseIso8601EpochNs? "1970-01-01T00:00:00.123456789Z" == some 123456789 &&
    parseIso8601EpochNs? "1970-01-01T00:00:00.123456789999Z" == some 123456789 &&
    parseIso8601EpochNs? "2024-02-29T12:00:00Z" == some 1709208000000000000 &&
    parseIso8601EpochNs? "2000-02-29T00:00:00Z" == some 951782400000000000 &&
    parseIso8601EpochNs? "0000-01-01T00:00:00Z" == some (-62167219200000000000) &&
    parseIso8601EpochNs? "0000-02-29T00:00:00Z" == some (-62162121600000000000) &&
    parseIso8601EpochNs? "1969-12-31T23:59:59.500Z" == some (-500000000) &&
    parseIso8601EpochNs? "1900-02-29T00:00:00Z" == none &&
    parseIso8601EpochNs? "2100-02-29T00:00:00Z" == none &&
    parseIso8601EpochNs? "2023-02-29T00:00:00Z" == none &&
    parseIso8601EpochNs? "2016-12-31T23:59:60Z" ==
      parseIso8601EpochNs? "2016-12-31T23:59:59.999999999Z" &&
    parseIso8601EpochNs? "2016-12-31T23:59:60.500Z" ==
      parseIso8601EpochNs? "2016-12-31T23:59:59.999999999Z" &&
    parseIso8601EpochNs? "2026-00-01T00:00:00Z" == none &&
    parseIso8601EpochNs? "2026-13-01T00:00:00Z" == none &&
    parseIso8601EpochNs? "2026-04-31T00:00:00Z" == none &&
    parseIso8601EpochNs? "2026-01-00T00:00:00Z" == none &&
    parseIso8601EpochNs? "2026-01-01T24:00:00Z" == none &&
    parseIso8601EpochNs? "2026-01-01T00:60:00Z" == none &&
    parseIso8601EpochNs? "2026-01-01T00:00:61Z" == none &&
    parseIso8601EpochNs? "2026-01-01T00:00:00+24:00" == none &&
    parseIso8601EpochNs? "2026-01-01T00:00:00-00:60" == none &&
    parseIso8601EpochNs? "2026-01-01T00:00:00.Z" == none &&
    parseIso8601EpochNs? "2026-01-01T00:00:00Zextra" == none &&
    parseIso8601EpochNs? "not-a-timestamp" == none
  let jsonTsOk :=
    jsonMsToEpochNs? (Lean.JsonNumber.mk 1798642525760123456 6) == some 1798642525760123456 &&
    jsonMsToEpochNs? (Lean.JsonNumber.mk 15 7) == some 2 &&
    jsonMsToEpochNs? (Lean.JsonNumber.mk (-15) 7) == some (-2) &&
    jsonMsToEpochNs? (Lean.JsonNumber.mk (-125) 1) == some (-12500000) &&
    jsonMsToEpochNs? (Lean.JsonNumber.mk 1 1000000) == some 0 &&
    jsonMsToEpochNs? (Lean.JsonNumber.mk 0 1000000) == some 0 &&
    jsonNumberToNs? (Lean.JsonNumber.mk 5 1) 1 == some 1 &&
    jsonNumberToNs? (Lean.JsonNumber.mk (-5) 1) 1 == some (-1) &&
    jsonNumberToNs? (Lean.JsonNumber.mk 49 2) 1 == some 0 &&
    jsonNumberToNs? (Lean.JsonNumber.mk (-49) 2) 1 == some 0 &&
    jsonNumberToNs? (Lean.JsonNumber.mk 25 1) 3 == some 8 &&
    jsonNumberToNs? (Lean.JsonNumber.mk (-25) 1) 3 == some (-8) &&
    jsonNumberToNs? (Lean.JsonNumber.mk 42 0) 0 == none
  check "ProfileTiming parseIso8601EpochNs? & exact 64-bit jsonMsToEpochNs? handle tz, frac, leap years/seconds, and invalid inputs"
    (isoOk && jsonTsOk)

  -- 2. Window normalization, clamping, and xctrace TOC XML parsing
  let normEp := normalizeEpochWindows #[(500, 600), (200, 100), (100, 200), (150, 250), (250, 300), (-50, -10), (-20, 0)]
  let normOff := normalizeOffsetWindows #[
    { startNs := 500, endNs := 600 }, { startNs := 300, endNs := 100 },
    { startNs := 100, endNs := 200 }, { startNs := 200, endNs := 250 }, { startNs := 150, endNs := 280 }
  ]
  let convCapped := epochWindowsToOffsetWindows 1000
    #[(100, 999), (1500, 1200), (800, 1200), (1150, 1400), (1450, 2000), (1600, 2000)] (some 500)
  let convUncapped := epochWindowsToOffsetWindows 1000 #[(800, 1200), (1450, 2000)] none
  let tocXml :=
    "<?xml version=\"1.0\"?>\n<trace-toc><run number=\"1\"><info>" ++
    "<start-date timezone=\"EST\">2026-12-30T09:51:58.893291-05:00</start-date>" ++
    "<duration/><duration units=\"s\">1.2345678919</duration>" ++
    "</info></run></trace-toc>"
  let winAlgebraOk :=
    normEp == #[(-50, 0), (100, 300), (500, 600)] &&
    inEpochWindows (-50) normEp && inEpochWindows 0 normEp && inEpochWindows 100 normEp &&
    inEpochWindows 300 normEp && !inEpochWindows (-51) normEp && !inEpochWindows 50 normEp && !inEpochWindows 499 normEp &&
    normOff == #[{ startNs := 100, endNs := 280 }, { startNs := 500, endNs := 600 }] &&
    inOffsetWindows 100 normOff && inOffsetWindows 280 normOff && !inOffsetWindows 99 normOff && !inOffsetWindows 400 normOff &&
    convCapped == #[{ startNs := 0, endNs := 400 }, { startNs := 450, endNs := 500 }] &&
    convUncapped == #[{ startNs := 0, endNs := 200 }, { startNs := 450, endNs := 1000 }] &&
    parseXctraceTocStartEpochNs? tocXml == parseIso8601EpochNs? "2026-12-30T14:51:58.893291Z" &&
    parseXctraceTocDurationNs? tocXml == some 1234567891 &&
    parseXctraceTocDurationNs? "<duration>3</duration>" == some 3000000000 &&
    parseXctraceTocDurationNs? "<duration></duration><duration>1.5</duration>" == some 1500000000 &&
    parseXctraceTocDurationNs? "<duration-unit>ms</duration-unit><duration>2.0</duration>" == some 2000000000 &&
    parseXctraceTocDurationNs? "<duration>-1.0</duration>" == none &&
    parseXctraceTocDurationNs? "<duration>1e3</duration>" == none &&
    parseXctraceTocStartEpochNs? "<trace-toc/>" == none &&
    parseXctraceTocDurationNs? "<duration>bad</duration>" == none
  check "ProfileTiming window algebra (normalize, in*Windows, epochWindowsToOffsetWindows) and xctrace TOC parsing" winAlgebraOk

  -- 3a. Firefox Profiler JSON window filtering (`samples.time`, `samples.timeDeltas` across `null` stacks, & `firefoxJsonHasSampleTimestamps`)
  let ffTimeJson :=
    "{\"meta\":{\"interval\":1.0,\"startTime\":1700000000000}," ++
    "\"threads\":[{\"stringArray\":[\"startup_fn\",\"steady_a\",\"steady_b\",\"teardown_fn\"]," ++
    "\"funcTable\":{\"name\":[0,1,2,3]},\"frameTable\":{\"func\":[0,1,2,3]}," ++
    "\"stackTable\":{\"frame\":[0,1,2,3],\"prefix\":[null,null,null,null]}," ++
    "\"samples\":{\"stack\":[0,1,2,3],\"time\":[10.0,50.0,90.0,150.0],\"weight\":[10,20,30,40]}}]}"
  let ffDeltaJson :=
    "{\"meta\":{\"interval\":1.0,\"startTime\":1700000000000}," ++
    "\"threads\":[{\"stringArray\":[\"startup_fn\",\"steady_mid\",\"teardown_fn\"]," ++
    "\"funcTable\":{\"name\":[0,1,2]},\"frameTable\":{\"func\":[0,1,2]}," ++
    "\"stackTable\":{\"frame\":[0,1,2],\"prefix\":[null,null,null]}," ++
    "\"samples\":{\"stack\":[0,null,1,null,2],\"timeDeltas\":[10.0,40.0,20.0,50.0,30.0],\"weight\":[10,5,25,5,40]}}]}"
  let ffWin : Array (Int × Int) := #[(1700000000040000000, 1700000000100000000)]
  let ffDeltaWin : Array (Int × Int) := #[(1700000000060000000, 1700000000100000000)]
  let ffTimeOk := match importFirefoxProfilerJson ffTimeJson defaultSymbolIsOwned none (some ffWin) with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      let hasA := attr.ownedCosts.any fun (sid, c) => ir.symbols[sid]?.map Symbol.name == some "steady_a" && c == 20000000
      let hasB := attr.ownedCosts.any fun (sid, c) => ir.symbols[sid]?.map Symbol.name == some "steady_b" && c == 30000000
      let noStart := !attr.ownedCosts.any fun (sid, _) => ir.symbols[sid]?.map Symbol.name == some "startup_fn"
      let noTear := !attr.ownedCosts.any fun (sid, _) => ir.symbols[sid]?.map Symbol.name == some "teardown_fn"
      attr.totalCost == 50000000 && hasA && hasB && noStart && noTear
    | .error _ => false
  let ffDeltaOk := match importFirefoxProfilerJson ffDeltaJson defaultSymbolIsOwned none (some ffDeltaWin) with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      let hasMid := attr.ownedCosts.any fun (sid, c) => ir.symbols[sid]?.map Symbol.name == some "steady_mid" && c == 25000000
      attr.totalCost == 25000000 && hasMid
    | .error _ => false
  let ffNoStartTimeJson :=
    "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"f0\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"time\":[10.0],\"weight\":[10]}}]}"
  let ffNullDeltaJson :=
    "{\"meta\":{\"interval\":1.0,\"startTime\":1700000000000}," ++
    "\"threads\":[{\"stringArray\":[\"s0\",\"s1_null_delta\",\"s2\"]," ++
    "\"funcTable\":{\"name\":[0,1,2]},\"frameTable\":{\"func\":[0,1,2]}," ++
    "\"stackTable\":{\"frame\":[0,1,2],\"prefix\":[null,null,null]}," ++
    "\"samples\":{\"stack\":[0,1,2],\"timeDeltas\":[10.0,null,60.0],\"weight\":[10,20,30]}}]}"
  let ffMissingStartOk := match importFirefoxProfilerJson ffNoStartTimeJson defaultSymbolIsOwned none (some ffWin) with
    | .ok ir => (computeOwnedAttribution ir).totalCost == 0
    | .error _ => false
  let ffNullDeltaWin : Array (Int × Int) := #[(1700000000005000000, 1700000000015000000)]
  let ffNullDeltaOk := match importFirefoxProfilerJson ffNullDeltaJson defaultSymbolIsOwned none (some ffNullDeltaWin) with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      attr.totalCost == 10000000 &&
      attr.ownedCosts.any (fun (sid, c) => ir.symbols[sid]?.map Symbol.name == some "s0" && c == 10000000) &&
      !attr.ownedCosts.any (fun (sid, _) => ir.symbols[sid]?.map Symbol.name == some "s1_null_delta")
    | .error _ => false
  let ffHasTsOk :=
    (match Lean.Json.parse ffTimeJson with | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => false) &&
    (match Lean.Json.parse ffDeltaJson with | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => false) &&
    (match Lean.Json.parse "{\"meta\":{\"startTime\":1700000000000},\"threads\":[]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => false) &&
    !(match Lean.Json.parse "{\"meta\":{\"interval\":1.0},\"threads\":[{\"samples\":{\"stack\":[0],\"time\":[1.0]}}]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => true) &&
    !(match Lean.Json.parse "{\"meta\":{\"startTime\":0},\"threads\":[{\"samples\":{\"stack\":[0],\"time\":[1.0]}}]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => true) &&
    !(match Lean.Json.parse "{\"meta\":{\"startTime\":1700000000000},\"threads\":[{\"samples\":{\"stack\":[0]}}]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => true) &&
    !(match Lean.Json.parse "{\"meta\":{\"startTime\":1700000000000},\"threads\":[{\"samples\":{\"stack\":[0],\"time\":[null]}}]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => true) &&
    !(match Lean.Json.parse "{\"meta\":{\"startTime\":1700000000000},\"threads\":[{\"samples\":{\"stack\":[0,1],\"time\":[1.0]}}]}" with
      | .ok j => firefoxJsonHasSampleTimestamps j | .error _ => true)
  check "importFirefoxProfilerJson epochWindows? filters samples.time, cumulative timeDeltas (incl. null delta & missing startTime), and firefoxJsonHasSampleTimestamps"
    (ffTimeOk && ffDeltaOk && ffMissingStartOk && ffNullDeltaOk && ffHasTsOk)

  -- 3b. `perf script` header timestamp parsing & `monoWindows?` filtering
  let perfTsOk :=
    parsePerfHeaderTimestampNs? "   kworker/u16:2   123 12345.678901:    5000000 cycles:" == some 12345678901000 &&
    parsePerfHeaderTimestampNs? "my_app 1 0.000000005: 1 cycles:" == some 5 &&
    parsePerfHeaderTimestampNs? "header_without_timestamp cycles:" == none
  let perfWinTxt :=
    "  app 1 10.100000: 1000000 cpu-clock:\n\t55ab12340010 startup_fn (/app/bin)\n\n" ++
    "  app 1 10.500000: 3000000 cpu-clock:\n\t55ab12340020 steady_fn (/app/bin)\n\n" ++
    "  app 1 10.900000: 2000000 cpu-clock:\n\t55ab12340030 teardown_fn (/app/bin)\n"
  let perfWinIr := importPerfScript perfWinTxt 1000000 defaultSymbolIsOwned
    (some #[{ startNs := 10400000000, endNs := 10600000000 }])
  let perfWinAttr := computeOwnedAttribution perfWinIr
  let perfWinOk :=
    perfWinAttr.totalCost == 3000000 &&
    perfWinAttr.ownedCosts.size == 1 &&
    (perfWinAttr.ownedCosts[0]?.bind fun (sid, c) =>
      if c == 3000000 then perfWinIr.symbols[sid]?.map Symbol.name else none) == some "steady_fn"
  check "parsePerfHeaderTimestampNs? & importPerfScript monoWindows? scope samples to monotonic windows"
    (perfTsOk && perfWinOk)

  -- 3c. `importJfrJson`, `CPUTimeSample` exclusivity, frame reversal, JVM external roll-up, windowing, & offline JFR JSON loader
  let jfrExecNativeJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.CPULoad\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\",\"jvmUser\":0.5}}," ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.100Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/Startup\"},\"name\":\"init\"},\"lineNumber\":12}" ++
    "]}}}," ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"java/util/HashMap\"},\"name\":\"get\"},\"lineNumber\":-1}," ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/Parser\"},\"name\":\"parse\"},\"lineNumber\":42}," ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/Main\"},\"name\":\"main\"},\"lineNumber\":0}" ++
    "]}}}," ++
    "{\"type\":\"jdk.NativeMethodSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.600Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"\"},\"name\":\"memcpy\"},\"lineNumber\":-1}," ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/Parser\"},\"name\":\"parse\"},\"lineNumber\":42}" ++
    "]}}}" ++
    "]}}"
  let jfrAllOk := match importJfrJson jfrExecNativeJson 1000000 defaultSymbolIsOwned none with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      let hasParser := attr.ownedCosts.any fun (sid, c) =>
        ir.symbols[sid]?.map (fun s => (s.name, s.line, s.isOwned)) == some ("com.acme.Parser.parse", some 42, true) &&
        c == 2000000
      let hasStartup := attr.ownedCosts.any fun (sid, c) =>
        ir.symbols[sid]?.map (fun s => (s.name, s.line)) == some ("com.acme.Startup.init", some 12) &&
        c == 1000000
      let mainNoZeroLine := ir.symbols.any fun s => s.name == "com.acme.Main.main" && s.line.isNone
      let hashMapExt := ir.symbols.any fun s => s.name == "java.util.HashMap.get" && !s.isOwned && s.line.isNone
      let memcpyExt := ir.symbols.any fun s => s.name == "memcpy" && !s.isOwned
      -- Verify leaf-to-root reversal: HotCallPath for HashMap.get ends in [Main.main, Parser.parse, HashMap.get]
      let hps := computeHotCallPaths ir
      let revOrderOk := hps.any fun hp =>
        let nms := hp.frames.filterMap fun sid => ir.symbols[sid]?.map Symbol.name
        nms == #["com.acme.Main.main", "com.acme.Parser.parse", "java.util.HashMap.get"]
      attr.totalCost == 3000000 && hasParser && hasStartup && mainNoZeroLine && hashMapExt && memcpyExt && revOrderOk
    | .error _ => false
  let jfrWinStart := (parseIso8601EpochNs? "2026-12-30T10:00:00.400Z").getD 0
  let jfrWinEnd := (parseIso8601EpochNs? "2026-12-30T10:00:00.700Z").getD 0
  let jfrWinOk := match importJfrJson jfrExecNativeJson 1000000 defaultSymbolIsOwned (some #[(jfrWinStart, jfrWinEnd)]) with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      let noStartup := !ir.symbols.any (·.name == "com.acme.Startup.init")
      attr.totalCost == 2000000 && noStartup
    | .error _ => false
  let jfrCpuTimeExclJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/ExecOnly\"},\"name\":\"run\"},\"lineNumber\":10}]}}}," ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.510Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/ExecOnly\"},\"name\":\"run\"},\"lineNumber\":10}]}}}," ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.520Z\",\"stackTrace\":{\"frames\":[" ++
      "{\"method\":{\"type\":{\"name\":\"com/acme/CpuOnly\"},\"name\":\"hot\"},\"lineNumber\":20}]}}}" ++
    "]}}"
  let jfrCpuExclOk := match importJfrJson jfrCpuTimeExclJson 1000000 defaultSymbolIsOwned none with
    | .ok ir =>
      let attr := computeOwnedAttribution ir
      attr.totalCost == 1000000 &&
      ir.symbols.any (·.name == "com.acme.CpuOnly.hot") &&
      !ir.symbols.any (·.name == "com.acme.ExecOnly.run")
    | .error _ => false
  let jvmExtDefaultsOk :=
    !defaultSymbolIsOwned "java.util.HashMap.get" none &&
    !defaultSymbolIsOwned "javax.crypto.Cipher.doFinal" none &&
    !defaultSymbolIsOwned "jdk.internal.misc.Unsafe.getInt" none &&
    !defaultSymbolIsOwned "sun.misc.Unsafe.putLong" none &&
    !defaultSymbolIsOwned "com.sun.proxy.$Proxy0.invoke" none &&
    defaultSymbolIsOwned "com.acme.App.run" none
  let jfrMissingTsJson :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.ExecutionSample\",\"values\":{\"stackTrace\":{\"frames\":[" ++
    "{\"method\":{\"type\":{\"name\":\"com/acme/NoTs\"},\"name\":\"run\"},\"lineNumber\":5}]}}}]}}"
  let jfrEdgeOk :=
    (match importJfrJson "{bad" with | .error _ => true | .ok _ => false) &&
    (match importJfrJson "{}" with | .error _ => true | .ok _ => false) &&
    (match importJfrJson "{\"recording\":{}}" with | .error _ => true | .ok _ => false) &&
    (match importJfrJson jfrMissingTsJson 1000000 defaultSymbolIsOwned (some #[(jfrWinStart, jfrWinEnd)]) with
      | .ok ir => (computeOwnedAttribution ir).totalCost == 0
      | .error _ => false)
  IO.FS.withTempDir fun tmpDir => do
    let jfrJsonFile := (tmpDir / "recording.jfr.json").toString
    IO.FS.writeFile ⟨jfrJsonFile⟩ jfrExecNativeJson
    let jfrLoadOk := match ← loadProfileFile jfrJsonFile defaultSymbolIsOwned with
      | .ok ir => (computeOwnedAttribution ir).totalCost == 3000000
      | .error _ => false
    let jfrSymsRejOk := match ← loadProfileFile jfrJsonFile defaultSymbolIsOwned (some "/tmp/ignored.syms.json") with
      | .error e => e.contains "--syms"
      | .ok _    => false
    check "importJfrJson (ExecutionSample+NativeMethodSample, CPUTimeSample exclusivity, frame reversal, windowing, malformed/missing-ts, JVM roll-up) & offline loadProfileFile JFR JSON"
      (jfrAllOk && jfrWinOk && jfrCpuExclOk && jvmExtDefaultsOk && jfrEdgeOk && jfrLoadOk && jfrSymsRejOk)

  -- 4. Java command detection, ProfilerOpt CLI parsing, ProfilerSubBackend, & chooseReplayMeasureRounds
  let parseOpt (s : String) : Option ProfilerOpt := _root_.Cli.ParseableType.parse? s
  let metaOk :=
    isJavaCommand #["java", "-jar", "app.jar"] &&
    isJavaCommand #["/usr/bin/java", "Main"] &&
    isJavaCommand #[".jdk/bin/java"] &&
    !isJavaCommand #["javac", "Main.java"] &&
    !isJavaCommand #["javap", "Main"] &&
    !isJavaCommand #[] &&
    parseOpt "auto" == some .auto &&
    parseOpt "samply" == some .samply &&
    parseOpt "perf" == some .perf &&
    parseOpt "xctrace" == some .xctrace &&
    parseOpt "python" == some .python &&
    parseOpt "jvm" == some .jvm &&
    parseOpt "jfr" == some .jfr &&
    parseOpt "asprof" == some .asprof &&
    parseOpt "none" == some .none &&
    parseOpt "bogus" == none &&
    ProfilerSubBackend.pyTachyon.fallback? == some .pyItimer &&
    ProfilerSubBackend.jvmAsprof.fallback? == some .jvmJfr &&
    ProfilerSubBackend.pyItimer.fallback? == none &&
    ProfilerSubBackend.jvmJfr.fallback? == none &&
    ProfilerSubBackend.pyTachyon.profilerOpt == .python &&
    ProfilerSubBackend.pyItimer.profilerOpt == .python &&
    ProfilerSubBackend.jvmAsprof.profilerOpt == .asprof &&
    ProfilerSubBackend.jvmJfr.profilerOpt == .jfr &&
    ProfilerSubBackend.pyTachyon.lockOpt == .python &&
    ProfilerSubBackend.pyItimer.lockOpt == .python &&
    ProfilerSubBackend.jvmAsprof.lockOpt == .jvm &&
    ProfilerSubBackend.jvmJfr.lockOpt == .jvm &&
    chooseReplayMeasureRounds #[49000000] (allCold := true) == 2 &&
    chooseReplayMeasureRounds #[50000000] (allCold := true) == 2 &&
    chooseReplayMeasureRounds #[60000000] (allCold := true) == 1 &&
    chooseReplayMeasureRounds #[100000000] (allCold := true) == 1 &&
    chooseReplayMeasureRounds #[10000000] (allCold := true) == 5 &&
    chooseReplayMeasureRounds #[0, 0] == 10 &&
    chooseReplayMeasureRounds #[5000000] == 200 &&
    chooseReplayMeasureRounds #[20000000] == 50 &&
    chooseReplayMeasureRounds (Array.replicate 18 10000000) == 10 &&
    chooseReplayMeasureRounds (Array.replicate 30 10000000) == 6
  check "isJavaCommand, ProfilerOpt ParseableType, ProfilerSubBackend.fallback?/lockOpt, and chooseReplayMeasureRounds" metaOk

  -- 5. Rust v0 (incl. Mach-O __R and duplicate consolidation) & Itanium C++ batch demangling + offline xctrace auto-demangle
  let hasDemangler := (← findInPath "c++filt").isSome || (← findInPath "llvm-cxxfilt").isSome
  if hasDemangler then
    let rustOwn := makeOwnershipFn ["roche_core::"]
    let synthIr : ProfileIR := {
      symbols := #[
        { name := "<root>", isOwned := false },
        { name := "_RNvNtCsdrVb2U0nPS0_10roche_core4html5parse", isOwned := false },
        { name := "__RNvNtCsdrVb2U0nPS0_10roche_core4html5parse", isOwned := false },
        { name := "_RNvNtCs11111111111_10roche_core4html5parse", isOwned := false },
        { name := "_ZN3foo3barEv", isOwned := false },
        { name := "plain_unmangled", isOwned := false }
      ]
      cctNodes := #[
        { parentId := none, symbolId := 0, selfNs := 0 },
        { parentId := some 0, symbolId := 1, selfNs := 5000000 },
        { parentId := some 0, symbolId := 2, selfNs := 2000000 },
        { parentId := some 0, symbolId := 3, selfNs := 1000000 },
        { parentId := some 0, symbolId := 4, selfNs := 3000000 },
        { parentId := some 0, symbolId := 5, selfNs := 1000000 }
      ]
    }
    let demIr ← demangleProfileIR synthIr rustOwn
    let demAttr := computeOwnedAttribution demIr
    let rustOk := demIr.symbols.any fun s => s.name == "roche_core::html::parse" && s.isOwned
    let cppOk := demIr.symbols.any fun s => s.name == "foo::bar()" && !s.isOwned
    let plainOk := demIr.symbols.any fun s => s.name == "plain_unmangled" && !s.isOwned
    let noMangleIr : ProfileIR := {
      symbols := #[{ name := "alpha", isOwned := true }]
      cctNodes := #[{ parentId := none, symbolId := 0, selfNs := 10 }]
    }
    let fastPathEq := (← demangleProfileIR noMangleIr defaultSymbolIsOwned) == noMangleIr
    let offlineXcDemOk ← IO.FS.withTempDir fun tmpDir => do
      let xcFile := (tmpDir / "rust_xc.json").toString
      let xcJson :=
        "{\"columns\":{\"Self Weight\":{\"unit\":\"ns\"}},\"nodes\":[" ++
        "{\"name\":\"_RNvNtCsdrVb2U0nPS0_10roche_core4html5parse (/src/html.rs:10) [disassembly]\"," ++
        "\"columns\":{\"Self Weight\":{\"value\":7000000}}}]}"
      IO.FS.writeFile ⟨xcFile⟩ xcJson
      match ← loadProfileFile xcFile rustOwn with
      | .ok ir =>
        let attr := computeOwnedAttribution ir
        pure (attr.totalCost == 7000000 && attr.ownedCosts.size == 1 &&
          (attr.ownedCosts[0]?.bind fun (sid, c) =>
            if c == 7000000 then ir.symbols[sid]?.map Symbol.name else none) == some "roche_core::html::parse")
      | .error _ => pure false
    let demAllOk :=
      rustOk && cppOk && plainOk && demAttr.ownedCosts.size == 1 &&
      demAttr.ownedCosts[0]?.map Prod.snd == some 8000000 && fastPathEq && offlineXcDemOk
    if !demAllOk then
      let syms := String.intercalate ", " (demIr.symbols.toList.map fun s => s!"{s.name}(owned={s.isOwned})")
      IO.eprintln s!"  demangleProfileIR fail: rustOk={rustOk} cppOk={cppOk} plainOk={plainOk} ownedCosts={demAttr.ownedCosts.size} fastPathEq={fastPathEq} offlineXcDemOk={offlineXcDemOk} syms=[{syms}]"
    check "demangleProfileIR handles Rust v0, Mach-O __R, duplicate bucket consolidation, C++, and offline xctrace auto-demangling" demAllOk

  -- 5b. Direct withTimingFifo, parseRawTimingLine?, closeTimingWindow, & wrapArgv tests (incl. live FIFO embedded NUL)
  let rawParseOk :=
    parseRawTimingLine? "READY".toUTF8 == some "READY" &&
    parseRawTimingLine? "READY\r".toUTF8 == some "READY" &&
    parseRawTimingLine? "READY\r\r".toUTF8 == some "READY\r" &&
    parseRawTimingLine? (ByteArray.mk (Array.replicate 65 0x41)) == none &&
    parseRawTimingLine? ("READY".toUTF8 ++ ByteArray.mk #[0x00]) == none &&
    parseRawTimingLine? (ByteArray.mk #[0xff, 0xfe]) == none &&
    (let cw := closeTimingWindow 1000 500 900 550
     cw.startEpochNs == 1000 && cw.endEpochNs == 1050 && cw.startMonoNs == 500 && cw.endMonoNs == 550)
  let fifoOk ← IO.FS.withTempDir fun tmpDir => do
    let tmpAbs ← IO.FS.realPath tmpDir
    let fifoPath := (tmpAbs / "mel_timing.fifo").toString
    -- Repeatable READY/DONE pairs + idempotent finish + FIFO cleanup
    let repOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let argv := fifo.wrapArgv #["/bin/sh", "-c",
        "printf 'READY\\n' >&$MEL_TIMING_FD; sleep 0.02; printf 'DONE\\n' >&$MEL_TIMING_FD; " ++
        "printf 'READY\\n' >&$MEL_TIMING_FD; sleep 0.02; printf 'DONE\\n' >&$MEL_TIMING_FD"]
      let r ← execTimed argv "" 10000
      let ws1 ← fifo.finish r.succeeded
      let ws2 ← fifo.finish r.succeeded
      pure (r.succeeded && ws1 == ws2 && ws1.size == 2 &&
        ws1[0]!.endMonoNs > ws1[0]!.startMonoNs && ws1[1]!.endMonoNs > ws1[1]!.startMonoNs &&
        ws1[0]!.endEpochNs >= ws1[0]!.startEpochNs && ws1[1]!.endEpochNs >= ws1[1]!.startEpochNs)
    with | .ok b => pure b | .error _ => pure false
    let cleanedAfter := !(← System.FilePath.pathExists ⟨fifoPath⟩)
    -- Child crash without opening FIFO -> returns promptly with empty windows
    let crashOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let r ← execTimed #["/bin/sh", "-c", "exit 1"] "" 5000
      let ws ← fifo.finish false
      pure (!r.succeeded && ws.isEmpty)
    with | .ok b => pure b | .error _ => pure false
    -- Helper to run a single-line FIFO test script
    let runFifoScript (shBody : String) : IO (Bool × Array TimingWindow) := do
      match ← withTimingFifo tmpAbs fun fifo => do
        let r ← execTimed (fifo.wrapArgv #["/bin/sh", "-c", shBody]) "" 10000
        let ws ← fifo.finish r.succeeded
        pure (r.succeeded, ws)
      with
      | .ok x => pure x
      | .error _ => pure (false, #[])
    let (okNoR, wsNoR) ← runFifoScript "printf 'IGNORED\\n' >&$MEL_TIMING_FD"
    let (okEof, wsEof) ← runFifoScript "printf 'READY\\n' >&$MEL_TIMING_FD; sleep 0.01"
    let (okDoneFirst, wsDoneFirst) ← runFifoScript "printf 'DONE\\n' >&$MEL_TIMING_FD"
    let (okUnterm, wsUnterm) ← runFifoScript "printf 'READY' >&$MEL_TIMING_FD"
    let (okCrlf, wsCrlf) ← runFifoScript "printf 'READY\\r\\nDONE\\r\\n' >&$MEL_TIMING_FD"
    let (okDblCr, wsDblCr) ← runFifoScript "printf 'READY\\r\\r\\nDONE\\n' >&$MEL_TIMING_FD"
    let (okNulFifo, wsNulFifo) ← runFifoScript "printf 'READY\\0\\nDONE\\n' >&$MEL_TIMING_FD"
    let (okNulRecover, wsNulRecover) ← runFifoScript "printf 'READY\\0\\nREADY\\nDONE\\n' >&$MEL_TIMING_FD"
    let longLine := String.ofList (List.replicate 70 'A')
    let (okLong, wsLong) ← runFifoScript s!"printf '{longLine}\\n' >&$MEL_TIMING_FD"
    -- wrapArgv #[] must exit non-zero (127), NOT 0; hyphen-prefixed cmdArgv[0] must fail closed
    let emptyWrapOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let r ← execTimed (fifo.wrapArgv #[]) "" 5000
      let _ ← fifo.finish false
      pure (!r.succeeded && r.exitCode == 127)
    with | .ok b => pure b | .error _ => pure false
    let dashOptFailOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let r ← execTimed (fifo.wrapArgv #["-c", "echo", "injected"]) "" 5000
      let _ ← fifo.finish false
      pure (!r.succeeded)
    with | .ok b => pure b | .error _ => pure false
    -- Exercise `wrapArgv` shim directly under `/bin/dash` when present (e.g. macOS & Linux)
    let dashWrapOk ←
      if ← isExecutable "/bin/dash" then
        match ← withTimingFifo tmpAbs fun fifo => do
          let baseArgv := fifo.wrapArgv #["/bin/dash", "-c", "printf 'READY\\nDONE\\n' >&$MEL_TIMING_FD"]
          let dashArgv := baseArgv.set! 0 "/bin/dash"
          let r ← execTimed dashArgv "" 10000
          let ws ← fifo.finish r.succeeded
          pure (r.succeeded && ws.size == 1)
        with | .ok b => pure b | .error _ => pure false
      else
        pure true
    let allFifo := repOk && cleanedAfter && crashOk &&
      okNoR && wsNoR.isEmpty &&
      okEof && wsEof.size == 1 &&
      okDoneFirst && wsDoneFirst.isEmpty &&
      okUnterm && wsUnterm.isEmpty &&
      okCrlf && wsCrlf.size == 1 &&
      okDblCr && wsDblCr.isEmpty &&
      okNulFifo && wsNulFifo.isEmpty &&
      okNulRecover && wsNulRecover.size == 1 &&
      okLong && wsLong.isEmpty &&
      emptyWrapOk && dashOptFailOk && dashWrapOk
    if !allFifo then
      IO.eprintln s!"  withTimingFifo fail: rep={repOk} clean={cleanedAfter} crash={crashOk} noR={okNoR}/{wsNoR.size} eof={okEof}/{wsEof.size} doneFirst={okDoneFirst}/{wsDoneFirst.size} unterm={okUnterm}/{wsUnterm.size} crlf={okCrlf}/{wsCrlf.size} dblCr={okDblCr}/{wsDblCr.size} nul={okNulFifo}/{wsNulFifo.size} nulRec={okNulRecover}/{wsNulRecover.size} long={okLong}/{wsLong.size} empty={emptyWrapOk} dashOpt={dashOptFailOk} dash={dashWrapOk}"
    pure allFifo
  check "withTimingFifo covers repeatable READY/DONE, embedded NUL rejection, EOF close, crash cleanup, CRLF/double-CR/unterminated/>64B, idempotent finish, /bin/dash compat, and wrapArgv #[]"
    (rawParseOk && fifoOk)

  -- 5c. findAsprofAgent, mock JVM/asprof stdout init-error fallback, special chars, paired probe fallback/crash/cross-lang
  IO.FS.withTempDir fun tmpDir => do
    let tmpAbs ← IO.FS.realPath tmpDir
    let libName := if System.Platform.isOSX then "libasyncProfiler.dylib" else "libasyncProfiler.so"
    let libDirect := (tmpAbs / "direct" / libName).toString
    let homeDir := tmpAbs / "asprof_home"
    let homeLib := (homeDir / "lib" / libName).toString
    let asprofDir := tmpAbs / "asprof_dist"
    let asprofBin := (asprofDir / "bin" / "asprof").toString
    let asprofSibLib := (asprofDir / "lib" / libName).toString
    IO.FS.createDirAll (tmpAbs / "direct")
    IO.FS.createDirAll (homeDir / "lib")
    IO.FS.createDirAll (asprofDir / "bin")
    IO.FS.createDirAll (asprofDir / "lib")
    IO.FS.writeFile ⟨libDirect⟩ "dummy"
    IO.FS.writeFile ⟨homeLib⟩ "dummy"
    IO.FS.writeFile ⟨asprofSibLib⟩ "dummy"
    IO.FS.writeFile ⟨asprofBin⟩ "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", asprofBin] "" 5000
    let findAsprofOk :=
      (← findAsprofAgent #[("ASPROF_LIB", libDirect)] #["ASPROF_HOME", "PATH"]) == some libDirect &&
      (← findAsprofAgent #[("ASPROF_HOME", homeDir.toString)] #["ASPROF_LIB", "PATH"]) == some homeLib &&
      (← findAsprofAgent #[] #["ASPROF_LIB", "ASPROF_HOME", "PATH"]).isNone &&
      (← findAsprofAgent #[("PATH", (asprofDir / "bin").toString)] #["ASPROF_LIB", "ASPROF_HOME"]) == some asprofSibLib
    -- Mock JDK (`java` + `jfr`) for deterministic asprof/jfr/paired-probe/cross-language tests
    let mockJdkBin := tmpAbs / "mock_jdk" / "bin"
    IO.FS.createDirAll mockJdkBin
    let mockJava := (mockJdkBin / "java").toString
    let mockJfr := (mockJdkBin / "jfr").toString
    let mockAsprofJfrJson :=
      "{\"recording\":{\"events\":[{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\"," ++
      "\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/mock/AsprofWork\"},\"name\":\"hot\"},\"lineNumber\":10}]}}}]}}"
    let mockJfrOnlyJson :=
      "{\"recording\":{\"events\":[{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\"," ++
      "\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/mock/JfrWork\"},\"name\":\"hot\"},\"lineNumber\":20}]}}}]}}"
    IO.FS.writeFile ⟨mockJfr⟩ (
      "#!/bin/sh\n" ++
      "last=''\n" ++
      "for a in \"$@\"; do last=\"$a\"; done\n" ++
      "cat \"$last\"\n")
    IO.FS.writeFile ⟨mockJava⟩ (
      "#!/bin/sh\n" ++
      "is_ver=0; has_dbg_ns=0; ap_file=''; jfr_file=''\n" ++
      "for a in \"$@\"; do\n" ++
      "  case \"$a\" in\n" ++
      "    -version) is_ver=1 ;;\n" ++
      "    -XX:+DebugNonSafepoints) has_dbg_ns=1 ;;\n" ++
      "    -agentpath:*) ap_file=\"${a##*file=}\" ;;\n" ++
      "    -XX:StartFlightRecording=*) tmp=\"${a#-XX:StartFlightRecording=filename=}\"; jfr_file=\"${tmp%%,*}\" ;;\n" ++
      "  esac\n" ++
      "done\n" ++
      "if [ -n \"$MOCK_JAVA_TRACE\" ] && { [ -n \"$ap_file\" ] || [ -n \"$jfr_file\" ]; }; then echo prof >> \"$MOCK_JAVA_TRACE\"; fi\n" ++
      "if [ \"$MOCK_ASPROF_MODE\" = 'no_debug_nonsafepoints' ] && [ \"$has_dbg_ns\" = '1' ]; then\n" ++
      "  echo 'Command-line option unrecognised: -XX:+DebugNonSafepoints' >&2\n" ++
      "  exit 1\n" ++
      "fi\n" ++
      "if [ \"$MOCK_JAVA_CRASH\" = '1' ] && [ \"$is_ver\" = '0' ]; then echo 'target boom' >&2; exit 2; fi\n" ++
      "if [ -n \"$ap_file\" ]; then\n" ++
      "  if [ \"$MOCK_ASPROF_MODE\" = 'stdout_init_err' ]; then\n" ++
      "    printf 'Error occurred during initialization of VM\\nCould not find agent library libasyncProfiler\\n'\n" ++
      "    exit 1\n" ++
      "  fi\n" ++
      "  if [ \"$MOCK_ASPROF_MODE\" = 'probe_ok_run_init_err' ] && [ \"$is_ver\" = '0' ]; then\n" ++
      "    printf 'Error occurred during initialization of VM\\nCould not find agent library libasyncProfiler\\n'\n" ++
      "    exit 1\n" ++
      "  fi\n" ++
      s!"  printf '%s' '{mockAsprofJfrJson}' > \"$ap_file\"\n" ++
      "  exit 0\n" ++
      "fi\n" ++
      "if [ -n \"$jfr_file\" ]; then\n" ++
      s!"  printf '%s' '{mockJfrOnlyJson}' > \"$jfr_file\"\n" ++
      "  exit 0\n" ++
      "fi\n" ++
      "exit 0\n")
    let _ ← execTimed #["/bin/chmod", "+x", mockJava, mockJfr] "" 5000
    let mockOwn := makeOwnershipFn ["com.mock."]
    let mockBaseEnv := #[("ASPROF_LIB", libDirect)]
    let mockUnset := #["ASPROF_HOME"]
    -- 1) HotSpot stdout agent init error falls back to .jfr under .jvm/.auto and fails hard under .asprof
    let stdoutErrEnv := mockBaseEnv.push ("MOCK_ASPROF_MODE", "probe_ok_run_init_err")
    let jvmFallbackOk ← match ← captureLiveProfile #[mockJava, "App"] mockOwn .jvm 15000 "" stdoutErrEnv none false mockUnset with
      | .captured .jfr ir _ (some .jvmJfr) false =>
        pure (ir.symbols.any (·.name == "com.mock.JfrWork.hot"))
      | _ => pure false
    let asprofHardFailOk ← match ← captureLiveProfile #[mockJava, "App"] mockOwn .asprof 15000 "" stdoutErrEnv none false mockUnset with
      | .failed _ => pure true
      | _         => pure false
    -- 2) Special characters (',' '=' '%' ' ') in ASPROF_LIB fail cleanly under .asprof and fall back under .jvm
    let mut badCharOk := true
    for badNm in ["bad,lib.so", "bad=lib.so", "bad%lib.so", "bad lib.so"] do
      let badP := (tmpAbs / badNm).toString
      IO.FS.writeFile ⟨badP⟩ "dummy"
      let badEnv := #[("ASPROF_LIB", badP)]
      let rAs ← captureLiveProfile #[mockJava, "App"] mockOwn .asprof 15000 "" badEnv none false mockUnset
      let rJvm ← captureLiveProfile #[mockJava, "App"] mockOwn .jvm 15000 "" badEnv none false mockUnset
      let okA := match rAs with | .failed _ => true | _ => false
      let okJ := match rJvm with | .captured .jfr _ _ (some .jvmJfr) _ => true | _ => false
      badCharOk := badCharOk && okA && okJ
    -- 3) capturePairedProbeProfiles symmetric jvmAsprof -> jvmJfr fallback under .jvm and .auto, strict fail under .asprof
    let pairJvmFbOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
        .jvm 1 15000 0 "base" "cand"
        #[mockJava, "App"] "" mockBaseEnv mockUnset mockOwn
        #[mockJava, "App"] "" stdoutErrEnv mockUnset mockOwn
        false false none none with
      | .ok (pUsed, _, some _) => pure (pUsed == "jfr")
      | _                      => pure false
    let pairAutoFbOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
        .auto 1 15000 0 "base" "cand"
        #[mockJava, "App"] "" mockBaseEnv mockUnset mockOwn
        #[mockJava, "App"] "" stdoutErrEnv mockUnset mockOwn
        false false none none with
      | .ok (pUsed, _, some _) => pure (pUsed == "jfr")
      | _                      => pure false
    let pairAsprofStrictOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
        .asprof 1 15000 0 "base" "cand"
        #[mockJava, "App"] "" mockBaseEnv mockUnset mockOwn
        #[mockJava, "App"] "" stdoutErrEnv mockUnset mockOwn
        false false none none with
      | .error _ => pure true
      | .ok _    => pure false
    -- 4) Candidate target crash (.failed) MUST return .error even under --profiler auto (never swallowed!)
    let pairAutoCrashFailOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
        .auto 1 15000 0 "base" "cand"
        #[mockJava, "App"] "" mockBaseEnv mockUnset mockOwn
        #[mockJava, "App"] "" (mockBaseEnv.push ("MOCK_JAVA_CRASH", "1")) mockUnset mockOwn
        false false none none with
      | .error e => pure (e.contains "cand profile capture failed")
      | .ok _    => pure false
    -- 5) Cross-language .auto (Java base vs non-Java cand) skips JVM profiler on base (zero wasted baseline run!)
    let crossTraceFile := (tmpAbs / "cross_trace.txt").toString
    let crossEnvB := mockBaseEnv.push ("MOCK_JAVA_TRACE", crossTraceFile)
    let _ ← Melpomene.Cli.capturePairedProbeProfiles
        .auto 1 15000 0 "base" "cand"
        #[mockJava, "App"] "" crossEnvB (mockUnset.push "PATH") mockOwn
        #["/bin/sh", "-c", "exit 0"] "" #[] (mockUnset.push "PATH") defaultSymbolIsOwned
        false false none none
    let crossNoWasteOk := !(← System.FilePath.pathExists ⟨crossTraceFile⟩)
    -- 6) Systems M2: probeAsprofAgent catches -XX:+DebugNonSafepoints incompatibility upfront and falls back cleanly to .jfr
    let noDbgNsEnv := mockBaseEnv.push ("MOCK_ASPROF_MODE", "no_debug_nonsafepoints")
    let dbgNsFallbackOk ← match ← captureLiveProfile #[mockJava, "App"] mockOwn .jvm 15000 "" noDbgNsEnv none false mockUnset with
      | .captured .jfr ir _ (some .jvmJfr) false => pure (ir.symbols.any (·.name == "com.mock.JfrWork.hot"))
      | _ => pure false
    let dbgNsAsprofFailOk ← match ← captureLiveProfile #[mockJava, "App"] mockOwn .asprof 15000 "" noDbgNsEnv none false mockUnset with
      | .failed _ => pure true
      | _         => pure false
    -- 7) Systems M1: findInEnvPath ignores empty PATH segments (never resolves executables in cwd)
    let secCwd := tmpAbs / "empty_path_cwd"
    IO.FS.createDirAll secCwd
    let cwdDummy := (secCwd / "mel_dummy_tool_xyz").toString
    let cwdJfr := (secCwd / "jfr").toString
    let cwdAsprof := (secCwd / "asprof").toString
    IO.FS.writeFile ⟨cwdDummy⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨cwdJfr⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile ⟨cwdAsprof⟩ "#!/bin/sh\nexit 0\n"
    IO.FS.writeFile (secCwd / libName) "dummy"
    let _ ← execTimed #["/bin/chmod", "+x", cwdDummy, cwdJfr, cwdAsprof] "" 5000
    let emptyPathSecOk :=
      (← findJdkTool none "mel_dummy_tool_xyz" secCwd.toString #[("PATH", ":/nonexistent_dir_xyz")] #["JAVA_HOME"]).isNone &&
      (← findJdkTool none "mel_dummy_tool_xyz" secCwd.toString #[("PATH", "::")] #["JAVA_HOME"]).isNone &&
      (← findJdkTool none "jfr" secCwd.toString #[("PATH", ":/nonexistent_dir_xyz")] #["JAVA_HOME"]) != some cwdJfr &&
      (← findAsprofAgent #[("PATH", ":/nonexistent_dir_xyz")] #["ASPROF_LIB", "ASPROF_HOME"] secCwd.toString).isNone
    check "findAsprofAgent, HotSpot stdout init-error & DebugNonSafepoints fallback, special-char & empty-PATH security, and paired-probe jvmAsprof->jvmJfr / crash / cross-language .auto"
      (findAsprofOk && jvmFallbackOk && asprofHardFailOk && badCharOk &&
       pairJvmFbOk && pairAutoFbOk && pairAsprofStrictOk && pairAutoCrashFailOk && crossNoWasteOk &&
       dbgNsFallbackOk && dbgNsAsprofFailOk && emptyPathSecOk)

  -- 5d. Mock `samply` & mock `perf` steady-state scoping (via `mel diagnose` with prepended mock PATH)
  let melBin := ".lake/build/bin/mel"
  if let (true, some pyBin) := (← isExecutable melBin, ← findInPath "python3") then
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let mockBin := tmpAbs / "mock_bin"
      IO.FS.createDirAll mockBin
      let hostPath := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
      let mockPath := s!"{mockBin.toString}:{hostPath}"
      -- Shared steady-state target script emitting READY/DONE and recording UTC & CLOCK_MONOTONIC timestamps
      let targetPy := (tmpAbs / "mock_target.py").toString
      IO.FS.writeFile ⟨targetPy⟩ (
        "import os, sys, time\n" ++
        "if os.environ.get('MOCK_CRASH_ON_SECOND') == '1':\n" ++
        "    m = os.environ['MOCK_CRASH_MARKER']\n" ++
        "    if os.path.exists(m):\n" ++
        "        sys.stderr.write('bad flag -k in user script\\n')\n" ++
        "        sys.exit(2)\n" ++
        "    with open(m, 'w') as fh: fh.write('1')\n" ++
        "clk = time.CLOCK_MONOTONIC_RAW if sys.platform == 'darwin' else time.CLOCK_MONOTONIC\n" ++
        "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
        "u_pre = time.time(); m_pre = time.clock_gettime(clk)\n" ++
        "time.sleep(0.05)\n" ++
        "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
        "time.sleep(0.05)\n" ++
        "u_mid = time.time(); m_mid = time.clock_gettime(clk)\n" ++
        "time.sleep(0.05)\n" ++
        "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
        "time.sleep(0.05)\n" ++
        "u_post = time.time(); m_post = time.clock_gettime(clk)\n" ++
        "if 'MOCK_TS_FILE' in os.environ:\n" ++
        "    with open(os.environ['MOCK_TS_FILE'], 'w') as fh:\n" ++
        "        fh.write(f'{u_pre} {u_mid} {u_post}\\n{m_pre} {m_mid} {m_post}\\n')\n")
      -- Mock samply
      let mockSamplyPy := (tmpAbs / "mock_samply.py").toString
      IO.FS.writeFile ⟨mockSamplyPy⟩ (
        "import gzip, json, os, subprocess, sys\n" ++
        "args = sys.argv[1:]\n" ++
        "out_p = args[args.index('-o') + 1]\n" ++
        "cmd = args[args.index('--') + 1:]\n" ++
        "tfd = os.environ.get('MEL_TIMING_FD')\n" ++
        "pass_fds = (int(tfd),) if (tfd and tfd.isdigit()) else ()\n" ++
        "rc = subprocess.call(cmd, pass_fds=pass_fds)\n" ++
        "if rc != 0: sys.exit(rc)\n" ++
        "u_pre, u_mid, u_post = [float(x) for x in open(os.environ['MOCK_TS_FILE']).readline().split()]\n" ++
        "start_ms = int(u_pre * 1000.0) - 50\n" ++
        "mode = os.environ.get('MOCK_SAMPLY_MODE', 'timed')\n" ++
        "samples = {'stack': [0, 1, 2], 'weight': [10, 20, 30]}\n" ++
        "if mode == 'timed':\n" ++
        "    samples['time'] = [u_pre * 1000.0 - start_ms, u_mid * 1000.0 - start_ms, u_post * 1000.0 - start_ms]\n" ++
        "elif mode == 'null_ts':\n" ++
        "    samples['time'] = [None, None, None]\n" ++
        "prof = {'meta': {'interval': 1.0, 'startTime': start_ms}, 'threads': [{'stringArray': ['startup_fn', 'steady_fn', 'teardown_fn'], 'funcTable': {'name': [0, 1, 2]}, 'frameTable': {'func': [0, 1, 2]}, 'stackTable': {'frame': [0, 1, 2], 'prefix': [None, None, None]}, 'samples': samples}]}\n" ++
        "with gzip.open(out_p, 'wb') as fh:\n" ++
        "    fh.write(json.dumps(prof).encode('utf-8'))\n")
      let mockSamplySh := (mockBin / "samply").toString
      IO.FS.writeFile ⟨mockSamplySh⟩ s!"#!/bin/sh\nexec '{pyBin}' '{mockSamplyPy}' \"$@\"\n"
      -- Mock perf
      let mockPerfPy := (tmpAbs / "mock_perf.py").toString
      IO.FS.writeFile ⟨mockPerfPy⟩ (
        "import os, subprocess, sys\n" ++
        "args = sys.argv[1:]\n" ++
        "sub = args[0]\n" ++
        "if sub == 'record':\n" ++
        "    cnt_f = os.environ.get('MOCK_PERF_CNT')\n" ++
        "    if cnt_f:\n" ++
        "        c = int(open(cnt_f).read()) if os.path.exists(cnt_f) else 0\n" ++
        "        open(cnt_f, 'w').write(str(c + 1))\n" ++
        "    has_k = '-k' in args\n" ++
        "    if os.environ.get('MOCK_PERF_MODE') == 'old_perf' and has_k:\n" ++
        "        sys.stderr.write(\"Error: unknown switch `k'\\n\")\n" ++
        "        sys.exit(129)\n" ++
        "    out_p = args[args.index('-o') + 1]\n" ++
        "    cmd = args[args.index('--') + 1:]\n" ++
        "    rc = subprocess.call(cmd)\n" ++
        "    if rc != 0: sys.exit(rc)\n" ++
        "    lines = open(os.environ['MOCK_TS_FILE']).read().splitlines()\n" ++
        "    open(out_p, 'w').write(lines[1])\n" ++
        "elif sub == 'script':\n" ++
        "    in_p = args[args.index('-i') + 1]\n" ++
        "    m_pre, m_mid, m_post = [float(x) for x in open(in_p).read().split()]\n" ++
        "    sys.stdout.write(f'  app 1 {m_pre:.6f}: 1000000 cpu-clock:\\n\\t55ab12340010 startup_fn (/app/bin)\\n\\n')\n" ++
        "    sys.stdout.write(f'  app 1 {m_mid:.6f}: 2000000 cpu-clock:\\n\\t55ab12340020 steady_fn (/app/bin)\\n\\n')\n" ++
        "    sys.stdout.write(f'  app 1 {m_post:.6f}: 3000000 cpu-clock:\\n\\t55ab12340030 teardown_fn (/app/bin)\\n\\n')\n")
      let mockPerfSh := (mockBin / "perf").toString
      IO.FS.writeFile ⟨mockPerfSh⟩ s!"#!/bin/sh\nexec '{pyBin}' '{mockPerfPy}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", mockSamplySh, mockPerfSh] "" 5000
      let tsFile := (tmpAbs / "ts.txt").toString
      let targetCmd := s!"'{pyBin}' '{targetPy}'"
      let parseDiag (r : ExecResult) : Option (String × String × Nat × Array String) :=
        if !r.succeeded then none
        else match Lean.Json.parse r.stdout with
        | .ok j =>
          let prof := (j.getObjValAs? String "profiler").toOption.getD ""
          let note := (j.getObjValAs? String "profile_note").toOption.getD ""
          let tot := (j.getObjValAs? Nat "total_profile_ns").toOption.getD 0
          let syms := match j.getObjVal? "owned_targets" with
            | .ok (.arr arr) => arr.filterMap fun o => (o.getObjValAs? String "symbol").toOption
            | _ => #[]
          some (prof, note, tot, syms)
        | .error _ => none
      let samplyBaseEnv := #[("PATH", mockPath), ("MOCK_TS_FILE", tsFile)]
      let ownArg := "steady_fn,startup_fn,teardown_fn"
      let rSampTimed ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "samply", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv.push ("MOCK_SAMPLY_MODE", "timed"))
      let rSampNoTs ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "samply", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv.push ("MOCK_SAMPLY_MODE", "no_ts"))
      let rSampNullTs ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "samply", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv.push ("MOCK_SAMPLY_MODE", "null_ts"))
      let samplyOk :=
        (match parseDiag rSampTimed with
          | some (p, n, tot, syms) => p == "samply" && n.contains "scoped to steady-state" && tot == 20000000 && syms == #["steady_fn"]
          | none => false) &&
        (match parseDiag rSampNoTs with
          | some (p, n, tot, _) => p == "samply" && n.contains "whole-process" && tot == 60000000
          | none => false) &&
        (match parseDiag rSampNullTs with
          | some (p, n, tot, _) => p == "samply" && n.contains "whole-process" && tot == 60000000
          | none => false)
      -- Mock perf: mono_ok, old_perf fallback, & crashing target with '-k' stderr (no double-run!)
      let cntMono := (tmpAbs / "perf_cnt_mono.txt").toString
      let cntOld := (tmpAbs / "perf_cnt_old.txt").toString
      let cntCrash := (tmpAbs / "perf_cnt_crash.txt").toString
      let crashMarker := (tmpAbs / "perf_crash_marker.txt").toString
      let rPerfMono ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "perf", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv ++ #[("MOCK_PERF_MODE", "mono_ok"), ("MOCK_PERF_CNT", cntMono)])
      let rPerfOld ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "perf", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv ++ #[("MOCK_PERF_MODE", "old_perf"), ("MOCK_PERF_CNT", cntOld)])
      let rPerfCrash ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "perf", "--owned-prefix", ownArg, "--json", "--cmd", targetCmd]
        "" 30000 (samplyBaseEnv ++ #[("MOCK_PERF_MODE", "mono_ok"), ("MOCK_PERF_CNT", cntCrash),
          ("MOCK_CRASH_ON_SECOND", "1"), ("MOCK_CRASH_MARKER", crashMarker)])
      let crashCount ← try pure ((← IO.FS.readFile ⟨cntCrash⟩).trimAscii.copy) catch _ => pure ""
      let perfOk :=
        (match parseDiag rPerfMono with
          | some (p, n, tot, syms) => p == "perf" && n.contains "scoped to steady-state" && tot == 2000000 && syms == #["steady_fn"]
          | none => false) &&
        (match parseDiag rPerfOld with
          | some (p, n, tot, _) => p == "perf" && n.contains "perf lacks -k CLOCK_MONOTONIC" && tot == 6000000
          | none => false) &&
        !rPerfCrash.succeeded && crashCount == "1"
      check "mock samply (timed/no-ts/null-ts) & mock perf (-k CLOCK_MONOTONIC, old-perf retry, no double-run on '-k' target crash)"
        (samplyOk && perfOk)

      -- 5e. Round 2 regressions: B1/Lean#1 (failOnUnavailable in paired probe & multi-rep .auto),
      --     B2 (Linux perf 0-byte perf.data + EPERM vs non-empty crashing target), & M3 (xctrace error tightening)
      let baseSh := (tmpAbs / "r2_base.sh").toString
      let hardenedSh := (tmpAbs / "r2_cand_hardened.sh").toString
      let crashSh := (tmpAbs / "r2_cand_crash.sh").toString
      let crashCntF := (tmpAbs / "r2_cand_crash_cnt.txt").toString
      IO.FS.writeFile ⟨baseSh⟩ "#!/bin/sh\necho ok\n"
      IO.FS.writeFile ⟨hardenedSh⟩ "#!/bin/sh\necho ok\n"
      IO.FS.writeFile ⟨crashSh⟩ (
        "#!/bin/sh\n" ++
        s!"M='{crashCntF}'\n" ++
        "n=0\n" ++
        "[ -f \"$M\" ] && read n < \"$M\"\n" ++
        "n=$((n + 1))\n" ++
        "printf '%s\\n' \"$n\" > \"$M\"\n" ++
        "if [ \"$n\" -ge 3 ]; then echo 'target exploded' >&2; exit 2; fi\n" ++
        "echo ok\n")
      let _ ← execTimed #["/bin/chmod", "+x", baseSh, hardenedSh, crashSh] "" 5000

      -- B1 / Lean #1: dedicated mock samply-only PATH (`samplyOnlyBin:/bin`)
      let samplyOnlyBin := tmpAbs / "r2_samply_bin"
      IO.FS.createDirAll samplyOnlyBin
      let r2SamplyPy := (tmpAbs / "r2_samply.py").toString
      IO.FS.writeFile ⟨r2SamplyPy⟩ (
        "import gzip, json, os, subprocess, sys\n" ++
        "args = sys.argv[1:]\n" ++
        "out_p = args[args.index('-o') + 1]\n" ++
        "cmd = args[args.index('--') + 1:]\n" ++
        "cnt_f = os.environ.get('R2_SAMPLY_REP_CNT')\n" ++
        "if cnt_f:\n" ++
        "    c = int(open(cnt_f).read()) if os.path.exists(cnt_f) else 0\n" ++
        "    with open(cnt_f, 'w') as fh: fh.write(str(c + 1))\n" ++
        "    if c >= 1:\n" ++
        "        sys.stderr.write('Hardened Runtime prevents profiling\\n')\n" ++
        "        sys.exit(1)\n" ++
        "if any(a.endswith('r2_cand_hardened.sh') for a in cmd):\n" ++
        "    sys.stderr.write('Hardened Runtime prevents profiling\\n')\n" ++
        "    sys.exit(1)\n" ++
        "rc = subprocess.call(cmd)\n" ++
        "if rc != 0: sys.exit(rc)\n" ++
        "prof = {'meta': {'interval': 1.0, 'startTime': 1700000000000}, 'threads': [{'stringArray': ['steady_fn'], 'funcTable': {'name': [0]}, 'frameTable': {'func': [0]}, 'stackTable': {'frame': [0], 'prefix': [None]}, 'samples': {'stack': [0], 'weight': [20]}}]}\n" ++
        "with gzip.open(out_p, 'wb') as fh:\n" ++
        "    fh.write(json.dumps(prof).encode('utf-8'))\n")
      let r2SamplySh := (samplyOnlyBin / "samply").toString
      IO.FS.writeFile ⟨r2SamplySh⟩ s!"#!/bin/sh\nexec '{pyBin}' '{r2SamplyPy}' \"$@\"\n"
      let _ ← execTimed #["/bin/chmod", "+x", r2SamplySh] "" 5000
      let samplyOnlyEnv := #[("PATH", s!"{samplyOnlyBin.toString}:/bin")]
      let rPrbAutoUnavail ← execClean #[melBin, "probe", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd-base", s!"'{baseSh}'", "--cmd-cand", s!"'{hardenedSh}'"] "" 30000 samplyOnlyEnv
      let rPrbExplUnavail ← execClean #[melBin, "probe", "--reps", "1", "--profiler", "samply", "--json",
        "--cmd-base", s!"'{baseSh}'", "--cmd-cand", s!"'{hardenedSh}'"] "" 30000 samplyOnlyEnv
      let rPrbAutoCrash ← execClean #[melBin, "probe", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd-base", s!"'{baseSh}'", "--cmd-cand", s!"'{crashSh}'"] "" 30000 samplyOnlyEnv
      let repCntAuto := (tmpAbs / "r2_rep_cnt_auto.txt").toString
      let repCntExpl := (tmpAbs / "r2_rep_cnt_expl.txt").toString
      let rMultiAuto ← execClean #[melBin, "diagnose", "--reps", "2", "--profiler", "auto", "--owned-prefix", "steady_fn", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (samplyOnlyEnv.push ("R2_SAMPLY_REP_CNT", repCntAuto))
      let rMultiExpl ← execClean #[melBin, "diagnose", "--reps", "2", "--profiler", "samply", "--owned-prefix", "steady_fn", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (samplyOnlyEnv.push ("R2_SAMPLY_REP_CNT", repCntExpl))
      let b1Ok :=
        rPrbAutoUnavail.succeeded &&
        (match Lean.Json.parse rPrbAutoUnavail.stdout with
          | .ok j =>
            (j.getObjValAs? String "profiler").toOption == some "none" &&
            (j.getObjValAs? String "profile_note").isOk
          | .error _ => false) &&
        !rPrbExplUnavail.succeeded &&
        !rPrbAutoCrash.succeeded &&
        (match parseDiag rMultiAuto with
          | some (p, n, tot, _) => p == "samply" && tot == 20000000 && n.contains "stopped after 1/"
          | none => false) &&
        !rMultiExpl.succeeded

      -- B2: Linux perf 0-byte perf.data + EPERM -> .unavailable under .auto; non-empty perf.data + crash -> .failed
      let perfOnlyBin := tmpAbs / "r2_perf_bin"
      IO.FS.createDirAll perfOnlyBin
      let r2PerfSh := (perfOnlyBin / "perf").toString
      IO.FS.writeFile ⟨r2PerfSh⟩ (
        "#!/bin/sh\n" ++
        "out=''\n" ++
        "while [ $# -gt 0 ]; do\n" ++
        "  if [ \"$1\" = '-o' ]; then out=\"$2\"; shift 2; continue; fi\n" ++
        "  shift\n" ++
        "done\n" ++
        "if [ \"$R2_PERF_MODE\" = 'empty_eperm' ]; then\n" ++
        "  : > \"$out\"\n" ++
        "  echo 'Error: Access to performance monitoring ... Operation not permitted' >&2\n" ++
        "  exit 255\n" ++
        "fi\n" ++
        "printf 'PERFILE2' > \"$out\"\n" ++
        "echo 'Permission denied' >&2\n" ++
        "exit 1\n")
      let _ ← execTimed #["/bin/chmod", "+x", r2PerfSh] "" 5000
      let perfOnlyEnv := #[("PATH", s!"{perfOnlyBin.toString}:/bin")]
      let rPerfEmptyEperm ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (perfOnlyEnv.push ("R2_PERF_MODE", "empty_eperm"))
      let rPerfNonEmptyCrash ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (perfOnlyEnv.push ("R2_PERF_MODE", "nonempty_crash"))
      let b2Ok :=
        (match parseDiag rPerfEmptyEperm with
          | some (p, n, _, _) => p == "none" && n.contains "perf record unavailable"
          | none => false) &&
        !rPerfNonEmptyCrash.succeeded

      -- M3: xctrace tightening — crashing target 'PermissionError: Permission denied' -> .failed,
      --     whereas 'Developer mode is currently disabled' -> .unavailable under .auto
      let xcOnlyBin := tmpAbs / "r2_xc_bin"
      IO.FS.createDirAll xcOnlyBin
      let r2XcSh := (xcOnlyBin / "xctrace").toString
      IO.FS.writeFile ⟨r2XcSh⟩ (
        "#!/bin/sh\n" ++
        "if [ \"$1\" = 'help' ] && [ \"$2\" = 'show' ]; then exit 0; fi\n" ++
        "if [ \"$R2_XC_MODE\" = 'dev_mode_off' ]; then\n" ++
        "  echo 'Developer mode is currently disabled' >&2\n" ++
        "  exit 1\n" ++
        "fi\n" ++
        "echo 'PermissionError: Permission denied' >&2\n" ++
        "exit 1\n")
      let _ ← execTimed #["/bin/chmod", "+x", r2XcSh] "" 5000
      let xcOnlyEnv := #[("PATH", s!"{xcOnlyBin.toString}:/bin")]
      let rXcTargetPerm ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (xcOnlyEnv.push ("R2_XC_MODE", "target_perm_err"))
      let rXcDevMode ← execClean #[melBin, "diagnose", "--reps", "1", "--profiler", "auto", "--json",
        "--cmd", s!"'{baseSh}'"] "" 30000 (xcOnlyEnv.push ("R2_XC_MODE", "dev_mode_off"))
      let m3Ok :=
        !rXcTargetPerm.succeeded &&
        (match parseDiag rXcDevMode with
          | some (p, n, _, _) => p == "none" && n.contains "xctrace record unavailable"
          | none => false)
      check "Round 2 regressions: B1/Lean#1 (failOnUnavailable paired probe & multi-rep .auto), B2 (perf 0-byte EPERM vs non-empty crash), and M3 (xctrace error tightening)"
        (b1Ok && b2Ok && m3Ok)

  -- 6. Live JVM steady-state profiling (guarded on java + javac + jfr) & offline .jfr binary loader
  let javaBin? ← findJdkTool none "java"
  let javacBin? ← findJdkTool javaBin? "javac"
  let jfrBin? ← findJdkTool javaBin? "jfr"
  if let (some javaBin, some javacBin, some _) := (javaBin?, javacBin?, jfrBin?) then
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let srcPath := (tmpAbs / "MelJfrSteadyTest.java").toString
      IO.FS.writeFile ⟨srcPath⟩ (
        "import java.io.FileOutputStream;\n" ++
        "import java.nio.charset.StandardCharsets;\n" ++
        "public class MelJfrSteadyTest {\n" ++
        "    private static volatile long sink = 0;\n" ++
        "    private static void startupNoise() {\n" ++
        "        long end = System.nanoTime() + 250_000_000L;\n" ++
        "        long acc = 1;\n" ++
        "        while (System.nanoTime() < end) {\n" ++
        "            for (int i = 1; i <= 4000; i++) acc = acc * 31L + (i ^ (acc >>> 17));\n" ++
        "        }\n" ++
        "        sink ^= acc;\n" ++
        "    }\n" ++
        "    private static void steadyHotWorkA() {\n" ++
        "        long end = System.nanoTime() + 250_000_000L;\n" ++
        "        long acc = 2;\n" ++
        "        while (System.nanoTime() < end) {\n" ++
        "            for (int i = 1; i <= 4000; i++) acc = acc * 37L + (i ^ (acc >>> 13));\n" ++
        "        }\n" ++
        "        sink ^= acc;\n" ++
        "    }\n" ++
        "    private static void middleNoise() {\n" ++
        "        long end = System.nanoTime() + 250_000_000L;\n" ++
        "        long acc = 3;\n" ++
        "        while (System.nanoTime() < end) {\n" ++
        "            for (int i = 1; i <= 4000; i++) acc = acc * 41L + (i ^ (acc >>> 11));\n" ++
        "        }\n" ++
        "        sink ^= acc;\n" ++
        "    }\n" ++
        "    private static void steadyHotWorkB() {\n" ++
        "        long end = System.nanoTime() + 250_000_000L;\n" ++
        "        long acc = 4;\n" ++
        "        while (System.nanoTime() < end) {\n" ++
        "            for (int i = 1; i <= 4000; i++) acc = acc * 43L + (i ^ (acc >>> 7));\n" ++
        "        }\n" ++
        "        sink ^= acc;\n" ++
        "    }\n" ++
        "    private static void teardownNoise() {\n" ++
        "        long end = System.nanoTime() + 250_000_000L;\n" ++
        "        long acc = 5;\n" ++
        "        while (System.nanoTime() < end) {\n" ++
        "            for (int i = 1; i <= 4000; i++) acc = acc * 47L + (i ^ (acc >>> 5));\n" ++
        "        }\n" ++
        "        sink ^= acc;\n" ++
        "    }\n" ++
        "    private static void send(FileOutputStream fos, String sig) throws Exception {\n" ++
        "        if (fos != null) {\n" ++
        "            fos.write((sig + \"\\n\").getBytes(StandardCharsets.UTF_8));\n" ++
        "            fos.flush();\n" ++
        "        }\n" ++
        "    }\n" ++
        "    public static void main(String[] args) throws Exception {\n" ++
        "        if (args.length > 0 && args[0].equals(\"fast\")) {\n" ++
        "            steadyHotWorkA();\n" ++
        "            System.out.println(sink);\n" ++
        "            return;\n" ++
        "        }\n" ++
        "        FileOutputStream fos = null;\n" ++
        "        String fd = System.getenv(\"MEL_TIMING_FD\");\n" ++
        "        if (fd != null && !fd.isEmpty()) fos = new FileOutputStream(\"/dev/fd/\" + fd);\n" ++
        "        try {\n" ++
        "            startupNoise();\n" ++
        "            Thread.sleep(90);\n" ++
        "            send(fos, \"READY\");\n" ++
        "            steadyHotWorkA();\n" ++
        "            send(fos, \"DONE\");\n" ++
        "            Thread.sleep(90);\n" ++
        "            middleNoise();\n" ++
        "            Thread.sleep(90);\n" ++
        "            send(fos, \"READY\");\n" ++
        "            steadyHotWorkB();\n" ++
        "            send(fos, \"DONE\");\n" ++
        "            Thread.sleep(90);\n" ++
        "            teardownNoise();\n" ++
        "        } finally {\n" ++
        "            if (fos != null) fos.close();\n" ++
        "        }\n" ++
        "        System.out.println(sink);\n" ++
        "    }\n" ++
        "}\n"
      )
      let jc ← execClean #[javacBin, "-d", tmpAbs.toString, srcPath] "" 30000
      if jc.succeeded then
        let jvmOwn := makeOwnershipFn ["MelJfrSteadyTest."]
        match ← captureLiveProfile #[javaBin, "-cp", tmpAbs.toString, "MelJfrSteadyTest"]
            jvmOwn .auto 60000 "" #[] none true extToolchainUnset with
        | .captured opt ir _ _ isScoped =>
          let attr := computeOwnedAttribution ir
          let hasA := ir.symbols.any fun s => s.name == "MelJfrSteadyTest.steadyHotWorkA" && s.isOwned
          let hasB := ir.symbols.any fun s => s.name == "MelJfrSteadyTest.steadyHotWorkB" && s.isOwned
          let noStart := !ir.symbols.any (·.name == "MelJfrSteadyTest.startupNoise")
          let noMid := !ir.symbols.any (·.name == "MelJfrSteadyTest.middleNoise")
          let noTear := !ir.symbols.any (·.name == "MelJfrSteadyTest.teardownNoise")
          check "live JVM captureLiveProfile (.auto) auto-detects jfr/asprof and scopes repeatable [READY, DONE] windows"
            ((opt == .jfr || opt == .asprof) && isScoped && attr.totalCost > 0 && hasA && hasB && noStart && noMid && noTear)
        | .unavailable r => throw <| IO.userError s!"live JVM capture unavailable: {r}"
        | .failed e      => throw <| IO.userError s!"live JVM capture failed: {e}"
        -- Offline binary .jfr recording load + --syms rejection
        let jfrBinFile := (tmpAbs / "offline.jfr").toString
        let recRes ← execClean #[
          javaBin, "-Xlog:jfr+startup=error",
          s!"-XX:StartFlightRecording=filename={jfrBinFile},dumponexit=true,settings=profile",
          "-cp", tmpAbs.toString, "MelJfrSteadyTest", "fast"
        ] "" 30000
        let offBinOk ← match ← loadProfileFile jfrBinFile jvmOwn with
          | .ok ir =>
            let attr := computeOwnedAttribution ir
            pure (recRes.succeeded && attr.totalCost > 0 &&
              ir.symbols.any fun s => s.name == "MelJfrSteadyTest.steadyHotWorkA" && s.isOwned)
          | .error _ => pure false
        let offBinSymsRej ← match ← loadProfileFile jfrBinFile jvmOwn (some "/tmp/ignored.syms.json") with
          | .error e => pure (e.contains "--syms")
          | .ok _    => pure false
        -- Offline gzipped .jfr.gz binary load + --syms rejection
        let jfrGzFile := (tmpAbs / "offline.jfr.gz").toString
        let gzRes ← execTimedToFile #["gzip", "-c", jfrBinFile] jfrGzFile "" 15000
        let offGzOk ← match ← loadProfileFile jfrGzFile jvmOwn with
          | .ok ir =>
            let attr := computeOwnedAttribution ir
            pure (gzRes.succeeded && attr.totalCost > 0 &&
              ir.symbols.any fun s => s.name == "MelJfrSteadyTest.steadyHotWorkA" && s.isOwned)
          | .error _ => pure false
        let offGzSymsRej ← match ← loadProfileFile jfrGzFile jvmOwn (some "/tmp/ignored.syms.json") with
          | .error e => pure (e.contains "--syms")
          | .ok _    => pure false
        check "loadProfileFile ingests binary .jfr and .jfr.gz recordings and rejects --syms"
          (offBinOk && offBinSymsRej && offGzOk && offGzSymsRej)
        -- Paired probe with explicit .jfr and strict non-fallback on explicit .asprof when absent
        let pairedJfrOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
            .jfr 1 60000 0 "base" "cand"
            #[javaBin, "-cp", tmpAbs.toString, "MelJfrSteadyTest", "fast"] "" #[] extToolchainUnset jvmOwn
            #[javaBin, "-cp", tmpAbs.toString, "MelJfrSteadyTest", "fast"] "" #[] extToolchainUnset jvmOwn
            false false none none with
          | .ok (pUsed, _, some _) => pure (pUsed == "jfr")
          | _                      => pure false
        let strictAsprofOk ← do
          if (← findAsprofAgent).isNone then
            match ← Melpomene.Cli.capturePairedProbeProfiles
                .asprof 1 30000 0 "base" "cand"
                #[javaBin, "-cp", tmpAbs.toString, "MelJfrSteadyTest", "fast"] "" #[] extToolchainUnset jvmOwn
                #[javaBin, "-cp", tmpAbs.toString, "MelJfrSteadyTest", "fast"] "" #[] extToolchainUnset jvmOwn
                false false none none with
            | .error _ => pure true
            | .ok _    => pure false
          else pure true
        check "capturePairedProbeProfiles supports explicit .jfr and never silently falls back on explicit .asprof"
          (pairedJfrOk && strictAsprofOk)

  -- 7. Live macOS xctrace steady-state [READY, DONE] scoping (guarded on macOS + xctrace show + cc)
  if System.Platform.isOSX then
    if let (some xcBin, some ccBin) := (← findInPath "xctrace", ← findInPath "cc") then
      let xcShowProbe ← execClean #[xcBin, "help", "show"] "" 10000
      if xcShowProbe.succeeded then
        IO.FS.withTempDir fun tmpDir => do
          let tmpAbs ← IO.FS.realPath tmpDir
          let cSrc := (tmpAbs / "xc_steady.c").toString
          let cExe := (tmpAbs / "xc_steady").toString
          IO.FS.writeFile ⟨cSrc⟩ (steadyStateBenchCSource false)
          let ccRes ← execClean #[ccBin, "-O1", "-g", "-fno-inline", "-o", cExe, cSrc] "" 30000
          if ccRes.succeeded then
            match ← captureLiveProfile #[cExe] (makeOwnershipFn ["phase_"]) .xctrace 60000 "" #[] none true extToolchainUnset (failOnUnavailable := false) with
            | .captured .xctrace ir _ none isScoped =>
              let attr := computeOwnedAttribution ir
              let hasSteady := ir.symbols.any fun s => s.name == "phase_steady" && s.isOwned
              let noStart := !ir.symbols.any (·.name == "phase_startup")
              let noTear := !ir.symbols.any (·.name == "phase_teardown")
              check "live xctrace captureLiveProfile (timingScope := true) scopes to [READY, DONE] excluding startup & teardown"
                (isScoped && attr.totalCost > 0 && hasSteady && noStart && noTear)
            | .captured other _ _ _ _ =>
              throw <| IO.userError s!"expected .xctrace capture, got {other.asStr}"
            | .unavailable r =>
              IO.println s!"[SKIP] live xctrace steady-state test unavailable: {r}"
            | .failed e =>
              if e.contains "authorization" || e.contains "permission" || e.contains "DevToolsSecurity" ||
                 e.contains "not authorized" || e.contains "Cannot record" then
                IO.println s!"[SKIP] live xctrace steady-state test skipped (host permissions): {e}"
              else
                throw <| IO.userError s!"live xctrace steady-state capture failed: {e}"

private def testGoalProfilingUpgrades : IO Unit := do
  -- 1. Raw-byte TimingLineState.feedBytes & driftCorrectEpoch
  let (stBasic, toksBasic) := ({} : TimingLineState).feedBytes "READY\nDONE\r\nREADY\r\r\n".toUTF8
  let (stNul, toksNul) := ({} : TimingLineState).feedBytes ("READY".toUTF8 ++ ByteArray.mk #[0x00, 0x0a] ++ "DONE\n".toUTF8)
  let (stJunk, toksJunk) := ({} : TimingLineState).feedBytes (ByteArray.mk (Array.replicate 4096 0x41))
  let (stAfterJunk, toksAfterJunk) := stJunk.feedBytes "\nREADY\n".toUTF8
  let (stUnterm, toksUnterm) := ({} : TimingLineState).feedBytes "READY".toUTF8
  let (_, toksBadUtf8) := ({} : TimingLineState).feedBytes (ByteArray.mk #[0xff, 0xfe, 0x0a])
  check "TimingLineState.feedBytes & driftCorrectEpoch" (
    parseRawTimingLine? (ByteArray.mk (Array.replicate 64 0x41)) == some (String.ofList (List.replicate 64 'A')) &&
    stBasic.buf.size == 0 && toksBasic == #["READY", "DONE", "READY\r"] &&
    stNul.buf.size == 0 && !stNul.hasNul && toksNul == #["DONE"] &&
    toksJunk.isEmpty && stJunk.buf.size <= 64 && stJunk.overflow &&
    !stAfterJunk.overflow && toksAfterJunk == #["READY"] &&
    toksUnterm.isEmpty && stUnterm.buf.size == 5 &&
    toksBadUtf8.isEmpty &&
    driftCorrectEpoch 1000 5000000000 2000 5000001000 == 5000001000 &&
    driftCorrectEpoch 1000 5000000000 2000 5020001000 == 5020001000 &&
    driftCorrectEpoch 1000 5000000000 2000 5060001000 == 5000001000 &&
    driftCorrectEpoch 1000 5000000000 2000 4900000000 == 5000001000)

  -- 2. Rust `<crate::Type>::method`, raw pointers/slices, depth-1 trait impls, & `*`-glob normalization
  let rustOwnFn := makeOwnershipFn ["roche_server::", "!roche_server::bench::"]
  let rustCoreOwn := makeOwnershipFn ["roche_core::"]
  let rustCoreGlob := makeOwnershipFn ["roche_core::*", "!roche_core::bench::*"]
  check "Rust prefix/trait/pointer/slice/glob ownership matching (symMatchesPrefix, symMatchesOwnedPrefix, defaultSymbolIsOwned, makeOwnershipFn)" (
    symMatchesPrefix "roche_core::" "<roche_core::html::HtmlSanitizer>::clean_with_base" &&
    symMatchesPrefix "roche_core::" "<roche_core::Foo as Trait>::bar" &&
    symMatchesPrefix "roche_core::" "<&roche_core::Foo as Trait>::bar" &&
    symMatchesPrefix "roche_core::" "<&mut roche_core::Foo as Trait>::bar" &&
    symMatchesPrefix "roche_core::" "<*const roche_core::Foo>::ptr" &&
    symMatchesPrefix "roche_core::" "<*mut roche_core::Foo>::as_mut" &&
    symMatchesPrefix "roche_core::" "<[roche_core::Foo]>::len" &&
    !symMatchesPrefix "roche_core::" "<alloc::vec::Vec<roche_core::Foo>>::retain" &&
    !symMatchesPrefix "roche_core::" "<other::roche_core::Foo>::bar" &&
    !symMatchesPrefix "app::" "other::app::foo" &&
    !defaultSymbolIsOwned "<std::io::BufReader>::read" none &&
    !defaultSymbolIsOwned "<core::ptr::drop_glue>" none &&
    !defaultSymbolIsOwned "<alloc::vec::Vec<u8>>::push" none &&
    !defaultSymbolIsOwned "<*const std::ffi::c_void>" none &&
    !defaultSymbolIsOwned "<[core::mem::MaybeUninit<u8>]>" none &&
    defaultSymbolIsOwned "<roche_core::Foo as core::fmt::Display>::fmt" none &&
    rustCoreOwn "<alloc::vec::Vec<u8> as roche_core::MyTrait>::do_thing" none &&
    rustCoreOwn "<str as roche_core::HtmlExt>::clean" none &&
    !rustCoreOwn "<foo::Bar<baz::A as roche_core::T>>::m" none &&
    rustCoreOwn "<*const roche_core::Foo>::ptr" none &&
    rustCoreOwn "<*mut roche_core::Foo>::as_mut" none &&
    rustCoreOwn "<[roche_core::Foo]>::len" none &&
    rustCoreGlob "<alloc::vec::Vec<u8> as roche_core::MyTrait>::do_thing" none &&
    rustCoreGlob "<roche_core::html::HtmlSanitizer>::clean" none &&
    !rustCoreGlob "<roche_core::bench::Suite>::run" none &&
    rustOwnFn "<roche_server::db::items::ItemRepo>::list_filtered_page" none &&
    !rustOwnFn "roche_server::bench::main" none &&
    !rustOwnFn "<roche_server::bench::mel_suite::Suite>::case_timed" none)

  -- 3. Firefox Profiler / `samply 0.13.1` `threadCPUDelta` (fractional, parked, all-null, no-units, weight=0, bytes)
  let ffSamplyUs :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[" ++
    "{\"stringArray\":[\"app::active\",\"app::idle_wait\"]," ++
    "\"funcTable\":{\"name\":[0,1]},\"frameTable\":{\"func\":[0,1]}," ++
    "\"stackTable\":{\"frame\":[0,1],\"prefix\":[null,null]}," ++
    "\"samples\":{\"stack\":[0,1,0],\"weight\":[1,5,1],\"threadCPUDelta\":[400,0,600]}}," ++
    "{\"stringArray\":[\"app::parked\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"weight\":[238],\"threadCPUDelta\":[0]}}]}"
  let ffSamplyCyc :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"variable CPU cycles\"}}," ++
    "\"threads\":[" ++
    "{\"stringArray\":[\"app::active\",\"app::idle_wait\"]," ++
    "\"funcTable\":{\"name\":[0,1]},\"frameTable\":{\"func\":[0,1]}," ++
    "\"stackTable\":{\"frame\":[0,1],\"prefix\":[null,null]}," ++
    "\"samples\":{\"stack\":[0,1,0],\"weight\":[1,5,1],\"threadCPUDelta\":[400,0,600]}}," ++
    "{\"stringArray\":[\"app::parked\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"weight\":[238],\"threadCPUDelta\":[0]}}]}"
  let ffBytesUntouched :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::alloc\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"weightType\":\"bytes\",\"stack\":[0,0],\"weight\":[128,256],\"threadCPUDelta\":[0,0]}}]}"
  let ffFracMs :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"ms\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::ms\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0,0,0],\"threadCPUDelta\":[0.0,0.45,1.25]}}]}"
  let ffFracUs :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::us\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"threadCPUDelta\":[12.5]}}]}"
  let ffAllParkedCyc :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"variable CPU cycles\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::parked\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"weight\":[238],\"threadCPUDelta\":[0]}}]}"
  let ffAllParkedUs :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::parked\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"weight\":[238],\"threadCPUDelta\":[0]}}]}"
  let ffMixedNullThread :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[" ++
    "{\"stringArray\":[\"app::cpu_th\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"threadCPUDelta\":[500]}}," ++
    "{\"stringArray\":[\"app::null_th\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0,0],\"weight\":[2,3],\"threadCPUDelta\":[null,null]}}]}"
  let ffAllZeroNoUnit :=
    "{\"meta\":{\"interval\":1.0}," ++
    "\"threads\":[{\"stringArray\":[\"app::no_unit\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0,0],\"weight\":[2,3],\"threadCPUDelta\":[0,0]}}]}"
  let ffZeroWeightMarker :=
    "{\"meta\":{\"interval\":1.0,\"sampleUnits\":{\"threadCPUDelta\":\"µs\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::marker\"]," ++
    "\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]}," ++
    "\"samples\":{\"stack\":[0],\"weight\":[0],\"threadCPUDelta\":[500]}}]}"
  let ffOk : Bool :=
    match importFirefoxProfilerJson ffSamplyUs defaultSymbolIsOwned,
          importFirefoxProfilerJson ffSamplyCyc defaultSymbolIsOwned,
          importFirefoxProfilerJson ffBytesUntouched defaultSymbolIsOwned,
          importFirefoxProfilerJson ffFracMs defaultSymbolIsOwned,
          importFirefoxProfilerJson ffFracUs defaultSymbolIsOwned,
          importFirefoxProfilerJson ffAllParkedCyc defaultSymbolIsOwned,
          importFirefoxProfilerJson ffAllParkedUs defaultSymbolIsOwned,
          importFirefoxProfilerJson ffMixedNullThread defaultSymbolIsOwned,
          importFirefoxProfilerJson ffAllZeroNoUnit defaultSymbolIsOwned,
          importFirefoxProfilerJson ffZeroWeightMarker defaultSymbolIsOwned with
    | .ok irUs, .ok irCyc, .ok irBytes, .ok irMs, .ok irFUs,
      .ok irPCyc, .ok irPUs, .ok irNull, .ok irNoUnit, .ok irZeroW =>
      let attrUs := computeOwnedAttribution irUs
      let attrCyc := computeOwnedAttribution irCyc
      let namesUs := attrUs.ownedCosts.filterMap fun (sid, _) => irUs.symbols[sid]?.map Symbol.name
      let namesCyc := attrCyc.ownedCosts.filterMap fun (sid, _) => irCyc.symbols[sid]?.map Symbol.name
      attrUs.totalCost == 1000000 && namesUs == #["app::active"] &&
      attrCyc.totalCost == 2000000 && namesCyc == #["app::active"] &&
      totalSelfNs irBytes.cctNodes == 384 &&
      totalSelfNs irMs.cctNodes == 1700000 &&
      totalSelfNs irFUs.cctNodes == 12500 &&
      totalSelfNs irPCyc.cctNodes == 0 &&
      totalSelfNs irPUs.cctNodes == 0 &&
      totalSelfNs irNull.cctNodes == 5500000 &&
      totalSelfNs irNoUnit.cctNodes == 5000000 &&
      totalSelfNs irZeroW.cctNodes == 0
    | _, _, _, _, _, _, _, _, _, _ => false
  check "Firefox/samply 0.13.1 threadCPUDelta (fractional ms/µs, parked cycles/µs, all-null thread, no-units fallback, weight=0, bytes)" ffOk

  -- 4. REAL LIVE `samply` repeatable 2-window [READY, DONE] test & macOS SIP degradation (guarded on samply + cc)
  if let (some _, some ccBin) := (← findInPath "samply", ← findInPath "cc") then
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let cSrc := (tmpAbs / "samply_steady.c").toString
      let cExe := (tmpAbs / "samply_steady").toString
      IO.FS.writeFile ⟨cSrc⟩ (steadyStateBenchCSource true)
      let ccRes ← execClean #[ccBin, "-O1", "-g", "-fno-inline", "-o", cExe, cSrc] "" 30000
      if ccRes.succeeded then
        match ← captureLiveProfile #[cExe] (makeOwnershipFn ["phase_"]) .samply 30000 tmpAbs.toString #[] none true extToolchainUnset (failOnUnavailable := false) with
        | .captured .samply ir _ none true =>
          let attr := computeOwnedAttribution ir
          let ownedNames := attr.ownedCosts.filterMap fun (sid, c) =>
            if c > 0 then ir.symbols[sid]?.map Symbol.name else none
          let activeFrames := (computeHotCallPaths ir).flatMap fun hp =>
            hp.frames.filterMap fun sid => ir.symbols[sid]?.map Symbol.name
          let hasA := ownedNames.contains "phase_steady_a"
          let hasB := ownedNames.contains "phase_steady_b"
          let noStart := !ownedNames.contains "phase_startup" && !activeFrames.contains "phase_startup"
          let noMid := !ownedNames.contains "phase_middle" && !activeFrames.contains "phase_middle"
          let noTear := !ownedNames.contains "phase_teardown" && !activeFrames.contains "phase_teardown"
          check "live samply captureLiveProfile (timingScope := true) scopes repeatable 2-window [READY, DONE] excluding startup, middle, & teardown"
            (attr.totalCost > 0 && hasA && hasB && noStart && noMid && noTear)
        | .captured opt _ _ sub? isScoped =>
          throw <| IO.userError s!"expected .captured .samply ... none true, got {opt.asStr} sub={repr sub?} scoped={isScoped}"
        | .unavailable r =>
          IO.println s!"[SKIP] live samply steady-state test unavailable: {r}"
        | .failed e =>
          throw <| IO.userError s!"live samply steady-state capture failed: {e}"
    if System.Platform.isOSX then
      let sipDummy : ExecResult := {
        status := .exited 1, timedOut := false, wallNs := 1,
        stdoutTruncated := false, stderrTruncated := false,
        stdoutBytes := ByteArray.empty,
        stderrBytes := "Could not obtain the root task".toUTF8
      }
      let sipUnitOk := isSamplyUnavailableErr sipDummy false
      let sipLiveOk ← match ← captureLiveProfile #["/usr/bin/true"] defaultSymbolIsOwned .samply 15000 "" #[] none false extToolchainUnset "--profile <file>" 0 none true false with
        | .unavailable reason =>
          pure (reason.contains "Could not obtain the root task" || reason.contains "samply capture unavailable")
        | .failed e =>
          throw <| IO.userError s!"expected .unavailable for SIP-protected /usr/bin/true under samply, got .failed: {e}"
        | .captured _ _ _ _ _ =>
          pure true
      check "macOS SIP-protected /usr/bin/true degrades cleanly to .unavailable under live samply"
        (sipUnitOk && sipLiveOk)

private def testReviewRegressions : IO Unit := do
  -- 1. `jfrProbeSupportsCpuTimeSample` (count > 0, sibling event rejection, timer_create/EPERM errors)
  let jfrCpuProbeOk :=
    jfrProbeSupportsCpuTimeSample "" " Event Type               Count   Size\n jdk.CPUTimeSample           12    512\n" &&
    !jfrProbeSupportsCpuTimeSample "" " Event Type               Count   Size\n jdk.CPUTimeSample            0      0\n" &&
    !jfrProbeSupportsCpuTimeSample "" " Event Type               Count   Size\n jdk.CPUTimeSampleLoss       12    512\n" &&
    !jfrProbeSupportsCpuTimeSample "" " Event Type               Count\n jdk.ExecutionSample         15\n jdk.NativeMethodSample       2\n" &&
    !jfrProbeSupportsCpuTimeSample "CPU time method sampling not supported in JFR on your platform\n" " jdk.CPUTimeSample 12 512\n" &&
    !jfrProbeSupportsCpuTimeSample "Permission denied" "jdk.CPUTimeSample 12 512" &&
    !jfrProbeSupportsCpuTimeSample "Operation not permitted" "jdk.CPUTimeSample 12 512" &&
    !jfrProbeSupportsCpuTimeSample "timer_create failed: EPERM" "jdk.CPUTimeSample 12 512" &&
    !jfrProbeSupportsCpuTimeSample "Failed to set timer for thread sampling" "jdk.CPUTimeSample 12 512" &&
    !jfrProbeSupportsCpuTimeSample "Failed to create timer" "jdk.CPUTimeSample 12 512"
  check "jfrProbeSupportsCpuTimeSample validates strictly positive count, exact event name, and timer/permission errors" jfrCpuProbeOk

  -- 2. `parseIso8601DurationNs?` & `importJfrJson` (`CPUTimeSample` windowing, `failed: true`, `samplingPeriod`)
  let durOk :=
    parseIso8601DurationNs? "PT0.001S" == some 1000000 &&
    parseIso8601DurationNs? "PT0.000017041S" == some 17041 &&
    parseIso8601DurationNs? "PT1M2.5S" == some 62500000000 &&
    parseIso8601DurationNs? "PT1H" == some 3600000000000 &&
    parseIso8601DurationNs? "PT0S" == some 0 &&
    parseIso8601DurationNs? "PT.5S" == none &&
    parseIso8601DurationNs? "-PT1S" == none &&
    parseIso8601DurationNs? "PT" == none &&
    parseIso8601DurationNs? "PT1S2S" == none
  let winLo := (parseIso8601EpochNs? "2026-12-30T10:00:01.000Z").getD 0
  let winHi := (parseIso8601EpochNs? "2026-12-30T10:00:02.000Z").getD 0
  let jfrOutWinCpuJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.200Z\"," ++
    "\"samplingPeriod\":\"PT0.002S\",\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Startup\"},\"name\":\"init\"}}]}}}," ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.500Z\"," ++
    "\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Steady\"},\"name\":\"run\"}}]}}}]}}"
  let jfrFailedOnlyCpuJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.200Z\",\"failed\":true,\"samplingPeriod\":\"PT0.001S\"}}," ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.500Z\"," ++
    "\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Steady\"},\"name\":\"run\"}}]}}}]}}"
  let jfrValidAndFailedCpuJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.200Z\",\"samplingPeriod\":\"PT0.002S\"," ++
    "\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Steady\"},\"name\":\"hot\"}}]}}}," ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.300Z\",\"failed\":true,\"samplingPeriod\":\"PT0.001S\"}}]}}"
  let jfrOwn := makeOwnershipFn ["com.app."]
  let jfrSemOk : Bool :=
    match importJfrJson jfrOutWinCpuJson 1000000 jfrOwn (some #[(winLo, winHi)]),
          importJfrJson jfrFailedOnlyCpuJson 1000000 jfrOwn (some #[(winLo, winHi)]),
          importJfrJson jfrValidAndFailedCpuJson 1000000 jfrOwn (some #[(winLo, winHi)]) with
    | .ok irOut, .ok irFailOnly, .ok irMix =>
      let aOut := computeOwnedAttribution irOut
      let aFail := computeOwnedAttribution irFailOnly
      let aMix := computeOwnedAttribution irMix
      aOut.totalCost == 1000000 && irOut.symbols.any (fun s => s.name == "com.app.Steady.run" && s.isOwned) &&
      aFail.totalCost == 1000000 && irFailOnly.symbols.any (fun s => s.name == "com.app.Steady.run" && s.isOwned) &&
      aMix.totalCost == 3000000 && aMix.externalCost == 1000000 &&
      aMix.ownedCosts.size == 1 && aMix.ownedCosts[0]?.map Prod.snd == some 2000000
    | _, _, _ => false
  check "parseIso8601DurationNs? and importJfrJson CPUTimeSample windowing, failed-sample attribution, & samplingPeriod weighting"
    (durOk && jfrSemOk)

  -- 3. `demangleProfileIRWithHints`, `perf` DSO preservation, secondary `rustfilt` pass, broader discovery, & negative safety
  let demSuiteOk ← IO.FS.withTempDir fun tmpDir => do
    let tmpAbs ← IO.FS.realPath tmpDir
    let binLlvm := tmpAbs / "bin_llvm"
    let binRust := tmpAbs / "bin_rust"
    let binDual := tmpAbs / "bin_dual"
    let binBadExit := tmpAbs / "bin_bad_exit"
    let binBadLines := tmpAbs / "bin_bad_lines"
    let binGnu := tmpAbs / "bin_gnu"
    let binApple := tmpAbs / "bin_apple"
    let binEmpty := tmpAbs / "bin_empty"
    for d in [binLlvm, binRust, binDual, binBadExit, binBadLines, binGnu, binApple, binEmpty] do
      IO.FS.createDirAll d
    let mockLlvm := (binLlvm / "llvm-cxxfilt-18").toString
    IO.FS.writeFile ⟨mockLlvm⟩ (
      "#!/bin/sh\n" ++
      "if [ \"$1\" != '--no-strip-underscore' ]; then exit 2; fi\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _RNvNtCsdrVb2U0nPS0_10roche_core4html5parse) printf 'roche_core::html::parse\\n' ;;\n" ++
      "    _ZN9thirdpart3barEv) printf 'thirdpart::bar()\\n' ;;\n" ++
      "    _ZN3app4workEv) printf 'app::work()\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    let mockRustfilt := (binRust / "rustfilt").toString
    IO.FS.writeFile ⟨mockRustfilt⟩ (
      "#!/bin/sh\n" ++
      "if [ $# -ne 0 ]; then exit 2; fi\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _RNvNtCsdrVb2U0nPS0_10roche_core4html5parse) printf 'roche_core::html::parse\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    let dualCxx := (binDual / "c++filt").toString
    let dualRf := (binDual / "rustfilt").toString
    IO.FS.writeFile ⟨dualCxx⟩ (
      "#!/bin/sh\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _ZN9legacy_rs3foo17h0123456789abcdefE) printf '_$LT$roche_core..Foo$GT$::bar::h0123456789abcdef\\n' ;;\n" ++
      "    _ZN10roche_core4html5clean17h0123456789abcdefE) printf 'roche_core::html::clean::h0123456789abcdef\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    IO.FS.writeFile ⟨dualRf⟩ (
      "#!/bin/sh\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _RNvNtCs1_10roche_core4html5parse) printf 'roche_core::html::parse\\n' ;;\n" ++
      "    _RNvNtCs2_10roche_core4html6render) printf 'roche_core::html::render\\n' ;;\n" ++
      "    _ZN9legacy_rs3foo17h0123456789abcdefE) printf '<roche_core::Foo>::bar\\n' ;;\n" ++
      "    _ZN10roche_core4html5clean17h0123456789abcdefE) printf 'roche_core::html::clean\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    let badExitBin := (binBadExit / "c++filt").toString
    IO.FS.writeFile ⟨badExitBin⟩ "#!/bin/sh\nexit 1\n"
    let badLinesBin := (binBadLines / "c++filt").toString
    IO.FS.writeFile ⟨badLinesBin⟩ "#!/bin/sh\nprintf 'only_one_line\\n'\n"
    -- Mock GNU binutils `c++filt`: emits verbose `[hex]` Rust v0 crate disambiguators unless `--no-verbose` is passed
    let mockGnu := (binGnu / "c++filt").toString
    IO.FS.writeFile ⟨mockGnu⟩ (
      "#!/bin/sh\n" ++
      "verbose=1\n" ++
      "for arg in \"$@\"; do\n" ++
      "  case \"$arg\" in\n" ++
      "    --no-strip-underscores|--no-strip-underscore|-n) ;;\n" ++
      "    --no-verbose|-i) verbose=0 ;;\n" ++
      "    *) printf 'unknown option: %s\\n' \"$arg\" >&2; exit 1 ;;\n" ++
      "  esac\n" ++
      "done\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _RNvNtCsdrVb2U0nPS0_10roche_core4html5parse)\n" ++
      "      if [ \"$verbose\" = 1 ]; then printf 'roche_core[9caa262aeaba6a29]::html::parse\\n'\n" ++
      "      else printf 'roche_core::html::parse\\n'; fi ;;\n" ++
      "    _RNvNtCs11111111111_10roche_core4html5parse)\n" ++
      "      if [ \"$verbose\" = 1 ]; then printf 'roche_core[bd6ac11cbc1c0ec]::html::parse\\n'\n" ++
      "      else printf 'roche_core::html::parse\\n'; fi ;;\n" ++
      "    _ZN3foo3barEv) printf 'foo::bar()\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    -- Mock Apple/LLVM `c++filt`: rejects `--no-verbose` and `--no-strip-underscores`, hides disambiguators by default
    let mockApple := (binApple / "c++filt").toString
    IO.FS.writeFile ⟨mockApple⟩ (
      "#!/bin/sh\n" ++
      "for arg in \"$@\"; do\n" ++
      "  case \"$arg\" in\n" ++
      "    --no-strip-underscore|-n) ;;\n" ++
      "    *) printf 'c++filt: error: unknown argument %s\\n' \"$arg\" >&2; exit 1 ;;\n" ++
      "  esac\n" ++
      "done\n" ++
      "while IFS= read -r line; do\n" ++
      "  case \"$line\" in\n" ++
      "    _RNvNtCsdrVb2U0nPS0_10roche_core4html5parse|_RNvNtCs11111111111_10roche_core4html5parse)\n" ++
      "      printf 'roche_core::html::parse\\n' ;;\n" ++
      "    _ZN3foo3barEv) printf 'foo::bar()\\n' ;;\n" ++
      "    *) printf '%s\\n' \"$line\" ;;\n" ++
      "  esac\n" ++
      "done\n")
    let _ ← execTimed #["/bin/chmod", "+x", mockLlvm, mockRustfilt, dualCxx, dualRf, badExitBin, badLinesBin, mockGnu, mockApple] "" 5000
    let envLlvm := #[("PATH", binLlvm.toString)]
    let envRust := #[("PATH", binRust.toString)]
    let envDual := #[("PATH", binDual.toString)]
    let envGnu := #[("PATH", binGnu.toString)]
    let envApple := #[("PATH", binApple.toString)]
    -- Broader discovery checks (incl. GNU `--no-verbose` probe & Apple fallback)
    let foundOk :=
      (← findDemangler envGnu #[]) == some (mockGnu, #["--no-strip-underscores", "--no-verbose"]) &&
      (← findDemangler envApple #[]) == some (mockApple, #["--no-strip-underscore"]) &&
      (← findDemangler #[("PATH", binBadLines.toString)] #[]) == some (badLinesBin, #["--no-strip-underscore"]) &&
      (← findDemangler envLlvm #[]) == some (mockLlvm, #["--no-strip-underscore"]) &&
      (← findDemangler envRust #[]) == some (mockRustfilt, #[]) &&
      (← findDemangler #[("PATH", binEmpty.toString)] #[]).isNone
    -- Both GNU `c++filt` (via `--no-verbose`) and Apple `c++filt` (fallback) consolidate Rust v0 disambiguators
    let v0Ir : ProfileIR := {
      symbols := #[
        { name := "<root>", isOwned := false },
        { name := "_RNvNtCsdrVb2U0nPS0_10roche_core4html5parse", isOwned := false },
        { name := "__RNvNtCsdrVb2U0nPS0_10roche_core4html5parse", isOwned := false },
        { name := "_RNvNtCs11111111111_10roche_core4html5parse", isOwned := false },
        { name := "_ZN3foo3barEv", isOwned := false }
      ]
      cctNodes := #[
        { parentId := none, symbolId := 0, selfNs := 0 },
        { parentId := some 0, symbolId := 1, selfNs := 5000000 },
        { parentId := some 0, symbolId := 2, selfNs := 2000000 },
        { parentId := some 0, symbolId := 3, selfNs := 1000000 },
        { parentId := some 0, symbolId := 4, selfNs := 3000000 }
      ]
    }
    let checkV0 := fun (ir : ProfileIR) =>
      let attr := computeOwnedAttribution ir
      ir.symbols.any (fun s => s.name == "roche_core::html::parse" && s.isOwned) &&
      ir.symbols.any (fun s => s.name == "foo::bar()" && !s.isOwned) &&
      attr.ownedCosts.size == 1 &&
      attr.ownedCosts[0]?.map Prod.snd == some 8000000
    let gnuV0Ok := checkV0 (← demangleProfileIR v0Ir (makeOwnershipFn ["roche_core::"]) #[] envGnu)
    let appleV0Ok := checkV0 (← demangleProfileIR v0Ir (makeOwnershipFn ["roche_core::"]) #[] envApple)
    -- `importPerfScriptWithDsos` + `demangleProfileIRWithHints` + offline `loadProfileFile` on `.perf.txt`
    let perfTxt :=
      "  myapp 100 100.000001: 2000000 cpu-clock:\n" ++
      "\t7f8a12345678 _ZN9thirdpart3barEv+0x4 (/usr/lib/libfoo.so)\n\n" ++
      "  myapp 100 100.000002: 3000000 cpu-clock:\n" ++
      "\t55ab12340010 _ZN3app4workEv+0x8 (/opt/myapp/bin)\n\n" ++
      "  myapp 100 100.000003: 4000000 cpu-clock:\n" ++
      "\t55ab12340020 _RNvNtCsdrVb2U0nPS0_10roche_core4html5parse+0x4 (/opt/myapp/bin)\n"
    let (pIrDef, pHintsDef) := importPerfScriptWithDsos perfTxt 1000000 defaultSymbolIsOwned
    let pDemDef ← demangleProfileIRWithHints pIrDef defaultSymbolIsOwned (some pHintsDef) #[] envLlvm
    let (pIrPath, pHintsPath) := importPerfScriptWithDsos perfTxt 1000000 (makeOwnershipFn ["/opt/myapp/"])
    let pDemPath ← demangleProfileIRWithHints pIrPath (makeOwnershipFn ["/opt/myapp/"]) (some pHintsPath) #[] envLlvm
    let perfFile := (tmpAbs / "sample.perf.txt").toString
    IO.FS.writeFile ⟨perfFile⟩ perfTxt
    let offPerfRustOk ← match ← loadProfileFile perfFile (makeOwnershipFn ["roche_core::"]) none #[] envLlvm with
      | .ok ir =>
        let a := computeOwnedAttribution ir
        pure (a.totalCost == 9000000 && a.ownedCosts.size == 1 &&
          a.ownedCosts[0]?.map Prod.snd == some 4000000 &&
          ir.symbols.any fun s => s.name == "roche_core::html::parse" && s.isOwned)
      | .error _ => pure false
    let perfHintsOk :=
      pDemDef.symbols.any (fun s => s.name == "thirdpart::bar()" && !s.isOwned) &&
      pDemPath.symbols.any (fun s => s.name == "app::work()" && s.isOwned) &&
      pDemPath.symbols.any (fun s => s.name == "thirdpart::bar()" && !s.isOwned) &&
      offPerfRustOk
    -- Secondary `rustfilt` pass (`_R...`, Mach-O `__R...`, legacy `_$LT$...`, and plain `::h<16-hex>`)
    let dualIr : ProfileIR := {
      symbols := #[
        { name := "<root>", isOwned := false },
        { name := "_RNvNtCs1_10roche_core4html5parse", isOwned := false },
        { name := "__RNvNtCs2_10roche_core4html6render", isOwned := false },
        { name := "_ZN9legacy_rs3foo17h0123456789abcdefE", isOwned := false },
        { name := "_ZN10roche_core4html5clean17h0123456789abcdefE", isOwned := false }
      ]
      cctNodes := #[
        { parentId := none, symbolId := 0, selfNs := 0 },
        { parentId := some 0, symbolId := 1, selfNs := 1000000 },
        { parentId := some 0, symbolId := 2, selfNs := 2000000 },
        { parentId := some 0, symbolId := 3, selfNs := 3000000 },
        { parentId := some 0, symbolId := 4, selfNs := 4000000 }
      ]
    }
    let dualDem ← demangleProfileIR dualIr (makeOwnershipFn ["roche_core::"]) #[] envDual
    let dualAttr := computeOwnedAttribution dualDem
    let dualOk :=
      dualAttr.totalCost == 10000000 && dualAttr.externalCost == 0 &&
      dualDem.symbols.any (fun s => s.name == "roche_core::html::parse" && s.isOwned) &&
      dualDem.symbols.any (fun s => s.name == "roche_core::html::render" && s.isOwned) &&
      dualDem.symbols.any (fun s => s.name == "<roche_core::Foo>::bar" && s.isOwned) &&
      dualDem.symbols.any (fun s => s.name == "roche_core::html::clean" && s.isOwned)
    -- Negative tests: failing demangler or mismatched line count leaves IR intact
    let negExitIr ← demangleProfileIR dualIr (makeOwnershipFn ["roche_core::"]) #[] #[("PATH", binBadExit.toString)]
    let negLinesIr ← demangleProfileIR dualIr (makeOwnershipFn ["roche_core::"]) #[] #[("PATH", binBadLines.toString)]
    let negOk := negExitIr == dualIr && negLinesIr == dualIr
    pure (foundOk && gnuV0Ok && appleV0Ok && perfHintsOk && dualOk && negOk)
  check "demangleProfileIRWithHints preserves perf DSO ownership, runs secondary rustfilt pass, discovers llvm-cxxfilt-18/rustfilt, and survives demangler errors" demSuiteOk

  -- 4. CLI `mel diagnose --profile` surfaces `Top External Call Paths (external=...)` iff external >= 20%
  let melBin := ".lake/build/bin/mel"
  if ← isExecutable melBin then
    IO.FS.withTempDir fun tmpDir => do
      let highExt := (tmpDir / "high_ext.folded").toString
      let lowExt := (tmpDir / "low_ext.folded").toString
      IO.FS.writeFile ⟨highExt⟩ "main;app::work 60\nworker;sqlite3_step 40\n"
      IO.FS.writeFile ⟨lowExt⟩ "main;app::work 90\nworker;sqlite3_step 10\n"
      let rHigh ← execClean #[melBin, "diagnose", "--profile", highExt, "--owned-prefix", "app::"] "" 15000
      let rLow ← execClean #[melBin, "diagnose", "--profile", lowExt, "--owned-prefix", "app::"] "" 15000
      check "CLI diagnose surfaces Top External Call Paths when external >= 20% and omits when < 20%" (
        rHigh.succeeded && rHigh.stdout.contains "Top External Call Paths (external=40.00%):" &&
        rHigh.stdout.contains "sqlite3_step" &&
        rLow.succeeded && !rLow.stdout.contains "Top External Call Paths")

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
      totalSelfNs ir7.cctNodes == 2000000)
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
    for _ in 0...<100 do
      chunk := chunk ++ "main;app::work_function_with_long_name_for_padding_bytes;libc::memcpy 1\n"
    IO.FS.withFile ⟨bigPath⟩ .write fun h => do
      for _ in 0...<800 do h.putStr chunk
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

  -- globMatch, glob-aware makeOwnershipFn, and RPython defaultSymbolIsOwned helpers
  let globOk :=
    globMatch "abc" "abc" && !globMatch "abc" "abcd" && !globMatch "abc" "ab" &&
    globMatch "*" "" && globMatch "*" "anything" &&
    globMatch "**" "" && globMatch "**" "foo/bar" &&
    globMatch "pypy_g_*" "pypy_g_ExprArena_cons_app" &&
    globMatch "pypy_g_*" "pypy_g_" &&
    !globMatch "pypy_g_*" "xpypy_g_foo" &&
    globMatch "*_alloc" "gc_alloc" &&
    globMatch "*_alloc" "_alloc" &&
    !globMatch "*_alloc" "gc_alloc_fast" &&
    globMatch "*GC_*" "pypy_g_IncrementalMiniMarkGC_collect" &&
    !globMatch "*GC_*" "pypy_g_ExprArena" &&
    !globMatch "a*a" "a" && globMatch "a*a" "aa" && globMatch "a*a" "aba" &&
    globMatch "a*b*c" "axbxc" && globMatch "a*b*c" "abc" &&
    !globMatch "a*b*c" "ac" && !globMatch "a*b*c" "abx"
  let ownPfxCompat := makeOwnershipFn ["app::"]
  let ownRpy := makeOwnershipFn ["rpylean/", "pypy_g_*", "!pypy_g_IncrementalMiniMarkGC_*", "!pypy_g_ll_*"] ["/repo"]
  let ownDegWild := makeOwnershipFn ["pypy_g_*", "!*", "!**", "!./*"]
  let ownOnlyDegWild := makeOwnershipFn ["!*", "!**", "!./*"]
  let ownStarExcl := makeOwnershipFn ["*", "!*GC_*"]
  let ownRelGlob := makeOwnershipFn ["src/*.py"] ["/repo"]
  let ownGlobOk :=
    ownPfxCompat "app::foo" none && !ownPfxCompat "other::app::foo" none &&
    ownRpy "pypy_g_ExprArena_cons_app" none &&
    ownRpy "infer" (some "/repo/rpylean/kernel.py") &&
    !ownRpy "pypy_g_IncrementalMiniMarkGC_collect_and_reserve" none &&
    !ownRpy "pypy_g_ll_malloc" none &&
    !ownRpy "other_sym" none &&
    ownDegWild "pypy_g_ExprArena_cons_app" none &&
    ownOnlyDegWild "app::foo" none &&
    !ownOnlyDegWild "libc::malloc" none &&
    ownStarExcl "anything_else" none &&
    !ownStarExcl "pypy_g_IncrementalMiniMarkGC_collect" none &&
    ownRelGlob "main" (some "/repo/src/app.py") &&
    !ownRelGlob "main" (some "/repo/tests/app.py") &&
    !ownRelGlob "main" (some "/other/src/app.py")
  let rpyDefaultOk :=
    !defaultSymbolIsOwned "pypy_g_IncrementalMiniMarkGC_collect_and_reserve" none &&
    !defaultSymbolIsOwned "pypy_g_ArenaCollection_malloc" none &&
    !defaultSymbolIsOwned "pypy_g_ll_malloc" none &&
    !defaultSymbolIsOwned "pypy_g__ll_malloc" none &&
    !defaultSymbolIsOwned "pypy_g_ll_arena" none &&
    !defaultSymbolIsOwned "pypy_g_rgc_collect" none &&
    defaultSymbolIsOwned "pypy_g_ExprArena_cons_app" none &&
    defaultSymbolIsOwned "pypy_g_KernelChecker__infer_app" none
  check "Profile.globMatch, glob-aware makeOwnershipFn (prefix compat, ! globs, degenerate wildcards, * include, root-relative glob), and defaultSymbolIsOwned RPython helpers"
    (globOk && ownGlobOk && rpyDefaultOk)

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
      let ownDegenerate := makeOwnershipFn ["/", "./", ".", "app/"] ["/repo"]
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
      check "makeOwnershipFn honors ! exclusions, ignores degenerate '/'/'./' prefixes, and loadProfileFile accepts 0-sample Gecko JSON" (
        ownEx "validate" (some "/repo/jsonschema/validators.py") &&
        !ownEx "run_bench" (some "/repo/jsonschema/benchmarks/bench_is_valid.py") &&
        !ownEx "parse" (some "/repo/other/mod.py") &&
        ownExOnly "validate" (some "/repo/jsonschema/validators.py") &&
        !ownExOnly "run_bench" (some "/repo/benchmarks/bench.py") &&
        !ownExOnly "run_bench" (some "./benchmarks/bench.py") &&
        !ownDotEx "run_bench" (some "benchmarks/bench.py") &&
        ownDegenerate "f" (some "/repo/app/mod.py") &&
        !ownDegenerate "f" (some "/usr/lib/python/os.py") &&
        !ownDegenerate "f" (some "./other/mod.py") &&
        (match zeroRes with | .ok ir => totalSelfNs ir.cctNodes == 0 | .error _ => false) &&
        !noThRes.isOk && !noMetaRes.isOk)
      -- Mock profiling.sampling (CPython 3.15 Tachyon) exercising melTachyonAttachScript + _GatedCollector
      -- (running getter/setter, timestamps_us forwarding, __getattr__) and symmetric ITIMER_PROF fallback
      -- in captureLiveProfileMulti (reps=2, subLock? = some .pyTachyon -> .unavailable, subLock? = none -> .pyItimer)!
      let mockPkgRoot := tmpAbs / "mock_tach_pkg"
      let mockSampDir := mockPkgRoot / "profiling" / "sampling"
      IO.FS.createDirAll mockSampDir
      IO.FS.writeFile (mockPkgRoot / "profiling" / "__init__.py") ""
      IO.FS.writeFile (mockSampDir / "__init__.py") ""
      IO.FS.writeFile (mockSampDir / "__main__.py") (
        "import json, sys\n" ++
        "out = None\n" ++
        "for i, a in enumerate(sys.argv):\n" ++
        "    if a == '-o' and i + 1 < len(sys.argv): out = sys.argv[i + 1]\n" ++
        "assert out\n" ++
        "open(out, 'w').write(json.dumps({'meta': {'interval': 0.2}, 'threads': []}))\n")
      IO.FS.writeFile (mockSampDir / "gecko_collector.py") (
        "import json\n" ++
        "class GeckoCollector:\n" ++
        "    def __init__(self, interval_us):\n" ++
        "        self.interval_us = interval_us\n" ++
        "        self.sample_count = 0\n" ++
        "        self.last_sample_time = 0.0\n" ++
        "        self.saw_ts = False\n" ++
        "    def collect(self, stack_frames, timestamps_us=None):\n" ++
        "        self.sample_count += 1\n" ++
        "        if timestamps_us is not None: self.saw_ts = True\n" ++
        "    def collect_failed_sample(self): pass\n" ++
        "    def export(self, path):\n" ++
        "        assert self.saw_ts and self.sample_count > 0\n" ++
        "        gecko = {'meta': {'interval': 0.2}, 'threads': [{'stringArray': ['mock_tach_hot', 'mock_app.py'], 'funcTable': {'name': [0], 'fileName': [1], 'lineNumber': [1]}, 'frameTable': {'func': [0], 'line': [1]}, 'stackTable': {'frame': [0], 'prefix': [None]}, 'samples': {'stack': [0], 'weight': [self.sample_count]}}]}\n" ++
        "        open(path, 'w').write(json.dumps(gecko))\n")
      IO.FS.writeFile (mockSampDir / "sample.py") (
        "import os, time\n" ++
        "from .gecko_collector import GeckoCollector\n" ++
        "class SampleProfiler:\n" ++
        "    def __init__(self, pid, interval_us, all_threads=True, native=True):\n" ++
        "        self.pid = pid\n" ++
        "    def sample(self, collector, duration_sec=None):\n" ++
        "        if os.environ.get('MEL_MOCK_TACH_FAIL') == '1':\n" ++
        "            raise RuntimeError('mock sample denied')\n" ++
        "        collector.running = True\n" ++
        "        _ = collector.interval_us\n" ++
        "        while collector.running:\n" ++
        "            collector.collect([('mock_tach_hot', 'mock_app.py', 1)], timestamps_us=[1000])\n" ++
        "            time.sleep(0.01)\n")
      let mockSteadyTarget := (tmpAbs / "mock_steady_target.py").toString
      IO.FS.writeFile ⟨mockSteadyTarget⟩ (
        "import os, time\n" ++
        "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
        "dur = 0.35 if os.environ.get('MEL_MOCK_TACH_FAIL') == '1' else 0.08\n" ++
        "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
        "t0 = time.monotonic()\n" ++
        "s = 0\n" ++
        "while time.monotonic() - t0 < dur:\n" ++
        "    s += sum(i * i for i in range(4000))\n" ++
        "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
        "print(s)\n")
      let tachOk ← match ← captureLiveProfileMulti #[pyBin, mockSteadyTarget]
          (makeOwnershipFn ["mock_app.py"] [tmpAbs.toString]) .python 2 30000 ""
          #[("PYTHONPATH", mockPkgRoot.toString)] (some .pyTachyon) true with
        | .captured .python ir _ (some .pyTachyon) true =>
          pure (ir.symbols.any fun s => s.name == "mock_tach_hot" && s.isOwned)
        | .captured b _ _ t? sc =>
          IO.eprintln s!"  mock tachOk unexpected captured: {b.asStr} sub={repr t?} sc={sc}"
          pure false
        | .unavailable r =>
          IO.eprintln s!"  mock tachOk unexpected unavailable: {r}"
          pure false
        | .failed e =>
          IO.eprintln s!"  mock tachOk unexpected failed: {e}"
          pure false
      let tachFailLockedUnavail ← match ← captureLiveProfileMulti #[pyBin, mockSteadyTarget]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString]) .python 2 30000 ""
          #[("PYTHONPATH", mockPkgRoot.toString), ("MEL_MOCK_TACH_FAIL", "1")] (some .pyTachyon) true with
        | .unavailable _ => pure true
        | .captured b _ _ t? sc =>
          IO.eprintln s!"  mock tachFailLockedUnavail unexpected captured: {b.asStr} sub={repr t?} sc={sc}"
          pure false
        | .failed e =>
          IO.eprintln s!"  mock tachFailLockedUnavail unexpected failed: {e}"
          pure false
      let tachFailAutoItimer ← match ← captureLiveProfileMulti #[pyBin, mockSteadyTarget]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString]) .python 2 30000 ""
          #[("PYTHONPATH", mockPkgRoot.toString), ("MEL_MOCK_TACH_FAIL", "1")] none true with
        | .captured .python _ _ (some .pyItimer) true => pure true
        | .captured b _ _ t? sc =>
          IO.eprintln s!"  mock tachFailAutoItimer unexpected captured: {b.asStr} sub={repr t?} sc={sc}"
          pure false
        | .unavailable r =>
          IO.eprintln s!"  mock tachFailAutoItimer unexpected unavailable: {r}"
          pure false
        | .failed e =>
          IO.eprintln s!"  mock tachFailAutoItimer unexpected failed: {e}"
          pure false
      check "mock profiling.sampling exercises melTachyonAttachScript + _GatedCollector + captureLiveProfileMulti symmetric fallback"
        (tachOk && tachFailLockedUnavail && tachFailAutoItimer)
      -- Paired probe symmetric fallback via capturePairedProbeProfiles (Tachyon on base, fail on cand -> symmetric pyItimer)
      let pairedPyFallbackOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
          .python 1 30000 0 "base" "cand"
          #[pyBin, mockSteadyTarget] "" #[("PYTHONPATH", mockPkgRoot.toString)] #[]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString])
          #[pyBin, mockSteadyTarget] "" #[("PYTHONPATH", mockPkgRoot.toString), ("MEL_MOCK_TACH_FAIL", "1")] #[]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString])
          true false (some tmpAbs.toString) (some tmpAbs.toString) with
        | .ok (pUsed, _, some _) => pure (pUsed == "python")
        | _                      => pure false
      let pairedAutoFallbackOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
          .auto 1 30000 0 "base" "cand"
          #[pyBin, mockSteadyTarget] "" #[("PYTHONPATH", mockPkgRoot.toString)] #[]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString])
          #[pyBin, mockSteadyTarget] "" #[("PYTHONPATH", mockPkgRoot.toString), ("MEL_MOCK_TACH_FAIL", "1")] #[]
          (makeOwnershipFn ["mock_steady_target.py"] [tmpAbs.toString])
          true false (some tmpAbs.toString) (some tmpAbs.toString) with
        | .ok (pUsed, _, some _) => pure (pUsed == "python")
        | _                      => pure false
      check "capturePairedProbeProfiles performs symmetric pyTachyon -> pyItimer fallback under .python and .auto"
        (pairedPyFallbackOk && pairedAutoFallbackOk)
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
  testProfileTimingAndJvm
  testGoalProfilingUpgrades
  testReviewRegressions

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

  -- Edge cases: noisy linear, sublinear O(sqrt(N)) (3pt & 4pt + offset invariance), noisy N log N on doubling grid,
  -- noisy 4-point uniform O(N^3) not misclassified as exponential, N=0, duplicate N, unsorted N log N, negative y
  let noisyLin : List (Nat × Rat) := [(1000, 1010), (2000, 1980), (4000, 4040), (8000, 7960)]
  let concave : List (Nat × Rat) := [(100, 1000), (400, 2000), (1600, 4000), (6400, 8000)]
  let concave3 : List (Nat × Rat) := [(100, 1000), (400, 2000), (1600, 4000)]
  let concaveShifted := concave.map fun (n, t) => (n, t + 500000000)
  let logDecade : List (Nat × Rat) := [10, 100, 1000, 10000].map fun n => (n, log2NRat n * 1000)
  let logDecade3 : List (Nat × Rat) := [10, 100, 1000].map fun n => (n, log2NRat n * 1000)
  let logDecadeShifted := logDecade.map fun (n, t) => (n, t + 500000000)
  let logDoubling : List (Nat × Rat) := [16, 32, 64, 128, 256].map fun n => (n, log2NRat n * 1000)
  let noisyNLogN : List (Nat × Rat) := [
    (1000, nLog2NRat 1000 * mkRat 102 100),
    (2000, nLog2NRat 2000 * mkRat 99 100),
    (4000, nLog2NRat 4000 * mkRat 101 100),
    (8000, nLog2NRat 8000 * mkRat 99 100)
  ]
  let noisyCubic4 : List (Nat × Rat) := [
    (10, 1000 * mkRat 105 100),
    (20, 8000 * mkRat 96 100),
    (30, 27000 * mkRat 98 100),
    (40, 64000 * mkRat 105 100)
  ]
  let noisyLin3 : List (Nat × Rat) := [(100, 100), (200, 220), (400, 400)]
  let flatDecadeJitter : List (Nat × Rat) := [(10, 980), (100, 1015), (1000, 1005), (10000, 1000)]
  let noisyExp12_4 : List (Nat × Rat) := [
    (10, 619 * mkRat 101 100),
    (20, 3834 * mkRat 99 100),
    (30, 23738 * mkRat 101 100),
    (40, 146977 * mkRat 99 100)
  ]
  let withZero : List (Nat × Rat) := [(0, 800), (1000, 1000), (2000, 2000), (4000, 4000)]
  let lowR2LogLinear : List (Nat × Rat) := [(0, 2500), (1, 1925), (2, 3350), (3, 3500)]
  let uShapedDip : List (Nat × Rat) := [(1, 1000), (2, 800), (3, 800), (4, 1001)]
  let uShapedGeom : List (Nat × Rat) := [(100, 1000), (200, 900), (400, 800), (800, 1001)]
  let dupN : List (Nat × Rat) := [(1000, 1000), (1000, 1010), (2000, 2000), (4000, 4000)]
  let unsortedLog := [(4000, nLog2NRat 4000), (1000, nLog2NRat 1000), (8000, nLog2NRat 8000), (2000, nLog2NRat 2000)]
  let negY := nlogn1.map fun (n, t) => (n, t - 200000)
  check "scaling edge cases: noisy linear (3pt/4pt), flat decade jitter != sublinear, low-R^2 != logLinear, U-shaped dip != superlinear, sublinear O(sqrt(N)) & O(log N) (decade 3pt/4pt + doubling + offset), noisy doubling N log N, noisy 4pt cubic != exponential, noisy 4pt 1.2^N == exponential, N=0, duplicate N, unsorted N log N, and negative y" (
    (classifyScaling noisyLin).cls == .linear &&
    (classifyScaling noisyLin3).cls == .linear &&
    (classifyScaling flatDecadeJitter).cls == .flatOrNoise &&
    (classifyScaling lowR2LogLinear).cls == .flatOrNoise &&
    (classifyScaling uShapedDip).cls == .flatOrNoise &&
    (classifyScaling uShapedGeom).cls == .flatOrNoise &&
    (classifyScaling noisyExp12_4).cls == .exponential &&
    (classifyScaling concave).cls == .sublinear &&
    (classifyScaling concave3).cls == .sublinear &&
    classifyScaling concave == classifyScaling concaveShifted &&
    (classifyScaling logDecade).cls == .sublinear &&
    (classifyScaling logDecade3).cls == .sublinear &&
    (classifyScaling logDoubling).cls == .sublinear &&
    classifyScaling logDecade == classifyScaling logDecadeShifted &&
    (classifyScaling noisyNLogN).cls == .logLinear &&
    (classifyScaling noisyCubic4).cls != .exponential &&
    (match (classifyScaling noisyCubic4).cls with | .superlinear _ => true | _ => false) &&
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
            let nonPyExec ← execTimed #[wtNonPy, "arg1"] "" 5000
            let nonPyRewritten :=
              !nonPyTxt.contains "'''exec'" && nonPyTxt.contains s!"{wtVenvReal}/bin/{longInterpName}" &&
              nonPyExec.succeeded && nonPyExec.stdout.trimAscii.copy == "nonpy:.mynonpy.mel_target:arg1"
            pure (toolRewritten && trampRewritten && nonPyRewritten &&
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
        "MEL_SUITE_FILTER = \"should_be_stripped\"\n" ++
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

/-- End-to-end CLI text & JSON output convention checks across compare, probe (live & offline
    `--profile-base` / `--profile-cand`), diagnose (`--scales` & `--profile`), and store
    (list/show/diff), plus formatting & math boundary unit tests. -/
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

/-- Comprehensive tests for the simplified 4-verb CLI (`diagnose`, `probe`, `compare`, `store`):
    removed-subcommand rejections, `mel --help` subcommand list, `diagnose --scale`/`--scales`
    modes & conflict matrix, `probe --profile-base`/`--profile-cand` modes & conflict matrix,
    and `store cache` / `store cache --clean` text/JSON & error paths. -/
private def testCliSimplification : IO Unit := do
  IO.println "\n=== CLI 4-Verb Simplification Tests ==="
  let melBin := ".lake/build/bin/mel"
  let parseHelpSubcommands (helpOut : String) : List String := Id.run do
    let mut inSubs := false
    let mut subs : Array String := #[]
    for line in helpOut.splitOn "\n" do
      if line.trimAscii.copy == "SUBCOMMANDS:" then
        inSubs := true
      else if inSubs then
        if line.isEmpty then
          continue
        else if !line.startsWith " " then
          break
        else if line.startsWith "    " && !line.startsWith "     " then
          let trimmed := line.trimAsciiStart.copy
          let name := String.ofList (trimmed.toList.takeWhile fun c => c != ' ' && c != '\t')
          if !name.isEmpty then subs := subs.push name
    return subs.toList

  -- 1. Removed top-level subcommands return exit 1, and `mel --help` lists strictly the 5 verbs (+ help)
  let removedCases : List (List String) := [
    ["diff-profiles"],
    ["diff-profiles", "/tmp/a.folded", "/tmp/b.folded"],
    ["scale"],
    ["scale", "--scales", "10,20,40", "--cmd", "/bin/echo {input}"],
    ["history"],
    ["history", "list"],
    ["cache"],
    ["cache", "list"]
  ]
  let mut allRemovedFail := true
  for args in removedCases do
    let rc ← Melpomene.Cli.runCli args
    if rc != 1 then
      IO.eprintln s!"  cliSimp fail: removed subcommand {args} returned rc={rc} (expected 1)"
      allRemovedFail := false
  let (helpOk, storeHelpOk, versionOk) ←
    if ← isExecutable melBin then
      let rHelp ← execTimed #[melBin, "--help"] "" 10000
      let subs := parseHelpSubcommands rHelp.stdout
      let removedNames := ["diff-profiles", "scale", "history", "cache"]
      let hOk :=
        rHelp.succeeded &&
        subs == ["doctor", "diagnose", "probe", "compare", "store", "help"] &&
        ["doctor", "diagnose", "probe", "compare", "store"].all (subs.contains ·) &&
        removedNames.all (!subs.contains ·)
      if !hOk then
        IO.eprintln s!"  cliSimp fail: mel --help rc={rHelp.exitCode} subs={repr subs}"
      let rStoreHelp ← execTimed #[melBin, "store", "--help"] "" 10000
      let storeSubs := parseHelpSubcommands rStoreHelp.stdout
      let shOk :=
        rStoreHelp.succeeded &&
        ["list", "show", "diff", "delete", "cache"].all (storeSubs.contains ·) &&
        rStoreHelp.stdout.contains "(default: list)" &&
        rStoreHelp.stdout.contains "(--clean)"
      if !shOk then
        IO.eprintln s!"  cliSimp fail: mel store --help rc={rStoreHelp.exitCode} subs={repr storeSubs}\n{rStoreHelp.stdout}"
      let rVer ← execTimed #[melBin, "--version"] "" 10000
      let validVerChar (c : Char) : Bool :=
        c.isAlphanum || c == '.' || c == '-' || c == '+' || c == '_'
      let vOk :=
        rVer.succeeded &&
        !Melpomene.buildVersion.isEmpty &&
        Melpomene.buildVersion.toList.all validVerChar &&
        rVer.stdout.trimAscii.copy == Melpomene.buildVersion
      if !vOk then
        IO.eprintln s!"  cliSimp fail: mel --version rc={rVer.exitCode} out={repr rVer.stdout} expected={repr Melpomene.buildVersion}"
      pure (hOk, shOk, vOk)
    else
      throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"
  check "CLI 5-verb surface: removed subcommands rejected (exit 1), mel --help lists strictly doctor/diagnose/probe/compare/store, mel store --help documents (default: list) & (--clean), and mel --version matches Melpomene.buildVersion"
    (allRemovedFail && helpOk && storeHelpOk && versionOk)

  let some pyBin ← findInPath "python3" | return
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    IO.FS.writeFile (dir / "pyproject.toml") "[project]\nname = \"cli-simp\"\nversion = \"0.1.0\"\n"
    let scScript := (dir / "sc_bench.py").toString
    IO.FS.writeFile ⟨scScript⟩ (
      "import os, sys, time\n" ++
      "n = int(sys.argv[1])\n" ++
      "cnt = os.environ.get('MEL_COUNT_FILE')\n" ++
      "if cnt:\n" ++
      "    with open(cnt, 'a') as f:\n" ++
      "        f.write(f'{n}\\n')\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "target = time.perf_counter_ns() + 1_000_000 * n\n" ++
      "while time.perf_counter_ns() < target:\n" ++
      "    pass\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n")
    let cfgPath := (dir / "melpomene.toml").toString
    IO.FS.writeFile ⟨cfgPath⟩ (
      "build_cmd = false\n" ++
      "owned_prefixes = [\"app::\"]\n" ++
      "[runtimes]\n" ++
      s!"py = \"{pyBin}\"\n" ++
      s!"py2 = \"{pyBin}\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sc_toml\"\n" ++
      s!"command = \"\{runtime} {scScript} \{input}\"\n" ++
      "scales = [\"10\", \"20\", \"40\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sc_mat\"\n" ++
      s!"command = \"\{runtime} {scScript} \{input}\"\n" ++
      "scales = [\"10\", \"20\", \"40\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\", \"py2\"]\n" ++
      "input = [\"100\", \"200\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sc_suite\"\n" ++
      s!"command = \"\{runtime} {dir}/sc_suite_worker.py \{input}\"\n" ++
      "suite = true\n" ++
      "scales = [\"10\", \"20\", \"40\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "runtime = [\"py\", \"py2\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"sc_empty\"\n" ++
      s!"command = \"\{runtime} {scScript} \{input}\"\n" ++
      "scales = []\n")
    -- Deterministic Worker Protocol v1 suite accepting `{input}` (scale N) and optional `--tag` passthrough.
    -- Exercises linear, quadratic, constant, sub-ns precision, partial per-scale skip, and all-scale skip.
    IO.FS.writeFile (dir / "sc_suite_worker.py") (
      "import json, sys\n" ++
      "n = int(sys.argv[1])\n" ++
      "extra = sys.argv[2:]\n" ++
      "tag = extra[1] if len(extra) >= 2 and extra[0] == '--tag' else 'def'\n" ++
      "grp = f'ops_{tag}'\n" ++
      "for raw in sys.stdin:\n" ++
      "    req = json.loads(raw)\n" ++
      "    cmd = req['cmd']\n" ++
      "    if cmd == 'init':\n" ++
      "        partial = {'id': 'ops[partial]', 'group': grp, 'skipped': 'too large'} if n >= 40 else {'id': 'ops[partial]', 'group': grp, 'iters': 1, 'warmup_iters': 0}\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [\n" ++
      "            {'id': 'ops[linear]', 'group': grp, 'iters': 2, 'warmup_iters': 0},\n" ++
      "            {'id': 'ops[quad]', 'group': grp, 'iters': 1, 'warmup_iters': 0},\n" ++
      "            {'id': 'ops[const]', 'group': grp, 'iters': 4, 'warmup_iters': 0},\n" ++
      "            {'id': 'ops[subns]', 'group': grp, 'iters': 1000, 'warmup_iters': 0},\n" ++
      "            partial,\n" ++
      "            {'id': 'ops[skipped]', 'group': grp, 'skipped': 'disabled'}\n" ++
      "        ]}), flush=True)\n" ++
      "    elif cmd == 'run':\n" ++
      "        idx, iters = req['idx'], req['iters']\n" ++
      "        if idx == 0:\n" ++
      "            tot = 1_000_000 * n * iters\n" ++
      "        elif idx == 1:\n" ++
      "            tot = 50_000 * n * n * iters\n" ++
      "        elif idx == 2:\n" ++
      "            tot = 250_000 * iters\n" ++
      "        elif idx == 3:\n" ++
      "            tot = 40 * n  # 0.40 ns, 0.80 ns, 1.60 ns per iter at iters=1000\n" ++
      "        else:\n" ++
      "            tot = 500_000 * n * iters\n" ++
      "        print(json.dumps({'iters': iters, 'total_ns': tot, 'parity': f'{tag}:{n}:{idx}'}), flush=True)\n" ++
      "    elif cmd == 'quit':\n" ++
      "        break\n")
    let fA := (dir / "prof_a.folded").toString
    let fB := (dir / "prof_b.folded").toString
    IO.FS.writeFile ⟨fA⟩ "main;app::foo 100\nmain;ext::bar 50\n"
    IO.FS.writeFile ⟨fB⟩ "main;app::foo 40\nmain;ext::bar 80\n"

    -- 2. `diagnose --scale` / `--scales`: TOML scales, `--reps 1` (no warmup) vs `--reps 2` (warmup + 2),
    --    `--scales` override, text/JSON contract, error paths (`--reps 0`, etc.), & full conflict matrix
    let cntReps1 := (dir / "cnt_reps1.txt").toString
    let rScReps1 ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_toml", "--runtime", "py", "--reps", "1", "--json"] "" 30000
      #[("MEL_COUNT_FILE", cntReps1)]
    let reps1Lines := (← IO.FS.readFile ⟨cntReps1⟩).splitOn "\n" |>.filter (!·.isEmpty)
    let scReps1Ok :=
      rScReps1.succeeded &&
      reps1Lines == ["10", "20", "40"] &&
      match Lean.Json.parse rScReps1.stdout with
      | .ok j =>
        let obsOk := match j.getObjVal? "observations" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 3 &&
            arr.toList.map (fun o => (o.getObjValAs? Nat "n").toOption) == [some 10, some 20, some 40] &&
            arr.all (fun o => (o.getObjValAs? Nat "wall_ns").toOption.getD 0 > 0)
          | _ => false
        (j.getObjValAs? String "command").toOption == some "diagnose" &&
        (j.getObjValAs? Bool "scale").toOption == some true &&
        (match (j.getObjValAs? String "classification").toOption with
         | some c => !c.isEmpty
         | none   => false) &&
        (j.getObjValAs? Nat "quad_share_bps").isOk &&
        (j.getObjValAs? String "timing_mode").toOption == some "steady_state" &&
        (j.getObjValAs? String "benchmark_id").toOption == some "sc_toml" &&
        (j.getObjValAs? String "runtime").toOption == some "py" &&
        obsOk
      | .error _ => false

    let cntReps2 := (dir / "cnt_reps2.txt").toString
    let rScReps2 ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_toml", "--runtime", "py", "--reps", "2", "--json"] "" 30000
      #[("MEL_COUNT_FILE", cntReps2)]
    let reps2Lines := (← IO.FS.readFile ⟨cntReps2⟩).splitOn "\n" |>.filter (!·.isEmpty)
    -- 1 warmup at first scale (10) + 2 measured reps at each of 10, 20, 40 = 7 runs
    let scReps2Ok := rScReps2.succeeded && reps2Lines == ["10", "10", "10", "20", "20", "40", "40"]

    let rScOverride ← execTimed #[melBin, "diagnose", "--config", cfgPath,
      "--bench", "sc_toml", "--runtime", "py", "--scales", "10,20,30,40", "--reps", "1", "--json"] "" 30000
    let scOverrideOk :=
      rScOverride.succeeded &&
      match Lean.Json.parse rScOverride.stdout with
      | .ok j =>
        let obsOk := match j.getObjVal? "observations" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 4 &&
            arr.toList.map (fun o => (o.getObjValAs? Nat "n").toOption) == [some 10, some 20, some 30, some 40]
          | _ => false
        (j.getObjValAs? String "command").toOption == some "diagnose" &&
        (j.getObjValAs? Bool "scale").toOption == some true &&
        (j.getObjValAs? String "benchmark_id").toOption == some "sc_toml" &&
        (j.getObjValAs? String "runtime").toOption == some "py" &&
        obsOk
      | .error _ => false

    let rScTxt ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_toml", "--runtime", "py", "--reps", "1"] "" 30000
    let scTxtOk :=
      rScTxt.succeeded &&
      rScTxt.stdout.contains "Scaling Diagnosis [sc_toml@py] (steady-state): "

    let missingCfg := (dir / "does_not_exist.toml").toString
    let scaleErrorCases : List (String × List String × String) := [
      ("reps=0", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--reps", "0"], "--reps"),
      ("<3 scales", ["diagnose", "--scales", "10,20", "--cmd", s!"{pyBin} {scScript} \{input}"], "at least 3"),
      ("duplicate scale", ["diagnose", "--scales", "10,10,20", "--cmd", s!"{pyBin} {scScript} \{input}"], "duplicate scale '10'"),
      ("empty --scales", ["diagnose", "--scales", "", "--cmd", s!"{pyBin} {scScript} \{input}"], "at least 3"),
      ("blank --scales", ["diagnose", "--scales", " , ", "--cmd", s!"{pyBin} {scScript} \{input}"], "at least 3"),
      ("empty TOML scales", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_empty", "--runtime", "py"], "at least 3"),
      ("missing --config", ["diagnose", "--scale", "--config", missingCfg, "--scales", "10,20,40", "--cmd", s!"{pyBin} {scScript} \{input}"], "config"),
      ("non-nat scale", ["diagnose", "--scales", "10,abc,40", "--cmd", s!"{pyBin} {scScript} \{input}"], "not a natural number"),
      ("missing {input}", ["diagnose", "--scales", "10,20,40", "--cmd", "/bin/echo hi"], "{input}"),
      ("cmd+bench", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--cmd", "/bin/echo {input}", "--scales", "10,20,40"], "cannot be combined"),
      ("--profile", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--profile", fA], "cannot be combined"),
      ("--syms", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--syms", fA], "cannot be combined"),
      ("--profile-event without --profiler", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--profile-event", "wall"], "requires --profiler"),
      ("--profile-cases without --profiler", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_suite", "--runtime", "py", "--profile-cases", "1"], "requires --profiler"),
      ("--profile-cases=0 on scale", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_suite", "--runtime", "py", "--profiler", "python", "--profile-cases", "0"], "at least 1"),
      ("--profile-cases non-suite scale", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--profiler", "python", "--profile-cases", "1"], "requires a suite"),
      ("--input", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--input", "10"], "cannot be combined"),
      ("--suite on non-suite script", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--suite", "--reps", "1"], "scale suite failed"),
      ("-k", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "-k", "foo"], "requires a suite"),
      ("--filter", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--filter", "foo"], "requires a suite"),
      ("--list", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--list"], "cannot be combined"),
      ("--smoke", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--smoke"], "cannot be combined"),
      ("--save", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--save", "snap1"], "cannot be combined"),
      ("--overwrite", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--overwrite"], "cannot be combined"),
      ("-v", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "-v"], "non-suite"),
      ("-- passthrough", ["diagnose", "--scale", "--config", cfgPath, "--bench", "sc_toml", "--runtime", "py", "--", "--extra-arg"], "require a suite"),
      ("--scales + --profile-event + --profiler none", ["diagnose", "--scales", "10,20,40", "--cmd", s!"{pyBin} {scScript} \{input}", "--profiler", "none", "--profile-event", "wall"], "requires --profiler"),
      ("--scales + --save", ["diagnose", "--scales", "10,20,40", "--cmd", s!"{pyBin} {scScript} \{input}", "--save", "snap1"], "cannot be combined"),
      ("--scales + --", ["diagnose", "--scales", "10,20,40", "--cmd", s!"{pyBin} {scScript} \{input}", "--", "--extra-arg"], "require a suite")
    ]
    let mut scaleErrorsOk := true
    for (lbl, args, wantErr) in scaleErrorCases do
      let rErr ← execTimed (#[melBin] ++ args.toArray) "" 15000
      if rErr.exitCode != 1 || !rErr.stderr.contains wantErr then
        IO.eprintln s!"  cliSimp fail: diagnose --scale error case '{lbl}' rc={rErr.exitCode} want='{wantErr}' stderr={rErr.stderr}"
        scaleErrorsOk := false

    -- `diagnose --scale` supports `suite = true` benchmarks (per-case scaling, sub-ns precision,
    -- partial per-scale skips, -k filter, `--` passthrough, JSON alerts & text alerts)
    let rScSuiteJson ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_suite", "--runtime", "py", "--reps", "1", "--json", "--", "--tag", "ok"] "" 25000
    let rScSuiteTxt ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_suite", "--runtime", "py", "--reps", "1"] "" 25000
    let rScSuiteFilt ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_suite", "--runtime", "py", "-k", "linear", "--reps", "1", "--json"] "" 25000
    let scSuiteOk :=
      rScSuiteJson.succeeded &&
      (match Lean.Json.parse rScSuiteJson.stdout with
        | .ok j =>
          let casesOk := match j.getObjValAs? (Array Lean.Json) "cases" with
            | .ok arr =>
              let subnsOk := arr.any fun c =>
                (c.getObjValAs? String "id").toOption == some "ops[subns]" &&
                (c.getObjValAs? String "classification").toOption == some "linear" &&
                match c.getObjValAs? (Array Lean.Json) "observations" with
                | .ok obs =>
                  obs.size == 3 &&
                  (obs[0]!.getObjValAs? Nat "median_total_ns").toOption == some 400 &&
                  (obs[2]!.getObjValAs? Nat "median_total_ns").toOption == some 1600
                | .error _ => false
              let partialOk := arr.any fun c =>
                (c.getObjValAs? String "id").toOption == some "ops[partial]" &&
                (c.getObjValAs? String "classification").toOption == some "insufficient_data" &&
                match c.getObjValAs? (Array Lean.Json) "observations" with
                | .ok obs =>
                  obs.size == 3 &&
                  (obs[2]!.getObjValAs? String "skipped").toOption == some "too large"
                | .error _ => false
              let tagGroupOk := arr.all fun c =>
                (c.getObjValAs? String "group").toOption == some "ops_ok"
              arr.size == 5 &&
              tagGroupOk && subnsOk && partialOk &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "ops[linear]" &&
                                (c.getObjValAs? String "classification").toOption == some "linear") &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "ops[quad]" &&
                                ((c.getObjValAs? String "classification").toOption == some "superlinear" ||
                                 (c.getObjValAs? String "classification").toOption == some "quadratic_mixed")) &&
              arr.any (fun c => (c.getObjValAs? String "id").toOption == some "ops[const]" &&
                                (c.getObjValAs? String "classification").toOption == some "flat_or_noise")
            | .error _ => false
          let alertsOk := match j.getObjValAs? (Array String) "alerts" with
            | .ok arr => arr == #["ops[quad]"]
            | .error _ => false
          let skipOk := match j.getObjValAs? (Array Lean.Json) "skipped" with
            | .ok arr => arr.size == 1 && (arr[0]!.getObjValAs? String "id").toOption == some "ops[skipped]"
            | .error _ => false
          (j.getObjValAs? Bool "scale").toOption == some true &&
          (j.getObjValAs? Bool "suite_mode").toOption == some true &&
          (j.getObjValAs? Nat "active_cases").toOption == some 5 &&
          casesOk && alertsOk && skipOk
        | .error _ => false) &&
      rScSuiteTxt.succeeded &&
      rScSuiteTxt.stdout.contains "Scaling Diagnosis [sc_suite@py] (suite: 5 cases, scales: 10, 20, 40):" &&
      rScSuiteTxt.stdout.contains "0.40 ns" &&
      rScSuiteTxt.stdout.contains "0.80 ns" &&
      rScSuiteTxt.stdout.contains "Scaling alerts (1): ops[quad]" &&
      rScSuiteTxt.stdout.contains "Partial skips (1): ops[partial]@N=40 (too large)" &&
      rScSuiteTxt.stdout.contains "Skipped (1): ops[skipped]" &&
      rScSuiteFilt.succeeded &&
      (match Lean.Json.parse rScSuiteFilt.stdout with
        | .ok j => (j.getObjValAs? Nat "active_cases").toOption == some 1
        | .error _ => false)

    -- `diagnose --scale` ignores matrix `input` axis: benchmark_id has no `[input=...]` & stderr note omits `--input`
    let rScMatJson ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_mat", "--reps", "1", "--json"] "" 30000
    let rScMatTxt ← execTimed #[melBin, "diagnose", "--scale", "--config", cfgPath,
      "--bench", "sc_mat", "--reps", "1"] "" 30000
    let scMatrixOk :=
      rScMatJson.succeeded &&
      (match Lean.Json.parse rScMatJson.stdout with
        | .ok j =>
          (j.getObjValAs? String "benchmark_id").toOption == some "sc_mat" &&
          !(j.getObjValAs? String "benchmark_id").toOption.any (·.contains "input=") &&
          (j.getObjValAs? String "runtime").toOption == some "py" &&
          (j.getObjValAs? Bool "scale").toOption == some true
        | .error _ => false) &&
      rScMatTxt.succeeded &&
      rScMatTxt.stderr.contains "expands to 2 matrix cells" &&
      rScMatTxt.stderr.contains "--runtime" &&
      !rScMatTxt.stderr.contains "--input"

    -- `diagnose --scale` fail-fast validation BEFORE runtime / uv resolution (no .melpomene/venvs/ created)
    let ffDir := dir / "fail_fast_uv"
    IO.FS.createDirAll ffDir
    IO.FS.writeFile (ffDir / "pyproject.toml") "[project]\nname = \"ff-uv\"\nversion = \"0.1.0\"\n"
    let ffCfg := (ffDir / "melpomene.toml").toString
    IO.FS.writeFile ⟨ffCfg⟩ (
      "build_cmd = false\n" ++
      "[runtimes]\n" ++
      "fake_uv = \"uv:no_such_python_999\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"ff_short\"\n" ++
      s!"command = \"\{runtime} {scScript} \{input}\"\n" ++
      "scales = [\"10\", \"20\"]\n" ++
      "runtimes = [\"fake_uv\"]\n")
    let rFfShort ← execTimed #[melBin, "diagnose", "--scale", "--config", ffCfg, "--bench", "ff_short"] "" 10000
    let rFfNoInp ← execTimed #[melBin, "diagnose", "--scales", "10,20,40", "--config", ffCfg,
      "--runtime", "fake_uv", "--cmd", "{runtime} -c 'print(1)'"] "" 10000
    let rFfBadRt ← execTimed #[melBin, "diagnose", "--scales", "10,20", "--runtime", "no_such_rt_999",
      "--cmd", s!"\{runtime} {scScript} \{input}"] "" 10000
    let ffNoVenvs := !(← (ffDir / ".melpomene" / "venvs").pathExists)
    let scFailFastOk :=
      rFfShort.exitCode == 1 &&
      rFfShort.stderr.contains "at least 3 input sizes" &&
      !rFfShort.stderr.contains "no_such_python_999" &&
      rFfNoInp.exitCode == 1 &&
      rFfNoInp.stderr.contains "{input}" &&
      !rFfNoInp.stderr.contains "no_such_python_999" &&
      rFfBadRt.exitCode == 1 &&
      rFfBadRt.stderr.contains "at least 3 input sizes" &&
      !rFfBadRt.stderr.contains "no_such_rt_999" &&
      ffNoVenvs

    if !scReps1Ok then IO.eprintln s!"  cliSimp fail: scReps1 lines={repr reps1Lines} out={rScReps1.stdout}"
    if !scReps2Ok then IO.eprintln s!"  cliSimp fail: scReps2 lines={repr reps2Lines}"
    if !scOverrideOk then IO.eprintln s!"  cliSimp fail: scOverride out={rScOverride.stdout}"
    if !scTxtOk then IO.eprintln s!"  cliSimp fail: scTxt out={rScTxt.stdout}"
    if !scSuiteOk then IO.eprintln s!"  cliSimp fail: scSuite json={rScSuiteJson.exitCode}|{rScSuiteJson.stdout}|{rScSuiteJson.stderr} txt={rScSuiteTxt.exitCode}|{rScSuiteTxt.stdout} filt={rScSuiteFilt.exitCode}|{rScSuiteFilt.stdout}"
    if !scMatrixOk then IO.eprintln s!"  cliSimp fail: scMatrix json={rScMatJson.stdout} txtErr={rScMatTxt.stderr}"
    if !scFailFastOk then IO.eprintln s!"  cliSimp fail: scFailFast short={rFfShort.errSummary} noInp={rFfNoInp.errSummary} badRt={rFfBadRt.errSummary} noVenvs={ffNoVenvs}"
    check "CLI diagnose --scale/--scales: TOML scales, --reps 1 vs warmup+reps, --scales override, suite scaling + -k + alerts, matrix input-axis exclusion, fail-fast before uv/runtime, JSON schema, and conflict rejections"
      (scReps1Ok && scReps2Ok && scOverrideOk && scTxtOk && scaleErrorsOk && scSuiteOk && scMatrixOk && scFailFastOk)

    -- 3. `probe --profile-base` / `--profile-cand`: config owned_prefixes, --owned-prefix override,
    --    text/JSON contract, error paths, & full conflict matrix
    let rProfCfg ← execTimed #[melBin, "probe", "--profile-base", fA, "--profile-cand", fB,
      "--config", cfgPath, "--format", "json"] "" 10000
    let profCfgOk :=
      rProfCfg.succeeded &&
      match Lean.Json.parse rProfCfg.stdout with
      | .ok j =>
        let diffOk := match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            match arr[0]?, arr[1]? with
            | some d0, some d1 =>
              arr.size == 2 &&
              (d0.getObjValAs? String "symbol").toOption == some "app::foo" &&
              (d0.getObjValAs? Nat "cost_a_ns").toOption == some 100000000 &&
              (d0.getObjValAs? Nat "cost_b_ns").toOption == some 40000000 &&
              (d0.getObjValAs? Int "delta_ns").toOption == some (-60000000) &&
              (d1.getObjValAs? String "symbol").toOption == some "<external>" &&
              (d1.getObjValAs? Int "delta_ns").toOption == some 30000000
            | _, _ => false
          | _ => false
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? String "profiler").toOption == some "file" &&
        (j.getObjValAs? Int "total_delta_ns").toOption == some (-30000000) &&
        diffOk
      | .error _ => false

    let rProfOv ← execTimed #[melBin, "probe", "--profile-base", fA, "--profile-cand", fB,
      "--owned-prefix", "ext::", "--json"] "" 10000
    let profOvOk :=
      rProfOv.succeeded &&
      match Lean.Json.parse rProfOv.stdout with
      | .ok j =>
        let diffOk := match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 2 &&
            arr.any (fun d => (d.getObjValAs? String "symbol").toOption == some "ext::bar" &&
                              (d.getObjValAs? Int "delta_ns").toOption == some 30000000) &&
            arr.any (fun d => (d.getObjValAs? String "symbol").toOption == some "<external>" &&
                              (d.getObjValAs? Int "delta_ns").toOption == some (-60000000))
          | _ => false
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? String "profiler").toOption == some "file" &&
        (j.getObjValAs? Int "total_delta_ns").toOption == some (-30000000) &&
        diffOk
      | .error _ => false

    let rProfTxt ← execTimed #[melBin, "probe", "--profile-base", fA, "--profile-cand", fB,
      "--owned-prefix", "app::"] "" 10000
    let profTxtOk :=
      rProfTxt.succeeded &&
      rProfTxt.stdout.contains "Owned-Code McKenney Profile Diff (total delta = -30.00 ms):" &&
      rProfTxt.stdout.contains "app::foo: -60.00 ms (100.00 ms -> 40.00 ms)" &&
      rProfTxt.stdout.contains "<external>: +30.00 ms (50.00 ms -> 80.00 ms)"

    let probeErrorCases : List (String × List String) := [
      ("only --profile-base", ["probe", "--profile-base", fA]),
      ("only --profile-cand", ["probe", "--profile-cand", fB]),
      ("empty --profile-base", ["probe", "--profile-base", "", "--profile-cand", fB]),
      ("empty --profile-cand", ["probe", "--profile-base", fA, "--profile-cand", ""]),
      ("missing base file", ["probe", "--profile-base", s!"{dir}/nope_a.folded", "--profile-cand", fB]),
      ("missing cand file", ["probe", "--profile-base", fA, "--profile-cand", s!"{dir}/nope_b.folded"]),
      ("missing --config", ["probe", "--profile-base", fA, "--profile-cand", fB, "--config", missingCfg]),
      ("--cmd-base/--cmd-cand", ["probe", "--profile-base", fA, "--profile-cand", fB, "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo b"]),
      ("--cmd", ["probe", "--profile-base", fA, "--profile-cand", fB, "--cmd", "/bin/echo a"]),
      ("--base", ["probe", "--profile-base", fA, "--profile-cand", fB, "--base", "HEAD"]),
      ("--cand", ["probe", "--profile-base", fA, "--profile-cand", fB, "--cand", "WORKTREE"]),
      ("--bench", ["probe", "--profile-base", fA, "--profile-cand", fB, "--bench", "sc_toml"]),
      ("--runtime", ["probe", "--profile-base", fA, "--profile-cand", fB, "--runtime", "py"]),
      ("--base-runtime/--cand-runtime", ["probe", "--profile-base", fA, "--profile-cand", fB, "--base-runtime", "py", "--cand-runtime", "py"]),
      ("--extra", ["probe", "--profile-base", fA, "--profile-cand", fB, "--extra", "fmt"]),
      ("--all-extras", ["probe", "--profile-base", fA, "--profile-cand", fB, "--all-extras"]),
      ("--no-extras", ["probe", "--profile-base", fA, "--profile-cand", fB, "--no-extras"]),
      ("--base-extra", ["probe", "--profile-base", fA, "--profile-cand", fB, "--base-extra", "fmt"]),
      ("--cand-extra", ["probe", "--profile-base", fA, "--profile-cand", fB, "--cand-extra", "fmt"]),
      ("--input", ["probe", "--profile-base", fA, "--profile-cand", fB, "--input", "10"]),
      ("--no-build", ["probe", "--profile-base", fA, "--profile-cand", fB, "--no-build"]),
      ("--no-share-caches", ["probe", "--profile-base", fA, "--profile-cand", fB, "--no-share-caches"]),
      ("--harness-from", ["probe", "--profile-base", fA, "--profile-cand", fB, "--harness-from", "cand"]),
      ("--reps", ["probe", "--profile-base", fA, "--profile-cand", fB, "--reps", "1"]),
      ("--profiler", ["probe", "--profile-base", fA, "--profile-cand", fB, "--profiler", "none"]),
      ("--min-stack-mb", ["probe", "--profile-base", fA, "--profile-cand", fB, "--min-stack-mb", "32"]),
      ("--suite", ["probe", "--profile-base", fA, "--profile-cand", fB, "--suite"]),
      ("-k", ["probe", "--profile-base", fA, "--profile-cand", fB, "-k", "foo"]),
      ("--list", ["probe", "--profile-base", fA, "--profile-cand", fB, "--list"]),
      ("-v", ["probe", "--profile-base", fA, "--profile-cand", fB, "-v"]),
      ("-- passthrough", ["probe", "--profile-base", fA, "--profile-cand", fB, "--", "--arg", "1"])
    ]
    let mut probeErrorsOk := true
    for (lbl, args) in probeErrorCases do
      let rc ← Melpomene.Cli.runCli args
      if rc != 1 then
        IO.eprintln s!"  cliSimp fail: probe offline error case '{lbl}' returned rc={rc} (expected 1)"
        probeErrorsOk := false
    -- Offline profile ownership with `--config <otherDir>/melpomene.toml` (CWD != <otherDir>):
    -- relative `owned_prefixes = ["my_pkg/", "!my_pkg/benchmarks/"]` resolves against `<otherDir>`'s
    -- repoRoot for both `probe --profile-base/--profile-cand` (normalizing `file`) and `diagnose --profile`!
    let otherDir := dir / "ext_proj"
    IO.FS.createDirAll otherDir
    let realOther := (← IO.FS.realPath otherDir).toString
    IO.FS.writeFile (otherDir / "pyproject.toml") "[project]\nname = \"ext-proj\"\nversion = \"0.1.0\"\n"
    let otherCfg := (otherDir / "melpomene.toml").toString
    IO.FS.writeFile ⟨otherCfg⟩ (
      "build_cmd = false\n" ++
      "owned_prefixes = [\"my_pkg/\", \"!my_pkg/benchmarks/\"]\n")
    let ffA := (dir / "ff_a.json").toString
    let ffB := (dir / "ff_b.json").toString
    let mkFfJson (wCore wBench : Nat) : String :=
      let corePath := s!"{realOther}/my_pkg/core.py"
      let benchPath := s!"{realOther}/my_pkg/benchmarks/b.py"
      "{\"meta\":{\"interval\":1.0},\"threads\":[{\"stringArray\":[\"hot_core\",\"bench_driver\"," ++
      s!"{Lean.Json.str corePath},{Lean.Json.str benchPath}]," ++
      "\"funcTable\":{\"name\":[0,1],\"fileName\":[2,3],\"lineNumber\":[10,20]}," ++
      "\"frameTable\":{\"func\":[0,1],\"line\":[10,20]}," ++
      "\"stackTable\":{\"frame\":[0,1],\"prefix\":[null,null]}," ++
      s!"\"samples\":\{\"stack\":[0,1],\"weight\":[{wCore},{wBench}]}}]}"
    IO.FS.writeFile ⟨ffA⟩ (mkFfJson 100 50)
    IO.FS.writeFile ⟨ffB⟩ (mkFfJson 40 80)
    let rExtProbe ← execTimed #[melBin, "probe", "--profile-base", ffA, "--profile-cand", ffB,
      "--config", otherCfg, "--json"] "" 10000
    let extProbeOk :=
      rExtProbe.succeeded &&
      match Lean.Json.parse rExtProbe.stdout with
      | .ok j =>
        let diffsOk := match j.getObjVal? "diffs" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 2 &&
            arr.any (fun d =>
              (d.getObjValAs? String "symbol").toOption == some "hot_core" &&
              (d.getObjValAs? String "file").toOption == some "my_pkg/core.py" &&
              (d.getObjValAs? Nat "cost_a_ns").toOption == some 100000000 &&
              (d.getObjValAs? Nat "cost_b_ns").toOption == some 40000000 &&
              (d.getObjValAs? Int "delta_ns").toOption == some (-60000000)) &&
            arr.any (fun d =>
              (d.getObjValAs? String "symbol").toOption == some "<external>" &&
              (d.getObjValAs? Nat "cost_a_ns").toOption == some 50000000 &&
              (d.getObjValAs? Nat "cost_b_ns").toOption == some 80000000 &&
              (d.getObjValAs? Int "delta_ns").toOption == some 30000000) &&
            !arr.any (fun d => (d.getObjValAs? String "symbol").toOption == some "bench_driver")
          | _ => false
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? String "profiler").toOption == some "file" &&
        (j.getObjValAs? Int "total_delta_ns").toOption == some (-30000000) &&
        diffsOk
      | .error _ => false
    let rExtDiag ← execTimed #[melBin, "diagnose", "--profile", ffA, "--config", otherCfg, "--json"] "" 10000
    let extDiagOk :=
      rExtDiag.succeeded &&
      match Lean.Json.parse rExtDiag.stdout with
      | .ok j =>
        let targetsOk := match j.getObjVal? "owned_targets" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 &&
            match arr[0]? with
            | some t0 =>
              (t0.getObjValAs? String "symbol").toOption == some "hot_core" &&
              (t0.getObjValAs? Nat "attributed_ns").toOption == some 100000000
            | none => false
          | _ => false
        (j.getObjValAs? String "command").toOption == some "diagnose" &&
        (j.getObjValAs? String "profiler").toOption == some "file" &&
        (j.getObjValAs? Nat "external_ns").toOption == some 50000000 &&
        (j.getObjValAs? Nat "total_profile_ns").toOption == some 150000000 &&
        targetsOk
      | .error _ => false

    -- `probe` missing-target error (empty config with no benchmarks) mentions `--profile-base/--profile-cand`
    let emptyProbeCfg := (dir / "empty_probe.toml").toString
    IO.FS.writeFile ⟨emptyProbeCfg⟩ "build_cmd = false\n"
    let rProbeNoTarget ← execTimed #[melBin, "probe", "--config", emptyProbeCfg] "" 10000
    let probeNoTargetOk :=
      rProbeNoTarget.exitCode == 1 &&
      rProbeNoTarget.stderr.contains "--profile-base/--profile-cand"

    if !profCfgOk then IO.eprintln s!"  cliSimp fail: profCfg out={rProfCfg.stdout}"
    if !profOvOk then IO.eprintln s!"  cliSimp fail: profOv out={rProfOv.stdout}"
    if !profTxtOk then IO.eprintln s!"  cliSimp fail: profTxt out={rProfTxt.stdout}"
    if !extProbeOk then IO.eprintln s!"  cliSimp fail: extProbe out={rExtProbe.stdout} err={rExtProbe.stderr}"
    if !extDiagOk then IO.eprintln s!"  cliSimp fail: extDiag out={rExtDiag.stdout} err={rExtDiag.stderr}"
    if !probeNoTargetOk then IO.eprintln s!"  cliSimp fail: probeNoTarget rc={rProbeNoTarget.exitCode} err={rProbeNoTarget.stderr}"
    check "CLI probe --profile-base/--profile-cand: config/owned-prefix modes, cross-dir repoRoot ownership & file normalization (probe & diagnose), missing-target hint, and error/conflict rejections"
      (profCfgOk && profOvOk && profTxtOk && probeErrorsOk && extProbeOk && extDiagOk && probeNoTargetOk)

    -- 4. `store cache` (empty & populated, text & JSON `cache_list`) and `store cache --clean`
    --    (text & JSON `cache_clean`), plus missing `--config` error across store actions
    let rCacheEmptyTxt ← execTimed #[melBin, "store", "cache", "--config", cfgPath] "" 10000
    let rCacheEmptyJson ← execTimed #[melBin, "store", "cache", "--config", cfgPath, "--json"] "" 10000
    let cacheEmptyOk :=
      rCacheEmptyTxt.succeeded &&
      rCacheEmptyTxt.stdout.contains "No cached uv virtualenvs in .melpomene/venvs/." &&
      rCacheEmptyJson.succeeded &&
      match Lean.Json.parse rCacheEmptyJson.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "store" &&
        (j.getObjValAs? String "action").toOption == some "cache_list" &&
        (j.getObjValAs? Nat "count").toOption == some 0 &&
        (j.getObjValAs? Nat "total_bytes").toOption == some 0 &&
        match j.getObjVal? "venvs" with
        | .ok (Lean.Json.arr arr) => arr.isEmpty
        | _ => false
      | .error _ => false

    let vReady := dir / ".melpomene" / "venvs" / "venv_ready"
    let vIncomp := dir / ".melpomene" / "venvs" / "venv_incomplete"
    IO.FS.createDirAll vReady
    IO.FS.createDirAll vIncomp
    IO.FS.writeFile (vReady / ".mel_uv_ready") "ok\n"
    IO.FS.writeFile (vReady / "payload.bin") (String.ofList (List.replicate 256 'a'))
    IO.FS.writeFile (vIncomp / "partial.bin") (String.ofList (List.replicate 128 'b'))

    let rCachePopTxt ← execTimed #[melBin, "store", "cache", "--config", cfgPath] "" 10000
    let rCachePopJson ← execTimed #[melBin, "store", "cache", "--config", cfgPath, "--json"] "" 10000
    let cachePopOk :=
      rCachePopTxt.succeeded &&
      rCachePopTxt.stdout.contains "Cached uv virtualenvs (2, total" &&
      rCachePopTxt.stdout.contains "venv_ready" &&
      rCachePopTxt.stdout.contains ", ready)" &&
      rCachePopTxt.stdout.contains "venv_incomplete" &&
      rCachePopTxt.stdout.contains ", incomplete)" &&
      rCachePopJson.succeeded &&
      match Lean.Json.parse rCachePopJson.stdout with
      | .ok j =>
        let venvsOk := match j.getObjVal? "venvs" with
          | .ok (Lean.Json.arr arr) =>
            match arr[0]?, arr[1]? with
            | some v0, some v1 =>
              arr.size == 2 &&
              (v0.getObjValAs? String "name").toOption == some "venv_incomplete" &&
              (v0.getObjValAs? Bool "ready").toOption == some false &&
              (v0.getObjValAs? String "path").isOk &&
              (v0.getObjValAs? Nat "size_bytes").toOption.getD 0 >= 128 &&
              (v1.getObjValAs? String "name").toOption == some "venv_ready" &&
              (v1.getObjValAs? Bool "ready").toOption == some true &&
              (v1.getObjValAs? String "path").isOk &&
              (v1.getObjValAs? Nat "size_bytes").toOption.getD 0 >= 256
            | _, _ => false
          | _ => false
        (j.getObjValAs? String "command").toOption == some "store" &&
        (j.getObjValAs? String "action").toOption == some "cache_list" &&
        (j.getObjValAs? Nat "count").toOption == some 2 &&
        (j.getObjValAs? Nat "total_bytes").toOption.getD 0 >= 384 &&
        venvsOk
      | .error _ => false

    let rCleanTxt ← execTimed #[melBin, "store", "cache", "--clean", "--config", cfgPath] "" 10000
    let cleanTxtOk :=
      rCleanTxt.succeeded &&
      rCleanTxt.stdout.contains "Cleaned 2 cached uv virtualenvs (freed "

    let vOne := dir / ".melpomene" / "venvs" / "venv_one"
    IO.FS.createDirAll vOne
    IO.FS.writeFile (vOne / ".mel_uv_ready") "ok\n"
    IO.FS.writeFile (vOne / "blob.bin") (String.ofList (List.replicate 512 'x'))
    let rCleanJson ← execTimed #[melBin, "store", "cache", "--clean", "--config", cfgPath, "--json"] "" 10000
    let venvsAfterClean ← listUvVenvCache dir.toString
    let cleanJsonOk :=
      rCleanJson.succeeded &&
      venvsAfterClean.toOption == some #[] &&
      match Lean.Json.parse rCleanJson.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "store" &&
        (j.getObjValAs? String "action").toOption == some "cache_clean" &&
        (j.getObjValAs? Nat "removed").toOption == some 1 &&
        (j.getObjValAs? Nat "freed_bytes").toOption.getD 0 >= 512
      | .error _ => false

    let storeMissingCfgCases : List (String × List String) := [
      ("store cache", ["store", "cache", "--config", missingCfg]),
      ("store cache --clean", ["store", "cache", "--clean", "--config", missingCfg]),
      ("store list", ["store", "list", "--config", missingCfg]),
      ("store show", ["store", "show", "snap_a", "--config", missingCfg]),
      ("store diff", ["store", "diff", "snap_a", "snap_b", "--config", missingCfg]),
      ("store delete", ["store", "delete", "snap_a", "--config", missingCfg])
    ]
    let mut storeMissingCfgOk := true
    for (lbl, args) in storeMissingCfgCases do
      let rc ← Melpomene.Cli.runCli args
      if rc != 1 then
        IO.eprintln s!"  cliSimp fail: missing --config case '{lbl}' returned rc={rc} (expected 1)"
        storeMissingCfgOk := false

    -- Also verify empty `store list` text & `store delete` text output
    let rEmptyStoreTxt ← execTimed #[melBin, "store", "list", "--config", cfgPath] "" 10000
    let _ ← saveBaseline dir.toString {
      name := "0001_tmp", createdEpochS := 100, os := "Darwin", arch := "arm64",
      suiteMode := false, wallNs := 1000000, peakMemBytes := 1048576
    } true
    let rDelTxt ← execTimed #[melBin, "store", "delete", "0001_tmp", "--config", cfgPath] "" 10000
    let storeTxtExtraOk :=
      rEmptyStoreTxt.succeeded && rEmptyStoreTxt.stdout.contains "No saved baselines found" &&
      rDelTxt.succeeded && rDelTxt.stdout.contains "Deleted baseline '0001_tmp'."

    if !cacheEmptyOk then IO.eprintln s!"  cliSimp fail: cacheEmpty txt={rCacheEmptyTxt.stdout} json={rCacheEmptyJson.stdout}"
    if !cachePopOk then IO.eprintln s!"  cliSimp fail: cachePop txt={rCachePopTxt.stdout} json={rCachePopJson.stdout}"
    if !cleanTxtOk then IO.eprintln s!"  cliSimp fail: cleanTxt={rCleanTxt.stdout}"
    if !cleanJsonOk then IO.eprintln s!"  cliSimp fail: cleanJson={rCleanJson.stdout}"
    if !storeTxtExtraOk then IO.eprintln s!"  cliSimp fail: storeTxtExtra empty={rEmptyStoreTxt.stdout} del={rDelTxt.stdout}"
    check "CLI store cache / store cache --clean (text & JSON cache_list/cache_clean) and missing --config errors"
      (cacheEmptyOk && cachePopOk && cleanTxtOk && cleanJsonOk && storeMissingCfgOk && storeTxtExtraOk)

/-- End-to-end CLI tests for multi-cell `probe`/`compare`, per-benchmark `blocks` overrides,
    `[[verify]].env` `{runtime}` expansion, glob ownership attribution, and regression checks
    (suite-cell probe rollups, deferred block validation under `--all -k`, zero-block rejection,
    `@` in benchmark IDs, `--profiler none|python`, identical-binary warning, and Darwin PMU warning). -/
private def testMultiCellProbeAndOverrides : IO Unit := do
  IO.println "\n=== Multi-Cell Probe, Overrides & Regression CLI Tests ==="
  let melBin := ".lake/build/bin/mel"
  if !(← isExecutable melBin) then
    throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"
  let some pyBin ← findInPath "python3" | return
  let pyAdapter ← adapterPath "python/mel_suite.py"
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir

    -- 1. Per-benchmark `blocks`, explicit `--blocks` on `jit = true`, and `--blocks 0` / `--min-win-blocks 0` rejections
    let jitRepo := dir / "jit_blocks_repo"
    IO.FS.createDirAll jitRepo
    IO.FS.writeFile (jitRepo / "pyproject.toml") "[project]\nname = \"jit-blocks\"\nversion = \"0.1.0\"\n"
    let jitRtBase := (jitRepo / "rt_base.sh").toString
    let jitRtCand := (jitRepo / "rt_cand.sh").toString
    IO.FS.writeFile ⟨jitRtBase⟩ s!"#!/bin/sh\n# base\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨jitRtCand⟩ s!"#!/bin/sh\n# cand\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", jitRtBase, jitRtCand] "" 5000
    let jitCfg := (jitRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨jitCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "blocks = 32\n" ++
      "[[benchmarks]]\n" ++
      "id = \"jit_fast\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "jit = true\n" ++
      "blocks = 4\n" ++
      "[[benchmarks]]\n" ++
      "id = \"jit_def\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "jit = true\n")
    let rJitBench ← execTimed #[melBin, "compare", "--config", jitCfg, "--bench", "jit_fast",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh", "--json"] "" 25000
    let jitBenchOk := rJitBench.succeeded && match Lean.Json.parse rJitBench.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "blocks_used").toOption == some 4 &&
        (j.getObjValAs? Bool "jit").toOption == some true &&
        (j.getObjValAs? Nat "min_win_blocks").toOption == some 4 &&
        (j.getObjValAs? String "jit_blocks_note").isOk
      | .error _ => false
    let rJitCli ← execTimed #[melBin, "compare", "--config", jitCfg, "--bench", "jit_def",
      "--blocks", "6", "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh", "--json"] "" 25000
    let jitCliOk := rJitCli.succeeded && match Lean.Json.parse rJitCli.stdout with
      | .ok j =>
        (j.getObjValAs? Nat "blocks_used").toOption == some 6 &&
        (j.getObjValAs? Bool "jit").toOption == some true &&
        (j.getObjValAs? Nat "min_win_blocks").toOption == some 6 &&
        (j.getObjValAs? String "jit_blocks_note").isOk
      | .error _ => false
    let rJitBadMinWin ← execTimed #[melBin, "compare", "--config", jitCfg, "--bench", "jit_fast",
      "--min-win-blocks", "8", "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 15000
    let jitBadMinWinOk :=
      rJitBadMinWin.exitCode == 1 &&
      rJitBadMinWin.stderr.contains "--min-win-blocks (8) cannot exceed" &&
      rJitBadMinWin.stderr.contains "blocks (4)"
    let rBlocksZero ← execTimed #[melBin, "compare", "--blocks", "0",
      "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 10000
    let rMinWinZero ← execTimed #[melBin, "compare", "--min-win-blocks", "0",
      "--cmd-base", "/bin/echo ok", "--cmd-cand", "/bin/echo ok"] "" 10000
    let zeroBlocksOk :=
      rBlocksZero.exitCode == 1 && rBlocksZero.stderr.contains "--blocks must be at least 1" &&
      rMinWinZero.exitCode == 1 && rMinWinZero.stderr.contains "--min-win-blocks must be at least 1"
    if !(jitBenchOk && jitCliOk && jitBadMinWinOk && zeroBlocksOk) then
      IO.eprintln s!"  mcpo jit/blocks fail: bench={rJitBench.exitCode}({rJitBench.stdout}|{rJitBench.stderr}) cli={rJitCli.exitCode}({rJitCli.stdout}|{rJitCli.stderr}) badMinWin={rJitBadMinWin.exitCode}({rJitBadMinWin.stderr}) b0={rBlocksZero.exitCode}({rBlocksZero.stderr}) mw0={rMinWinZero.exitCode}({rMinWinZero.stderr})"
    check "CLI compare: per-benchmark blocks and explicit --blocks override JIT 32-block floor (with jit_blocks_note), reject --min-win-blocks > bench blocks, and reject --blocks 0 / --min-win-blocks 0"
      (jitBenchOk && jitCliOk && jitBadMinWinOk && zeroBlocksOk)

    -- 2. Multi-cell `mel probe` (`--all`, `--all -k`, multi-point matrix, parity mismatch, identical binaries, git-ref mode, conflicts)
    let probeRepo := dir / "probe_multi_repo"
    IO.FS.createDirAll probeRepo
    let _ ← execTimed #["git", "init", "-q"] probeRepo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] probeRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] probeRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] probeRepo.toString 5000
    let pRtBase := (probeRepo / "rt_base.sh").toString
    let pRtCand := (probeRepo / "rt_cand.sh").toString
    let pSame := (probeRepo / "same.sh").toString
    let pSameCopy := (probeRepo / "same_copy.sh").toString
    IO.FS.writeFile ⟨pRtBase⟩ s!"#!/bin/sh\nexport MEL_SIDE=BASE\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨pRtCand⟩ s!"#!/bin/sh\nexport MEL_SIDE=CAND\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨pSame⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨pSameCopy⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", pRtBase, pRtCand, pSame, pSameCopy] "" 5000
    let probeCfg := (probeRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨probeCfg⟩ (
      "build_cmd = false\n" ++
      "[runtimes]\n" ++
      "rt = \"./rt_base.sh\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"alpha\"\n" ++
      "command = \"{runtime} -c \\\"import sys; print(sys.argv[1], sum(i*i for i in range(10000)))\\\" {input}\"\n" ++
      "runtimes = [\"rt\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"small\", \"big\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"beta\"\n" ++
      "command = \"{runtime} -c \\\"import sys; print(sys.argv[1], sum(i*i for i in range(10000)))\\\" {input}\"\n" ++
      "runtimes = [\"rt\"]\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"one\"]\n")
    let parityCfg := (probeRepo / "parity.toml").toString
    IO.FS.writeFile ⟨parityCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"ok_cell\"\n" ++
      "command = \"{runtime} -c 'print(42)'\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"bad_cell\"\n" ++
      "command = \"{runtime} -c \\\"import os; print(os.environ.get('MEL_SIDE', ''))\\\"\"\n")
    let profA := (probeRepo / "a.folded").toString
    let profB := (probeRepo / "b.folded").toString
    IO.FS.writeFile ⟨profA⟩ "main;app::f 10\n"
    IO.FS.writeFile ⟨profB⟩ "main;app::f 8\n"
    let _ ← execTimed #["git", "add", "."] probeRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] probeRepo.toString 5000

    let rPrbAllJson ← execTimed #[melBin, "probe", "--config", probeCfg, "--all", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 30000
    let prbAllJsonOk := rPrbAllJson.succeeded && match Lean.Json.parse rPrbAllJson.stdout with
      | .ok j =>
        let benchCnt := match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) => arr.size
          | _ => 0
        let grpCnt := match j.getObjVal? "groups" with
          | .ok (Lean.Json.arr arr) => arr.size
          | _ => 0
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        benchCnt == 3 && grpCnt == 2 &&
        (j.getObjValAs? Float "overall_geo_mean_factor").toOption.getD 0.0 > 0.0 &&
        (j.getObjValAs? String "profile_note").isOk
      | .error _ => false
    let rPrbAllTxt ← execTimed #[melBin, "probe", "--config", probeCfg, "--all", "--reps", "1",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 30000
    let prbAllTxtOk :=
      rPrbAllTxt.succeeded &&
      rPrbAllTxt.stdout.contains "Summary (3 cells):" &&
      rPrbAllTxt.stdout.contains "By group:" &&
      rPrbAllTxt.stdout.contains "Overall geomean"
    let rPrbFilt ← execTimed #[melBin, "probe", "--config", probeCfg, "--all", "-k", "big", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 25000
    let prbFiltOk := rPrbFilt.succeeded && match Lean.Json.parse rPrbFilt.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 &&
          (arr[0]!.getObjValAs? String "benchmark_id").toOption == some "alpha[input=big]"
        | _ => false
      | .error _ => false
    let rPrbMat ← execTimed #[melBin, "probe", "--config", probeCfg, "--bench", "alpha", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 25000
    let prbMatOk := rPrbMat.succeeded && match Lean.Json.parse rPrbMat.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        (j.getObjValAs? Float "overall_geo_mean_factor").toOption.getD 0.0 > 0.0 &&
        (j.getObjValAs? String "profile_note").isOk &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.filterMap (fun x => (x.getObjValAs? String "benchmark_id").toOption) ==
            #["alpha[input=small]", "alpha[input=big]"]
        | _ => false
      | .error _ => false
    let rPrbParity ← execTimed #[melBin, "probe", "--config", parityCfg, "--all", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 25000
    let prbParityOk := rPrbParity.exitCode == 5 && match Lean.Json.parse rPrbParity.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "PARITY_MISMATCH" &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.any (fun x => (x.getObjValAs? String "verdict").toOption == some "PARITY_MISMATCH")
        | _ => false
      | .error _ => false
    let rPrbIdent ← execTimed #[melBin, "probe", "--config", probeCfg, "--all", "--reps", "1", "--json",
      "--base-runtime", "./same.sh", "--cand-runtime", "./same_copy.sh"] "" 30000
    let prbIdentOk :=
      rPrbIdent.succeeded &&
      rPrbIdent.stderr.contains "warning:" &&
      match Lean.Json.parse rPrbIdent.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) => arr.size == 3
        | _ => false
      | .error _ => false
    let rPrbGit ← execTimed #[melBin, "probe", "--config", probeCfg, "--all",
      "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--json"] "" 30000
    let prbGitOk := rPrbGit.succeeded && match Lean.Json.parse rPrbGit.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        (j.getObjValAs? String "base_ref").toOption == some "HEAD" &&
        (j.getObjValAs? String "cand_ref").toOption == some "WORKTREE" &&
        (j.getObjValAs? Float "overall_geo_mean_factor").toOption.getD 0.0 > 0.0 &&
        (j.getObjValAs? String "profile_note").isOk &&
        match j.getObjVal? "benchmarks", j.getObjVal? "groups" with
        | .ok (Lean.Json.arr bArr), .ok (Lean.Json.arr gArr) => bArr.size == 3 && gArr.size == 2
        | _, _ => false
      | .error _ => false
    let rPrbBadBench ← execTimed #[melBin, "probe", "--config", probeCfg, "--all", "--bench", "alpha"] "" 10000
    let rPrbBadCmd ← execTimed #[melBin, "probe", "--config", probeCfg, "--all",
      "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo a"] "" 10000
    let rPrbBadProf ← execTimed #[melBin, "probe", "--config", probeCfg, "--all",
      "--profile-base", profA, "--profile-cand", profB] "" 10000
    let prbConflictsOk :=
      rPrbBadBench.exitCode == 1 && rPrbBadCmd.exitCode == 1 && rPrbBadProf.exitCode == 1
    if !(prbAllJsonOk && prbAllTxtOk && prbFiltOk && prbMatOk && prbParityOk && prbIdentOk && prbGitOk && prbConflictsOk) then
      IO.eprintln s!"  mcpo probe fail: allJson={prbAllJsonOk}({rPrbAllJson.exitCode}|{rPrbAllJson.stderr}) allTxt={prbAllTxtOk}({rPrbAllTxt.exitCode}) filt={prbFiltOk}({rPrbFilt.exitCode}) mat={prbMatOk}({rPrbMat.exitCode}) parity={prbParityOk}({rPrbParity.exitCode}) ident={prbIdentOk}({rPrbIdent.exitCode}|{rPrbIdent.stderr}) git={prbGitOk}({rPrbGit.exitCode}|{rPrbGit.stderr}) conf={prbConflictsOk}"
    check "CLI multi-cell probe: --all (JSON/text), --all -k, matrix --bench, parity mismatch (exit 5), identical-binary stderr warning with clean JSON stdout, git-ref --all, and conflict rejections"
      (prbAllJsonOk && prbAllTxtOk && prbFiltOk && prbMatOk && prbParityOk && prbIdentOk && prbGitOk && prbConflictsOk)

    -- 3. Multi-cell `mel compare --all` mixed-metric rollups & `[[verify]].env` `{runtime}` expansion
    let mixRepo := dir / "mix_compare_repo"
    IO.FS.createDirAll mixRepo
    IO.FS.writeFile (mixRepo / "pyproject.toml") "[project]\nname = \"mix-compare\"\nversion = \"0.1.0\"\n"
    let mRtBase := (mixRepo / "rt_base.sh").toString
    let mRtCand := (mixRepo / "rt_cand.sh").toString
    IO.FS.writeFile ⟨mRtBase⟩ s!"#!/bin/sh\n# base\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨mRtCand⟩ s!"#!/bin/sh\n# cand\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", mRtBase, mRtCand] "" 5000
    let verifyScript := (mixRepo / "verify_rt.py").toString
    IO.FS.writeFile ⟨verifyScript⟩ (
      "import os, sys\n" ++
      "rt = os.path.realpath(os.environ['TARGET_RT'])\n" ++
      "cand = os.path.realpath(sys.argv[1])\n" ++
      "base = os.path.realpath(sys.argv[2])\n" ++
      "assert rt == cand and rt != base, f'TARGET_RT={rt} cand={cand} base={base}'\n" ++
      "with open(sys.argv[3], 'w') as f:\n" ++
      "    f.write(rt)\n")
    let verifyFlag := mixRepo / "verify_seen.txt"
    let mixCfg := (mixRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨mixCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"grp_wall\"\n" ++
      "command = \"{runtime} -c \\\"import sys; print(sys.argv[1], sum(i*i for i in range(60000)))\\\" {input}\"\n" ++
      "metric = \"wall\"\n" ++
      "blocks = 4\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"a\", \"b\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"grp_user\"\n" ++
      "command = \"{runtime} -c \\\"import sys; print(sys.argv[1], sum(i*i for i in range(60000)))\\\" {input}\"\n" ++
      "metric = \"user\"\n" ++
      "blocks = 4\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"c\", \"d\"]\n" ++
      "[[verify]]\n" ++
      "name = \"check_env_rt\"\n" ++
      s!"command = \"'{pyBin}' verify_rt.py ./rt_cand.sh ./rt_base.sh verify_seen.txt\"\n" ++
      "env = { TARGET_RT = \"{runtime}\" }\n")
    let rMixJson ← execTimed #[melBin, "compare", "--config", mixCfg, "--all", "--verify", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 40000
    let verifySeenOk ← do
      if !(← verifyFlag.pathExists) then pure false
      else
        let got := (← IO.FS.readFile verifyFlag).trimAscii.copy
        let exp := (← IO.FS.realPath ⟨mRtCand⟩).toString
        pure (got == exp)
    let mixJsonOk := rMixJson.succeeded && verifySeenOk && match Lean.Json.parse rMixJson.stdout with
      | .ok j =>
        let groupsOk := match j.getObjVal? "groups" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 2 &&
            (arr[0]!.getObjValAs? String "group").toOption == some "grp_user" &&
            (arr[0]!.getObjValAs? String "metric").toOption == some "user" &&
            (arr[0]!.getObjValAs? Nat "count").toOption == some 2 &&
            (arr[1]!.getObjValAs? String "group").toOption == some "grp_wall" &&
            (arr[1]!.getObjValAs? String "metric").toOption == some "wall" &&
            (arr[1]!.getObjValAs? Nat "count").toOption == some 2
          | _ => false
        let verifyOk := match j.getObjVal? "verify" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 &&
            (arr[0]!.getObjValAs? String "name").toOption == some "check_env_rt@./rt_cand.sh" &&
            (arr[0]!.getObjValAs? Bool "passed").toOption == some true
          | _ => false
        !(j.getObjVal? "overall_geo_mean_factor").isOk &&
        groupsOk && verifyOk
      | .error _ => false
    let rMixTxt ← execTimed #[melBin, "compare", "--config", mixCfg, "--all",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 40000
    let mixTxtOk :=
      rMixTxt.succeeded &&
      rMixTxt.stdout.contains "Metric" &&
      rMixTxt.stdout.contains "Wall Δ" &&
      rMixTxt.stdout.contains "By group:" &&
      !rMixTxt.stdout.contains "Overall geomean"
    if !(mixJsonOk && mixTxtOk) then
      IO.eprintln s!"  mcpo mix fail: json={mixJsonOk}({rMixJson.exitCode}|vSeen={verifySeenOk}|{rMixJson.stderr}) txt={mixTxtOk}({rMixTxt.exitCode})\nJSON:\n{rMixJson.stdout}\nTXT:\n{rMixTxt.stdout}"
    check "CLI compare --all: mixed-metric rollups (distinct group metrics, no mixed overall geomean, Metric + Wall Δ columns) and [[verify]].env {runtime} binds candidate executable"
      (mixJsonOk && mixTxtOk)

    -- 4. Glob ownership attribution end-to-end via `mel diagnose --profile ... --owned-prefix ... --json`
    let rpyFolded := (dir / "rpy_glob.folded").toString
    IO.FS.writeFile ⟨rpyFolded⟩ (
      "main;pypy_g_ExprArena_cons_app;pypy_g_IncrementalMiniMarkGC_collect_and_reserve 70\n" ++
      "main;pypy_g_ExprArena_cons_app 30\n")
    let rDiagGlob ← execTimed #[melBin, "diagnose", "--profile", rpyFolded,
      "--owned-prefix", "pypy_g_*,!pypy_g_IncrementalMiniMarkGC_*", "--json"] "" 15000
    let diagGlobOk := rDiagGlob.succeeded && match Lean.Json.parse rDiagGlob.stdout with
      | .ok j =>
        let extOk := (j.getObjValAs? Nat "external_ns").toOption == some 0
        let totOk := (j.getObjValAs? Nat "total_profile_ns").toOption == some 100000000
        let targetsOk := match j.getObjVal? "owned_targets" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 &&
            (arr[0]!.getObjValAs? String "symbol").toOption == some "pypy_g_ExprArena_cons_app" &&
            (arr[0]!.getObjValAs? Nat "attributed_ns").toOption == some 100000000 &&
            (arr[0]!.getObjValAs? Nat "share_bps").toOption == some 10000
          | _ => false
        extOk && totOk && targetsOk
      | .error _ => false
    if !diagGlobOk then
      IO.eprintln s!"  mcpo diagGlob fail: rc={rDiagGlob.exitCode} out={rDiagGlob.stdout} err={rDiagGlob.stderr}"
    check "CLI diagnose --profile with glob/exclusion --owned-prefix rolls excluded RPython GC helper onto owned caller with external_ns == 0"
      diagGlobOk

    -- 5. Multi-cell `mel probe` with `{py_suite}` AND custom `suite = true`:
    --    calibrated suite delta (NOT raw whole-process startup delta) in `Summary (2 cells):` Wall/Wall Δ,
    --    plus `--all -k`, `--all --list --json`, and multi-point matrix `{py_suite}` `--bench ...`
    let suitePrbRepo := dir / "suite_probe_repo"
    IO.FS.createDirAll suitePrbRepo
    IO.FS.writeFile (suitePrbRepo / "pyproject.toml") "[project]\nname = \"suite-probe\"\nversion = \"0.1.0\"\n"
    let spRtBase := (suitePrbRepo / "rt_base.sh").toString
    let spRtCand := (suitePrbRepo / "rt_cand.sh").toString
    IO.FS.writeFile ⟨spRtBase⟩ s!"#!/bin/sh\nexport MEL_SIDE=BASE\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨spRtCand⟩ s!"#!/bin/sh\nexport MEL_SIDE=CAND\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", spRtBase, spRtCand] "" 5000
    let pySuiteFile := (suitePrbRepo / "py_s.py").toString
    IO.FS.writeFile ⟨pySuiteFile⟩ (
      "import os\n" ++
      "def bench_py_s(b):\n" ++
      "    n = 80000 if os.environ.get('MEL_SIDE') == 'BASE' else 2000\n" ++
      "    tag = 1 if '--b' in b.args else 0\n" ++
      "    def work():\n" ++
      "        s = sum(range(n))\n" ++
      "        return (1 if s >= 0 else 0) + tag\n" ++
      "    b.case('shared_py', work, expect=1 + tag, iters=4, warmup=1)\n" ++
      "    b.case('other_py', work, expect=1 + tag, iters=4, warmup=1)\n")
    let customSuiteFile := (suitePrbRepo / "custom_s.py").toString
    IO.FS.writeFile ⟨customSuiteFile⟩ (
      "import json, os, sys, time\n" ++
      "side = os.environ.get('MEL_SIDE', '')\n" ++
      "if side == 'CAND':\n" ++
      "    time.sleep(0.06)\n" ++
      "ns = 10000000 if side == 'BASE' else 5000000\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [\n" ++
      "            {'id': 'custom_s[shared_custom]', 'group': 'custom_s', 'iters': 10, 'warmup_iters': 0, 'rounds': 1},\n" ++
      "            {'id': 'custom_s[other_custom]', 'group': 'custom_s', 'iters': 10, 'warmup_iters': 0, 'rounds': 1}\n" ++
      "        ]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let suitePrbCfg := (suitePrbRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨suitePrbCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"py_s\"\n" ++
      "suite = true\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' py_s.py\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"custom_s\"\n" ++
      "command = \"{runtime} custom_s.py\"\n" ++
      "suite = true\n")
    let suiteMatCfg := (suitePrbRepo / "mat_suite.toml").toString
    IO.FS.writeFile ⟨suiteMatCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"py_mat\"\n" ++
      "suite = true\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' py_s.py\"\n" ++
      "[benchmarks.matrix]\n" ++
      "args = [\"--a\", \"--b\"]\n")
    let rSpTxt ← execTimed #[melBin, "probe", "--config", suitePrbCfg, "--all", "--reps", "1",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 35000
    let spSummaryTail := match rSpTxt.stdout.splitOn "Summary (2 cells):" with
      | _ :: rest :: _ => rest
      | _              => ""
    let (spTablePart, spRollupPart) := match spSummaryTail.splitOn "By group:" with
      | tbl :: roll :: _ => (tbl, roll)
      | _                => ("", "")
    let spRowTokens (cellName : String) : List String :=
      match (spTablePart.splitOn "\n").find? fun ln =>
        let toks := (ln.splitOn " ").filter (!·.isEmpty)
        toks.head? == some cellName
      with
      | some ln => (ln.splitOn " ").filter (!·.isEmpty)
      | none    => []
    let spCustomRow := spRowTokens "custom_s"
    let spPyRow := spRowTokens "py_s"
    let spTxtOk :=
      rSpTxt.succeeded &&
      !spTablePart.isEmpty &&
      spCustomRow[0]? == some "custom_s" &&
      spCustomRow[1]? == some "-" &&
      spCustomRow[2]? == some "-50.00%" &&
      spPyRow[0]? == some "py_s" &&
      spPyRow[1]? == some "-" &&
      (spPyRow[2]?.map (·.startsWith "-")).getD false &&
      spRollupPart.contains "custom_s (n=1): -50.00% (2.00x faster)" &&
      spRollupPart.contains "py_s (n=1):" &&
      spRollupPart.contains "Overall geomean (n=2): -"
    let rSpJson ← execTimed #[melBin, "probe", "--config", suitePrbCfg, "--all", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 35000
    let spJsonOk := rSpJson.succeeded && match Lean.Json.parse rSpJson.stdout with
      | .ok j =>
        let benchesOk := match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 2 &&
            arr.any (fun b =>
              (b.getObjValAs? String "benchmark_id").toOption == some "custom_s" &&
              (b.getObjValAs? Bool "suite_mode").toOption == some true &&
              (b.getObjValAs? Int "delta_bps").toOption == some (-5000) &&
              (b.getObjValAs? Nat "cand_wall_ns").toOption.getD 0 < (b.getObjValAs? Nat "base_wall_ns").toOption.getD 0) &&
            arr.any (fun b =>
              (b.getObjValAs? String "benchmark_id").toOption == some "py_s" &&
              (b.getObjValAs? Bool "suite_mode").toOption == some true &&
              (b.getObjValAs? Int "delta_bps").toOption.getD 0 < 0)
          | _ => false
        let groupsOk := match j.getObjVal? "groups" with
          | .ok (Lean.Json.arr arr) => arr.size == 2
          | _ => false
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        (j.getObjValAs? Float "overall_geo_mean_factor").toOption.getD 0.0 > 1.0 &&
        (j.getObjValAs? Int "overall_geo_mean_delta_bps").toOption.getD 0 < 0 &&
        benchesOk && groupsOk
      | .error _ => false
    let rSpFilt ← execTimed #[melBin, "probe", "--config", suitePrbCfg, "--all", "-k", "shared", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 35000
    let spFiltOk := rSpFilt.succeeded && match Lean.Json.parse rSpFilt.stdout with
      | .ok j =>
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.all (fun b => (b.getObjValAs? Nat "active_cases").toOption == some 1)
        | _ => false
      | .error _ => false
    let rSpList ← execTimed #[melBin, "probe", "--config", suitePrbCfg, "--all", "--list", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 20000
    let spListOk := rSpList.succeeded && match Lean.Json.parse rSpList.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "list").toOption == some true &&
        rSpList.stdout.contains "shared_py" && rSpList.stdout.contains "other_py" &&
        rSpList.stdout.contains "shared_custom" && rSpList.stdout.contains "other_custom"
      | .error _ => false
    let rSpMat ← execTimed #[melBin, "probe", "--config", suiteMatCfg, "--bench", "py_mat", "--reps", "1", "--json",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 35000
    let spMatOk := rSpMat.succeeded && match Lean.Json.parse rSpMat.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "probe" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        (j.getObjValAs? String "verdict").toOption == some "OK" &&
        (j.getObjValAs? Float "overall_geo_mean_factor").toOption.getD 0.0 > 1.0 &&
        (j.getObjValAs? String "profile_note").isOk &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.all (fun b => (b.getObjValAs? Bool "suite_mode").toOption == some true) &&
          arr.filterMap (fun b => (b.getObjValAs? String "benchmark_id").toOption) ==
            #["py_mat[args=--a]", "py_mat[args=--b]"]
        | _ => false
      | .error _ => false
    if !(spTxtOk && spJsonOk && spFiltOk && spListOk && spMatOk) then
      IO.eprintln s!"  mcpo suiteProbe fail: txt={spTxtOk}(custom={repr spCustomRow} py={repr spPyRow}) json={spJsonOk}({rSpJson.exitCode}|{rSpJson.stderr}) filt={spFiltOk}({rSpFilt.exitCode}|{rSpFilt.stderr}) list={spListOk}({rSpList.exitCode}|{rSpList.stderr}) mat={spMatOk}({rSpMat.exitCode}|{rSpMat.stderr})\nTXT:\n{rSpTxt.stdout}\nJSON:\n{rSpJson.stdout}"
    check "CLI multi-cell probe (Python adapter + custom suite = true): Summary renders '-' Wall and calibrated suite Wall Δ (not raw startup delta), plus --all -k, --all --list, and matrix suite"
      (spTxtOk && spJsonOk && spFiltOk && spListOk && spMatOk)

    -- 6. Mixed `{py_suite}` (`blocks = 8`) + plain (`blocks = 16`) `mel compare --all -k <plain> --min-win-blocks 12`:
    --    must succeed in BOTH runtime-pair and git-ref modes (NOT falsely rejected by unmatched suite's `blocks = 8`),
    --    while matching the suite case still rejects `--min-win-blocks 12 > 8`
    let mixBlkRepo := dir / "mix_blocks_filter_repo"
    IO.FS.createDirAll mixBlkRepo
    let _ ← execTimed #["git", "init", "-q"] mixBlkRepo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] mixBlkRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] mixBlkRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] mixBlkRepo.toString 5000
    let mbRtBase := (mixBlkRepo / "rt_base.sh").toString
    let mbRtCand := (mixBlkRepo / "rt_cand.sh").toString
    IO.FS.writeFile ⟨mbRtBase⟩ s!"#!/bin/sh\n# base\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨mbRtCand⟩ s!"#!/bin/sh\n# cand\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", mbRtBase, mbRtCand] "" 5000
    let mbSuite := (mixBlkRepo / "mb_suite.py").toString
    IO.FS.writeFile ⟨mbSuite⟩ (
      "def bench_mb(b):\n" ++
      "    b.case('suite_case', lambda: 1, expect=1, iters=2, warmup=1)\n")
    let mbCfg := (mixBlkRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨mbCfg⟩ (
      "build_cmd = false\n" ++
      "[runtimes]\n" ++
      "rt = \"./rt_base.sh\"\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"suite_small\"\n" ++
      "suite = true\n" ++
      s!"command = \"\{runtime} '{pyAdapter}' mb_suite.py\"\n" ++
      "runtimes = [\"rt\"]\n" ++
      "blocks = 8\n" ++
      "[[benchmarks]]\n" ++
      "id = \"plain_big\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "runtimes = [\"rt\"]\n" ++
      "blocks = 16\n")
    let _ ← execTimed #["git", "add", "."] mixBlkRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] mixBlkRepo.toString 5000
    let rMbRtOk ← execTimed #[melBin, "compare", "--config", mbCfg, "--all", "-k", "plain_big",
      "--min-win-blocks", "12", "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh", "--json"] "" 40000
    let mbRtOk := rMbRtOk.succeeded && match Lean.Json.parse rMbRtOk.stdout with
      | .ok j =>
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 && (arr[0]!.getObjValAs? String "benchmark_id").toOption == some "plain_big"
        | _ => false
      | .error _ => false
    let rMbGitOk ← execTimed #[melBin, "compare", "--config", mbCfg, "--all", "-k", "plain_big",
      "--min-win-blocks", "12", "--base", "HEAD", "--cand", "WORKTREE", "--json"] "" 40000
    let mbGitOk := rMbGitOk.succeeded && match Lean.Json.parse rMbGitOk.stdout with
      | .ok j =>
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 && (arr[0]!.getObjValAs? String "benchmark_id").toOption == some "plain_big"
        | _ => false
      | .error _ => false
    let rMbSuiteReject ← execTimed #[melBin, "compare", "--config", mbCfg, "--all", "-k", "suite_case",
      "--min-win-blocks", "12", "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh"] "" 20000
    let mbSuiteRejectOk :=
      rMbSuiteReject.exitCode == 1 &&
      rMbSuiteReject.stderr.contains "--min-win-blocks (12) cannot exceed" &&
      rMbSuiteReject.stderr.contains "blocks (8)"
    if !(mbRtOk && mbGitOk && mbSuiteRejectOk) then
      IO.eprintln s!"  mcpo mixBlk fail: rt={mbRtOk}({rMbRtOk.exitCode}|{rMbRtOk.stderr}) git={mbGitOk}({rMbGitOk.exitCode}|{rMbGitOk.stderr}) rej={mbSuiteRejectOk}({rMbSuiteReject.exitCode}|{rMbSuiteReject.stderr})"
    check "CLI compare --all -k <plain> --min-win-blocks N: succeeds when unmatched suite has smaller blocks (runtime-pair & git-ref) and still rejects when suite matches"
      (mbRtOk && mbGitOk && mbSuiteRejectOk)

    -- 7. Benchmark IDs containing `@` (`pkg@v1`, `pkg@v2`) preserve distinct `"groups"` in `--all --json` (`compare` & `probe`)
    let atRepo := dir / "at_bench_id_repo"
    IO.FS.createDirAll atRepo
    IO.FS.writeFile (atRepo / "pyproject.toml") "[project]\nname = \"at-id\"\nversion = \"0.1.0\"\n"
    let atRtBase := (atRepo / "rt_base.sh").toString
    let atRtCand := (atRepo / "rt_cand.sh").toString
    IO.FS.writeFile ⟨atRtBase⟩ s!"#!/bin/sh\n# base\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨atRtCand⟩ s!"#!/bin/sh\n# cand\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", atRtBase, atRtCand] "" 5000
    let atCfg := (atRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨atCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"pkg@v1\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "blocks = 4\n" ++
      "[[benchmarks]]\n" ++
      "id = \"pkg@v2\"\n" ++
      "command = \"{runtime} -c 'print(2)'\"\n" ++
      "blocks = 4\n")
    let checkAtGroups (raw : String) : Bool :=
      match Lean.Json.parse raw with
      | .ok j =>
        match j.getObjVal? "groups" with
        | .ok (Lean.Json.arr arr) =>
          arr.filterMap (fun g => (g.getObjValAs? String "group").toOption) == #["pkg@v1", "pkg@v2"]
        | _ => false
      | .error _ => false
    let rAtCmp ← execTimed #[melBin, "compare", "--config", atCfg, "--all",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh", "--json"] "" 30000
    let rAtPrb ← execTimed #[melBin, "probe", "--config", atCfg, "--all", "--reps", "1",
      "--base-runtime", "./rt_base.sh", "--cand-runtime", "./rt_cand.sh", "--json"] "" 30000
    let atGroupsOk := rAtCmp.succeeded && checkAtGroups rAtCmp.stdout && rAtPrb.succeeded && checkAtGroups rAtPrb.stdout
    if !atGroupsOk then
      IO.eprintln s!"  mcpo atGroups fail: cmp={rAtCmp.exitCode}({rAtCmp.stdout}|{rAtCmp.stderr}) prb={rAtPrb.exitCode}({rAtPrb.stdout}|{rAtPrb.stderr})"
    check "CLI compare/probe --all --json: benchmark IDs containing '@' (pkg@v1, pkg@v2) keep distinct groups instead of collapsing into 'pkg'"
      atGroupsOk

    -- 8. Git-ref `mel compare --base HEAD --cand WORKTREE --verify` expands `{runtime}` in `[[verify]].env`
    let gitVerRepo := dir / "git_verify_env_repo"
    IO.FS.createDirAll gitVerRepo
    let _ ← execTimed #["git", "init", "-q"] gitVerRepo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] gitVerRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] gitVerRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] gitVerRepo.toString 5000
    let gvRt := (gitVerRepo / "rt_git.sh").toString
    IO.FS.writeFile ⟨gvRt⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", gvRt] "" 5000
    let gvCheck := (gitVerRepo / "check_git_rt.py").toString
    IO.FS.writeFile ⟨gvCheck⟩ (
      "import os, sys\n" ++
      "rt = os.path.realpath(os.environ['TARGET_RT'])\n" ++
      "exp = os.path.realpath(sys.argv[1])\n" ++
      "assert rt == exp and os.access(rt, os.X_OK), f'TARGET_RT={rt} exp={exp}'\n" ++
      "with open(sys.argv[2], 'w') as f:\n" ++
      "    f.write(rt)\n")
    let gvSeen := gitVerRepo / "verify_git_seen.txt"
    let gvCfg := (gitVerRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨gvCfg⟩ (
      "build_cmd = false\n" ++
      "[runtimes]\n" ++
      "rt = \"./rt_git.sh\"\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b_git\"\n" ++
      "command = \"{runtime} -c 'print(1)'\"\n" ++
      "runtimes = [\"rt\"]\n" ++
      "blocks = 4\n" ++
      "[[verify]]\n" ++
      "name = \"check_git_env_rt\"\n" ++
      s!"command = \"'{pyBin}' check_git_rt.py ./rt_git.sh verify_git_seen.txt\"\n" ++
      "env = { TARGET_RT = \"{runtime}\" }\n")
    let _ ← execTimed #["git", "add", "."] gitVerRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] gitVerRepo.toString 5000
    let rGv ← execTimed #[melBin, "compare", "--config", gvCfg, "--base", "HEAD", "--cand", "WORKTREE",
      "--verify", "--json"] "" 30000
    let gvSeenOk ← do
      if !(← gvSeen.pathExists) then pure false
      else
        let got := (← IO.FS.readFile gvSeen).trimAscii.copy
        let exp := (← IO.FS.realPath ⟨gvRt⟩).toString
        pure (got == exp)
    let gvOk := rGv.succeeded && gvSeenOk && match Lean.Json.parse rGv.stdout with
      | .ok j =>
        match j.getObjVal? "verify" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 1 &&
          (arr[0]!.getObjValAs? String "name").toOption == some "check_git_env_rt@rt" &&
          (arr[0]!.getObjValAs? Bool "passed").toOption == some true
        | _ => false
      | .error _ => false
    if !gvOk then
      IO.eprintln s!"  mcpo gitVerifyEnv fail: rc={rGv.exitCode} seen={gvSeenOk} out={rGv.stdout} err={rGv.stderr}"
    check "CLI git-ref compare --base HEAD --cand WORKTREE --verify expands {runtime} in [[verify]].env cleanly and passes"
      gvOk

    -- 9. Multi-cell `mel probe` `--profiler none` (omits `profile_note`) vs `--profiler python` (live profiling opt-in)
    let pyProfRepo := dir / "probe_py_prof_repo"
    IO.FS.createDirAll pyProfRepo
    let _ ← execTimed #["git", "init", "-q"] pyProfRepo.toString 10000
    let _ ← execTimed #["git", "config", "user.email", "t@example.com"] pyProfRepo.toString 5000
    let _ ← execTimed #["git", "config", "user.name", "Test"] pyProfRepo.toString 5000
    let _ ← execTimed #["git", "config", "commit.gpgsign", "false"] pyProfRepo.toString 5000
    let pyBurn := (pyProfRepo / "burn.py").toString
    IO.FS.writeFile ⟨pyBurn⟩ (
      "import sys\n" ++
      "def hot(n):\n" ++
      "    return sum(i * i for i in range(n))\n" ++
      "print(sys.argv[1], sum(hot(6000) for _ in range(30)))\n")
    let pyProfCfg := (pyProfRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨pyProfCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"py_a\"\n" ++
      s!"command = \"'{pyBin}' burn.py a\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"py_b\"\n" ++
      s!"command = \"'{pyBin}' burn.py b\"\n")
    let _ ← execTimed #["git", "add", "."] pyProfRepo.toString 5000
    let _ ← execTimed #["git", "commit", "-q", "-m", "init"] pyProfRepo.toString 5000
    let rPrbNone ← execTimed #[melBin, "probe", "--config", pyProfCfg, "--all",
      "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let prbNoneOk := rPrbNone.succeeded && match Lean.Json.parse rPrbNone.stdout with
      | .ok j =>
        !(j.getObjVal? "profile_note").isOk &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.all (fun b => (b.getObjValAs? String "profiler").toOption == some "none" && !(b.getObjVal? "profile_note").isOk)
        | _ => false
      | .error _ => false
    let rPrbPy ← execTimed #[melBin, "probe", "--config", pyProfCfg, "--all",
      "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "python", "--json"] "" 40000
    let prbPyOk := rPrbPy.succeeded && !rPrbPy.stdout.contains "live profiling skipped" && match Lean.Json.parse rPrbPy.stdout with
      | .ok j =>
        !(j.getObjVal? "profile_note").isOk &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 2 &&
          arr.all (fun b =>
            (b.getObjValAs? String "profiler").toOption == some "python" &&
            (match b.getObjVal? "diffs" with | .ok (Lean.Json.arr _) => true | _ => false))
        | _ => false
      | .error _ => false
    if !(prbNoneOk && prbPyOk) then
      IO.eprintln s!"  mcpo probeProf fail: none={prbNoneOk}({rPrbNone.exitCode}|{rPrbNone.stdout}|{rPrbNone.stderr}) py={prbPyOk}({rPrbPy.exitCode}|{rPrbPy.stdout}|{rPrbPy.stderr})"
    check "CLI multi-cell probe: --profiler none omits profile_note, and --profiler python runs live profiling on every cell with profiler='python'"
      (prbNoneOk && prbPyOk)

    -- 10. `mel compare` identical-binary stderr warning with strictly valid JSON stdout (direct & non-argv[0] `{runtime}`)
    let identCmpRepo := dir / "ident_compare_repo"
    IO.FS.createDirAll identCmpRepo
    IO.FS.writeFile (identCmpRepo / "pyproject.toml") "[project]\nname = \"ident-cmp\"\nversion = \"0.1.0\"\n"
    let icSame := (identCmpRepo / "same.sh").toString
    let icSameCopy := (identCmpRepo / "same_copy.sh").toString
    IO.FS.writeFile ⟨icSame⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    IO.FS.writeFile ⟨icSameCopy⟩ s!"#!/bin/sh\nexec '{pyBin}' \"$@\"\n"
    let _ ← execTimed #["/bin/chmod", "+x", icSame, icSameCopy] "" 5000
    let icCfg := (identCmpRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨icCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "[[benchmarks]]\n" ++
      "id = \"ident_direct\"\n" ++
      "command = \"{runtime} -c 'print(42)'\"\n" ++
      "blocks = 4\n" ++
      "[[benchmarks]]\n" ++
      "id = \"ident_wrapped\"\n" ++
      "command = \"/usr/bin/env MEL_WRAP=1 {runtime} -c 'print(42)'\"\n" ++
      "blocks = 4\n")
    let rIcDirect ← execTimed #[melBin, "compare", "--config", icCfg, "--bench", "ident_direct",
      "--base-runtime", "./same.sh", "--cand-runtime", "./same_copy.sh", "--json"] "" 25000
    let icDirectOk :=
      rIcDirect.succeeded &&
      rIcDirect.stderr.contains "warning:" &&
      match Lean.Json.parse rIcDirect.stdout with
      | .ok j => (j.getObjValAs? String "command").toOption == some "compare"
      | .error _ => false
    let rIcWrapped ← execTimed #[melBin, "compare", "--config", icCfg, "--bench", "ident_wrapped",
      "--base-runtime", "./same.sh", "--cand-runtime", "./same_copy.sh", "--json"] "" 25000
    let icWrappedOk :=
      rIcWrapped.succeeded &&
      rIcWrapped.stderr.contains "warning:" &&
      match Lean.Json.parse rIcWrapped.stdout with
      | .ok j => (j.getObjValAs? String "command").toOption == some "compare"
      | .error _ => false
    if !(icDirectOk && icWrappedOk) then
      IO.eprintln s!"  mcpo identCmp fail: direct={icDirectOk}({rIcDirect.exitCode}|{rIcDirect.stderr}) wrap={icWrappedOk}({rIcWrapped.exitCode}|{rIcWrapped.stderr})"
    check "CLI compare identical-binary warning: emits warning on stderr while keeping stdout strictly valid JSON (direct & non-argv[0] {runtime})"
      (icDirectOk && icWrappedOk)

    -- 11. `pmu_warning` end-to-end on macOS / task-scoped PMU (child subprocess CPU work omitted from task-scoped counters)
    let rUname ← execTimed #["/usr/bin/uname", "-s"] "" 5000
    let isDarwin := rUname.succeeded && rUname.stdout.trimAscii.copy == "Darwin"
    let pmuHostProbe ← execTimed #[pyBin, "-c", "sum(range(50000))"] "" 10000
    if isDarwin && pmuHostProbe.usage.instructions.isSome && pmuHostProbe.usage.cycles.isSome then
      let pmuDir := dir / "pmu_warn_repo"
      IO.FS.createDirAll pmuDir
      let pmuCfg := (pmuDir / "melpomene.toml").toString
      IO.FS.writeFile ⟨pmuCfg⟩ (
        "build_cmd = false\n" ++
        "[objectives]\n" ++
        "rope_percent = 500\n" ++
        "max_regression_percent = 500\n")
      let childCpuPy := (pmuDir / "child_cpu.py").toString
      IO.FS.writeFile ⟨childCpuPy⟩ (
        "import time\n" ++
        "t0 = time.process_time_ns()\n" ++
        "x = 0\n" ++
        "while time.process_time_ns() - t0 < 90_000_000:\n" ++
        "    x += sum(range(50000))\n")
      let pmuChildCmd := s!"/bin/sh -c \"'{pyBin}' '{childCpuPy}'; echo ok\""
      let rPmuJson ← execTimed #[melBin, "compare", "--config", pmuCfg, "--metric", "instructions",
        "--blocks", "4", "--min-win-blocks", "4",
        "--cmd-base", pmuChildCmd, "--cmd-cand", pmuChildCmd, "--json"] "" 35000
      let rPmuTxt ← execTimed #[melBin, "compare", "--config", pmuCfg, "--metric", "instructions",
        "--blocks", "4", "--min-win-blocks", "4",
        "--cmd-base", pmuChildCmd, "--cmd-cand", pmuChildCmd] "" 35000
      let pmuJsonOk := rPmuJson.succeeded && match Lean.Json.parse rPmuJson.stdout with
        | .ok j =>
          match (j.getObjValAs? String "pmu_warning").toOption with
          | some w => w.contains "task-scoped PMU counters"
          | none   => false
        | .error _ => false
      let pmuTxtOk :=
        rPmuTxt.succeeded &&
        rPmuTxt.stdout.contains "Warning:" &&
        rPmuTxt.stdout.contains "task-scoped PMU counters"
      if !(pmuJsonOk && pmuTxtOk) then
        IO.eprintln s!"  mcpo pmuWarn fail: json={pmuJsonOk}({rPmuJson.exitCode}|{rPmuJson.stdout}|{rPmuJson.stderr}) txt={pmuTxtOk}({rPmuTxt.exitCode}|{rPmuTxt.stdout}|{rPmuTxt.stderr})"
      check "CLI compare --metric instructions on Darwin emits pmu_warning (JSON & text Warning:) when forked child work dominates task-scoped PMU counters"
        (pmuJsonOk && pmuTxtOk)
    else
      IO.println "[SKIP] CLI pmu_warning test (requires Darwin with hardware instructions/cycles PMU counters)"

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

private def testDoctorAndDeepProfiling : IO Unit := do
  IO.println "\n=== Doctor, Multi-Event Profiling, Per-Case & Scaling Emergent Hotspot Tests ==="

  -- 1. ProfileEvent parsing/units, interval overlap, Firefox wall/alloc/lock validation & steady-state clamping
  let evOk :=
    ProfileEvent.parse? "cpu" == some .cpu &&
    ProfileEvent.parse? "wall" == some .wall &&
    ProfileEvent.parse? "lock" == some .lock &&
    ProfileEvent.parse? "alloc" == some .alloc &&
    ProfileEvent.parse? "bogus" == none &&
    !ProfileEvent.cpu.isBytes && !ProfileEvent.wall.isBytes && !ProfileEvent.lock.isBytes &&
    ProfileEvent.alloc.isBytes && ProfileEvent.alloc.unitStr == "bytes" && ProfileEvent.lock.unitStr == "ns" &&
    ProfileEvent.alloc.costKey "attributed" == "attributed_bytes" &&
    ProfileEvent.cpu.costKey "attributed" == "attributed_ns"
  let ovWs := normalizeEpochWindows #[(1000, 1050), (1100, 1150)]
  let overlapOk :=
    intervalOverlapEpochWindows 501 1001 ovWs == 1 &&
    intervalOverlapEpochWindows 1005 1060 ovWs == 45 &&
    intervalOverlapEpochWindows 1040 1120 ovWs == 30 &&
    intervalOverlapEpochWindows 1050 1050 ovWs == 0 &&
    intervalOverlapEpochWindows 1060 1040 ovWs == 0
  let ffWallJson :=
    "{\"meta\":{\"interval\":1.0,\"startTime\":0,\"sampleUnits\":{\"threadCPUDelta\":\"us\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::active\",\"app::blocked\",\"semaphore_wait_trap\"]," ++
    "\"funcTable\":{\"name\":[0,1,2]},\"frameTable\":{\"func\":[0,1,2]}," ++
    "\"stackTable\":{\"frame\":[0,1,2],\"prefix\":[null,null,1]}," ++
    "\"samples\":{\"stack\":[0,2,2,2],\"threadCPUDelta\":[1000,0,0,0]}}]}"
  let ffWallWindowJson :=
    "{\"meta\":{\"interval\":1.0,\"startTime\":1000000,\"sampleUnits\":{\"threadCPUDelta\":\"us\"}}," ++
    "\"threads\":[{\"stringArray\":[\"app::wait_pre\",\"app::wait_post\"]," ++
    "\"funcTable\":{\"name\":[0,1]},\"frameTable\":{\"func\":[0,1]}," ++
    "\"stackTable\":{\"frame\":[0,1],\"prefix\":[null,null]}," ++
    "\"samples\":{\"stack\":[0,1],\"weight\":[500,55],\"time\":[1001.0,1060.0],\"threadCPUDelta\":[0,0]}}]}"
  let ffBytesJson :=
    "{\"meta\":{\"interval\":1.0},\"threads\":[" ++
    "{\"stringArray\":[\"app::cpu_only\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"weightType\":\"samples\",\"stack\":[0],\"weight\":[10]}}," ++
    "{\"stringArray\":[\"app::alloc_th\"],\"funcTable\":{\"name\":[0]},\"frameTable\":{\"func\":[0]}," ++
    "\"stackTable\":{\"frame\":[0],\"prefix\":[null]},\"samples\":{\"weightType\":\"bytes\",\"stack\":[0],\"weight\":[4096]}}]}"
  let ffRoot := (Lean.Json.parse ffWallJson).toOption.get!
  let ownApp := makeOwnershipFn ["app::"]
  let ffCpuIr := (importFirefoxProfilerJsonValue ffRoot ownApp none none .cpu).toOption.getD emptyProfileIR
  let ffWallIr := (importFirefoxProfilerJson ffWallJson ownApp none none .wall).toOption.getD emptyProfileIR
  let ffCpuAttr := computeOwnedAttribution ffCpuIr
  let ffWallAttr := computeOwnedAttribution ffWallIr
  let ffWallWinIr := (importFirefoxProfilerJson ffWallWindowJson ownApp none (some #[(1001000000000, 1001050000000)]) .wall).toOption.getD emptyProfileIR
  let ffLockErr := (importFirefoxProfilerJson ffWallJson ownApp none none .lock).isOk == false
  let ffAllocNonBytesErr := (importFirefoxProfilerJson ffWallJson ownApp none none .alloc).isOk == false
  let ffAllocBytesIr := (importFirefoxProfilerJson ffBytesJson ownApp none none .alloc).toOption.getD emptyProfileIR
  let ffWallOk :=
    ffCpuAttr.totalCost == 1000000 &&
    ffCpuAttr.ownedCosts.size == 1 &&
    ffWallAttr.totalCost == 4000000 &&
    ffWallIr.symbols.any (fun s => s.name == "app::blocked" && s.isOwned) &&
    totalSelfNs ffWallWinIr.cctNodes == 46000000 &&
    ffLockErr && ffAllocNonBytesErr &&
    totalSelfNs ffAllocBytesIr.cctNodes == 4096 &&
    ffAllocBytesIr.symbols.any (fun s => s.name == "app::alloc_th") &&
    !ffAllocBytesIr.symbols.any (fun s => s.name == "app::cpu_only")
  check "ProfileEvent metadata, interval overlap clamping, & Firefox Profiler JSON wall/alloc/lock validation"
    (evOk && overlapOk && ffWallOk)

  -- 2. JFR multi-event importer (cpu + Linux JDK 25+ nativeWeight, asprof 4.x WallClockSample,
  --    lock interval overlap & runWorker preservation, alloc TLAB stack/size guard)
  let jfrMultiJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.000Z\",\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Hot\"},\"name\":\"run\"},\"lineNumber\":12}]}}}," ++
    "{\"type\":\"jdk.NativeMethodSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.001Z\",\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Db\"},\"name\":\"nativeStep\"},\"lineNumber\":0}]}}}," ++
    "{\"type\":\"jdk.JavaMonitorEnter\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.002Z\",\"duration\":\"PT0.005S\",\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/LockOwner\"},\"name\":\"syncWrite\"},\"lineNumber\":44}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.003Z\",\"duration\":\"PT0.003S\",\"parkedClass\":{\"name\":\"java/util/concurrent/locks/ReentrantLock$NonfairSync\"},\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/LockOwner\"},\"name\":\"parkWrite\"},\"lineNumber\":55}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.0035Z\",\"duration\":\"PT0.004S\",\"parkedClass\":null,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"jdk/internal/misc/Unsafe\"},\"name\":\"park\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"java/util/concurrent/locks/LockSupport\"},\"name\":\"park\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"java/util/concurrent/locks/AbstractQueuedSynchronizer\"},\"name\":\"acquire\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"com/app/UserMutex\"},\"name\":\"lock\"},\"lineNumber\":9},{\"method\":{\"type\":{\"name\":\"kotlinx/coroutines/scheduling/CoroutineScheduler$Worker\"},\"name\":\"runWorker\"},\"lineNumber\":1}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.004Z\",\"duration\":\"PT0.500S\",\"parkedClass\":{\"name\":\"kotlinx/coroutines/scheduling/CoroutineScheduler$Worker\"},\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"kotlinx/coroutines/scheduling/CoroutineScheduler$Worker\"},\"name\":\"park\"},\"lineNumber\":1}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.004Z\",\"duration\":\"PT0.900S\",\"parkedClass\":null,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"java/util/concurrent/locks/LockSupport\"},\"name\":\"parkNanos\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"kotlinx/coroutines/scheduling/CoroutineScheduler$Worker\"},\"name\":\"tryPark\"},\"lineNumber\":1}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.004Z\",\"duration\":\"PT0.700S\",\"parkedClass\":null,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"jdk/internal/misc/Unsafe\"},\"name\":\"park\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"java/util/concurrent/locks/LockSupport\"},\"name\":\"parkNanos\"},\"lineNumber\":1},{\"method\":{\"type\":{\"name\":\"kotlinx/coroutines/scheduling/CoroutineScheduler$Worker\"},\"name\":\"runWorker\"},\"lineNumber\":1}]}}}," ++
    "{\"type\":\"jdk.ObjectAllocationSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.005Z\",\"weight\":65536,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Alloc\"},\"name\":\"makeList\"},\"lineNumber\":88}]}}}" ++
    "]}}"
  let jfrRoot := (Lean.Json.parse jfrMultiJson).toOption.get!
  let ownJava := makeOwnershipFn ["com.app."]
  let (jfrCpuIr, jfrNatW) := (importJfrJsonValueWithMeta jfrRoot 1000000 ownJava none .cpu).toOption.getD (emptyProfileIR, 0)
  let jfrLockIr := (importJfrJsonValue jfrRoot 1000000 ownJava none .lock).toOption.getD emptyProfileIR
  let jfrAllocIr := (importJfrJsonValue jfrRoot 1000000 ownJava none .alloc).toOption.getD emptyProfileIR
  -- Verify async-profiler 4.x `profiler.WallClockSample` (timeSpan + batched samples + interval clamping)
  -- and that `event == .wall` never selects `jdk.CPUTimeSample`, while `jdk.CPUTimeSample` tracks nativeWeight.
  let t1000 := (parseIso8601EpochNs? "2026-12-30T10:00:01.000Z").get!
  let t1050 := (parseIso8601EpochNs? "2026-12-30T10:00:01.050Z").get!
  let jfrWall4xJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.010Z\",\"samplingPeriod\":\"PT0.002S\",\"failed\":false,\"stackTrace\":{\"frames\":[{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"com/app/Jni\"},\"name\":\"step\"},\"lineNumber\":0}]}}}," ++
    "{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.012Z\",\"samplingPeriod\":\"PT0.003S\",\"failed\":true,\"stackTrace\":{\"frames\":[]}}}," ++
    "{\"type\":\"profiler.WallClockSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.995Z\",\"timeSpan\":\"PT0.020S\",\"samples\":20,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Wall4\"},\"name\":\"sleepA\"},\"lineNumber\":7}]}}}," ++
    "{\"type\":\"profiler.WallClockSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.045Z\",\"samples\":10,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Wall4\"},\"name\":\"sleepB\"},\"lineNumber\":8}]}}}," ++
    "{\"type\":\"jdk.JavaMonitorEnter\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.995Z\",\"duration\":\"PT0.012S\",\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/LockWin\"},\"name\":\"early\"},\"lineNumber\":1}]}}}," ++
    "{\"type\":\"jdk.ThreadPark\",\"values\":{\"startTime\":\"2026-12-30T10:00:01.048Z\",\"duration\":\"PT5.000S\",\"parkedClass\":{\"name\":\"java/util/concurrent/locks/ReentrantLock\"},\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/LockWin\"},\"name\":\"late\"},\"lineNumber\":2}]}}}" ++
    "]}}"
  let jfrWall4xRoot := (Lean.Json.parse jfrWall4xJson).toOption.get!
  let (jfrWall4xIr, _) := (importJfrJsonValueWithMeta jfrWall4xRoot 1000000 ownJava (some #[(t1000, t1050)]) .wall).toOption.getD (emptyProfileIR, 0)
  let (jfrCpu25Ir, jfrCpu25NatW) := (importJfrJsonValueWithMeta jfrWall4xRoot 1000000 ownJava (some #[(t1000, t1050)]) .cpu).toOption.getD (emptyProfileIR, 0)
  let jfrLockWinIr := (importJfrJsonValue jfrWall4xRoot 1000000 ownJava (some #[(t1000, t1050)]) .lock).toOption.getD emptyProfileIR
  -- Verify TLAB events supersede ObjectAllocationSample ONLY when TLAB events have valid frames & size
  let jfrTlabJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.ObjectAllocationInNewTLAB\",\"values\":{\"tlabSize\":524288,\"allocationSize\":128,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Alloc\"},\"name\":\"tlabHot\"},\"lineNumber\":10}]}}}," ++
    "{\"type\":\"jdk.ObjectAllocationOutsideTLAB\",\"values\":{\"allocationSize\":1048576,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Alloc\"},\"name\":\"humongous\"},\"lineNumber\":20}]}}}," ++
    "{\"type\":\"jdk.ObjectAllocationSample\",\"values\":{\"weight\":999999,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Alloc\"},\"name\":\"dupSample\"},\"lineNumber\":30}]}}}" ++
    "]}}"
  let jfrStacklessTlabJson :=
    "{\"recording\":{\"events\":[" ++
    "{\"type\":\"jdk.ObjectAllocationInNewTLAB\",\"values\":{\"tlabSize\":524288,\"stackTrace\":{\"frames\":[]}}}," ++
    "{\"type\":\"jdk.ObjectAllocationSample\",\"values\":{\"weight\":4096,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"com/app/Alloc\"},\"name\":\"keptSample\"},\"lineNumber\":31}]}}}" ++
    "]}}"
  let jfrTlabIr := (importJfrJson jfrTlabJson 1000000 ownJava none .alloc).toOption.getD emptyProfileIR
  let jfrStacklessTlabIr := (importJfrJson jfrStacklessTlabJson 1000000 ownJava none .alloc).toOption.getD emptyProfileIR
  let jfrOk :=
    totalSelfNs jfrCpuIr.cctNodes == 2000000 && jfrNatW == 1000000 &&
    -- 5ms monitor + 3ms ReentrantLock + 4ms UserMutex inside runWorker = 12ms; idle parks filtered
    totalSelfNs jfrLockIr.cctNodes == 12000000 &&
    jfrLockIr.symbols.any (·.name == "com.app.UserMutex.lock") &&
    !jfrLockIr.symbols.any (·.name.contains "tryPark") &&
    totalSelfNs jfrAllocIr.cctNodes == 65536 &&
    totalSelfNs jfrTlabIr.cctNodes == (524288 + 1048576) &&
    !jfrTlabIr.symbols.any (·.name.contains "dupSample") &&
    totalSelfNs jfrStacklessTlabIr.cctNodes == 4096 &&
    jfrStacklessTlabIr.symbols.any (·.name == "com.app.Alloc.keptSample") &&
    -- WallClockSample: 15ms overlap + 5ms overlap = 20ms, never CPUTimeSample
    totalSelfNs jfrWall4xIr.cctNodes == 20000000 &&
    jfrWall4xIr.symbols.any (·.name == "com.app.Wall4.sleepA") &&
    !jfrWall4xIr.symbols.any (·.name == "com.app.Jni.step") &&
    -- Linux JDK 25+ CPUTimeSample nativeWeight: 2ms Native leaf + 3ms failed = 5ms
    totalSelfNs jfrCpu25Ir.cctNodes == 5000000 && jfrCpu25NatW == 5000000 &&
    -- Lock interval overlap: 7ms early + 2ms late = 9ms
    totalSelfNs jfrLockWinIr.cctNodes == 9000000
  check "JFR importer: cpu/nativeWeight (incl. JDK 25+), asprof 4.x WallClockSample, lock interval overlap & runWorker preservation, TLAB guard" jfrOk

  -- 3. Emergent hotspots (pair + topOwnedSummary + normDiffFileRoots), ProfileLive helpers, .wall Amdahl & fmtHotFrameNames
  let irMin := importFoldedStacks "main;app::linear 80\nmain;app::grow 10\nworker;sqlite3_step;sqlite3BtreeInit 10\n" 1000000 ownApp
  let irMax := importFoldedStacks "main;app::linear 10\nmain;app::quad 40\nmain;app::grow 20\nworker;sqlite3_step;sqlite3BtreeScan 30\n" 1000000 ownApp
  let emOwned := computeEmergentHotspots irMin irMax
  let emExt := computeEmergentExternalHotspots irMin irMax
  let (emPairOwned, emPairExt) := computeEmergentHotspotsPair irMin irMax
    (computeOwnedAttribution irMin) (computeOwnedAttribution irMax)
  let emEmptyMin := computeEmergentHotspots emptyProfileIR irMax
  let topMax := topOwnedSummary irMax (computeOwnedAttribution irMax) none 5
  let liveHelpersOk :=
    asprofAgentOpts .cpu "/tmp/a.jfr" == "start,event=cpu,interval=1ms,file=/tmp/a.jfr" &&
    asprofAgentOpts .wall "/tmp/a.jfr" == "start,event=wall,interval=1ms,file=/tmp/a.jfr" &&
    asprofAgentOpts .lock "/tmp/a.jfr" == "start,event=lock,lock=10us,file=/tmp/a.jfr" &&
    asprofAgentOpts .alloc "/tmp/a.jfr" == "start,event=alloc,alloc=512k,file=/tmp/a.jfr" &&
    filterMergedNote irMax (some "jfr captured 0 cpu samples; async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)") ==
      some "async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)" &&
    filterMergedNote irMax (some "jfr captured 0 alloc samples in [READY, DONE] window") == none &&
    filterMergedNote emptyProfileIR (some "jfr captured 0 cpu samples") == some "jfr captured 0 cpu samples" &&
    mergeRepNotes
      (some "async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)")
      (some "JFR: 85.00% of samples were in native JNI/FFI frames invisible to JFR") ==
      some "async-profiler not found (using JFR fallback); 85.00% of samples were in native JNI/FFI frames invisible to JFR" &&
    ProfilerOpt.lockAfterCapture .auto .jfr (some .jvmJfr) == .jvm &&
    ProfilerOpt.lockAfterCapture .asprof .asprof (some .jvmAsprof) == .asprof
  let wallBdSingle : WallTimeBreakdown := { wallNs := 100000000, userNs := 20000000, sysNs := 0, offCpuWaitNs := 80000000 }
  let wallSingleCeil := wallAmdahlForEvent .wall wallBdSingle false none 100000000 50000000
  let wallMultiCeil := wallAmdahlForEvent .wall wallBdSingle false none 400000000 100000000
  let wallJsonArr := profileTargetsToJson irMax (computeOwnedAttribution irMax) (groupTopHotPaths irMax 3).1 .wall
    (wallAmdahlForEvent .wall wallBdSingle false none) 5
  let wallJsonOk :=
    (match wallSingleCeil with | .bound _ => true | _ => false) &&
    wallMultiCeil == .unavailable "multi-threaded wall profile" &&
    !wallJsonArr.isEmpty &&
    !wallJsonArr[0]!.compress.contains "on_cpu_amdahl" &&
    wallJsonArr[0]!.compress.contains "wall_amdahl"
  let deepFrames : Array String := #["f0", "f1", "f2", "owned_mid", "f4", "f5", "f6", "f7", "f8", "f9"]
  let anchoredStr := fmtHotFrameNames deepFrames (some "owned_mid")
  let emOk :=
    emEmptyMin.isEmpty &&
    emOwned == emPairOwned && emExt == emPairExt &&
    emOwned.size == 2 &&
    emOwned[0]!.symbol == "app::quad" && emOwned[0]!.kind == EmergentKind.emergent &&
    emOwned[0]!.shareMinBps == 0 && emOwned[0]!.shareMaxBps == 4000 && emOwned[0]!.hotPathMax?.isSome &&
    emOwned[1]!.symbol == "app::grow" && emOwned[1]!.kind == EmergentKind.growing &&
    emOwned[1]!.shareMinBps == 1000 && emOwned[1]!.shareMaxBps == 2000 &&
    emExt.size == 1 &&
    emExt[0]!.symbol == "sqlite3BtreeScan" && emExt[0]!.kind == EmergentKind.emergent && emExt[0]!.shareMaxBps == 3000 &&
    !topMax.isEmpty && topMax[0]!.1 == "app::quad" &&
    normDiffFileRoots ["/root"] (some "/root/") == none &&
    anchoredStr.contains "owned_mid" && anchoredStr.startsWith "... ->" && anchoredStr.endsWith "-> ..."
  check "Emergent hotspots pair/anchoring, ProfileLive note/lock helpers, & sound .wall Amdahl ceilings"
    (emOk && liveHelpersOk && wallJsonOk)

  -- 4. Doctor pure helpers (power/thermal/paranoid, isNativeOwnedPattern positive & negative,
  --    matrix/alias java/python/uv detectors, checkProjectManifest priority)
  let bJvm : BenchmarkSpec := {
    id := "jvm_ffi", command := "{runtime} -jar app.jar", runtimes := ["jbr25"],
    ownedPrefixes? := some ["com.example.", "Java_com_example_Native", "crates/core/"]
  }
  let bPy : BenchmarkSpec := { id := "py_mat", command := "{runtime} bench.py" }
  let mockCfg : Config := {
    runtimeAliases := [("jbr25", "/opt/jbr/bin/java"), ("py314", "python3.14")],
    matrix? := some { runtimes := ["uv:3.14"] },
    benchmarks := [bJvm, bPy]
  }
  let manifestNoJdk := checkProjectManifest mockCfg false false
  let manifestJfrOnly := checkProjectManifest mockCfg true false
  let docHelpersOk :=
    parseMacOsAcPower? "Now drawing from 'AC Power'\n -InternalBattery-0 100%" == some true &&
    parseMacOsAcPower? "Now drawing from 'Battery Power'\n" == some false &&
    parseMacOsCpuSpeedLimit? "CPU_Scheduler_Limit = 100\nCPU_Speed_Limit = 80\n" == some 80 &&
    parsePerfEventParanoid? "  2\n" == some 2 &&
    parsePerfEventParanoid? "-1\n" == some (-1) &&
    classifyNoiseFloor 100 == "low" && classifyNoiseFloor 250 == "moderate" && classifyNoiseFloor 500 == "high" &&
    -- Positive native patterns
    isNativeOwnedPattern "roche_core::" && isNativeOwnedPattern "core-ffi/src/" &&
    isNativeOwnedPattern "Java_com_app_Db_open" && isNativeOwnedPattern "crates/sql/" &&
    isNativeOwnedPattern "native/bridge.c" && isNativeOwnedPattern "foo.hpp" &&
    -- Negative (non-native / JVM source) patterns
    !isNativeOwnedPattern "com.grayvines.roche." && !isNativeOwnedPattern "!roche_server::bench::" &&
    !isNativeOwnedPattern "src/jvmMain/kotlin/Foo.kt" && !isNativeOwnedPattern "src/commonMain/kotlin/" &&
    !isNativeOwnedPattern "src/test/java/Bar.java" && !isNativeOwnedPattern "src/main/java/com/app/jni/Bridge.java" &&
    !isNativeOwnedPattern "com/example/" && !isNativeOwnedPattern "benchmarks/" &&
    -- Matrix/alias detectors & manifest check ordering
    benchUsesJava mockCfg bJvm &&
    !benchUsesJava mockCfg bPy &&
    benchUsesPython mockCfg bPy &&
    projectUsesUv mockCfg &&
    manifestNoJdk.any (fun c => c.name == "bench:jvm_ffi" && c.detail.contains "neither async-profiler nor JDK jfr") &&
    manifestJfrOnly.any (fun c => c.name == "bench:jvm_ffi" && c.detail.contains "0% attribution under JFR fallback") &&
    fmtSignedBytes (-2048) == "-2.00 KiB" && fmtSignedBytes 0 == "0 B"
  check "Doctor pure parsers, isNativeOwnedPattern precision, matrix/alias detectors & manifest warning priority" docHelpersOk

  -- 5. CLI E2E: mel doctor, offline --profile-event validation, --profile-cases,
  --    --scale --profiler (single & suite), and multi-cell probe fail-closed
  let melBin := (← IO.FS.realPath ⟨".lake/build/bin/mel"⟩).toString
  let pyAdapter := (← IO.FS.realPath ⟨"adapters/python/mel_suite.py"⟩).toString
  IO.FS.withTempDir fun dir => do
    let dirAbs ← IO.FS.realPath dir
    -- 5a. mel doctor (JSON + text, noise_probe, polyglot Java/native FFI manifest check, bad & malformed config, subdir discovery)
    let rDocFast ← execClean #[melBin, "doctor", "--no-noise", "--json"] dirAbs.toString 20000
    let rDocTxt ← execClean #[melBin, "doctor", "--no-noise"] dirAbs.toString 20000
    let rDocNoise ← execClean #[melBin, "doctor", "--json"] dirAbs.toString 20000
    let rDocBadCfg ← execClean #[melBin, "doctor", "--config", (dirAbs / "nope.toml").toString] dirAbs.toString 10000
    let badToml := (dirAbs / "broken.toml").toString
    IO.FS.writeFile ⟨badToml⟩ "[[benchmarks]\nid = broken\n"
    let rDocBrokenCfg ← execClean #[melBin, "doctor", "--config", badToml, "--no-noise"] dirAbs.toString 10000
    let polyDir := dirAbs / "poly_proj"
    let polySub := polyDir / "sub"
    IO.FS.createDirAll polySub
    let _ ← execClean #["git", "init", "-q"] polyDir.toString 10000
    IO.FS.writeFile (polyDir / "melpomene.toml") (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"jvm_ffi\"\n" ++
      "command = \"java -cp . Main\"\n" ++
      "owned_prefixes = [\"com.example.\", \"my_ffi::\", \"core-ffi/src/\"]\n")
    let rDocJava ← execClean #[melBin, "doctor", "--no-noise", "--json"] polySub.toString 20000
    let docFastOk := rDocFast.succeeded && match Lean.Json.parse rDocFast.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "doctor" &&
        !(j.getObjVal? "noise_probe").isOk &&
        (match j.getObjValAs? (Array Lean.Json) "checks" with | .ok xs => !xs.isEmpty | .error _ => false)
      | .error _ => false
    let docTxtOk := rDocTxt.succeeded && rDocTxt.stdout.contains "Melpomene Doctor" && rDocTxt.stdout.contains "Summary:"
    let docNoiseOk := rDocNoise.succeeded && match Lean.Json.parse rDocNoise.stdout with
      | .ok j =>
        match j.getObjVal? "noise_probe" with
        | .ok np => (np.getObjValAs? Nat "samples").toOption == some 11 &&
                    (np.getObjValAs? Nat "median_ns").toOption.any (· > 0)
        | .error _ => false
      | .error _ => false
    let docJavaOk := rDocJava.succeeded && match Lean.Json.parse rDocJava.stdout with
      | .ok j =>
        match j.getObjValAs? (Array Lean.Json) "checks" with
        | .ok chks =>
          let hasManifest := chks.any fun c => (c.getObjValAs? String "name").toOption == some "manifest"
          let asprofOk := chks.any fun c =>
            (c.getObjValAs? String "name").toOption == some "async-profiler" &&
            (c.getObjValAs? String "status").toOption == some "ok"
          let hasJvmWarn := chks.any fun c =>
            (c.getObjValAs? String "name").toOption == some "bench:jvm_ffi" &&
            (c.getObjValAs? String "status").toOption == some "warn"
          hasManifest && (asprofOk || hasJvmWarn)
        | .error _ => false
      | .error _ => false
    check "CLI mel doctor (text & JSON, noise_probe, subdir manifest FFI warning, bad/malformed config exit 1)"
      (docFastOk && docTxtOk && docNoiseOk && docJavaOk && rDocBadCfg.exitCode == 1 && rDocBrokenCfg.exitCode == 1)

    -- 5b. Offline --profile-event alloc/lock/wall & fail-closed format validation
    let jfrA := (dirAbs / "alloc_a.json").toString
    let jfrB := (dirAbs / "alloc_b.json").toString
    let jfrLockF := (dirAbs / "lock_a.json").toString
    let foldedF := (dirAbs / "cpu.folded").toString
    let ffCpuF := (dirAbs / "samply_cpu.json").toString
    IO.FS.writeFile ⟨jfrA⟩ jfrTlabJson
    IO.FS.writeFile ⟨jfrB⟩ (jfrTlabJson.replace "1048576" "262144")
    IO.FS.writeFile ⟨jfrLockF⟩ jfrMultiJson
    IO.FS.writeFile ⟨foldedF⟩ "main;app::hot 42\n"
    IO.FS.writeFile ⟨ffCpuF⟩ ffWallJson
    let rOffDiag ← execClean #[melBin, "diagnose", "--profile", jfrA, "--profile-event", "alloc",
      "--owned-prefix", "com.app.", "--json"] dirAbs.toString 15000
    let rOffDiagTxt ← execClean #[melBin, "diagnose", "--profile", jfrA, "--profile-event", "alloc",
      "--owned-prefix", "com.app."] dirAbs.toString 15000
    let rOffLockDiag ← execClean #[melBin, "diagnose", "--profile", jfrLockF, "--profile-event", "lock",
      "--owned-prefix", "com.app.", "--json"] dirAbs.toString 15000
    let rOffWallFf ← execClean #[melBin, "diagnose", "--profile", ffCpuF, "--profile-event", "wall",
      "--owned-prefix", "app::", "--json"] dirAbs.toString 15000
    let rOffFoldedAlloc ← execClean #[melBin, "diagnose", "--profile", foldedF, "--profile-event", "alloc"] dirAbs.toString 10000
    let rOffFfAlloc ← execClean #[melBin, "diagnose", "--profile", ffCpuF, "--profile-event", "alloc"] dirAbs.toString 10000
    let rOffFfLock ← execClean #[melBin, "diagnose", "--profile", ffCpuF, "--profile-event", "lock"] dirAbs.toString 10000
    let rOffProbe ← execClean #[melBin, "probe", "--profile-base", jfrA, "--profile-cand", jfrB,
      "--profile-event", "alloc", "--owned-prefix", "com.app.", "--json"] dirAbs.toString 15000
    let rOffProbeTxt ← execClean #[melBin, "probe", "--profile-base", jfrA, "--profile-cand", jfrB,
      "--profile-event", "alloc", "--owned-prefix", "com.app."] dirAbs.toString 15000
    let rEvNoneConflict ← execClean #[melBin, "diagnose", "--cmd", "/bin/echo hi", "--profiler", "none", "--profile-event", "alloc"] dirAbs.toString 10000
    let rProbeEvNoneConflict ← execClean #[melBin, "probe", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo b", "--profiler", "none", "--profile-event", "alloc"] dirAbs.toString 10000
    let rScaleOwnNoProf ← execClean #[melBin, "diagnose", "--scales", "10,20,40", "--cmd", "/bin/echo {input}", "--owned-prefix", "foo::"] dirAbs.toString 10000
    let offAllocOk :=
      rOffDiag.succeeded && rOffDiag.stdout.contains "\"profile_event\": \"alloc\"" &&
      rOffDiag.stdout.contains "\"profile_unit\": \"bytes\"" &&
      rOffDiag.stdout.contains "\"attributed_bytes\": 1048576" &&
      rOffDiagTxt.succeeded && rOffDiagTxt.stdout.contains "Top Owned Allocations [alloc]" &&
      rOffDiagTxt.stdout.contains "1.00 MiB" &&
      rOffLockDiag.succeeded && rOffLockDiag.stdout.contains "\"profile_event\": \"lock\"" &&
      rOffLockDiag.stdout.contains "com.app.UserMutex.lock" &&
      rOffWallFf.succeeded && rOffWallFf.stdout.contains "\"profile_event\": \"wall\"" &&
      !rOffWallFf.stdout.contains "on_cpu_amdahl" &&
      rOffFoldedAlloc.exitCode == 1 && rOffFfAlloc.exitCode == 1 && rOffFfLock.exitCode == 1 &&
      rOffProbe.succeeded && rOffProbe.stdout.contains "\"total_delta_bytes\": -786432" &&
      rOffProbeTxt.succeeded && rOffProbeTxt.stdout.contains "-768.00 KiB" &&
      rEvNoneConflict.exitCode == 1 && rProbeEvNoneConflict.exitCode == 1 && rScaleOwnNoProf.exitCode == 1
    check "CLI offline --profile-event alloc/lock/wall, fail-closed format rejection, & flag conflicts" offAllocOk

    -- 5c. Multi-cell probe --profile-event without --profiler fails closed fast + --list --profile-event conflict
    let multiProbeCfg := (dirAbs / "multi_probe.toml").toString
    IO.FS.writeFile ⟨multiProbeCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\nid = \"b1\"\ncommand = \"{runtime} one\"\n" ++
      "[[benchmarks]]\nid = \"b2\"\ncommand = \"{runtime} two\"\n")
    let rMultiProbeEv ← execClean #[melBin, "probe", "--config", multiProbeCfg, "--all",
      "--base-runtime", "/bin/echo", "--cand-runtime", "/bin/echo",
      "--profile-event", "alloc"] dirAbs.toString 10000
    let rProbeListEv ← execClean #[melBin, "probe", "--suite",
      "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo b",
      "--list", "--profile-event", "alloc"] dirAbs.toString 10000
    check "CLI multi-cell probe --profile-event without --profiler & probe --list --profile-event fail closed"
      (rMultiProbeEv.exitCode == 1 && rMultiProbeEv.stderr.contains "--profiler" && rProbeListEv.exitCode == 1)

    -- 5d. Per-case suite profiling (`--profile-cases 2` JSON/text & conflicts) & scaling emergent hotspots (single + suite)
    if let some pyBin ← findInPath "python3" then
      let multiBench := (dirAbs / "per_case_bench.py").toString
      IO.FS.writeFile ⟨multiBench⟩ (
        "def slow_fn():\n" ++
        "    return sum(i * i for i in range(80000))\n" ++
        "def mid_fn():\n" ++
        "    return sum(i * i for i in range(30000))\n" ++
        "def fast_fn():\n" ++
        "    return sum(range(200))\n" ++
        "def bench_cases(b):\n" ++
        "    b.case('case_slow', slow_fn, iters=3, warmup=1)\n" ++
        "    b.case('case_mid', mid_fn, iters=3, warmup=1)\n" ++
        "    b.case('case_fast', fast_fn, iters=5, warmup=1)\n")
      let suiteCmd := s!"{pyBin} {pyAdapter} {multiBench}"
      let rPerCase ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd,
        "--profiler", "python", "--profile-cases", "2",
        "--owned-prefix", "per_case_bench.py", "--reps", "1", "--json"] dirAbs.toString 45000
      let rPerCaseTxt ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd,
        "--profiler", "python", "--profile-cases", "2",
        "--owned-prefix", "per_case_bench.py", "--reps", "1"] dirAbs.toString 45000
      let rPerCaseBadNonSuite ← execClean #[melBin, "diagnose", "--cmd", "/bin/echo hi", "--profile-cases", "1"] dirAbs.toString 10000
      let rPerCaseBadZero ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--profile-cases", "0"] dirAbs.toString 10000
      let rPerCaseProfConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--profile", foldedF, "--profile-cases", "1"] dirAbs.toString 10000
      let rPerCaseNoneConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--profiler", "none", "--profile-cases", "1"] dirAbs.toString 10000
      let rPerCaseListConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--list", "--profile-cases", "1"] dirAbs.toString 10000
      let rPerCaseSmokeConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--smoke", "--profile-cases", "1"] dirAbs.toString 10000
      let rEvListConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--list", "--profile-event", "wall"] dirAbs.toString 10000
      let rEvSmokeConflict ← execClean #[melBin, "diagnose", "--suite", "--cmd", suiteCmd, "--smoke", "--profile-event", "wall"] dirAbs.toString 10000
      let perCaseOk :=
        rPerCase.succeeded && rPerCaseTxt.succeeded &&
        rPerCaseTxt.stdout.contains "Per-Case Profiles (top 2 slowest):" &&
        rPerCaseTxt.stdout.contains "bench_cases[case_slow]" &&
        rPerCaseBadNonSuite.exitCode == 1 && rPerCaseBadZero.exitCode == 1 &&
        rPerCaseProfConflict.exitCode == 1 && rPerCaseNoneConflict.exitCode == 1 &&
        rPerCaseListConflict.exitCode == 1 && rPerCaseSmokeConflict.exitCode == 1 &&
        rEvListConflict.exitCode == 1 && rEvSmokeConflict.exitCode == 1 &&
        match Lean.Json.parse rPerCase.stdout with
        | .ok j =>
          (j.getObjValAs? String "profile_mode").toOption == some "per_case" &&
          !(j.getObjVal? "owned_targets").isOk &&
          !(j.getObjVal? "total_profile_ns").isOk &&
          match j.getObjValAs? (Array Lean.Json) "case_profiles" with
          | .ok arr =>
            arr.size == 2 &&
            (arr[0]!.getObjValAs? String "id").toOption == some "bench_cases[case_slow]" &&
            (arr[0]!.compress).contains "slow_fn" &&
            !(arr[0]!.compress).contains "mid_fn" &&
            (arr[1]!.getObjValAs? String "id").toOption == some "bench_cases[case_mid]" &&
            (arr[1]!.compress).contains "mid_fn" &&
            !(arr[1]!.compress).contains "slow_fn"
          | .error _ => false
        | .error _ => false
      check "CLI diagnose --profile-cases N (per_case JSON, text output, isolation, & conflict guards)" perCaseOk

      -- Scaling emergent hotspot profiling: non-suite Python script (JSON + text)
      let scaleEmergentPy := (dirAbs / "scale_emergent.py").toString
      IO.FS.writeFile ⟨scaleEmergentPy⟩ (
        "import os, sys\n" ++
        "n = int(sys.argv[1])\n" ++
        "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
        "def base_linear(k):\n" ++
        "    acc = 0\n" ++
        "    for _ in range(8000):\n" ++
        "        for i in range(400):\n" ++
        "            acc += i\n" ++
        "    return acc + k\n" ++
        "def quad_blowup(k):\n" ++
        "    acc = 0\n" ++
        "    for i in range(k):\n" ++
        "        for j in range(k):\n" ++
        "            acc += i ^ j\n" ++
        "    return acc\n" ++
        "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
        "out = base_linear(n) + quad_blowup(n)\n" ++
        "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
        "print(out)\n")
      let rScEm ← execClean #[melBin, "diagnose", "--scales", "50,800,2000",
        "--cmd", s!"{pyBin} {scaleEmergentPy} \{input}",
        "--profiler", "python", "--owned-prefix", "scale_emergent.py",
        "--reps", "1", "--json"] dirAbs.toString 60000
      let rScEmTxt ← execClean #[melBin, "diagnose", "--scales", "50,800,2000",
        "--cmd", s!"{pyBin} {scaleEmergentPy} \{input}",
        "--profiler", "python", "--owned-prefix", "scale_emergent.py",
        "--reps", "1"] dirAbs.toString 60000
      let scEmOk := rScEm.succeeded && rScEmTxt.succeeded &&
        rScEmTxt.stdout.contains "Emergent Hotspots [python] (N=50 -> N=2000):" &&
        rScEmTxt.stdout.contains "quad_blowup" &&
        match Lean.Json.parse rScEm.stdout with
        | .ok j =>
          match j.getObjVal? "scale_profile" with
          | .ok sp =>
            (sp.getObjValAs? Nat "n_min").toOption == some 50 &&
            (sp.getObjValAs? Nat "n_max").toOption == some 2000 &&
            (sp.getObjValAs? String "profiler").toOption == some "python" &&
            (match sp.getObjVal? "emergent_hotspots" with
             | .ok eh => eh.compress.contains "quad_blowup"
             | .error _ => false)
          | .error _ => false
        | .error _ => false
      check "CLI diagnose --scales --profiler (single-command JSON & text) detects emergent hotspots" scEmOk

      -- Scaling emergent hotspot profiling: multi-case suite (alert targeting, scale_profiles JSON & text, --profile-cases)
      let scaleSuitePy := (dirAbs / "scale_suite_bench.py").toString
      IO.FS.writeFile ⟨scaleSuitePy⟩ (
        "import os\n" ++
        "N = int(os.environ.get('MEL_TEST_N', '50'))\n" ++
        "def lin_work():\n" ++
        "    return sum(range(N * 50))\n" ++
        "def base_pad():\n" ++
        "    acc = 0\n" ++
        "    for i in range(40000):\n" ++
        "        acc += i\n" ++
        "    return acc\n" ++
        "def quad_work():\n" ++
        "    acc = base_pad()\n" ++
        "    for i in range(N):\n" ++
        "        for j in range(N):\n" ++
        "            acc += i ^ j\n" ++
        "    return acc\n" ++
        "def bench_cases(b):\n" ++
        "    b.case('case_lin', lin_work, iters=2, warmup=1)\n" ++
        "    b.case('case_quad', quad_work, iters=1, warmup=1)\n")
      -- Use a small python wrapper so `isPythonCommand` recognizes `cmdArgv[0]` directly as python.
      let scaleSuiteWrap := (dirAbs / "scale_suite_wrap.py").toString
      IO.FS.writeFile ⟨scaleSuiteWrap⟩ (
        "import os, sys, runpy\n" ++
        "os.environ['MEL_TEST_N'] = sys.argv[1]\n" ++
        "sys.argv = [sys.argv[2], sys.argv[3]] + sys.argv[4:]\n" ++
        "runpy.run_path(sys.argv[0], run_name='__main__')\n")
      let scaleSuiteCmd := s!"{pyBin} {scaleSuiteWrap} \{input} {pyAdapter} {scaleSuitePy}"
      let rScSuiteJson ← execClean #[melBin, "diagnose", "--suite", "--scales", "50,450,1200",
        "--cmd", scaleSuiteCmd, "--profiler", "python", "--profile-cases", "1",
        "--owned-prefix", "scale_suite_bench.py", "--reps", "1", "--json"] dirAbs.toString 60000
      let rScSuiteTxt ← execClean #[melBin, "diagnose", "--suite", "--scales", "50,450,1200",
        "--cmd", scaleSuiteCmd, "--profiler", "python", "--profile-cases", "1",
        "--owned-prefix", "scale_suite_bench.py", "--reps", "1"] dirAbs.toString 60000
      let scSuiteOk := rScSuiteJson.succeeded && rScSuiteTxt.succeeded &&
        rScSuiteTxt.stdout.contains "Emergent Hotspots [bench_cases[case_quad]] [python]" &&
        match Lean.Json.parse rScSuiteJson.stdout with
        | .ok j =>
          match j.getObjValAs? (Array Lean.Json) "scale_profiles" with
          | .ok arr =>
            arr.size == 1 &&
            (arr[0]!.getObjValAs? String "case_id").toOption == some "bench_cases[case_quad]" &&
            (arr[0]!.getObjValAs? Nat "n_min").toOption == some 50 &&
            (arr[0]!.getObjValAs? Nat "n_max").toOption == some 1200 &&
            (arr[0]!.compress).contains "quad_work"
          | .error _ => false
        | .error _ => false
      if !scSuiteOk then
        IO.eprintln s!"  scSuite fail: json={rScSuiteJson.exitCode}|{rScSuiteJson.stderr}|{rScSuiteJson.stdout}\n  txt={rScSuiteTxt.exitCode}|{rScSuiteTxt.stderr}|{rScSuiteTxt.stdout}"
      check "CLI diagnose --suite --scales --profiler --profile-cases (JSON scale_profiles & text alert targeting)" scSuiteOk

    -- 5e. Live JDK JFR --profile-event alloc/lock/wall & capturePairedProbeProfiles non-CPU (when JDK present)
    if let (some javaBin, some javacBin, some _) := (← findJdkTool none "java", ← findJdkTool none "javac", ← findJdkTool none "jfr") then
      let srcPath := (dirAbs / "MelEventJvmTest.java").toString
      IO.FS.writeFile ⟨srcPath⟩ (
        "public class MelEventJvmTest {\n" ++
        "    static volatile long sink;\n" ++
        "    static final Object LOCK = new Object();\n" ++
        "    static void allocBurst(int n) {\n" ++
        "        long s = 0;\n" ++
        "        for (int i = 0; i < n; i++) {\n" ++
        "            byte[] buf = new byte[16384];\n" ++
        "            buf[0] = (byte) i;\n" ++
        "            s += buf[0];\n" ++
        "        }\n" ++
        "        sink ^= s;\n" ++
        "    }\n" ++
        "    static void contendLock() throws Exception {\n" ++
        "        Thread t = new Thread(() -> {\n" ++
        "            synchronized (LOCK) {\n" ++
        "                try { Thread.sleep(40); } catch (InterruptedException ignored) {}\n" ++
        "            }\n" ++
        "        });\n" ++
        "        t.start();\n" ++
        "        Thread.sleep(5);\n" ++
        "        synchronized (LOCK) {\n" ++
        "            sink ^= 1;\n" ++
        "        }\n" ++
        "        t.join();\n" ++
        "    }\n" ++
        "    public static void main(String[] args) throws Exception {\n" ++
        "        if (args.length > 0 && args[0].equals(\"lock\")) {\n" ++
        "            for (int i = 0; i < 3; i++) contendLock();\n" ++
        "        } else {\n" ++
        "            int n = args.length > 1 ? Integer.parseInt(args[1]) : 4000;\n" ++
        "            allocBurst(n);\n" ++
        "        }\n" ++
        "        System.out.println(sink);\n" ++
        "    }\n" ++
        "}\n")
      let jc ← execClean #[javacBin, "-d", dirAbs.toString, srcPath] "" 30000
      if jc.succeeded then
        let ownJvm := makeOwnershipFn ["MelEventJvmTest."]
        let allocArgvB := #[javaBin, "-cp", dirAbs.toString, "MelEventJvmTest", "alloc", "5000"]
        let allocArgvC := #[javaBin, "-cp", dirAbs.toString, "MelEventJvmTest", "alloc", "1500"]
        let allocOk ← match ← captureLiveProfile allocArgvB
            ownJvm .jfr 30000 "" #[] none false extToolchainUnset (event := .alloc) with
          | .captured .jfr ir _ _ _ =>
            pure (totalSelfNs ir.cctNodes > 0 && ir.symbols.any (fun s => s.name == "MelEventJvmTest.allocBurst" && s.isOwned))
          | _ => pure false
        let lockOk ← match ← captureLiveProfile #[javaBin, "-cp", dirAbs.toString, "MelEventJvmTest", "lock"]
            ownJvm .jfr 30000 "" #[] none false extToolchainUnset (event := .lock) with
          | .captured .jfr ir _ _ _ =>
            pure (totalSelfNs ir.cctNodes > 0 && ir.symbols.any (fun s => s.name == "MelEventJvmTest.contendLock" && s.isOwned))
          | _ => pure false
        let wallRejOk ← match ← captureLiveProfile allocArgvB
            ownJvm .jfr 30000 "" #[] none false extToolchainUnset (event := .wall) with
          | .failed msg => pure (msg.contains "async-profiler")
          | _           => pure false
        let pairedAllocOk ← match ← Melpomene.Cli.capturePairedProbeProfiles
            .jfr 1 30000 0 "base" "cand"
            allocArgvB "" #[] extToolchainUnset ownJvm
            allocArgvC "" #[] extToolchainUnset ownJvm
            false false none none [] [] none none .alloc with
          | .ok ("jfr", _, some (diffs, _)) =>
            pure (diffs.any fun e => e.symbol == "MelEventJvmTest.allocBurst")
          | _ => pure false
        check "live JDK JFR supports --profile-event alloc & lock, paired probe alloc diff, & wall rejection"
          (allocOk && lockOk && wallRejOk && pairedAllocOk)

    -- 6. Binary-search window filtering, xctrace coalescing, Python per-iter READY/DONE, & probe --profile-cases
    let mut bigEpochRaw : Array (Int × Int) := Array.emptyWithCapacity 500
    let mut bigOffRaw : Array OffsetWindow := Array.emptyWithCapacity 500
    for i in 0...<500 do
      let s : Int := Int.ofNat (i * 2000)
      bigEpochRaw := bigEpochRaw.push (s, s + 1000)
      bigOffRaw := bigOffRaw.push { startNs := i * 2000, endNs := i * 2000 + 1000 }
    let normBigEp := normalizeEpochWindows bigEpochRaw
    let normBigOff := normalizeOffsetWindows bigOffRaw
    let mut binMatchOk := normBigEp.size == 500 && normBigOff.size == 500
    for probeT in #[(-1 : Int), 0, 500, 1000, 1001, 1999, 2000, 500000, 500999, 501500, 999000, 999500] do
      if inSortedEpochWindows probeT normBigEp != inEpochWindows probeT normBigEp then
        binMatchOk := false
    for probeO in #[0, 500, 1000, 1001, 1999, 2000, 500500, 501500, 999000, 999999] do
      if inSortedOffsetWindows probeO normBigOff != inOffsetWindows probeO normBigOff then
        binMatchOk := false
    let ovBig := intervalOverlapEpochWindows 500 5500 normBigEp
    -- Overlaps: [500,1000]=500, [2000,3000]=1000, [4000,5000]=1000 => 2500
    -- Edge cases: empty, singleton, negative epochs, zero-width, inverted query, exact boundary touches
    let negEp := normalizeEpochWindows #[(-5000, -3000), (-1000, -1000), (100, 200)]
    let edgeBinOk :=
      !inSortedEpochWindows 0 #[] &&
      !inSortedOffsetWindows 0 #[] &&
      intervalOverlapEpochWindows 0 100 #[] == 0 &&
      intervalOverlapEpochWindows 500 500 normBigEp == 0 &&
      intervalOverlapEpochWindows 600 500 normBigEp == 0 &&
      inSortedEpochWindows (-4000) negEp &&
      inSortedEpochWindows (-1000) negEp &&
      !inSortedEpochWindows (-2000) negEp &&
      intervalOverlapEpochWindows (-6000) (-2000) negEp == 2000 &&
      intervalOverlapEpochWindows (-3000) (-1000) negEp == 0 &&
      intervalOverlapEpochWindows 200 500 negEp == 0
    check "binary-search inSortedEpochWindows/inSortedOffsetWindows/intervalOverlapEpochWindows match linear scan & edge cases"
      (binMatchOk && ovBig == 2500 && edgeBinOk)

    -- xctrace window coalescing bridges <1ms gaps and caps spans at maxWindows in O(W log W) while preserving superset coverage
    let mut manySpans : Array OffsetWindow := Array.emptyWithCapacity 2000
    for i in 0...<2000 do
      -- 2ms apart (>1ms gap) so pass 2 cap (32) must merge smallest gaps
      manySpans := manySpans.push { startNs := i * 3_000_000, endNs := i * 3_000_000 + 1_000_000 }
    let (cappedSpans, bridged1) := coalesceOffsetWindowsForXctrace manySpans 1_000_000 32
    let mut supersetOk := bridged1 && cappedSpans.size == 32
    for i in 0...<2000 do
      let mid := i * 3_000_000 + 500_000
      if !inSortedOffsetWindows mid cappedSpans then supersetOk := false
    let subMsRaw : Array OffsetWindow := #[
      { startNs := 0, endNs := 500_000 },
      { startNs := 800_000, endNs := 1_500_000 },       -- 300us gap < 1ms -> merged
      { startNs := 2_500_000, endNs := 3_000_000 }      -- exact 1ms gap == minGapNs -> kept separate
    ]
    let (subMsCoalesced, bridged2) := coalesceOffsetWindowsForXctrace subMsRaw 1_000_000 32
    let (emptyCoal, emptyBridged) := coalesceOffsetWindowsForXctrace #[] 1_000_000 32
    let (singleCoal, singleBridged) := coalesceOffsetWindowsForXctrace #[{ startNs := 10, endNs := 20 }] 1_000_000 32
    let (capZeroCoal, capZeroBridged) := coalesceOffsetWindowsForXctrace subMsRaw 0 0
    let (noBridgeCoal, noBridgeFlag) := coalesceOffsetWindowsForXctrace #[{ startNs := 0, endNs := 10 }, { startNs := 20, endNs := 30 }] 0 32
    check "coalesceOffsetWindowsForXctrace O(W log W) bridges sub-1ms gaps, caps at max 1 maxWindows, and handles edge cases"
      (supersetOk && bridged2 && subMsCoalesced.size == 2 &&
       subMsCoalesced[0]! == { startNs := 0, endNs := 1_500_000 } &&
       subMsCoalesced[1]! == { startNs := 2_500_000, endNs := 3_000_000 } &&
       emptyCoal.isEmpty && !emptyBridged &&
       singleCoal.size == 1 && !singleBridged &&
       capZeroCoal.size == 1 && capZeroBridged &&
       noBridgeCoal.size == 2 && !noBridgeFlag)

    -- rankProbeCasesForProfiling: largest |deltaBps| first, tie-break by slower max(base,cand), then id
    let mkCaseRep (id : String) (b c : Nat) (d : Int) : SuiteCaseReport := {
      id, group := "g", iters := 1, basePerIterNs := b, candPerIterNs := c, deltaBps := d, factor := 1.0
    }
    let rankedProbe := Melpomene.Cli.rankProbeCasesForProfiling #[
      mkCaseRep "steady_fast" 100 100 0,
      mkCaseRep "regressed" 1000 1200 2000,
      mkCaseRep "improved_big" 1000 700 (-3000),
      mkCaseRep "tie_b" 500 600 2000,
      mkCaseRep "tie_a" 500 600 2000,
      mkCaseRep "steady_slow" 5000 5000 0
    ]
    let rankedIds := rankedProbe.map (·.id)
    check "rankProbeCasesForProfiling sorts by |deltaBps| desc, max(base,cand) desc, then id asc"
      (rankedIds == #["improved_big", "regressed", "tie_a", "tie_b", "steady_slow", "steady_fast"])

    -- CLI conflict guards and end-to-end live `probe --profile-cases` + repeatable Python ITIMER_PROF READY/DONE
    if let some pyBin ← findInEnvPath "python3" "" #[] extToolchainUnset then
      let rZero ← execClean #[melBin, "probe", "--profile-cases", "0"] "" 15000
      let rNone ← execClean #[melBin, "probe", "--profile-cases", "2", "--profiler", "none"] "" 15000
      let rList ← execClean #[melBin, "probe", "--profile-cases", "2", "--list"] "" 15000
      let rOff  ← execClean #[melBin, "probe", "--profile-base", "a.folded", "--profile-cand", "b.folded", "--profile-cases", "2"] "" 15000
      let rNonSuite ← execClean #[melBin, "probe", "--cmd-base", s!"{pyBin} -c pass", "--cmd-cand", s!"{pyBin} -c pass", "--profile-cases", "2"] "" 15000
      check "probe --profile-cases enforces CLI validation and conflict guards"
        (!rZero.succeeded && rZero.stderr.contains "at least 1" &&
         !rNone.succeeded && rNone.stderr.contains "--profiler none" &&
         !rList.succeeded && rList.stderr.contains "--list" &&
         !rOff.succeeded && rOff.stderr.contains "--profile-cases" &&
         !rNonSuite.succeeded && rNonSuite.stderr.contains "requires a suite benchmark")

      IO.FS.withTempDir fun tmpDir => do
        let dirAbs ← IO.FS.realPath tmpDir
        let adapterPath ← IO.FS.realPath ⟨"adapters/python/mel_suite.py"⟩
        let writeParitySafe (fileName : String) (hotA hotB hotC : Nat) : IO String := do
          let p := (dirAbs / fileName).toString
          IO.FS.writeFile ⟨p⟩ (
            "import sys\n" ++
            s!"sys.path.insert(0, {repr adapterPath.parent.get!.toString})\n" ++
            "from mel_suite import RunOut, RuntimeOpts, run_with\n" ++
            "def untimed_setup_burn():\n" ++
            "    s = 0\n" ++
            "    for i in range(60000):\n" ++
            "        s += (i * 3) & 7\n" ++
            "    return s\n" ++
            "def work_case_a(n):\n" ++
            "    s = 0\n" ++
            "    for i in range(n):\n" ++
            "        s += (i * 5) & 15\n" ++
            "    return s\n" ++
            "def work_case_b(n):\n" ++
            "    s = 0\n" ++
            "    for i in range(n):\n" ++
            "        s += (i * 7) & 15\n" ++
            "    return s\n" ++
            "def work_case_c(n):\n" ++
            "    s = 0\n" ++
            "    for i in range(n):\n" ++
            "        s += (i * 11) & 15\n" ++
            "    return s\n" ++
            "def setup(init, suite):\n" ++
            "    suite.set_runtime(RuntimeOpts(jit=False, min_warm_iters=1, min_warm_ms=1))\n" ++
            s!"    suite.case_timed('case_a', lambda ctx: ctx.measure_each(lambda _: untimed_setup_burn(), lambda _: RunOut(parity='a' if work_case_a({hotA}) >= 0 else 'x')), iters=8, warmup_iters=0, rounds=1)\n" ++
            s!"    suite.case_timed('case_b', lambda ctx: ctx.measure_scoped(lambda _, t: (untimed_setup_burn(), t.time(lambda: RunOut(parity='b' if work_case_b({hotB}) >= 0 else 'x')))[1]), iters=8, warmup_iters=0, rounds=1)\n" ++
            s!"    suite.case_timed('case_c', lambda ctx: ctx.measure(lambda _: RunOut(parity='c' if work_case_c({hotC}) >= 0 else 'x')), iters=8, warmup_iters=0, rounds=1)\n" ++
            "if __name__ == '__main__':\n" ++
            "    run_with(setup)\n")
          return p
        let basePy2 ← writeParitySafe "suite_base.py" 25000 25000 25000
        let candPy2 ← writeParitySafe "suite_cand.py" 120000 100000 25000
        let probeJsonRes ← execClean #[
          melBin, "probe", "--suite", "--reps", "1",
          "--cmd-base", s!"{pyBin} {basePy2}",
          "--cmd-cand", s!"{pyBin} {candPy2}",
          "--profiler", "python", "--profile-cases", "2",
          "--owned-prefix", dirAbs.toString, "--json"
        ] "" 60000
        let probeJsonOk :=
          probeJsonRes.succeeded &&
          match Lean.Json.parse probeJsonRes.stdout with
          | .ok j =>
            let modeOk := (j.getObjValAs? String "profile_mode").toOption == some "per_case"
            let cps := match j.getObjVal? "case_profiles" with | .ok (.arr xs) => xs | _ => #[]
            let ids := cps.filterMap fun c => (c.getObjValAs? String "id").toOption
            let diffsOk := cps.all fun c =>
              let profOk := (c.getObjValAs? String "profiler").toOption == some "python"
              let ds := match c.getObjVal? "diffs" with | .ok (.arr xs) => xs | _ => #[]
              let syms := ds.filterMap fun d => (d.getObjValAs? String "symbol").toOption
              let cid := (c.getObjValAs? String "id").toOption.getD ""
              let expectedWork := if cid == "case_a" then "work_case_a" else "work_case_b"
              let hasExpected := syms.any (·.contains expectedWork)
              let noSetupLeak := !syms.any (·.contains "untimed_setup_burn")
              profOk && !ds.isEmpty && hasExpected && noSetupLeak
            -- Both case_a and case_b changed drastically (>3x) while case_c stayed flat -> top-2 must be {case_a, case_b}
            modeOk && cps.size == 2 && diffsOk && ids.contains "case_a" && ids.contains "case_b" && !ids.contains "case_c"
          | .error _ => false
        check "probe --profile-cases 2 captures isolated per-case McKenney diffs (with work_case_* and zero untimed_setup_burn)"
          probeJsonOk

        -- N > activeCases clamps cleanly, and unavailable event (wall on Python under auto) omits profile_mode & profile_event
        let probeClampRes ← execClean #[
          melBin, "probe", "--suite", "--reps", "1",
          "--cmd-base", s!"{pyBin} {basePy2}",
          "--cmd-cand", s!"{pyBin} {candPy2}",
          "--profiler", "python", "--profile-cases", "10",
          "--owned-prefix", dirAbs.toString, "--json"
        ] "" 60000
        let clampOk := probeClampRes.succeeded && match Lean.Json.parse probeClampRes.stdout with
          | .ok j =>
            let cps := match j.getObjVal? "case_profiles" with | .ok (.arr xs) => xs | _ => #[]
            cps.size == 3
          | .error _ => false
        let probeWallUnavail ← execClean #[
          melBin, "probe", "--suite", "--reps", "1",
          "--cmd-base", s!"{pyBin} {basePy2}",
          "--cmd-cand", s!"{pyBin} {candPy2}",
          "--profiler", "auto", "--profile-event", "lock", "--profile-cases", "2", "--json"
        ] "" 60000
        let unavailJsonOk := probeWallUnavail.succeeded && match Lean.Json.parse probeWallUnavail.stdout with
          | .ok j =>
            (j.getObjValAs? String "profiler").toOption == some "none" &&
            !(j.getObjVal? "profile_mode").isOk &&
            !(j.getObjVal? "profile_event").isOk &&
            (j.getObjValAs? String "profile_note").isOk
          | .error _ => false
        check "probe --profile-cases clamps N > activeCases and omits profile_mode/profile_event when profiler degrades to none"
          (clampOk && unavailJsonOk)

        -- Also verify text mode renders Per-Case McKenney Diffs and Python ITIMER_PROF handles 2500 rapid READY/DONE windows
        let probeTxtRes ← execClean #[
          melBin, "probe", "--suite", "--reps", "1",
          "--cmd-base", s!"{pyBin} {basePy2}",
          "--cmd-cand", s!"{pyBin} {candPy2}",
          "--profiler", "python", "--profile-cases", "1",
          "--owned-prefix", dirAbs.toString
        ] "" 60000
        check "probe --profile-cases text output renders Per-Case McKenney Diffs section"
          (probeTxtRes.succeeded && probeTxtRes.stdout.contains "Per-Case McKenney Diffs (top 1 largest |Δ|):")

        let stormPy := (dirAbs / "timing_storm.py").toString
        IO.FS.writeFile ⟨stormPy⟩ (
          "import os\n" ++
          "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
          "def hot_work():\n" ++
          "    s = 0\n" ++
          "    for i in range(600):\n" ++
          "        s += i * 3\n" ++
          "    return s\n" ++
          "total = 0\n" ++
          "for _ in range(2500):\n" ++
          "    if fd >= 3: os.write(fd, b'READY\\n')\n" ++
          "    total += hot_work()\n" ++
          "    if fd >= 3: os.write(fd, b'DONE\\n')\n" ++
          "print(total)\n")
        -- 2500 * 11 bytes = 27.5 KiB (> 16 KiB macOS pipe capacity) must never deadlock in ITIMER_PROF
        -- and must produce unbiased non-zero calibrated CPU cost on hot_work.
        let stormOwn := makeOwnershipFn [dirAbs.toString]
        let stormRes ← captureLiveProfile #[pyBin, stormPy] stormOwn .python 30000 "" #[] (some .pyItimer) true extToolchainUnset
        let stormOk := match stormRes with
          | .captured .python ir _ (some .pyItimer) true =>
            let tot := totalSelfNs ir.cctNodes
            let hasHot := ir.symbols.any fun s => s.name == "hot_work" && s.isOwned
            tot >= 5_000_000 && hasHot
          | _ => false
        check "Python ITIMER_PROF handles 2500 repeatable [READY, DONE] pairs (>16 KiB pipe buffer) with unbiased CPU calibration"
          stormOk

    -- async-profiler JFR native library frame normalization, DSO hints, defaultSymbolIsOwned safety, & Java .so package preservation
    let asprofMixedJfr :=
      "{\"recording\":{\"events\":[" ++
      "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.500Z\",\"stackTrace\":{\"frames\":[" ++
        "{\"type\":\"C++\",\"method\":{\"type\":{\"name\":\"libroche_core_ffi.dylib\"},\"name\":\"__RNvNtNtCs3G3pzDmZEDc_10roche_core7ranking2ep18solve_ep_component\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"com/acme/Bridge\"},\"name\":\"nativeCall\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"com.so.Bridge\"},\"name\":\"keepDotSoPkg\"},\"lineNumber\":0}" ++
      "]}}}," ++
      "{\"type\":\"jdk.ExecutionSample\",\"values\":{\"startTime\":\"2026-12-30T10:00:00.510Z\",\"stackTrace\":{\"frames\":[" ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"libroche_core_ffi.so.1\"},\"name\":\"roche_core::ranking::ep::extract\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"librocksdbjni.jnilib\"},\"name\":\"rocksdb::Get\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"libjvm.dylib\"},\"name\":\"WorkerThread::run\"},\"lineNumber\":0}," ++
        "{\"type\":\"C++\",\"method\":{\"type\":{\"name\":\"libjvm.dylib\"},\"name\":\"\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"libsystem_kernel.dylib\"},\"name\":\"mach_msg2_trap\"},\"lineNumber\":0}," ++
        "{\"type\":\"Kernel\",\"method\":{\"type\":{\"name\":\"kmod.so\"},\"name\":\"do_syscall_64\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"libfoo.so\"},\"name\":\"unknown\"},\"lineNumber\":0}," ++
        "{\"type\":\"Native\",\"method\":{\"type\":{\"name\":\"\"},\"name\":\"unknown\"},\"lineNumber\":0}" ++
      "]}}}" ++
      "]}}"
    let hasDemangler := (← findDemangler).isSome
    let mixedOwn := makeOwnershipFn ["com.acme.", "com.so.", "roche_core::"]
    let asprofNatOk ← match Lean.Json.parse asprofMixedJfr with
      | .error _ => pure false
      | .ok root =>
        let explicitOk ← match importJfrJsonValueWithMetaAndDsos root 1000000 mixedOwn none .cpu with
          | .ok (ir0, _, dsoHints) =>
            let ir ← demangleProfileIRWithHints ir0 mixedOwn (some dsoHints)
            let hasDemangledOwned :=
              if hasDemangler then
                ir.symbols.any fun s => s.name == "roche_core::ranking::ep::solve_ep_component" && s.isOwned
              else
                ir.symbols.any fun s => s.name.startsWith "__RNv"
            let hasSoOwned := ir.symbols.any fun s =>
              s.name == "roche_core::ranking::ep::extract" && s.isOwned
            let hasJnilibStripped := ir.symbols.any fun s =>
              s.name == "rocksdb::Get" && !s.isOwned
            let hasJavaNativeBridge := ir.symbols.any fun s =>
              s.name == "com.acme.Bridge.nativeCall" && s.isOwned
            let keptDotSoPkg := ir.symbols.any fun s =>
              s.name == "com.so.Bridge.keepDotSoPkg" && s.isOwned
            let hasNormUnknown := ir.symbols.any fun s =>
              s.name == "[unknown]" && !s.isOwned
            let noRawUnknown := !ir.symbols.any (·.name == "unknown")
            let noLibPrefix := !ir.symbols.any fun s =>
              s.name.contains "libroche_core_ffi.dylib." || s.name.contains "libroche_core_ffi.so.1." ||
              s.name.contains "librocksdbjni.jnilib."
            pure (hasDemangledOwned && hasSoOwned && hasJnilibStripped && hasJavaNativeBridge &&
                  keptDotSoPkg && hasNormUnknown && noRawUnknown && noLibPrefix)
          | .error _ => pure false
        -- Default ownership must exclude libjvm (named & empty-method)/libsystem/Kernel/[unknown]
        -- via DSO hints while keeping app classes and user source files like src/libzip.c / src/libnet.rs
        let defaultOk ← match importJfrJsonValueWithMetaAndDsos root 1000000 defaultSymbolIsOwned none .cpu with
          | .ok (irDef0, _, dsoHintsDef) =>
            let irDef ← demangleProfileIRWithHints irDef0 defaultSymbolIsOwned (some dsoHintsDef)
            let jvmExt := irDef.symbols.any fun s => s.name == "WorkerThread::run" && !s.isOwned
            let jvmEmptyExt := irDef.symbols.any fun s => s.name == "libjvm.dylib" && !s.isOwned
            let sysExt := irDef.symbols.any fun s => s.name == "mach_msg2_trap" && !s.isOwned
            let kernExt := irDef.symbols.any fun s => s.name == "do_syscall_64" && !s.isOwned
            let unkExt := irDef.symbols.any fun s => s.name == "[unknown]" && !s.isOwned
            let appOwned := irDef.symbols.any fun s => s.name == "com.so.Bridge.keepDotSoPkg" && s.isOwned
            let srcFilesOwned :=
              defaultSymbolIsOwned "decompress" (some "src/libzip.c") &&
              defaultSymbolIsOwned "connect" (some "src/libnet.rs") &&
              defaultSymbolIsOwned "dispatch_msg" (some "libdispatch.py") &&
              !defaultSymbolIsOwned "inflate" (some "libzip.dylib")
            pure (jvmExt && jvmEmptyExt && sysExt && kernExt && unkExt && appOwned && srcFilesOwned)
          | .error _ => pure false
        pure (explicitOk && defaultOk)
    check "importJfrJson strips native libs with DSO hints for demangling & default ownership while preserving Java .so packages"
      asprofNatOk

private def testBatch1 : IO Unit := do
  IO.println "\n=== Batch 1: Warm Build Stamps, Per-Bench Objectives/Memory Floor & Asymmetric Flag/Env A/B ==="
  let melBin := ".lake/build/bin/mel"
  if !(← isExecutable melBin) then
    throw <| IO.userError s!"expected executable '{melBin}' (build 'mel' before running 'lake test')"
  let some pyBin ← findInPath "python3" | return
  let pyAdapter ← adapterPath "python/mel_suite.py"

  -- 1. Unit tests: applyMemoryGate with memFloorBytes floor
  let mib : Nat := 1048576
  let memFloorUnitOk :=
    -- +67% (> 25%) but only +4 MiB (<= 16 MiB floor) -> preserved
    applyMemoryGate .dominantWin (6 * mib) (10 * mib) 2500 (16 * mib) == .dominantWin &&
    applyMemoryGate .equivalent (6 * mib) (10 * mib) 2500 (16 * mib) == .equivalent &&
    applyMemoryGate (.inconclusive "underpowered") (6 * mib) (10 * mib) 2500 (16 * mib) == .inconclusive "underpowered" &&
    -- Exact boundary (+16 MiB == 16 MiB floor) -> preserved; +1 byte -> memRegression
    applyMemoryGate .dominantWin (10 * mib) (26 * mib) 2500 (16 * mib) == .dominantWin &&
    (match applyMemoryGate .dominantWin (10 * mib) (26 * mib + 1) 2500 (16 * mib) with
     | .memRegression _ => true | _ => false) &&
    -- Exceeds both pct (> 25%) and floor (> 16 MiB) -> promoted to memRegression
    applyMemoryGate .dominantWin (6 * mib) (23 * mib) 2500 (16 * mib) == .memRegression (relDeltaBps (6 * mib) (23 * mib)) &&
    -- Pure absolute cap via maxMemRegBps = 0 + floor = 16 MiB
    applyMemoryGate .equivalent (100 * mib) (116 * mib) 0 (16 * mib) == .equivalent &&
    (match applyMemoryGate .equivalent (100 * mib) (117 * mib) 0 (16 * mib) with
     | .memRegression _ => true | _ => false) &&
    -- Higher-priority verdicts always preserved
    applyMemoryGate .regression (6 * mib) (30 * mib) 2500 (16 * mib) == .regression &&
    applyMemoryGate .parityMismatch (6 * mib) (30 * mib) 2500 (16 * mib) == .parityMismatch &&
    applyMemoryGate (.verifyFailed "t") (6 * mib) (30 * mib) 2500 (16 * mib) == .verifyFailed "t"
  check "applyMemoryGate enforces memFloorBytes floor alongside maxMemRegBps while preserving higher-priority verdicts"
    memFloorUnitOk

  -- 2. Config parsing & validation: per-benchmark objectives, memory_floor_mb, and structured [runtimes.<name>]
  let cfgToml :=
    "[vars]\n" ++
    "extra_dir = \"{repo_root}/dir with space\"\n" ++
    "[runtimes]\n" ++
    "plain = \"python3\"\n" ++
    "[runtimes.py_opt]\n" ++
    "exe = \"" ++ pyBin ++ "\"\n" ++
    "args = [\"-O\", \"{extra_dir}\"]\n" ++
    "env = { MODE = \"${MEL_TEST_RT_MODE:-fast}\", DATA = \"{repo_root}/d\" }\n" ++
    "jit = false\n" ++
    "[runtimes.java_zgc]\n" ++
    "exe = \"/opt/jdk/bin/java\"\n" ++
    "args = \"-XX:+UseZGC -Xmx1g\"\n" ++
    "jit = true\n" ++
    "[objectives]\n" ++
    "rope_percent = 1.0\n" ++
    "max_regression_percent = 2.0\n" ++
    "layout_floor_percent = 3.0\n" ++
    "max_memory_regression_pct = 25.0\n" ++
    "memory_floor_mb = 16\n" ++
    "[[benchmarks]]\n" ++
    "id = \"tight\"\n" ++
    "command = \"{runtime} run.py\"\n" ++
    "runtimes = [\"py_opt\"]\n" ++
    "rope_percent = 0.5\n" ++
    "max_regression_percent = 1.5\n" ++
    "layout_floor_percent = 0.0\n" ++
    "max_memory_regression_pct = 10.0\n" ++
    "memory_floor_mb = 0.5\n" ++
    "[[benchmarks]]\n" ++
    "id = \"jvm_b\"\n" ++
    "command = \"{runtime} Main\"\n" ++
    "runtimes = [\"java_zgc\"]\n"
  let cfgOk ← match ← parseTomlString cfgToml "batch1.toml" with
    | .error e => IO.eprintln s!"  batch1 parse err: {e}"; pure false
    | .ok rawCfg =>
      match ← rawCfg.expandPlaceholders "/tmp/my repo" "batch1.toml" (fun _ => pure none) with
      | .error e => IO.eprintln s!"  batch1 expand err: {e}"; pure false
      | .ok cfg =>
        let bTight? := cfg.benchmarks.find? (·.id == "tight")
        let bJvm? := cfg.benchmarks.find? (·.id == "jvm_b")
        let rtPy? := cfg.lookupCmdRuntime "py_opt"
        let rtJava? := cfg.lookupCmdRuntime "java_zgc"
        let objOk :=
          cfg.memFloorBytes == 16 * mib &&
          cfg.effectiveRopeBps bTight? none == 50 &&
          cfg.effectiveRopeBps bTight? (some 250) == 250 &&
          cfg.effectiveRopeBps bJvm? none == 100 &&
          cfg.effectiveRegBps bTight? none == 150 &&
          cfg.effectiveRegBps bJvm? none == 200 &&
          cfg.effectiveLayoutFloorBps bTight? none == 0 &&
          cfg.effectiveMaxMemRegBps bTight? none == 1000 &&
          cfg.effectiveMaxMemRegBps bJvm? none == 2500 &&
          cfg.effectiveMemFloorBytes bTight? none == 524288 &&
          cfg.effectiveMemFloorBytes bJvm? none == 16 * mib
        let rtOk :=
          (match rtPy? with
           | some s =>
             s.exe == pyBin &&
             s.args == ["-O", "/tmp/my repo/dir with space"] &&
             s.env == [("MODE", "fast"), ("DATA", "/tmp/my repo/d")] &&
             s.jit == some false
           | none => false) &&
          (match rtJava? with
           | some s => s.exe == "/opt/jdk/bin/java" && s.args == ["-XX:+UseZGC", "-Xmx1g"] && s.jit == some true
           | none => false) &&
          (match bJvm? with | some b => benchUsesJava cfg b | none => false) &&
          (match bTight? with | some b => benchUsesPython cfg b | none => false)
        pure (objOk && rtOk)
  let doctorWrapCfg ← parseTomlString (
    "[runtimes.env_java]\nexe = \"/usr/bin/env\"\nargs = [\"java\", \"-Xmx1g\"]\n" ++
    "[[benchmarks]]\nid = \"j\"\ncommand = \"{runtime} -cp app.jar Main\"\nruntimes = [\"env_java\"]\n") "doc.toml"
  let doctorWrapOk := match doctorWrapCfg with
    | .ok c => match c.benchmarks.head? with | some b => benchUsesJava c b | none => false
    | .error _ => false
  check "Config parses per-benchmark objectives, memory_floor_mb, and structured command [runtimes.<name>] (and Doctor recognizes them)"
    (cfgOk && doctorWrapOk)

  let badTomls : List String := [
    "[objectives]\nmemory_floor_mb = -1\n",
    "[objectives]\nmemory_floor_mb = \"16\"\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"echo\"\nmemory_floor_mb = -0.5\n",
    "[[benchmarks]]\nid = \"b\"\ncommand = \"echo\"\nmax_regression_percent = -1\n",
    "[runtimes.both]\npython = \"3.14\"\nexe = \"python3\"\n",
    "[runtimes.neither]\njit = true\n",
    "[runtimes.bad_uv]\nexe = \"uv:3.14\"\n",
    "[runtimes.bad_env]\nexe = \"python3\"\nenv = { MEL_SUITE_WORKER = \"0\" }\n",
    "[runtimes.bad_args]\nexe = \"python3\"\nargs = 123\n"
  ]
  let mut badAllRejected := true
  for bt in badTomls do
    if (← parseTomlString bt "bad.toml").isOk then
      IO.eprintln s!"  expected error for:\n{bt}"
      badAllRejected := false
  let embedErr ← resolveTemplateArgvSpecWithUvIO "--bin={runtime} foo" [] none false (some "r") true
    [] [] [("r", { exe := pyBin, args := ["-O"] })]
  check "Config rejects invalid memory_floor_mb / [runtimes.<name>] schemas and embedded {runtime} with non-empty args"
    (badAllRejected && !embedErr.isOk)

  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    let runGitB (args : Array String) (cwd : String) : IO Unit := do
      let r ← execTimed (#["git", "-c", "user.email=t@example.com", "-c", "user.name=Test",
                           "-c", "commit.gpgsign=false"] ++ args) cwd 15000
      if !r.succeeded then throw <| IO.userError s!"git {args} failed: {r.errSummary}"

    -- 3. Warm worktree build-stamp caching & --force-build
    let warmRepo := dir / "warm_stamp_repo"
    IO.FS.createDirAll warmRepo
    runGitB #["init", "-q"] warmRepo.toString
    let buildLog := (dir / "warm_build_log.txt").toString
    let failToggle := (dir / "warm_build_fail.flag").toString
    IO.FS.writeFile (warmRepo / ".gitignore") "build_out/\n"
    IO.FS.writeFile (warmRepo / "shared_cfg.txt") "cfg_v1\n"
    IO.FS.writeFile (warmRepo / "build.py") (
      "import os, sys, stat\n" ++
      "target = sys.argv[1]\n" ++
      "log_path = sys.argv[2]\n" ++
      "fail_flag = sys.argv[3]\n" ++
      "with open(log_path, 'a') as f:\n" ++
      "    f.write(f'{target}:{os.path.realpath(os.getcwd())}\\n')\n" ++
      "if os.path.exists(fail_flag):\n" ++
      "    sys.exit(2)\n" ++
      "os.makedirs('build_out', exist_ok=True)\n" ++
      "out = f'build_out/{target}.sh'\n" ++
      "with open(out, 'w') as f:\n" ++
      "    f.write('#!/bin/sh\\necho ok_' + target + '\\n')\n" ++
      "os.chmod(out, os.stat(out).st_mode | stat.S_IXUSR)\n")
    let warmCfg := (warmRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨warmCfg⟩ (
      "build_cmd = false\n" ++
      "warm_worktrees = true\n" ++
      "share_paths = [\"shared_cfg.txt\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b1\"\n" ++
      "command = \"./build_out/b1.sh\"\n" ++
      "build_cmd = \"" ++ pyBin ++ " build.py b1 " ++ buildLog ++ " " ++ failToggle ++ "\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b2\"\n" ++
      "command = \"./build_out/b2.sh\"\n" ++
      "build_cmd = \"" ++ pyBin ++ " build.py b2 " ++ buildLog ++ " " ++ failToggle ++ "\"\n")
    runGitB #["add", ".gitignore", "build.py", "melpomene.toml"] warmRepo.toString
    runGitB #["commit", "-q", "-m", "v1"] warmRepo.toString
    runGitB #["tag", "v1"] warmRepo.toString
    IO.FS.writeFile (warmRepo / "note.txt") "v2\n"
    runGitB #["add", "note.txt"] warmRepo.toString
    runGitB #["commit", "-q", "-m", "v2"] warmRepo.toString
    runGitB #["tag", "v2"] warmRepo.toString

    let countBuilds (exactLine : String) : IO Nat := do
      if !(← System.FilePath.pathExists ⟨buildLog⟩) then return 0
      let txt ← IO.FS.readFile ⟨buildLog⟩
      return (txt.splitOn "\n").foldl (fun acc ln => if ln == exactLine then acc + 1 else acc) 0
    let baseSlotPath := (worktreesDir warmRepo.toString / "base").toString
    let candSlotPath := (worktreesDir warmRepo.toString / "cand").toString
    let warmRootPath := warmRepo.toString

    -- 3a. Run 1 builds base + WORKTREE; Run 2 skips base (stamp hit) while rebuilding WORKTREE
    let rW1 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base1 ← countBuilds s!"b1:{baseSlotPath}"
    let b1Live1 ← countBuilds s!"b1:{warmRootPath}"
    let rW2 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base2 ← countBuilds s!"b1:{baseSlotPath}"
    let b1Live2 ← countBuilds s!"b1:{warmRootPath}"
    let warmHitOk := rW1.succeeded && rW2.succeeded && b1Base1 == 1 && b1Live1 == 1 && b1Base2 == 1 && b1Live2 == 2

    -- 3b. --force-build bypasses stamp hit
    let rWForce ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--force-build", "--json"] "" 30000
    let b1Base3 ← countBuilds s!"b1:{baseSlotPath}"
    let forceBuildOk := rWForce.succeeded && b1Base3 == 2

    -- 3c. Deleting expected executable in base slot auto-invalidates cache
    IO.FS.removeFile (System.FilePath.mk baseSlotPath / "build_out" / "b1.sh")
    let rWDel ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base4 ← countBuilds s!"b1:{baseSlotPath}"
    let delInvalidateOk := rWDel.succeeded && b1Base4 == 3

    -- 3d. Editing share_paths content auto-invalidates cache (and A -> B -> A revert ALSO rebuilds!)
    IO.FS.writeFile (warmRepo / "shared_cfg.txt") "cfg_v2_changed\n"
    let rWSh1 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base5 ← countBuilds s!"b1:{baseSlotPath}"
    let rWSh2 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base6 ← countBuilds s!"b1:{baseSlotPath}"
    -- Revert back to v1 (A -> B -> A): must NOT hit stale v1 stamp!
    IO.FS.writeFile (warmRepo / "shared_cfg.txt") "cfg_v1\n"
    let rWShRev ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1BaseRev ← countBuilds s!"b1:{baseSlotPath}"
    -- Ambient CFLAGS A -> B -> A must also rebuild on both transitions (no poisoning)
    let rWCflags1 ← execTimed #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000 #[("CFLAGS", "-O0")]
    let b1BaseCf1 ← countBuilds s!"b1:{baseSlotPath}"
    let rWCflags2 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1BaseCf2 ← countBuilds s!"b1:{baseSlotPath}"
    -- --no-share-caches on -> off -> on (A -> B -> A) must also rebuild on both transitions
    let rWNoSh ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--no-share-caches", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1BaseNoSh1 ← countBuilds s!"b1:{baseSlotPath}"
    let rWReSh ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1BaseNoSh2 ← countBuilds s!"b1:{baseSlotPath}"
    let shareInvalidateOk := rWSh1.succeeded && rWSh2.succeeded && rWShRev.succeeded &&
      rWCflags1.succeeded && rWCflags2.succeeded && rWNoSh.succeeded && rWReSh.succeeded &&
      b1Base5 == 4 && b1Base6 == 4 && b1BaseRev == 5 && b1BaseCf1 == 6 && b1BaseCf2 == 7 &&
      b1BaseNoSh1 == 8 && b1BaseNoSh2 == 9

    -- 3e. Multi-task accumulation in same warm slot: building b2 keeps b1's stamp, so --all has 0 base rebuilds
    let rWb2 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b2", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b2Base1 ← countBuilds s!"b2:{baseSlotPath}"
    let rWall ← execClean #[melBin, "probe", "--config", warmCfg, "--all", "--base", "v1", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base7 ← countBuilds s!"b1:{baseSlotPath}"
    let b2Base2 ← countBuilds s!"b2:{baseSlotPath}"
    let multiTaskOk := rWb2.succeeded && rWall.succeeded && b2Base1 == 1 && b1Base7 == 9 && b2Base2 == 1

    -- 3f. Two committed refs (v1 vs v2) cache independently; untracked stray file in base invalidates base only
    let rW2Ref1 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Cand1 ← countBuilds s!"b1:{candSlotPath}"
    let rW2Ref2 ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base8 ← countBuilds s!"b1:{baseSlotPath}"
    let b1Cand2 ← countBuilds s!"b1:{candSlotPath}"
    IO.FS.writeFile (System.FilePath.mk baseSlotPath / "stray_untracked.txt") "junk\n"
    let rWStray ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base9 ← countBuilds s!"b1:{baseSlotPath}"
    let b1Cand3 ← countBuilds s!"b1:{candSlotPath}"
    let twoRefOk := rW2Ref1.succeeded && rW2Ref2.succeeded && rWStray.succeeded &&
      b1Cand1 == 1 && b1Base8 == 9 && b1Cand2 == 1 && b1Base9 == 10 && b1Cand3 == 1

    -- 3g. Failed --force-build clears stamp so next normal run rebuilds (never serves stale stamp);
    --     --no-build + --force-build fails closed; store cache --clean removes .builds metadata
    IO.FS.writeFile ⟨failToggle⟩ "fail\n"
    let rWFail ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--force-build"] "" 30000
    IO.FS.removeFile ⟨failToggle⟩
    let rWAfterFail ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base10 ← countBuilds s!"b1:{baseSlotPath}"
    let rConflictBuild ← execClean #[melBin, "compare", "--config", warmCfg, "--bench", "b1", "--no-build", "--force-build"] "" 10000
    let rCleanW ← execClean #[melBin, "store", "cache", "--clean", "--config", warmCfg] "" 10000
    let buildsFileGone := !(← (worktreesDir warmRepo.toString / ".base.builds").pathExists) &&
                          !(← (worktreesDir warmRepo.toString / ".cand.builds").pathExists)
    let failAndCleanOk := !rWFail.succeeded && rWAfterFail.succeeded && b1Base10 == 12 &&
      rConflictBuild.exitCode == 1 && rConflictBuild.stderr.contains "--no-build and --force-build cannot be combined" &&
      rCleanW.succeeded && buildsFileGone
    if !(warmHitOk && forceBuildOk && delInvalidateOk && shareInvalidateOk && multiTaskOk && twoRefOk && failAndCleanOk) then
      IO.eprintln s!"  warm stamp fail: hit={warmHitOk}({b1Base1},{b1Live1},{b1Base2},{b1Live2}) force={forceBuildOk}({b1Base3}) del={delInvalidateOk}({b1Base4}) share={shareInvalidateOk}({b1Base5},{b1Base6},{b1BaseRev},{b1BaseCf1},{b1BaseCf2},{b1BaseNoSh1},{b1BaseNoSh2}) multi={multiTaskOk}({b2Base1},{b1Base7},{b2Base2}) twoRef={twoRefOk}({b1Cand1},{b1Base8},{b1Cand2},{b1Base9},{b1Cand3}) failClean={failAndCleanOk}({b1Base10},gone={buildsFileGone})"
    check "Warm worktree build-stamp caching skips unchanged base builds, supports multi-task stamps & --force-build, and invalidates on deleted artifacts, share_paths/CFLAGS A->B->A, untracked cleans, and failed rebuilds"
      (warmHitOk && forceBuildOk && delInvalidateOk && shareInvalidateOk && multiTaskOk && twoRefOk && failAndCleanOk)

    -- 3h. Regression tests for review findings #1 (cross-benchmark output clobbering) and #2 (shared build_cmd missing sibling exe)
    let clobRepo := dir / "warm_clobber_repo"
    IO.FS.createDirAll clobRepo
    runGitB #["init", "-q"] clobRepo.toString
    let clobLog := (dir / "clob_log.txt").toString
    IO.FS.writeFile (clobRepo / ".gitignore") "out/\n"
    IO.FS.writeFile (clobRepo / "mk.py") (
      "import os, sys, stat\n" ++
      "mode = sys.argv[1]\n" ++
      "logp = sys.argv[2]\n" ++
      "with open(logp, 'a') as f:\n" ++
      "    f.write(f'{mode}:{os.path.realpath(os.getcwd())}\\n')\n" ++
      "os.makedirs('out', exist_ok=True)\n" ++
      "def mk(name, txt):\n" ++
      "    p = f'out/{name}.sh'\n" ++
      "    with open(p, 'w') as f: f.write('#!/bin/sh\\necho ' + txt + '\\n')\n" ++
      "    os.chmod(p, os.stat(p).st_mode | stat.S_IXUSR)\n" ++
      "if mode == 'both':\n" ++
      "    mk('s1', 's1'); mk('s2', 's2')\n" ++
      "else:\n" ++
      "    mk('shared', mode)\n")
    let clobCfg := (clobRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨clobCfg⟩ (
      "build_cmd = false\n" ++
      "warm_worktrees = true\n" ++
      "[[benchmarks]]\nid = \"clob_a\"\ncommand = \"./out/shared.sh\"\nbuild_cmd = \"" ++ pyBin ++ " mk.py fast " ++ clobLog ++ "\"\n" ++
      "[[benchmarks]]\nid = \"clob_b\"\ncommand = \"./out/shared.sh\"\nbuild_cmd = \"" ++ pyBin ++ " mk.py safe " ++ clobLog ++ "\"\n" ++
      "[[benchmarks]]\nid = \"sh_1\"\ncommand = \"./out/s1.sh\"\nbuild_cmd = \"" ++ pyBin ++ " mk.py both " ++ clobLog ++ "\"\n" ++
      "[[benchmarks]]\nid = \"sh_2\"\ncommand = \"./out/s2.sh\"\nbuild_cmd = \"" ++ pyBin ++ " mk.py both " ++ clobLog ++ "\"\n")
    runGitB #["add", ".gitignore", "mk.py", "melpomene.toml"] clobRepo.toString
    runGitB #["commit", "-q", "-m", "init"] clobRepo.toString
    let countClob (exactLine : String) : IO Nat := do
      if !(← System.FilePath.pathExists ⟨clobLog⟩) then return 0
      let txt ← IO.FS.readFile ⟨clobLog⟩
      return (txt.splitOn "\n").foldl (fun acc ln => if ln == exactLine then acc + 1 else acc) 0
    let clobBaseSlot := (worktreesDir clobRepo.toString / "base").toString
    let rCA1 ← execClean #[melBin, "probe", "--config", clobCfg, "--bench", "clob_a", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none"] "" 30000
    let rCB1 ← execClean #[melBin, "probe", "--config", clobCfg, "--bench", "clob_b", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none"] "" 30000
    let rCA2 ← execClean #[melBin, "probe", "--config", clobCfg, "--bench", "clob_a", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none"] "" 30000
    let fastBaseCnt ← countClob s!"fast:{clobBaseSlot}"
    -- Shared build_cmd across sh_1 & sh_2: sh_1 caches stamp, deleting s2.sh must force sh_2 to rebuild
    let rS1 ← execClean #[melBin, "probe", "--config", clobCfg, "--bench", "sh_1", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none"] "" 30000
    let bothCnt1 ← countClob s!"both:{clobBaseSlot}"
    IO.FS.removeFile (System.FilePath.mk clobBaseSlot / "out" / "s2.sh")
    let rS2 ← execClean #[melBin, "probe", "--config", clobCfg, "--bench", "sh_2", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--profiler", "none"] "" 30000
    let bothCnt2 ← countClob s!"both:{clobBaseSlot}"
    let clobAndSharedOk := rCA1.succeeded && rCB1.succeeded && rCA2.succeeded && fastBaseCnt == 2 &&
      rS1.succeeded && rS2.succeeded && bothCnt1 == 1 && bothCnt2 == 2
    if !clobAndSharedOk then
      IO.eprintln s!"  warm clob/shared fail: fast={fastBaseCnt} both=({bothCnt1},{bothCnt2}) rcs=({rCA1.exitCode},{rCB1.exitCode},{rCA2.exitCode},{rS1.exitCode},{rS2.exitCode})"
    check "Warm worktree stamps evict clobbered overlapping outputs (A->B->A) and verify current benchmark's expected outputs on shared build_cmd hits"
      clobAndSharedOk

    -- 4. End-to-end CLI: per-benchmark objectives + memory_floor_mb + CLI --memory-floor-mb / --max-memory-regression / --max-regression
    let memRepo := dir / "mem_floor_repo"
    IO.FS.createDirAll memRepo
    let memPy := (memRepo / "alloc.py").toString
    IO.FS.writeFile ⟨memPy⟩ (
      "import os\n" ++
      "mb = int(os.environ.get('ALLOC_MB', '0'))\n" ++
      "buf = bytearray(mb * 1024 * 1024)\n" ++
      "for i in range(0, len(buf), 4096): buf[i] = 1\n" ++
      "print('ok')\n")
    let memCfg := (memRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨memCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "max_memory_regression_pct = 20.0\n" ++
      "memory_floor_mb = 0\n" ++
      "blocks = 4\n" ++
      "[[benchmarks]]\n" ++
      "id = \"strict_mem\"\n" ++
      "command = \"" ++ pyBin ++ " " ++ memPy ++ "\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"floored_mem\"\n" ++
      "command = \"" ++ pyBin ++ " " ++ memPy ++ "\"\n" ++
      "memory_floor_mb = 128\n")
    let rMemFail ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem",
      "--base-env", "ALLOC_MB=0", "--cand-env", "ALLOC_MB=24", "--json"] "" 30000
    let memFailOk := rMemFail.exitCode == 4 && match Lean.Json.parse rMemFail.stdout with
      | .ok j => (j.getObjValAs? String "verdict").toOption == some "MEMORY_REGRESSION"
      | .error _ => false
    let rMemBenchFloor ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "floored_mem",
      "--base-env", "ALLOC_MB=0", "--cand-env", "ALLOC_MB=24", "--json"] "" 30000
    let memBenchFloorOk := rMemBenchFloor.succeeded && match Lean.Json.parse rMemBenchFloor.stdout with
      | .ok j => (j.getObjValAs? String "verdict").toOption != some "MEMORY_REGRESSION"
      | .error _ => false
    let rMemCliFloor ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem",
      "--base-env", "ALLOC_MB=0", "--cand-env", "ALLOC_MB=24", "--memory-floor-mb", "128", "--json"] "" 30000
    let memCliFloorOk := rMemCliFloor.succeeded && match Lean.Json.parse rMemCliFloor.stdout with
      | .ok j => (j.getObjValAs? String "verdict").toOption != some "MEMORY_REGRESSION"
      | .error _ => false
    let rMemCliPct ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem",
      "--base-env", "ALLOC_MB=0", "--cand-env", "ALLOC_MB=24", "--max-memory-regression", "5000", "--json"] "" 30000
    let memCliPctOk := rMemCliPct.succeeded && match Lean.Json.parse rMemCliPct.stdout with
      | .ok j => (j.getObjValAs? String "verdict").toOption != some "MEMORY_REGRESSION"
      | .error _ => false
    -- Invalid --memory-floor-mb boundary inputs fail closed
    let rBadMb1 ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem", "--memory-floor-mb", "-1"] "" 10000
    let rBadMb2 ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem", "--memory-floor-mb", "1000000000.5"] "" 10000
    let rBadMb3 ← execClean #[melBin, "compare", "--config", memCfg, "--bench", "strict_mem", "--memory-floor-mb", "1."] "" 10000
    let badMbOk := rBadMb1.exitCode == 1 && rBadMb2.exitCode == 1 && rBadMb3.exitCode == 1
    if !(memFailOk && memBenchFloorOk && memCliFloorOk && memCliPctOk && badMbOk) then
      IO.eprintln s!"  mem floor cli fail: fail={rMemFail.exitCode}({rMemFail.stdout}|{rMemFail.stderr}) benchFloor={rMemBenchFloor.exitCode}({rMemBenchFloor.stdout}) cliFloor={rMemCliFloor.exitCode} cliPct={rMemCliPct.exitCode} badMb=({rBadMb1.exitCode},{rBadMb2.exitCode},{rBadMb3.exitCode})"
    check "CLI compare: memory_floor_mb (per-benchmark & CLI --memory-floor-mb) and --max-memory-regression gate peak RSS cleanly"
      (memFailOk && memBenchFloorOk && memCliFloorOk && memCliPctOk && badMbOk)

    -- 5. End-to-end CLI: structured [runtimes.<name>] (args/env/jit/verify/diagnose/scale) & asymmetric --base-args/--cand-args/--base-env/--cand-env (local A/B + git-ref mode)
    let abRepo := dir / "ab_flags_repo"
    IO.FS.createDirAll abRepo
    runGitB #["init", "-q"] abRepo.toString
    let suitePy := (abRepo / "suite.py").toString
    let suiteSideLog := (dir / "suite_side_log.txt").toString
    IO.FS.writeFile ⟨suitePy⟩ (
      "import os, sys\n" ++
      "sys.path.insert(0, os.path.dirname('" ++ pyAdapter ++ "'))\n" ++
      "import mel_suite\n" ++
      "analyzed = '--analyze' in sys.argv\n" ++
      "tag = os.environ.get('TAG', 'none')\n" ++
      "lst = os.environ.get('LIST', 'none')\n" ++
      "with open('" ++ suiteSideLog ++ "', 'a') as f:\n" ++
      "    f.write(f'{analyzed}|{tag}|{lst}\\n')\n" ++
      "s = mel_suite.Suite()\n" ++
      "s.case('c1', lambda: 'ok', group='g', diagnostics={'analyzed': analyzed, 'tag': tag, 'list': lst})\n" ++
      "s.run_main()\n")
    let plainPy := (abRepo / "plain.py").toString
    let plainVerifyLog := (dir / "plain_verify_log.txt").toString
    IO.FS.writeFile ⟨plainPy⟩ (
      "import os, sys\n" ++
      "if '--verify' in sys.argv:\n" ++
      "    with open('" ++ plainVerifyLog ++ "', 'a') as f:\n" ++
      "        f.write(f'opt={sys.flags.optimize}|env={os.environ.get(\"RT_VAR\", \"\")}|ov={os.environ.get(\"OV\", \"\")}\\n')\n" ++
      "    sys.exit(0)\n" ++
      "if '--check-prec' in sys.argv:\n" ++
      "    assert os.environ.get('OV') == sys.argv[sys.argv.index('--check-prec') + 1], f\"got {os.environ.get('OV')}\"\n" ++
      "if '--scale' in sys.argv:\n" ++
      "    n = int(sys.argv[sys.argv.index('--scale') + 1])\n" ++
      "    assert sys.flags.optimize >= 1, 'expected -O from structured runtime'\n" ++
      "    print(sum(range(n)))\n" ++
      "else:\n" ++
      "    print('parity_ok')\n")
    let abCfg := (abRepo / "melpomene.toml").toString
    IO.FS.writeFile ⟨abCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "blocks = 4\n" ++
      "[runtimes.py_o1]\n" ++
      "exe = \"" ++ pyBin ++ "\"\n" ++
      "args = [\"-O\"]\n" ++
      "env = { RT_VAR = \"o1\", OV = \"from_rt\" }\n" ++
      "jit = false\n" ++
      "[runtimes.py_o2]\n" ++
      "exe = \"" ++ pyBin ++ "\"\n" ++
      "args = [\"-OO\"]\n" ++
      "env = { RT_VAR = \"o2\", OV = \"from_rt\" }\n" ++
      "jit = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"no_rt_suite\"\n" ++
      "command = \"" ++ pyBin ++ " " ++ suitePy ++ "\"\n" ++
      "suite = true\n" ++
      "[[benchmarks]]\n" ++
      "id = \"rt_plain\"\n" ++
      "command = \"{runtime} " ++ plainPy ++ "\"\n" ++
      "runtimes = [\"py_o1\"]\n" ++
      "env = { OV = \"from_bench\" }\n" ++
      "[[benchmarks]]\n" ++
      "id = \"rt_scale\"\n" ++
      "command = \"{runtime} " ++ plainPy ++ " --scale {input}\"\n" ++
      "runtimes = [\"py_o1\"]\n" ++
      "scales = [\"100\", \"200\", \"400\"]\n" ++
      "[[verify]]\n" ++
      "name = \"rt_check\"\n" ++
      "benchmarks = [\"rt_plain\"]\n" ++
      "command = \"{runtime} " ++ plainPy ++ " --verify\"\n")
    runGitB #["add", "."] abRepo.toString
    runGitB #["commit", "-q", "-m", "init"] abRepo.toString

    -- 5a. Suite without {runtime} + --cand-args "--analyze" + repeatable --cand-env with commas & '='
    let rSuiteAb ← execClean #[melBin, "probe", "--config", abCfg, "--bench", "no_rt_suite",
      "--cand-args", "--analyze",
      "--base-env", "TAG=base_tag",
      "--cand-env", "TAG=cand_tag", "--cand-env", "LIST=a,b=c",
      "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let sideLogTxt ← if ← System.FilePath.pathExists ⟨suiteSideLog⟩ then IO.FS.readFile ⟨suiteSideLog⟩ else pure ""
    let suiteAbOk := rSuiteAb.succeeded &&
      !rSuiteAb.stderr.contains "resolve to the same executable" &&
      sideLogTxt.contains "False|base_tag|none" &&
      sideLogTxt.contains "True|cand_tag|a,b=c" &&
      match Lean.Json.parse rSuiteAb.stdout with
      | .ok j =>
        (j.getObjValAs? String "cand_args").toOption == some "--analyze" &&
        (j.getObjVal? "cand_env").toOption.bind (fun e => (e.getObjValAs? String "LIST").toOption) == some "a,b=c" &&
        (j.getObjVal? "base_env").toOption.bind (fun e => (e.getObjValAs? String "TAG").toOption) == some "base_tag" &&
        !(j.getObjVal? "base_runtime").isOk
      | .error _ => false

    -- 5b. Identical no-op --base-args / --cand-args DOES emit identical-executable warning
    let rSameArgs ← execClean #[melBin, "probe", "--config", abCfg, "--bench", "no_rt_suite",
      "--base-args", "--analyze", "--cand-args", "--analyze", "--reps", "1", "--profiler", "none"] "" 30000
    let sameArgsWarnOk := rSameArgs.succeeded && rSameArgs.stderr.contains "resolve to the same executable"

    -- 5c. Structured [runtimes.<name>]: diagnose, diagnose --scale, compare --base-runtime/--cand-runtime --verify,
    --     and env precedence (b.env < rt.env < CLI --cand-env) without false identical-binary warning
    let rDiagRt ← execClean #[melBin, "diagnose", "--config", abCfg, "--bench", "rt_plain", "--runtime", "py_o1", "--reps", "1", "--profiler", "none", "--json"] "" 25000
    let rScaleRt ← execClean #[melBin, "diagnose", "--config", abCfg, "--bench", "rt_scale", "--scale", "--reps", "1", "--json"] "" 25000
    let rCmpRt ← execClean #[melBin, "compare", "--config", abCfg, "--bench", "rt_plain",
      "--base-runtime", "py_o1", "--cand-runtime", "py_o2",
      "--base-args", "--check-prec from_rt", "--cand-args", "--check-prec from_cli",
      "--cand-env", "OV=from_cli", "--verify", "--json"] "" 30000
    let verifyLogTxt ← if ← System.FilePath.pathExists ⟨plainVerifyLog⟩ then IO.FS.readFile ⟨plainVerifyLog⟩ else pure ""
    let structRtOk := rDiagRt.succeeded && rScaleRt.succeeded && rCmpRt.succeeded &&
      !rCmpRt.stderr.contains "resolve to the same executable" &&
      verifyLogTxt.contains "opt=2|env=o2|ov=from_rt"

    -- 5d. Git-ref mode with explicit --base HEAD --cand WORKTREE + --cand-args / --cand-env
    let rGitSide ← execClean #[melBin, "probe", "--config", abCfg, "--bench", "no_rt_suite",
      "--base", "HEAD", "--cand", "WORKTREE",
      "--cand-args", "--analyze", "--cand-env", "TAG=git_cand", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let gitSideOk := rGitSide.succeeded && match Lean.Json.parse rGitSide.stdout with
      | .ok j =>
        (j.getObjValAs? String "base_ref").toOption == some "HEAD" &&
        (j.getObjValAs? String "cand_ref").toOption == some "WORKTREE" &&
        (j.getObjValAs? String "cand_args").toOption == some "--analyze" &&
        (j.getObjVal? "cand_env").toOption.bind (fun e => (e.getObjValAs? String "TAG").toOption) == some "git_cand"
      | .error _ => false

    -- 5e. CLI conflict / validation checks fail closed
    let rC1 ← execClean #[melBin, "compare", "--config", abCfg, "--bench", "no_rt_suite", "--cand-args", "--analyze", "--no-build"] "" 10000
    let rC2 ← execClean #[melBin, "compare", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo a", "--cand-args", "--x"] "" 10000
    let rC3 ← execClean #[melBin, "compare", "--config", abCfg, "--bench", "no_rt_suite", "--cand-env", "NO_EQUALS"] "" 10000
    let rC4 ← execClean #[melBin, "compare", "--config", abCfg, "--bench", "no_rt_suite", "--cand-env", "MEL_SUITE_WORKER=0"] "" 10000
    let rC5 ← execClean #[melBin, "compare", "--config", abCfg, "--bench", "rt_plain", "--base-runtime", "py_o1", "--cand-runtime", "py_o2", "--force-build"] "" 10000
    let conflictsOk :=
      rC1.exitCode == 1 && rC2.exitCode == 1 && rC3.exitCode == 1 && rC4.exitCode == 1 && rC5.exitCode == 1
    if !(suiteAbOk && sameArgsWarnOk && structRtOk && gitSideOk && conflictsOk) then
      IO.eprintln s!"  ab flags fail: suiteAb={suiteAbOk}({rSuiteAb.exitCode}|{rSuiteAb.stdout}|{rSuiteAb.stderr}|log={sideLogTxt}) sameWarn={sameArgsWarnOk} structRt={structRtOk}(diag={rDiagRt.exitCode},scale={rScaleRt.exitCode},cmp={rCmpRt.exitCode}|{rCmpRt.stderr}|vlog={verifyLogTxt}) gitSide={gitSideOk}({rGitSide.exitCode}|{rGitSide.stdout}|{rGitSide.stderr}) conflicts={conflictsOk}({rC1.exitCode},{rC2.exitCode},{rC3.exitCode},{rC4.exitCode},{rC5.exitCode})"
    check "CLI asymmetric --base-args/--cand-args/--base-env/--cand-env (local A/B & git-ref) and structured [runtimes.<name>] work end-to-end and fail closed on conflicts"
      (suiteAbOk && sameArgsWarnOk && structRtOk && gitSideOk && conflictsOk)

    -- 5f. Review regression tests:
    --     (a) structured runtime with `{harness_root}` in `exe` + verify gate (Finding #4)
    --     (b) literal `{harness_root}` in `--cand-env` across local & git-ref paths (Finding #8)
    --     (c) duplicate `--cand-env K=1 --cand-env K=2` deduplicates in text & JSON (Low #1)
    --     (d) repeatable `--cand-args` + `-- <suite_args>` + git-ref `--save` & `mel store diff` (Finding #6)
    let harnessSh := abRepo / "h_runner.sh"
    IO.FS.writeFile harnessSh ("#!/bin/sh\nexec " ++ pyBin ++ " \"$@\"\n")
    let _ ← execTimed #["chmod", "+x", harnessSh.toString] "" 5000
    let hrCfg := (abRepo / "hr.toml").toString
    IO.FS.writeFile ⟨hrCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\nblocks = 4\n" ++
      "[runtimes.hr_py]\nexe = \"{harness_root}/h_runner.sh\"\nargs = [\"-O\"]\n" ++
      "[[benchmarks]]\nid = \"hr_plain\"\ncommand = \"{runtime} " ++ plainPy ++ "\"\nruntimes = [\"hr_py\"]\n" ++
      "[[verify]]\nname = \"hr_v\"\nbenchmarks = [\"hr_plain\"]\ncommand = \"{runtime} " ++ plainPy ++ " --verify\"\n")
    let rHrLocal ← execClean #[melBin, "compare", "--config", hrCfg, "--bench", "hr_plain",
      "--cand-args=-O", "--cand-args", "--check-prec {harness_root}",
      "--cand-env", "OV=first", "--cand-env", "OV={harness_root}", "--verify"] "" 30000
    let hrLocalOk := rHrLocal.succeeded &&
      !rHrLocal.stdout.contains "OV=first" &&
      rHrLocal.stdout.contains "OV={harness_root}"

    -- Git-ref --save persists suite --cand-args, non-suite extra_args, and extra_env; store diff warns on mismatch
    let runSaveRetry (snapName : String) (extraFlags : Array String) : IO ExecResult := do
      let dst := abRepo / ".melpomene" / "baselines" / s!"{snapName}.json"
      let mut last : ExecResult := default
      for _ in 0...<4 do
        last ← execClean (#[melBin, "compare", "--config", abCfg, "--bench", "no_rt_suite",
          "--base", "HEAD", "--cand", "WORKTREE", "--blocks", "12", "--min-win-blocks", "12",
          "--save", snapName, "--overwrite", "--json"] ++ extraFlags) "" 30000
        if !last.succeeded || (← dst.pathExists) then break
      return last
    let rSave1 ← runSaveRetry "snap_base_args" #[]
    let rSave2 ← runSaveRetry "snap_cand_args" #["--cand-args", "--analyze", "--cand-env", "TAG=saved_env"]
    let rDiffSnaps ← execClean #[melBin, "store", "diff", "snap_base_args", "snap_cand_args", "--config", abCfg, "--json"] "" 15000
    let saveDiffOk := rSave1.succeeded && rSave2.succeeded && rDiffSnaps.succeeded &&
      rDiffSnaps.stdout.contains "suite args differ" &&
      rDiffSnaps.stdout.contains "extra env differs"
    if !(hrLocalOk && saveDiffOk) then
      IO.eprintln s!"  review reg fail: hrLocal={hrLocalOk}({rHrLocal.exitCode}|{rHrLocal.stdout}|{rHrLocal.stderr}) saveDiff={saveDiffOk}({rSave1.exitCode},{rSave2.exitCode},{rDiffSnaps.exitCode}|{rDiffSnaps.stdout}|{rDiffSnaps.stderr})"
    check "Review regressions: {harness_root} in structured runtime exe/verify, literal & deduped --cand-env, repeatable --cand-args, and git-ref --save/store diff"
      (hrLocalOk && saveDiffOk)

private def testRpyleanPhase1 : IO Unit := do
  IO.println "\n=== Testing Phase 1: default=false, matrix -k, multi-cell diagnose, probe --metric/--no-warmup, telemetry ==="

  -- 1. Config `default = false`, `defaultBenchmarks`, `primaryBenchmark?`, Doctor opt-in audit, & `fmtPairUserSysLine?`
  let cfgRes ← Melpomene.Config.parseTomlString (
    "build_cmd = false\n" ++
    "[[benchmarks]]\nid = \"opt_first\"\ndefault = false\ncommand = \"/bin/echo opt\"\n" ++
    "[[benchmarks]]\nid = \"def_one\"\ncommand = \"/bin/echo one\"\n" ++
    "[[benchmarks]]\nid = \"def_two\"\ndefault = true\ncommand = \"/bin/echo two\"\n"
  ) "default_test.toml" 0 "unknown" none
  let cfgDefaultOk := match cfgRes with
    | .ok c =>
      c.benchmarks.length == 3 &&
      (c.defaultBenchmarks.map (·.id)) == ["def_one", "def_two"] &&
      (c.primaryBenchmark?.map (·.id)) == some "def_one" &&
      let docChecks := Melpomene.Doctor.checkProjectManifest c false false
      docChecks.any fun chk => chk.name == "manifest" && chk.detail.contains "1 opt-in"
    | .error _ => false
  let cfgAllOptRes ← Melpomene.Config.parseTomlString (
    "build_cmd = false\n" ++
    "[[benchmarks]]\nid = \"only_opt\"\ndefault = false\ncommand = \"/bin/echo opt\"\n"
  ) "all_opt.toml" 0 "unknown" none
  let cfgAllOptOk := match cfgAllOptRes with
    | .ok c =>
      c.defaultBenchmarks.isEmpty &&
      c.primaryBenchmark?.isNone
    | .error _ => false
  let cfgResVarRtExe ← Melpomene.Config.parseTomlString (
    "build_cmd = false\n[vars]\nruntime_exe = \"x\"\n"
  ) "res_var.toml" 0 "unknown" none
  let cfgResMatRtExe ← Melpomene.Config.parseTomlString (
    "build_cmd = false\n[[benchmarks]]\nid = \"b\"\ncommand = \"/bin/echo {runtime_exe}\"\n[benchmarks.matrix]\nruntime_exe = [\"a\", \"b\"]\n"
  ) "res_mat.toml" 0 "unknown" none
  let rtExeReservedOk := !cfgResVarRtExe.isOk && !cfgResMatRtExe.isOk
  -- Unit check for `{runtime_exe}` in `[[verify]]` with a runtime declaring `args` & `env`
  let rtExeVerifyCfg : Melpomene.Config.Config := {
    verify := [
      { name := some "env_exe", command := "/bin/echo ok", env := [("BIN", "{runtime_exe}")] },
      { name := some "cmd_exe", command := "/bin/echo --bin={runtime_exe}" }
    ]
  }
  let rtExeVerifyCells : Array Melpomene.Runtime.CompareCell := #[{
    benchId? := some "b", runtime? := some "nojit", runtimeExe? := some "/bin/sh",
    runtimeArgs := #["--jit", "off"], runtimeEnv := #[("RT_ONLY", "1")],
    argv := #["/bin/sh", "--jit", "off"], isJit := false
  }]
  let vgRtExeRes ← Melpomene.Runtime.expandVerifyGates rtExeVerifyCfg rtExeVerifyCells
  let vgRtFailRes ← Melpomene.Runtime.expandVerifyGates {
    verify := [{ name := some "env_rt", command := "/bin/echo ok", env := [("BIN", "{runtime}")] }]
  } rtExeVerifyCells
  let vgRtExeOk :=
    (match vgRtExeRes with
     | .ok gs =>
       match gs.toList with
       | [g0, g1] =>
         g0.name == "env_exe@nojit" && g0.runtimeExe? == some "/bin/sh" &&
         g0.env == #[("BIN", "/bin/sh")] && !g0.env.any (·.1 == "RT_ONLY") &&
         g1.name == "cmd_exe@nojit" && g1.argv == #["/bin/echo", "--bin=/bin/sh"]
       | _ => false
     | .error _ => false) &&
    (match vgRtFailRes with
     | .error e => e.contains "{runtime_exe}"
     | .ok _    => false)
  let cfgBadDefault ← Melpomene.Config.parseTomlString (
    "build_cmd = false\n[[benchmarks]]\nid = \"bad\"\ndefault = \"no\"\ncommand = \"/bin/echo x\"\n"
  ) "bad_def.toml" 0 "unknown" none
  let badDefOk := match cfgBadDefault with
    | .error e => e.contains "'default' must be a boolean"
    | .ok _    => false
  let usLineOk :=
    (Melpomene.Format.fmtPairUserSysLine? (some 0) (some 0) (some 0) (some 0)).isNone &&
    match Melpomene.Format.fmtPairUserSysLine? (some 100000000) (some 80000000) (some 10000000) (some 5000000) with
    | some s => s.contains "user (-20.00%)" && s.contains "sys"
    | none   => false
  check "Config parses default = false (failing closed when all opt-in), reserves runtime_exe, Doctor surfaces opt-in count, expandVerifyGates supports {runtime_exe} with rtArgs, and fmtPairUserSysLine? formats cleanly"
    (cfgDefaultOk && cfgAllOptOk && rtExeReservedOk && vgRtExeOk && badDefOk && usLineOk)

  -- 2. End-to-end CLI tests across diagnose, probe, and compare
  let melBin := ".lake/build/bin/mel"
  if !(← System.FilePath.pathExists ⟨melBin⟩) then
    IO.eprintln "  skipping Phase 1 CLI tests (.lake/build/bin/mel not found)"
    return
  let some pyBin ← findInEnvPath "python3" "" #[] extToolchainUnset | do
    IO.eprintln "  skipping Phase 1 CLI tests (python3 not found)"
    return
  let pyAdapter ← IO.FS.realPath ⟨"adapters/python/mel_suite.py"⟩
  IO.FS.withTempDir fun tmpDir => do
    let dir ← IO.FS.realPath tmpDir
    let repo := dir / "p1_repo"
    IO.FS.createDirAll repo
    let runGitP1 (args : Array String) : IO Unit := do
      let r ← execClean (#["git"] ++ args) repo.toString 15000
        #[("GIT_AUTHOR_NAME", "Mel"), ("GIT_AUTHOR_EMAIL", "mel@example.com"),
          ("GIT_COMMITTER_NAME", "Mel"), ("GIT_COMMITTER_EMAIL", "mel@example.com")]
      if !r.succeeded then
        throw (IO.userError s!"git {args} failed: {r.errSummary}")
    runGitP1 #["init", "-q"]
    runGitP1 #["config", "commit.gpgsign", "false"]
    runGitP1 #["config", "tag.gpgsign", "false"]
    let workPy := (repo / "work.py").toString
    let countLog := (dir / "runs.log").toString
    IO.FS.writeFile ⟨workPy⟩ (
      "import os, sys\n" ++
      "tag = sys.argv[1]\n" ++
      "logp = os.environ.get('RUN_LOG', '')\n" ++
      "if logp:\n" ++
      "    with open(logp, 'a') as f:\n" ++
      "        f.write(tag + '|' + os.environ.get('SIDE', 'def') + '\\n')\n" ++
      "n = 120000 if os.environ.get('SIDE') == 'base' else 80000\n" ++
      "s = sum(i * i for i in range(n))\n" ++
      "print(tag, s >= 0)\n")
    let suitePy := (repo / "s.py").toString
    IO.FS.writeFile ⟨suitePy⟩ (
      "import os, sys\n" ++
      "sys.path.insert(0, os.path.dirname('" ++ pyAdapter.toString ++ "'))\n" ++
      "import mel_suite\n" ++
      "s = mel_suite.Suite()\n" ++
      "s.case('only_suite_case', lambda: 'ok', group='g', iters=4, warmup=1)\n" ++
      "s.run_main()\n")
    let cfgPath := (repo / "melpomene.toml").toString
    IO.FS.writeFile ⟨cfgPath⟩ (
      "build_cmd = false\n" ++
      "[objectives]\n" ++
      "rope_percent = 500\n" ++
      "max_regression_percent = 500\n" ++
      "blocks = 4\n" ++
      "[[benchmarks]]\n" ++
      "id = \"opt_first\"\n" ++
      "default = false\n" ++
      "command = \"" ++ pyBin ++ " " ++ workPy ++ " opt\"\n" ++
      "[[benchmarks]]\n" ++
      "id = \"mat_user\"\n" ++
      "command = \"" ++ pyBin ++ " " ++ workPy ++ " {input}\"\n" ++
      "metric = \"user\"\n" ++
      "blocks = 4\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"alpha\", \"beta\", \"gamma\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"mat_wall\"\n" ++
      "command = \"" ++ pyBin ++ " " ++ workPy ++ " {input}\"\n" ++
      "metric = \"wall\"\n" ++
      "blocks = 4\n" ++
      "[benchmarks.matrix]\n" ++
      "input = [\"alpha\", \"beta\"]\n" ++
      "[[benchmarks]]\n" ++
      "id = \"opt_suite\"\n" ++
      "default = false\n" ++
      "suite = true\n" ++
      "command = \"" ++ pyBin ++ " " ++ suitePy ++ "\"\n")
    let allOptCfg := (repo / "all_opt.toml").toString
    IO.FS.writeFile ⟨allOptCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\nid = \"heavy\"\ndefault = false\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " heavy\"\n")
    runGitP1 #["add", "."]
    runGitP1 #["commit", "-q", "-m", "init"]

    -- 2a. `default = false` excluded from `--all` & bare default across diagnose/probe/compare,
    --     reachable via `--bench opt_first`, and all-opt-in `--all` fails closed
    let rDiagAll ← execClean #[melBin, "diagnose", "--config", cfgPath, "--all", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let rDiagAllTxt ← execClean #[melBin, "diagnose", "--config", cfgPath, "--all", "-k", "alpha", "--reps", "1", "--profiler", "none"] "" 30000
    let rDiagBare ← execClean #[melBin, "diagnose", "--config", cfgPath, "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let rDiagOpt ← execClean #[melBin, "diagnose", "--config", cfgPath, "--bench", "opt_first", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let rAllOptDiag ← execClean #[melBin, "diagnose", "--config", allOptCfg, "--all", "--reps", "1", "--profiler", "none"] "" 15000
    let rAllOptPrb ← execClean #[melBin, "probe", "--config", allOptCfg, "--all", "--cand-env", "SIDE=cand", "--reps", "1"] "" 15000
    let rAllOptCmp ← execClean #[melBin, "compare", "--config", allOptCfg, "--all", "--cand-env", "SIDE=cand"] "" 15000
    let diagAllOk := rDiagAll.succeeded && match Lean.Json.parse rDiagAll.stdout with
      | .ok j =>
        (j.getObjValAs? String "command").toOption == some "diagnose" &&
        (j.getObjValAs? Bool "suite").toOption == some true &&
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 5 &&
          !arr.any (fun b => (b.getObjValAs? String "benchmark_id").toOption == some "opt_first")
        | _ => false
      | .error _ => false
    let diagAllTxtOk := rDiagAllTxt.succeeded &&
      rDiagAllTxt.stdout.contains "Summary (2 cells):" &&
      rDiagAllTxt.stdout.contains "mat_user[input=alpha]" &&
      rDiagAllTxt.stdout.contains "mat_wall[input=alpha]" &&
      rDiagAllTxt.stdout.contains "User" &&
      rDiagAllTxt.stdout.contains "MinFlt"
    let diagBareOk := rDiagBare.succeeded && match Lean.Json.parse rDiagBare.stdout with
      | .ok j =>
        -- Bare `mel diagnose` skips `opt_first` (`default = false`) and runs `mat_user` (3 cells)
        match j.getObjVal? "benchmarks" with
        | .ok (Lean.Json.arr arr) =>
          arr.size == 3 &&
          arr.all (fun b => ((b.getObjValAs? String "benchmark_id").toOption.getD "").startsWith "mat_user[")
        | _ => false
      | .error _ => false
    let diagOptOk := rDiagOpt.succeeded && match Lean.Json.parse rDiagOpt.stdout with
      | .ok j => (j.getObjValAs? String "benchmark_id").toOption == some "opt_first"
      | .error _ => false
    let allOptErrOk :=
      rAllOptDiag.exitCode == 1 && rAllOptDiag.stderr.contains "matched 0 default benchmarks" &&
      rAllOptPrb.exitCode == 1 && rAllOptPrb.stderr.contains "matched 0 default benchmarks" &&
      rAllOptCmp.exitCode == 1 && rAllOptCmp.stderr.contains "matched 0 default benchmarks"
    if !(diagAllOk && diagAllTxtOk && diagBareOk && diagOptOk && allOptErrOk) then
      IO.eprintln s!"  p1 default/diagAll fail: all={diagAllOk}({rDiagAll.exitCode}|{rDiagAll.stderr}) txt={diagAllTxtOk}({rDiagAllTxt.stdout}) bare={diagBareOk}({rDiagBare.stdout}) opt={diagOptOk} allOptErr={allOptErrOk}"
    check "default = false excludes opt-in benchmarks from --all & bare default, multi-cell diagnose --all renders summary table, and --bench still selects opt-in entries"
      (diagAllOk && diagAllTxtOk && diagBareOk && diagOptOk && allOptErrOk)

    -- 2b. `-k` / `--filter` on non-suite matrix `--bench` across diagnose, probe, and compare (local A/B & git-ref)
    let rDiagMat1 ← execClean #[melBin, "diagnose", "--config", cfgPath, "--bench", "mat_user", "-k", "beta", "--reps", "1", "--profiler", "none", "--save", "p1_beta", "--json"] "" 25000
    let rDiagMat2 ← execClean #[melBin, "diagnose", "--config", cfgPath, "--bench", "mat_user", "-k", "alpha,gamma", "--reps", "1", "--profiler", "none", "--json"] "" 25000
    let rDiagMatSaveErr ← execClean #[melBin, "diagnose", "--config", cfgPath, "--bench", "mat_user", "--reps", "1", "--profiler", "none", "--save", "p1_multi"] "" 15000
    let rPrbMat1 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "mat_user", "-k", "alpha", "--base-env", "SIDE=base", "--cand-env", "SIDE=cand", "--reps", "1", "--no-warmup", "--profiler", "none", "--json"] "" 25000
    let rPrbMat2 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "mat_user", "-k", "alpha,gamma", "--base-env", "SIDE=base", "--cand-env", "SIDE=cand", "--reps", "1", "--no-warmup", "--json"] "" 25000
    let rCmpMatGit1 ← execClean #[melBin, "compare", "--config", cfgPath, "--bench", "mat_user", "-k", "beta", "--base", "HEAD", "--cand", "WORKTREE", "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 30000
    let rCmpMatLoc2 ← execClean #[melBin, "compare", "--config", cfgPath, "--bench", "mat_user", "-k", "alpha,gamma", "--base-env", "SIDE=base", "--cand-env", "SIDE=cand", "--blocks", "4", "--min-win-blocks", "4"] "" 30000
    let rFilt0 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "mat_user", "-k", "no_such_cell", "--cand-env", "SIDE=cand", "--reps", "1"] "" 15000
    let rFiltNonMat ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_first", "-k", "opt", "--cand-env", "SIDE=cand", "--reps", "1"] "" 15000
    let matFiltOk :=
      (rDiagMat1.succeeded && match Lean.Json.parse rDiagMat1.stdout with
        | .ok j => (j.getObjValAs? String "benchmark_id").toOption == some "mat_user[input=beta]" && !(j.getObjVal? "benchmarks").isOk
        | .error _ => false) &&
      (rDiagMat2.succeeded && match Lean.Json.parse rDiagMat2.stdout with
        | .ok j => match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) =>
            arr.filterMap (fun b => (b.getObjValAs? String "benchmark_id").toOption) == #["mat_user[input=alpha]", "mat_user[input=gamma]"]
          | _ => false
        | .error _ => false) &&
      (rDiagMatSaveErr.exitCode == 1 && rDiagMatSaveErr.stderr.contains "--save requires a single benchmark cell") &&
      (rPrbMat1.succeeded && match Lean.Json.parse rPrbMat1.stdout with
        | .ok j =>
          (j.getObjValAs? String "benchmark_id").toOption == some "mat_user[input=alpha]" &&
          (j.getObjValAs? String "metric").toOption == some "user" &&
          (j.getObjValAs? Bool "warmup").toOption == some false &&
          (j.getObjVal? "base_metric_median").isOk &&
          (j.getObjVal? "cand_metric_median").isOk &&
          !(j.getObjVal? "benchmarks").isOk
        | .error _ => false) &&
      (rPrbMat2.succeeded && match Lean.Json.parse rPrbMat2.stdout with
        | .ok j => match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) => arr.size == 2
          | _ => false
        | .error _ => false) &&
      (rCmpMatGit1.succeeded && match Lean.Json.parse rCmpMatGit1.stdout with
        | .ok j => (j.getObjValAs? String "benchmark_id").toOption == some "mat_user[input=beta]" && !(j.getObjVal? "benchmarks").isOk
        | .error _ => false) &&
      (rCmpMatLoc2.succeeded &&
        rCmpMatLoc2.stdout.contains "User/Sys (mean):" &&
        rCmpMatLoc2.stdout.contains "Summary (2 cells):" &&
        rCmpMatLoc2.stdout.contains "MinFlt Δ") &&
      (rFilt0.exitCode == 1 && rFilt0.stderr.contains "matched 0 matrix cells") &&
      (rFiltNonMat.exitCode == 1 && rFiltNonMat.stderr.contains "requires a suite or multi-cell matrix benchmark")
    if !matFiltOk then
      IO.eprintln s!"  p1 matFilt fail: d1={rDiagMat1.exitCode} d2={rDiagMat2.exitCode} dSave={rDiagMatSaveErr.exitCode} p1={rPrbMat1.exitCode}({rPrbMat1.stdout}|{rPrbMat1.stderr}) p2={rPrbMat2.exitCode} cGit1={rCmpMatGit1.exitCode} cLoc2={rCmpMatLoc2.exitCode}({rCmpMatLoc2.stdout}) f0={rFilt0.exitCode} fNm={rFiltNonMat.exitCode}"
    check "Matrix -k filtering works on --bench across diagnose/probe/compare (1 cell -> single-cell + --save, >1 -> multi-cell) and fails closed on 0 matches or non-matrix benchmarks"
      matFiltOk

    -- 2c. `probe --no-warmup` skips warmup runs (2 total vs 4 total for --reps 1),
    --     `probe --metric` overrides benchmark metric, and mixed-metric `probe --all` renders Metric/Wall Δ/User Δ/MinFlt Δ & per-group rollups
    let countLogLines : IO Nat := do
      if !(← System.FilePath.pathExists ⟨countLog⟩) then return 0
      let txt ← IO.FS.readFile ⟨countLog⟩
      return (txt.splitOn "\n").filter (!·.isEmpty) |>.length
    let rWarm ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_first",
      "--base-env", "SIDE=base", "--cand-env", "SIDE=cand",
      "--base-env", s!"RUN_LOG={countLog}", "--cand-env", s!"RUN_LOG={countLog}",
      "--reps", "1", "--profiler", "none"] "" 25000
    let warmCnt ← countLogLines
    if ← System.FilePath.pathExists ⟨countLog⟩ then IO.FS.removeFile ⟨countLog⟩
    let rNoWarm ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_first",
      "--base-env", "SIDE=base", "--cand-env", "SIDE=cand",
      "--base-env", s!"RUN_LOG={countLog}", "--cand-env", s!"RUN_LOG={countLog}",
      "--reps", "1", "--no-warmup", "--metric", "minor-faults", "--profiler", "none"] "" 25000
    let noWarmCnt ← countLogLines
    let rPrbAllMix ← execClean #[melBin, "probe", "--config", cfgPath, "--all",
      "--base-env", "SIDE=base", "--cand-env", "SIDE=cand",
      "--reps", "1", "--no-warmup"] "" 35000
    let rPrbAllMixJson ← execClean #[melBin, "probe", "--config", cfgPath, "--all",
      "--base-env", "SIDE=base", "--cand-env", "SIDE=cand",
      "--reps", "1", "--no-warmup", "--json"] "" 35000
    let probeMixOk :=
      rWarm.succeeded && warmCnt == 4 &&
      rNoWarm.succeeded && noWarmCnt == 2 &&
      rNoWarm.stdout.contains ", no warmup" &&
      rNoWarm.stdout.contains "Minor faults (median):" &&
      rNoWarm.stdout.contains "User/Sys (median):" &&
      rPrbAllMix.succeeded &&
      rPrbAllMix.stdout.contains "Summary (5 cells):" &&
      rPrbAllMix.stdout.contains "Metric" &&
      rPrbAllMix.stdout.contains "Wall Δ" &&
      rPrbAllMix.stdout.contains "User Δ" &&
      rPrbAllMix.stdout.contains "MinFlt Δ" &&
      rPrbAllMix.stdout.contains "By group:" &&
      !rPrbAllMix.stdout.contains "Overall geomean" &&
      (rPrbAllMixJson.succeeded && match Lean.Json.parse rPrbAllMixJson.stdout with
        | .ok j =>
          !(j.getObjVal? "overall_geo_mean_factor").isOk &&
          match j.getObjVal? "groups" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 2 &&
            arr.any (fun g => (g.getObjValAs? String "group").toOption == some "mat_user" && (g.getObjValAs? String "metric").toOption == some "user") &&
            arr.any (fun g => (g.getObjValAs? String "group").toOption == some "mat_wall" && (g.getObjValAs? String "metric").toOption == some "wall")
          | _ => false
        | .error _ => false)
    if !probeMixOk then
      IO.eprintln s!"  p1 probeMix fail: warm=({rWarm.exitCode},{warmCnt}) noWarm=({rNoWarm.exitCode},{noWarmCnt}|{rNoWarm.stdout}) mixTxt={rPrbAllMix.exitCode}({rPrbAllMix.stdout}) mixJson={rPrbAllMixJson.exitCode}({rPrbAllMixJson.stdout})"
    check "probe --no-warmup halves 1-rep executions, probe respects per-benchmark/CLI --metric, and mixed-metric probe --all renders Metric/Wall Δ/User Δ/MinFlt Δ & per-group rollups"
      probeMixOk

    -- 2d. Conflict guards for new flags fail closed
    let c1 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_suite", "--cand-env", "SIDE=cand", "--no-warmup", "--reps", "1"] "" 15000
    let c2 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_suite", "--cand-env", "SIDE=cand", "--metric", "user", "--reps", "1"] "" 15000
    let c3 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_suite", "--list", "--no-warmup"] "" 15000
    let c4 ← execClean #[melBin, "probe", "--config", cfgPath, "--bench", "opt_suite", "--list", "--metric", "user"] "" 15000
    let c5 ← execClean #[melBin, "probe", "--profile-base", "a.folded", "--profile-cand", "b.folded", "--no-warmup"] "" 10000
    let c6 ← execClean #[melBin, "probe", "--profile-base", "a.folded", "--profile-cand", "b.folded", "--metric", "user"] "" 10000
    let c7 ← execClean #[melBin, "diagnose", "--config", cfgPath, "--all", "--scale"] "" 10000
    let c8 ← execClean #[melBin, "diagnose", "--config", cfgPath, "--all", "--bench", "mat_user"] "" 10000
    let c9 ← execClean #[melBin, "diagnose", "--config", cfgPath, "--all", "--save", "bad"] "" 10000
    let guardsOk :=
      c1.exitCode == 1 && c1.stderr.contains "non-suite" &&
      c2.exitCode == 1 && c2.stderr.contains "non-suite" &&
      c3.exitCode == 1 && c3.stderr.contains "--list" &&
      c4.exitCode == 1 && c4.stderr.contains "--list" &&
      c5.exitCode == 1 && c5.stderr.contains "--no-warmup" &&
      c6.exitCode == 1 && c6.stderr.contains "--metric" &&
      c7.exitCode == 1 && c7.stderr.contains "--scale" &&
      c8.exitCode == 1 && c8.stderr.contains "--bench" &&
      c9.exitCode == 1 && c9.stderr.contains "--save"
    if !guardsOk then
      IO.eprintln s!"  p1 guards fail: c1={c1.exitCode}({c1.stderr}) c2={c2.exitCode} c3={c3.exitCode} c4={c4.exitCode} c5={c5.exitCode} c6={c6.exitCode} c7={c7.exitCode} c8={c8.exitCode} c9={c9.exitCode}"
    check "Phase 1 flag conflict guards (--no-warmup/--metric on suites/--list/--profile-base, diagnose --all conflicts) fail closed"
      guardsOk

    -- 2e. `diagnose --all --build` deduplication (custom + inherited + duplicate + build_cmd=false)
    --     and fail-fast validation before `--build` on `--list`, `--smoke`, and `--profile-cases`
    let buildLog := (dir / "build.log").toString
    let buildPy := (repo / "build_step.py").toString
    IO.FS.writeFile ⟨buildPy⟩ (
      "import sys\n" ++
      "with open('" ++ buildLog ++ "', 'a') as f:\n" ++
      "    f.write(sys.argv[1] + '\\n')\n")
    let buildCfg := (repo / "build_dedup.toml").toString
    IO.FS.writeFile ⟨buildCfg⟩ (
      "build_cmd = \"" ++ pyBin ++ " " ++ buildPy ++ " top\"\n" ++
      "[[benchmarks]]\nid = \"b_custom\"\nbuild_cmd = \"" ++ pyBin ++ " " ++ buildPy ++ " custom\"\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " b1\"\n" ++
      "[[benchmarks]]\nid = \"b_inh1\"\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " b2\"\n" ++
      "[[benchmarks]]\nid = \"b_inh2\"\nbuild_timeout_seconds = 600\nmin_stack_mb = 32\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " b3\"\n" ++
      "[[benchmarks]]\nid = \"b_nobuild\"\nbuild_cmd = false\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " b4\"\n" ++
      "[[benchmarks]]\nid = \"b_custom_dup\"\nbuild_cmd = \"" ++ pyBin ++ " " ++ buildPy ++ " custom\"\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " b5\"\n")
    let readBuildLog : IO (List String) := do
      if !(← System.FilePath.pathExists ⟨buildLog⟩) then return []
      let txt ← IO.FS.readFile ⟨buildLog⟩
      return (txt.splitOn "\n").filter (!·.isEmpty)
    let rBuildListErr ← execClean #[melBin, "diagnose", "--config", buildCfg, "--all", "--build", "--list"] "" 15000
    let rBuildSmokeErr ← execClean #[melBin, "diagnose", "--config", buildCfg, "--bench", "b_custom", "--build", "--smoke"] "" 15000
    let rBuildProfCasesErr ← execClean #[melBin, "diagnose", "--config", buildCfg, "--bench", "b_custom", "--build", "--profile-cases", "1", "--profiler", "python"] "" 15000
    let buildLogAfterFailFast ← readBuildLog
    let rBuildAll ← execClean #[melBin, "diagnose", "--config", buildCfg, "--all", "--build", "--reps", "1", "--profiler", "none"] "" 35000
    let buildLogAfterAll ← readBuildLog
    let rBuildFalseErr ← execClean #[melBin, "diagnose", "--config", buildCfg, "--bench", "b_nobuild", "--build", "--reps", "1", "--profiler", "none"] "" 15000
    let diagBuildOk :=
      rBuildListErr.exitCode == 1 && rBuildListErr.stderr.contains "--list requires a suite" &&
      rBuildSmokeErr.exitCode == 1 && rBuildSmokeErr.stderr.contains "--smoke requires a suite" &&
      rBuildProfCasesErr.exitCode == 1 && rBuildProfCasesErr.stderr.contains "--profile-cases requires a suite" &&
      buildLogAfterFailFast.isEmpty &&
      rBuildAll.succeeded &&
      buildLogAfterAll == ["custom", "top"] &&
      rBuildFalseErr.exitCode == 1 && rBuildFalseErr.stderr.contains "no build_cmd"
    if !diagBuildOk then
      IO.eprintln s!"  p1 diagBuild fail: list={rBuildListErr.exitCode} smoke={rBuildSmokeErr.exitCode} pc={rBuildProfCasesErr.exitCode} preLog={buildLogAfterFailFast} all={rBuildAll.exitCode}({rBuildAll.stderr}) postLog={buildLogAfterAll} noBuild={rBuildFalseErr.exitCode}"
    check "diagnose --all --build deduplicates custom/inherited/build_cmd=false builds and validates --list/--smoke/--profile-cases before building"
      diagBuildOk

    -- 2f. Default suite present under `--all -k` (diagnose, local probe, git-ref probe),
    --     `probe --metric`/`--no-warmup` in `--cmd-base`/`--cmd-cand` & git-ref modes,
    --     `--no-warmup` parity mismatch + `READY` steady-state (`Time` summary header)
    let readyPy := (repo / "ready_work.py").toString
    IO.FS.writeFile ⟨readyPy⟩ (
      "import os, sys\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "s = sum(i * i for i in range(60000))\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
      "print(sys.argv[1], s >= 0)\n")
    let mixedSuiteCfg := (repo / "mixed_suite.toml").toString
    IO.FS.writeFile ⟨mixedSuiteCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nblocks = 4\n" ++
      "[[benchmarks]]\nid = \"def_suite\"\nsuite = true\ncommand = \"" ++ pyBin ++ " " ++ suitePy ++ "\"\n" ++
      "[[benchmarks]]\nid = \"plain_m\"\nmetric = \"user\"\ncommand = \"" ++ pyBin ++ " " ++ workPy ++ " {input}\"\n" ++
      "[benchmarks.matrix]\ninput = [\"alpha\", \"beta\"]\n" ++
      "[[benchmarks]]\nid = \"ready_m\"\ncommand = \"" ++ pyBin ++ " " ++ readyPy ++ " {input}\"\n" ++
      "[benchmarks.matrix]\ninput = [\"r1\", \"r2\"]\n" ++
      "[[benchmarks]]\nid = \"suite_mat\"\ndefault = false\nsuite = true\ncommand = \"" ++ pyBin ++ " " ++ suitePy ++ "\"\n" ++
      "[benchmarks.matrix]\nenv = { TAG = [\"t1\", \"t2\"] }\n")
    let mismatchCfg := (repo / "mismatch.toml").toString
    IO.FS.writeFile ⟨mismatchCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\nid = \"def_suite\"\nsuite = true\ncommand = \"" ++ pyBin ++ " " ++ suitePy ++ "\"\n" ++
      "[[benchmarks]]\nid = \"bad_plain\"\nmetric = \"user\"\ncommand = \"" ++ pyBin ++ " -c 'import os; print(os.environ.get(\\\"SIDE\\\", \\\"x\\\"))'\"\n")
    let relTool := (repo / "bin_tool.sh").toString
    IO.FS.writeFile ⟨relTool⟩ (
      "#!/bin/sh\n" ++
      "if [ \"$1\" = \"--flag\" ]; then shift; fi\n" ++
      "exec \"" ++ pyBin ++ "\" \"" ++ workPy ++ "\" \"$@\"\n")
    let _ ← execTimed #["/bin/chmod", "+x", relTool] "" 5000
    let verifyAbsCfg := (repo / "verify_abs.toml").toString
    IO.FS.writeFile ⟨verifyAbsCfg⟩ (
      "build_cmd = false\n" ++
      "[objectives]\nrope_percent = 500\nmax_regression_percent = 500\nblocks = 4\n" ++
      "[runtimes.rt_rel_args]\nexe = \"./bin_tool.sh\"\nargs = [\"--flag\"]\njit = false\n" ++
      "[matrix]\nruntime = [\"rt_rel_args\"]\n" ++
      "[[benchmarks]]\nid = \"mat_rt\"\nmetric = \"user\"\nblocks = 4\ncommand = \"{runtime} {input}\"\n" ++
      "[benchmarks.matrix]\ninput = [\"alpha\", \"beta\"]\n" ++
      "[[benchmarks]]\nid = \"single_mat\"\ncommand = \"{runtime} single\"\n" ++
      "[[verify]]\nname = \"check_abs_bin\"\ncommand = \"/bin/sh -c 'case \\\"$RPYLEAN_BIN\\\" in /*) test -x \\\"$RPYLEAN_BIN\\\" ;; *) exit 1 ;; esac'\"\n" ++
      "env = { RPYLEAN_BIN = \"{runtime_exe}\" }\n")
    let foldedProf := (dir / "sample.folded").toString
    IO.FS.writeFile ⟨foldedProf⟩ "main;foo 50\nmain;bar 50\n"
    runGitP1 #["add", "."]
    runGitP1 #["commit", "-q", "-m", "add phase1 regression fixtures"]

    let rMixDiagAll ← execClean #[melBin, "diagnose", "--config", mixedSuiteCfg, "--all", "-k", "alpha", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let rMixPrbLoc ← execClean #[melBin, "probe", "--config", mixedSuiteCfg, "--all", "-k", "alpha", "--base-env", "SIDE=base", "--cand-env", "SIDE=cand", "--reps", "1", "--no-warmup", "--metric", "user", "--json"] "" 30000
    let rMixPrbGit ← execClean #[melBin, "probe", "--config", mixedSuiteCfg, "--all", "-k", "alpha", "--base", "HEAD", "--cand", "WORKTREE", "--reps", "1", "--no-warmup", "--metric", "minor-faults", "--json"] "" 35000
    let rCmdPrb ← execClean #[melBin, "probe", "--cmd-base", s!"{pyBin} {workPy} a", "--cmd-cand", s!"{pyBin} {workPy} a", "--reps", "1", "--no-warmup", "--metric", "user", "--profiler", "none", "--json"] "" 25000
    let rParityNoWarm ← execClean #[melBin, "probe", "--cmd-base", s!"{pyBin} -c 'print(1)'", "--cmd-cand", s!"{pyBin} -c 'print(2)'", "--reps", "1", "--no-warmup", "--profiler", "none"] "" 20000
    let rReadyPrb ← execClean #[melBin, "probe", "--cmd-base", s!"{pyBin} {readyPy} x", "--cmd-cand", s!"{pyBin} {readyPy} x", "--reps", "1", "--no-warmup", "--profiler", "none", "--json"] "" 25000
    let rReadyDiag ← execClean #[melBin, "diagnose", "--config", mixedSuiteCfg, "--bench", "ready_m", "--reps", "1", "--profiler", "none"] "" 30000
    let rSuiteMatDiag ← execClean #[melBin, "diagnose", "--config", mixedSuiteCfg, "--bench", "suite_mat", "-k", "only_suite_case", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let rMixSuiteParity ← execClean #[melBin, "probe", "--config", mismatchCfg, "--all", "--base-env", "SIDE=base", "--cand-env", "SIDE=cand", "--reps", "1"] "" 30000
    let mixedAndNoWarmOk :=
      rMixDiagAll.succeeded &&
      (rMixPrbLoc.succeeded && match Lean.Json.parse rMixPrbLoc.stdout with
        | .ok j => match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 && (arr[0]?.bind fun b => (b.getObjValAs? String "metric").toOption) == some "user"
          | _ => false
        | .error _ => false) &&
      (rMixPrbGit.succeeded && match Lean.Json.parse rMixPrbGit.stdout with
        | .ok j => match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 && (arr[0]?.bind fun b => (b.getObjValAs? String "metric").toOption) == some "minor-faults"
          | _ => false
        | .error _ => false) &&
      (rCmdPrb.succeeded && match Lean.Json.parse rCmdPrb.stdout with
        | .ok j =>
          (j.getObjValAs? String "metric").toOption == some "user" &&
          (j.getObjValAs? Bool "warmup").toOption == some false
        | .error _ => false) &&
      (rParityNoWarm.exitCode == 5) &&
      (rReadyPrb.succeeded && match Lean.Json.parse rReadyPrb.stdout with
        | .ok j =>
          (j.getObjValAs? String "timing_mode").toOption == some "steady_state" &&
          (j.getObjValAs? Bool "warmup").toOption == some false
        | .error _ => false) &&
      (rReadyDiag.succeeded && rReadyDiag.stdout.contains "Summary (2 cells):" &&
       rReadyDiag.stdout.contains "Time" && !rReadyDiag.stdout.contains "Cell             Wall") &&
      (rSuiteMatDiag.succeeded && match Lean.Json.parse rSuiteMatDiag.stdout with
        | .ok j => match j.getObjVal? "benchmarks" with
          | .ok (Lean.Json.arr arr) => arr.size == 2
          | _ => false
        | .error _ => false) &&
      (rMixSuiteParity.exitCode == 5 &&
       rMixSuiteParity.stdout.contains "Summary (2 cells):" &&
       rMixSuiteParity.stdout.contains "PARITY_MISMATCH")
    if !mixedAndNoWarmOk then
      IO.eprintln s!"  p1 mixed/noWarm fail: dAll={rMixDiagAll.exitCode}({rMixDiagAll.stderr}) pLoc={rMixPrbLoc.exitCode}({rMixPrbLoc.stderr}) pGit={rMixPrbGit.exitCode}({rMixPrbGit.stderr}) cmd={rCmdPrb.exitCode} par={rParityNoWarm.exitCode} rdyP={rReadyPrb.exitCode} rdyD={rReadyDiag.exitCode}({rReadyDiag.stdout}) sMat={rSuiteMatDiag.exitCode}({rSuiteMatDiag.stderr}) mixPar={rMixSuiteParity.exitCode}({rMixSuiteParity.stdout}|{rMixSuiteParity.stderr})"
    check "Default suite narrowing under --all -k, probe --metric/--no-warmup in cmd/git/READY/PARITY_MISMATCH modes, diagnose suite-matrix -k, and steady-state Time summary header all work"
      mixedAndNoWarmOk

    -- 2g. Local A/B `-k "@<rt>"` matching, single-cell `[matrix]` rejecting `-k`,
    --     `diagnose --bench <matrix> --profile` `-k` & hint (no `--extra`),
    --     git-ref `[[verify]]` `{runtime_exe}` absolute path resolution with `rtArgs`,
    --     and all-opt-in bare default failing closed across diagnose/scale/probe/compare
    let rSymRtFilt ← execClean #[melBin, "probe", "--config", verifyAbsCfg, "--bench", "mat_rt", "--runtime", "rt_rel_args", "--cand-env", "SIDE=cand", "-k", "alpha+@rt_rel_args", "--reps", "1", "--no-warmup", "--profiler", "none", "--json"] "" 25000
    let rSingleMatDiag ← execClean #[melBin, "diagnose", "--config", verifyAbsCfg, "--bench", "single_mat", "-k", "single_mat", "--reps", "1", "--profiler", "none"] "" 15000
    let rSingleMatPrb ← execClean #[melBin, "probe", "--config", verifyAbsCfg, "--bench", "single_mat", "--cand-env", "SIDE=cand", "-k", "single_mat", "--reps", "1"] "" 15000
    let rProfMat1 ← execClean #[melBin, "diagnose", "--config", verifyAbsCfg, "--bench", "mat_rt", "-k", "beta", "--profile", foldedProf, "--reps", "1", "--json"] "" 25000
    let rProfMat2Err ← execClean #[melBin, "diagnose", "--config", verifyAbsCfg, "--bench", "mat_rt", "-k", "alpha,beta", "--profile", foldedProf, "--reps", "1"] "" 15000
    let rProfMatNote ← execClean #[melBin, "diagnose", "--config", verifyAbsCfg, "--bench", "mat_rt", "--profile", foldedProf, "--reps", "1"] "" 25000
    let rGitVerifyAbs ← execClean #[melBin, "compare", "--config", verifyAbsCfg, "--bench", "mat_rt", "-k", "alpha", "--runtime", "rt_rel_args", "--base", "HEAD", "--cand", "WORKTREE", "--blocks", "4", "--min-win-blocks", "4", "--json"] "" 35000
    let rAllOptBareDiag ← execClean #[melBin, "diagnose", "--config", allOptCfg, "--reps", "1", "--profiler", "none"] "" 15000
    let rAllOptBareScale ← execClean #[melBin, "diagnose", "--config", allOptCfg, "--scale", "--scales", "1,2,3"] "" 15000
    let rAllOptBarePrb ← execClean #[melBin, "probe", "--config", allOptCfg, "--cand-env", "SIDE=cand", "--reps", "1"] "" 15000
    let rAllOptBareCmp ← execClean #[melBin, "compare", "--config", allOptCfg, "--base", "HEAD", "--cand", "WORKTREE"] "" 15000
    let rAllOptOfflineProf ← execClean #[melBin, "diagnose", "--config", allOptCfg, "--profile", foldedProf] "" 15000
    let reviewRegsOk :=
      (rSymRtFilt.succeeded && match Lean.Json.parse rSymRtFilt.stdout with
        | .ok j => (j.getObjValAs? String "benchmark_id").toOption == some "mat_rt[input=alpha]"
        | .error _ => false) &&
      (rSingleMatDiag.exitCode == 1 && rSingleMatDiag.stderr.contains "requires a suite or multi-cell matrix benchmark") &&
      (rSingleMatPrb.exitCode == 1 && rSingleMatPrb.stderr.contains "requires a suite or multi-cell matrix benchmark") &&
      (rProfMat1.succeeded && match Lean.Json.parse rProfMat1.stdout with
        | .ok j => (j.getObjValAs? String "benchmark_id").toOption == some "mat_rt[input=beta]"
        | .error _ => false) &&
      (rProfMat2Err.exitCode == 1 && rProfMat2Err.stderr.contains "--profile requires a single benchmark cell") &&
      (rProfMatNote.succeeded && rProfMatNote.stderr.contains "using first cell" && !rProfMatNote.stderr.contains "--extra") &&
      (rGitVerifyAbs.succeeded && match Lean.Json.parse rGitVerifyAbs.stdout with
        | .ok j => match j.getObjVal? "verify" with
          | .ok (Lean.Json.arr arr) =>
            arr.size == 1 && (arr[0]?.bind fun v => (v.getObjValAs? Bool "passed").toOption) == some true
          | _ => false
        | .error _ => false) &&
      (rAllOptBareDiag.exitCode == 1 && rAllOptBareDiag.stderr.contains "no default benchmark") &&
      (rAllOptBareScale.exitCode == 1 && rAllOptBareScale.stderr.contains "no default benchmark") &&
      (rAllOptBarePrb.exitCode == 1 && rAllOptBarePrb.stderr.contains "no default benchmark") &&
      (rAllOptBareCmp.exitCode == 1 && rAllOptBareCmp.stderr.contains "no default benchmark") &&
      rAllOptOfflineProf.succeeded
    if !reviewRegsOk then
      IO.eprintln s!"  p1 reviewRegs fail: symRt={rSymRtFilt.exitCode}({rSymRtFilt.stderr}) smD={rSingleMatDiag.exitCode} smP={rSingleMatPrb.exitCode} pm1={rProfMat1.exitCode}({rProfMat1.stderr}) pm2={rProfMat2Err.exitCode} pmN={rProfMatNote.exitCode}({rProfMatNote.stderr}) gitV={rGitVerifyAbs.exitCode}({rGitVerifyAbs.stdout}|{rGitVerifyAbs.stderr}) bare=({rAllOptBareDiag.exitCode},{rAllOptBareScale.exitCode},{rAllOptBarePrb.exitCode},{rAllOptBareCmp.exitCode},{rAllOptOfflineProf.exitCode})"
    check "Local A/B -k @runtime matching, single-cell [matrix] -k rejection, --profile matrix -k & hint, git-ref {runtime_exe} abs-path verify with rtArgs, and all-opt-in bare fail-closed all work"
      reviewRegsOk

def main (args : List String) : IO Unit := do
  if args == ["batch1"] then
    testBatch1
    IO.println "\nBATCH 1 TESTS PASSED!"
    return
  if args == ["phase1"] then
    testRpyleanPhase1
    IO.println "\nPHASE 1 TESTS PASSED!"
    return
  testExec
  testConfig
  testStats
  testProfile
  testScaling
  testGit
  testSuite
  testStoreAndWorkflow
  testCli
  testCliUvLive
  testOutputConventions
  testCliSimplification
  testMultiCellProbeAndOverrides
  testLanguageAgnosticWorkerProtocol
  testPolyglotAndWarmWorktrees
  testDoctorAndDeepProfiling
  testBatch1
  testRpyleanPhase1
  IO.println "\nALL TESTS PASSED!"
