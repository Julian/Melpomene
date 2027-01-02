import Test.Common
import Test.Exec
import Test.Config
import Test.Profile
import Test.ProfileTiming
import Test.Suite
import Test.UvLive
import Test.CliCore
import Test.CliMatrix
import Test.Cli

def main (args : List String) : IO Unit := do
  Test.Common.resetPassCount
  if args == ["batch1"] then
    Test.Cli.runBatch1Tests
    let n ← Test.Common.getPassCount
    IO.println s!"\nBATCH 1 TESTS PASSED! ({n} checks)"
    return
  if args == ["phase1"] then
    Test.Cli.runPhase1Tests
    let n ← Test.Common.getPassCount
    IO.println s!"\nPHASE 1 TESTS PASSED! ({n} checks)"
    return
  Test.Exec.runExecTests
  Test.Config.runConfigTests
  Test.Profile.runProfileTests
  Test.ProfileTiming.runProfileTimingTests
  Test.Suite.runSuiteTests
  Test.CliCore.runCliCoreTests
  Test.UvLive.runUvLiveTests
  Test.CliMatrix.runCliMatrixTests
  Test.Cli.runCliTests
  let n ← Test.Common.getPassCount
  IO.println s!"\nALL TESTS PASSED! ({n} checks)"
