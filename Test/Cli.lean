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

namespace Test.Cli

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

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
  let rep0Meta : CaptureNoteMeta := {
    warnings           := #["warn0"]
    zeroSampleNote?    := some "jfr captured 0 cpu samples"
    jfrFallbackReason? := some "async-profiler not found"
    jfrNativeWeight    := 0
    jfrTotalWeight     := 100
  }
  let rep1Meta : CaptureNoteMeta := {
    warnings        := #["warn0", "warn1"]
    jfrNativeWeight := 80
    jfrTotalWeight  := 100
  }
  let mergedMeta := rep0Meta.merge rep1Meta
  let tinyNatMeta : CaptureNoteMeta := {
    jfrFallbackReason? := some "async-profiler not found"
    jfrNativeWeight    := 1
    jfrTotalWeight     := 100000
  }
  let clampNatMeta : CaptureNoteMeta := { jfrNativeWeight := 500, jfrTotalWeight := 100 }
  let liveHelpersOk :=
    asprofAgentOpts .cpu "/tmp/a.jfr" == "start,event=cpu,interval=1ms,file=/tmp/a.jfr" &&
    asprofAgentOpts .wall "/tmp/a.jfr" == "start,event=wall,interval=1ms,file=/tmp/a.jfr" &&
    asprofAgentOpts .lock "/tmp/a.jfr" == "start,event=lock,lock=10us,file=/tmp/a.jfr" &&
    asprofAgentOpts .alloc "/tmp/a.jfr" == "start,event=alloc,alloc=512k,file=/tmp/a.jfr" &&
    (({} : CaptureNoteMeta).addWarning "  dup " |>.addWarning "dup" |>.addWarning "" |>.addWarning "next").warnings == #["dup", "next"] &&
    mergedMeta.render 200 ==
      some "warn0; warn1; async-profiler not found (using JFR fallback); 40.00% of samples were in native JNI/FFI frames invisible to JFR (install async-profiler for mixed Java+native stacks)" &&
    rep0Meta.render 0 ==
      some "warn0; jfr captured 0 cpu samples; async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)" &&
    (clampNatMeta.render 100 |>.map (·.contains "100.00%") |>.getD false) &&
    tinyNatMeta.render 100000 ==
      some "async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)" &&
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
    --     --no-build + --force-build fails closed; corrupt/deleted/symlinked .base.warm_state.json
    --     fail closed; valid version=1 .base/.cand.warm_state.json exist before clean and are removed after
    IO.FS.writeFile ⟨failToggle⟩ "fail\n"
    let rWFail ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--force-build"] "" 30000
    IO.FS.removeFile ⟨failToggle⟩
    let rWAfterFail ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base10 ← countBuilds s!"b1:{baseSlotPath}"
    let baseStateFile := worktreesDir warmRepo.toString / warmSlotStateFile "base"
    let candStateFile := worktreesDir warmRepo.toString / warmSlotStateFile "cand"
    let checkStateJsonV1 (p : System.FilePath) : IO Bool := do
      if (← lstatType? p) != some .file then return false
      let raw ← try IO.FS.readFile p catch _ => return false
      return match Lean.Json.parse raw with
        | .ok j => (j.getObjValAs? Nat "version").toOption == some 1
        | .error _ => false
    let stateValidBefore := (← checkStateJsonV1 baseStateFile) && (← checkStateJsonV1 candStateFile)
    -- Corrupt .base.warm_state.json fails closed (must rebuild, never trust stale stamp)
    IO.FS.writeFile baseStateFile "{corrupt warm state"
    let rWCorrupt ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base11 ← countBuilds s!"b1:{baseSlotPath}"
    let corruptRecoveredV1 ← checkStateJsonV1 baseStateFile
    -- Deleted .base.warm_state.json fails closed (must rebuild and recreate valid version=1 JSON)
    IO.FS.removeFile baseStateFile
    let rWDeleted ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let b1Base12 ← countBuilds s!"b1:{baseSlotPath}"
    let deletedRecoveredV1 ← checkStateJsonV1 baseStateFile
    -- Symlinked .base.warm_state.json fails closed without modifying target
    let symGuard := dir / "warm_state_sym_guard.txt"
    IO.FS.writeFile symGuard "do_not_touch\n"
    IO.FS.removeFile baseStateFile
    let _ ← execTimed #["ln", "-s", "--", symGuard.toString, baseStateFile.toString] "" 5000
    let rWSymFail ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let symGuardIntact := (← IO.FS.readFile symGuard) == "do_not_touch\n"
    IO.FS.removeFile baseStateFile
    let rWRestore ← execClean #[melBin, "probe", "--config", warmCfg, "--bench", "b1", "--base", "v1", "--cand", "v2", "--reps", "1", "--profiler", "none", "--json"] "" 30000
    let stateValidPreClean := (← checkStateJsonV1 baseStateFile) && (← checkStateJsonV1 candStateFile)
    let rConflictBuild ← execClean #[melBin, "compare", "--config", warmCfg, "--bench", "b1", "--no-build", "--force-build"] "" 10000
    let rCleanW ← execClean #[melBin, "store", "cache", "--clean", "--config", warmCfg] "" 10000
    let stateFilesGone := !(← baseStateFile.pathExists) && !(← candStateFile.pathExists)
    let failAndCleanOk := !rWFail.succeeded && rWAfterFail.succeeded && b1Base10 == 12 &&
      stateValidBefore &&
      rWCorrupt.succeeded && b1Base11 == 13 && corruptRecoveredV1 &&
      rWDeleted.succeeded && b1Base12 == 14 && deletedRecoveredV1 &&
      !rWSymFail.succeeded && symGuardIntact &&
      rWRestore.succeeded && stateValidPreClean &&
      rConflictBuild.exitCode == 1 && rConflictBuild.stderr.contains "--no-build and --force-build cannot be combined" &&
      rCleanW.succeeded && stateFilesGone
    if !(warmHitOk && forceBuildOk && delInvalidateOk && shareInvalidateOk && multiTaskOk && twoRefOk && failAndCleanOk) then
      IO.eprintln s!"  warm stamp fail: hit={warmHitOk}({b1Base1},{b1Live1},{b1Base2},{b1Live2}) force={forceBuildOk}({b1Base3}) del={delInvalidateOk}({b1Base4}) share={shareInvalidateOk}({b1Base5},{b1Base6},{b1BaseRev},{b1BaseCf1},{b1BaseCf2},{b1BaseNoSh1},{b1BaseNoSh2}) multi={multiTaskOk}({b2Base1},{b1Base7},{b2Base2}) twoRef={twoRefOk}({b1Cand1},{b1Base8},{b1Cand2},{b1Base9},{b1Cand3}) failClean={failAndCleanOk}({b1Base10},{b1Base11},{b1Base12},v1={stateValidBefore}/{corruptRecoveredV1}/{deletedRecoveredV1}/{stateValidPreClean},symFail={!rWSymFail.succeeded}/{symGuardIntact},gone={stateFilesGone})"
    check "Warm worktree build-stamp caching skips unchanged base builds, supports multi-task stamps & --force-build, fails closed on corrupt/deleted/symlinked .warm_state.json, and cleans .warm_state.json"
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

private def testCliPreParserAndRopeRegressions : IO Unit := do
  let pyBin := (← findInPath "python3").getD "python3"
  let melBin := (← IO.FS.realPath ⟨".lake/build/bin/mel"⟩).toString
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir

    -- 1. CLI --rope 1.235 rounds to 124 bps (not 123 bps!), and --rope 1.234 rounds to 123 bps.
    --    Synthetic worker emits base=1,000,000 ns and cand=987,650 ns (exact -123.5 bps):
    --    with rope=124 bps -> EQUIVALENT; with rope=123 bps -> DOMINANT_WIN.
    let ropeWorker := (dir / "rope_worker.py").toString
    IO.FS.writeFile ⟨ropeWorker⟩ (
      "import json, sys\n" ++
      "ns = 987650 if sys.argv[1] == 'cand' else 1000000\n" ++
      "for line in sys.stdin:\n" ++
      "    req = json.loads(line)\n" ++
      "    if req['cmd'] == 'init':\n" ++
      "        print(json.dumps({'protocol': 1, 'cases': [{'id': 'c1', 'iters': 10, 'warmup_iters': 0}]}), flush=True)\n" ++
      "    elif req['cmd'] == 'run':\n" ++
      "        print(json.dumps({'iters': req['iters'], 'total_ns': ns, 'parity': 'ok'}), flush=True)\n" ++
      "    elif req['cmd'] == 'quit':\n" ++
      "        break\n")
    let rRope1235 ← execClean #[melBin, "compare", "--suite",
      "--cmd-base", s!"{pyBin} {ropeWorker} base",
      "--cmd-cand", s!"{pyBin} {ropeWorker} cand",
      "--rope", "1.235", "--layout-floor", "0", "--blocks", "8", "--min-win-blocks", "8", "--json"] "" 30000
    let rRope1234 ← execClean #[melBin, "compare", "--suite",
      "--cmd-base", s!"{pyBin} {ropeWorker} base",
      "--cmd-cand", s!"{pyBin} {ropeWorker} cand",
      "--rope", "1.234", "--layout-floor", "0", "--blocks", "8", "--min-win-blocks", "8", "--json"] "" 30000
    let rRopeBad1 ← execClean #[melBin, "compare", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo a", "--rope", "-0.0"] "" 10000
    let rRopeBad2 ← execClean #[melBin, "compare", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo a", "--rope", "1.5%"] "" 10000
    let rRopeBad3 ← execClean #[melBin, "compare", "--cmd-base", "/bin/echo a", "--cmd-cand", "/bin/echo a", "--rope", "1e2"] "" 10000
    let verdictOf (r : ExecResult) : Option String :=
      match Lean.Json.parse r.stdout with
      | .ok j    => (j.getObjValAs? String "verdict").toOption
      | .error _ => none
    let ropeOk :=
      rRope1235.succeeded && verdictOf rRope1235 == some "EQUIVALENT" &&
      rRope1234.succeeded && verdictOf rRope1234 == some "DOMINANT_WIN" &&
      !rRopeBad1.succeeded && !rRopeBad2.succeeded && !rRopeBad3.succeeded
    if !ropeOk then
      IO.eprintln s!"  cli rope fail: r1235={rRope1235.exitCode}({verdictOf rRope1235}|{rRope1235.stderr}) r1234={rRope1234.exitCode}({verdictOf rRope1234}|{rRope1234.stderr}) bad=({rRopeBad1.exitCode},{rRopeBad2.exitCode},{rRopeBad3.exitCode})"
    check "CLI --rope 1.235 rounds to 124 bps (EQUIVALENT at -123.5 bps) while --rope 1.234 rounds to 123 bps (DOMINANT_WIN), and invalid --rope values fail closed"
      ropeOk

    -- 2. Direct unit tests for Melpomene.Cli.preparseCliArgs (per-subcommand value flags & missing values)
    let emptyPre : Melpomene.Cli.CliPreparse := {}
    let preparseUnitOk :=
      Melpomene.Cli.preparseCliArgs ["compare", "--reps", "--", "--scale", "2"] ==
        (["compare", "--reps"], ({ suitePassArgs := #["--scale", "2"] } : Melpomene.Cli.CliPreparse)) &&
      Melpomene.Cli.preparseCliArgs ["diagnose", "--reps", "--", "--scale", "2"] ==
        (["diagnose", "--reps", "--", "--scale", "2"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--base-args", "foo", "--base-args"] ==
        (["compare", "--base-args"], ({ baseArgsRaw := #["foo"] } : Melpomene.Cli.CliPreparse)) &&
      Melpomene.Cli.preparseCliArgs ["store", "--", "--scale", "2"] ==
        (["store", "--", "--scale", "2"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["diagnose", "--base-env", "FOO=1"] ==
        (["diagnose", "--base-env", "FOO=1"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--bench", "--base-args", "--base-args", "--x"] ==
        (["compare", "--bench", "--base-args"], ({ baseArgsRaw := #["--x"] } : Melpomene.Cli.CliPreparse)) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--extra", "fmt", "--bench"] ==
        (["compare", "--extra", "fmt", "--bench"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["diagnose", "--extra", "fmt", "--reps"] ==
        (["diagnose", "--extra", "fmt", "--reps"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--extra", "fmt", "--base-args"] ==
        (["compare", "--extra", "fmt", "--base-args"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--extra", "fmt", "--extra"] ==
        (["compare", "--extra", "fmt", "--extra"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "--base-args=", "--base-env="] ==
        (["compare"], ({ baseArgsRaw := #[""], baseEnvRaw := #[""] } : Melpomene.Cli.CliPreparse)) &&
      Melpomene.Cli.preparseCliArgs ["compare", "-k", "--base-args"] ==
        (["compare", "-k", "--base-args"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["compare", "-k", "--", "--scale", "2"] ==
        (["compare", "-k", "--", "--scale", "2"], emptyPre) &&
      Melpomene.Cli.preparseCliArgs ["doctor", "--", "--foo"] ==
        (["doctor", "--", "--foo"], emptyPre)
    check "Melpomene.Cli.preparseCliArgs enforces per-subcommand value flags, -- splitting, and trailing missing-value preservation"
      preparseUnitOk

    -- 3. CLI pre-parser & --base-env/--cand-env live subprocess regressions
    let dummyCfg := (dir / "preparser.toml").toString
    IO.FS.writeFile ⟨dummyCfg⟩ (
      "build_cmd = false\n" ++
      "[[benchmarks]]\n" ++
      "id = \"b1\"\n" ++
      "command = \"/bin/echo ok\"\n")
    -- (a) `mel store -- --scale 2` and `mel store show -- --bad-name` do NOT split `--` into suitePassArgs
    let rStoreDash ← execClean #[melBin, "store", "--", "--scale", "2"] dir.toString 10000
    let rStoreShowDash ← execClean #[melBin, "store", "show", "--", "--bad-name"] dir.toString 10000
    -- (b) `mel compare --base-env MEL_SUITE_SEED=1` (and TARGET_MS / MEL_TIMING_FD) rejected
    let rBaseSeed ← execClean #[melBin, "compare", "--config", dummyCfg, "--bench", "b1",
      "--base-env", "MEL_SUITE_SEED=1"] "" 10000
    let rCandTarget ← execClean #[melBin, "compare", "--config", dummyCfg, "--bench", "b1",
      "--cand-env", "MEL_SUITE_TARGET_MS=10"] "" 10000
    let rBaseTiming ← execClean #[melBin, "compare", "--config", dummyCfg, "--bench", "b1",
      "--base-env", "MEL_TIMING_FD=3"] "" 10000
    -- (c) `mel diagnose --base-env FOO=1` (single & repeated) rejected as unknown flag (NOT stripped by compare's flag list!)
    let rDiagBaseEnv1 ← execClean #[melBin, "diagnose", "--base-env", "FOO=1", "--cmd", "/bin/echo ok"] "" 10000
    let rDiagBaseEnv2 ← execClean #[melBin, "diagnose", "--base-env", "FOO=1", "--base-env", "BAR=2", "--cmd", "/bin/echo ok"] "" 10000
    -- (d) `mel compare --bench --base-args` treats `--base-args` as value of `--bench` (not repeatable flag!)
    let rBenchVal1 ← execClean #[melBin, "compare", "--config", dummyCfg, "--bench", "--base-args"] "" 10000
    let rBenchVal2 ← execClean #[melBin, "compare", "--config", dummyCfg, "--bench", "--base-args",
      "--base-args", "--x", "--base-args", "--y"] "" 10000
    -- (e) Coalesced `--extra` before trailing dangling flags emits `Missing argument for flag`,
    --     and `doctor -- --foo` does not treat `--` as suite passthrough!
    let rDangleBench ← execClean #[melBin, "compare", "--extra", "fmt", "--bench"] "" 10000
    let rDangleReps ← execClean #[melBin, "diagnose", "--extra", "fmt", "--reps"] "" 10000
    let rDangleBaseArgs ← execClean #[melBin, "compare", "--extra", "fmt", "--base-args"] "" 10000
    let rDangleExtra ← execClean #[melBin, "compare", "--extra", "fmt", "--extra"] "" 10000
    let rDocDash ← execClean #[melBin, "doctor", "--", "--foo"] "" 10000
    let preParserOk :=
      !rStoreDash.succeeded &&
      rStoreDash.stderr.contains "Redundant positional argument" &&
      !rStoreDash.stderr.contains "suite benchmark" &&
      !rStoreShowDash.succeeded &&
      rStoreShowDash.stderr.contains "invalid baseline name" &&
      rBaseSeed.exitCode == 1 && rBaseSeed.stderr.contains "MEL_SUITE_SEED" &&
      rCandTarget.exitCode == 1 && rCandTarget.stderr.contains "MEL_SUITE_TARGET_MS" &&
      rBaseTiming.exitCode == 1 && rBaseTiming.stderr.contains "MEL_TIMING_FD" &&
      !rDiagBaseEnv1.succeeded && (rDiagBaseEnv1.stderr ++ rDiagBaseEnv1.stdout).contains "base-env" &&
      !rDiagBaseEnv2.succeeded && (rDiagBaseEnv2.stderr ++ rDiagBaseEnv2.stdout).contains "base-env" &&
      rBenchVal1.exitCode == 1 && rBenchVal1.stderr.contains "benchmark '--base-args' not found" &&
      rBenchVal2.exitCode == 1 && rBenchVal2.stderr.contains "benchmark '--base-args' not found" &&
      !rDangleBench.succeeded && rDangleBench.stderr.contains "Missing argument for flag" &&
      !rDangleReps.succeeded && rDangleReps.stderr.contains "Missing argument for flag" &&
      !rDangleBaseArgs.succeeded && rDangleBaseArgs.stderr.contains "Missing argument for flag" &&
      !rDangleExtra.succeeded && rDangleExtra.stderr.contains "Missing argument for flag" &&
      !rDocDash.succeeded && !rDocDash.stderr.contains "suite benchmark"
    if !preParserOk then
      IO.eprintln s!"  cli preparser fail: storeDash={rStoreDash.exitCode}({rStoreDash.stderr}) storeShowDash={rStoreShowDash.exitCode}({rStoreShowDash.stderr}) baseSeed={rBaseSeed.exitCode}({rBaseSeed.stderr}) candTarget={rCandTarget.exitCode} baseTiming={rBaseTiming.exitCode} diag1={rDiagBaseEnv1.exitCode}({rDiagBaseEnv1.stderr}|{rDiagBaseEnv1.stdout}) diag2={rDiagBaseEnv2.exitCode}({rDiagBaseEnv2.stderr}|{rDiagBaseEnv2.stdout}) bv1={rBenchVal1.exitCode}({rBenchVal1.stderr}) bv2={rBenchVal2.exitCode}({rBenchVal2.stderr}) dangle=({rDangleBench.stderr}|{rDangleReps.stderr}|{rDangleBaseArgs.stderr}|{rDangleExtra.stderr}|{rDocDash.stderr})"
    check "CLI pre-parser rejects `store -- --scale 2`, `store show -- --bad-name`, `--base-env MEL_SUITE_SEED=1`, `diagnose --base-env FOO=1`, and preserves `--bench --base-args` as a flag value"
      preParserOk

def runBatch1Tests : IO Unit := testBatch1

def runPhase1Tests : IO Unit := testRpyleanPhase1

def runCliTests : IO Unit := do
  testDoctorAndDeepProfiling
  testBatch1
  testRpyleanPhase1
  testCliPreParserAndRopeRegressions

end Test.Cli
