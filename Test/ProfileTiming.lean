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

namespace Test.ProfileTiming

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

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

private def testProfileTimingWave1Regressions : IO Unit := do
  let pyBin := (← findInPath "python3").getD "python3"
  IO.FS.withTempDir fun tmpDir => do
    let tmpAbs ← IO.FS.realPath tmpDir
    -- 1a. withTimingFifo: stray background grandchild holding fd 3 open (`sleep 5`) does not stall `finish`
    let gcOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let holder ← IO.Process.spawn {
        cmd := "/bin/sh"
        args := #["-c", "exec 3>\"$1\"; printf 'READY\\n' >&3; sleep 0.01; printf 'DONE\\n' >&3; exec /bin/sleep 5",
                  "_", fifo.fifoPath]
        stdin := .null
        stdout := .null
        stderr := .null
      }
      try
        IO.sleep 80
        let t0 ← IO.monoNanosNow
        let ws ← fifo.finish true
        let t1 ← IO.monoNanosNow
        return (ws.size == 1 && (t1 - t0) < 2_500_000_000)
      finally
        try holder.kill catch _ => pure ()
        try let _ ← holder.wait catch _ => pure ()
    with
    | .ok ok => pure ok
    | .error _ => pure false

    -- 1b. withTimingFifo: failing child writing >20 KiB of non-NUL garbage without '\n' does not deadlock
    let spamChildOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let t0 ← IO.monoNanosNow
      let r ← execTimed (fifo.wrapArgv #[pyBin, "-c",
        "import os, sys; fd = int(os.environ['MEL_TIMING_FD']); os.write(fd, b'A' * 24576); sys.exit(1)"]) "" 5000
      let ws ← fifo.finish r.succeeded
      let t1 ← IO.monoNanosNow
      return (!r.succeeded && !r.timedOut && ws.isEmpty && (t1 - t0) < 3_000_000_000)
    with
    | .ok ok => pure ok
    | .error _ => pure false

    -- 1c. withTimingFifo: active writer filling FIFO with >20 KiB non-NUL garbage without '\n' while finish(false) runs
    let fullFifoOk ← match ← withTimingFifo tmpAbs fun fifo => do
      let spammer ← IO.Process.spawn {
        cmd := pyBin
        args := #["-c",
          "import os, sys\nfd = os.open(sys.argv[1], os.O_WRONLY)\nchunk = b'B' * 24576\ntry:\n    for _ in range(16):\n        os.write(fd, chunk)\nexcept OSError:\n    pass\n",
          fifo.fifoPath]
        stdin := .null
        stdout := .null
        stderr := .null
      }
      try
        IO.sleep 30
        let t0 ← IO.monoNanosNow
        let ws ← fifo.finish false
        let t1 ← IO.monoNanosNow
        return (ws.isEmpty && (t1 - t0) < 2_500_000_000)
      finally
        try spammer.kill catch _ => pure ()
        try let _ ← spammer.wait catch _ => pure ()
    with
    | .ok ok => pure ok
    | .error _ => pure false

    check "withTimingFifo returns promptly without deadlock on stray fd-3 grandchild and >20 KiB non-NUL garbage without newline"
      (gcOk && spamChildOk && fullFifoOk)

    -- 2. findJdkTool scrubs JAVA_TOOL_OPTIONS / _JAVA_OPTIONS / JDK_JAVA_OPTIONS
    let (sanEnv, sanUnset) := sanitizeJvmProbeEnv
      #[("KEEP", "1"), ("JAVA_TOOL_OPTIONS", "-XX:+Bogus"), ("_JAVA_OPTIONS", "-XX:+Bogus"), ("JDK_JAVA_OPTIONS", "-XX:+Bogus")]
      #["OTHER"]
    let sanOk :=
      sanEnv == #[("KEEP", "1")] &&
      sanUnset.contains "JAVA_TOOL_OPTIONS" &&
      sanUnset.contains "_JAVA_OPTIONS" &&
      sanUnset.contains "JDK_JAVA_OPTIONS" &&
      sanUnset.contains "OTHER"
    let fakeJdkHome := tmpAbs / "fake_jdk_home"
    let fakeJdkBin := fakeJdkHome / "bin"
    let fakeWrapDir := tmpAbs / "fake_java_wrap"
    IO.FS.createDirAll fakeJdkBin
    IO.FS.createDirAll fakeWrapDir
    let fakeTool := fakeJdkBin / "mel_fake_jdk_tool"
    IO.FS.writeFile fakeTool "#!/bin/sh\nexit 0\n"
    let fakeJava := fakeWrapDir / "java"
    IO.FS.writeFile fakeJava (
      "#!/bin/sh\n" ++
      "if [ -n \"${JAVA_TOOL_OPTIONS:-}\" ] || [ -n \"${_JAVA_OPTIONS:-}\" ] || [ -n \"${JDK_JAVA_OPTIONS:-}\" ]; then\n" ++
      "  echo 'poisoned JVM env leaked' >&2\n  exit 1\nfi\n" ++
      s!"echo '    java.home = {fakeJdkHome}' >&2\nexit 0\n")
    let _ ← execTimed #["/bin/chmod", "+x", fakeTool.toString, fakeJava.toString] "" 5000
    let fakeFound? ← findJdkTool (some fakeJava.toString) "mel_fake_jdk_tool" ""
      #[("JAVA_TOOL_OPTIONS", "-XX:+InvalidBogusFlag"),
        ("_JAVA_OPTIONS", "-XX:+InvalidBogusFlag"),
        ("JDK_JAVA_OPTIONS", "-XX:+InvalidBogusFlag")]
      #["JAVA_HOME"]
    let hostJfrOk ← match ← findJdkTool none "jfr" "" #[] #[] with
      | some _ =>
        let withBogus? ← findJdkTool none "jfr" "" #[("JAVA_TOOL_OPTIONS", "-XX:+InvalidBogusFlag")] #[]
        pure withBogus?.isSome
      | none => pure true
    check "findJdkTool scrubs JAVA_TOOL_OPTIONS=-XX:+InvalidBogusFlag cleanly (hermetic probe + host JDK if present)"
      (sanOk && fakeFound? == some fakeTool.toString && hostJfrOk)

    -- 3. mel_tachyon_attach.py fatal errors on <150 ms target fall back to .pyItimer instead of 0-sample exit 0
    let mockPkg := tmpAbs / "mock_tach_fatal_pkg"
    IO.FS.createDirAll (mockPkg / "profiling" / "sampling")
    IO.FS.writeFile (mockPkg / "profiling" / "__init__.py") ""
    IO.FS.writeFile (mockPkg / "profiling" / "sampling" / "__init__.py") ""
    IO.FS.writeFile (mockPkg / "profiling" / "sampling" / "__main__.py") (
      "import sys\n" ++
      "if '-o' in sys.argv:\n" ++
      "    out = sys.argv[sys.argv.index('-o') + 1]\n" ++
      "    with open(out, 'w') as f:\n" ++
      "        f.write('{\"meta\":{\"interval\":1},\"libs\":[],\"threads\":[]}')\n")
    IO.FS.writeFile (mockPkg / "profiling" / "sampling" / "sample.py") (
      "import errno, json, os\n" ++
      "def _trace(ev):\n" ++
      "    lp = os.environ.get('MEL_MOCK_TRACE_LOG', '')\n" ++
      "    if lp:\n" ++
      "        with open(lp, 'a', encoding='utf-8') as tf:\n" ++
      "            tf.write(ev + '\\n')\n" ++
      "class GeckoCollector:\n" ++
      "    def __init__(self, interval):\n" ++
      "        self.sample_count = 0\n" ++
      "        self.last_sample_time = 0.0\n" ++
      "    def collect(self, stack_frames, timestamps_us=None):\n" ++
      "        self.sample_count += 1\n" ++
      "    def collect_failed_sample(self):\n" ++
      "        pass\n" ++
      "    def export(self, out_path):\n" ++
      "        with open(out_path, 'w') as f:\n" ++
      "            json.dump({'meta': {'interval': 1}, 'libs': [], 'threads': []}, f)\n" ++
      "class SampleProfiler:\n" ++
      "    def __init__(self, pid, interval, all_threads=True, native=True):\n" ++
      "        _trace('init')\n" ++
      "        mode = os.environ.get('MEL_MOCK_FATAL_MODE', '')\n" ++
      "        if mode == 'init_rt':\n" ++
      "            raise RuntimeError('permission denied')\n" ++
      "        if mode == 'init_eperm':\n" ++
      "            raise OSError(errno.EPERM, 'denied')\n" ++
      "    def sample(self, collector, duration_sec=None):\n" ++
      "        _trace('sample')\n" ++
      "        mode = os.environ.get('MEL_MOCK_FATAL_MODE', '')\n" ++
      "        if mode == 'sample_rt':\n" ++
      "            raise RuntimeError('permission denied')\n" ++
      "        if mode == 'sample_eperm':\n" ++
      "            raise OSError(errno.EPERM, 'denied')\n")
    let fastTarget := (tmpAbs / "fast_tach_target.py").toString
    IO.FS.writeFile ⟨fastTarget⟩ (
      "import os, time\n" ++
      "fd = int(os.environ.get('MEL_TIMING_FD', '-1'))\n" ++
      "if fd >= 0: os.write(fd, b'READY\\n')\n" ++
      "t0 = time.monotonic()\n" ++
      "acc = 0\n" ++
      "while time.monotonic() - t0 < 0.09:\n" ++
      "    acc += sum(i * i for i in range(2000))\n" ++
      "if fd >= 0: os.write(fd, b'DONE\\n')\n" ++
      "print(acc)\n")
    let mut allFallbackOk := true
    for mode in #["init_rt", "init_eperm", "sample_rt", "sample_eperm"] do
      let tracePath := (tmpAbs / s!"tach_trace_{mode}.log").toString
      let res ← captureLiveProfile #[pyBin, fastTarget]
        (makeOwnershipFn ["fast_tach_target.py"] [tmpAbs.toString])
        .python 30000 "" #[
          ("PYTHONPATH", mockPkg.toString),
          ("MEL_MOCK_FATAL_MODE", mode),
          ("MEL_MOCK_TRACE_LOG", tracePath)
        ] none true
      let traceLines : List String ← do
        if ← System.FilePath.pathExists ⟨tracePath⟩ then
          let raw ← IO.FS.readFile ⟨tracePath⟩
          pure ((raw.splitOn "\n").filter (!·.isEmpty))
        else pure []
      let initCalls := traceLines.countP (· == "init")
      let sampleCalls := traceLines.countP (· == "sample")
      let traceOk :=
        if mode.startsWith "init_" then initCalls == 1 && sampleCalls == 0
        else initCalls == 1 && sampleCalls == 1
      match res with
      | .captured .python _ _ (some .pyItimer) true =>
        if !traceOk then
          IO.eprintln s!"  tachyon fatal ({mode}): unexpected call counts init={initCalls} sample={sampleCalls}"
          allFallbackOk := false
      | .captured opt _ _ sub? sc =>
        IO.eprintln s!"  tachyon fatal ({mode}): expected .pyItimer fallback, got {opt.asStr} sub={repr sub?} sc={sc} (init={initCalls} sample={sampleCalls})"
        allFallbackOk := false
      | .unavailable r =>
        IO.eprintln s!"  tachyon fatal ({mode}): unexpected unavailable: {r}"
        allFallbackOk := false
      | .failed e =>
        IO.eprintln s!"  tachyon fatal ({mode}): unexpected failed: {e}"
        allFallbackOk := false
    check "mel_tachyon_attach.py fatal RuntimeError/EPERM in __init__ or sample on <150 ms target aborts immediately (no retry) and falls back to .pyItimer"
      allFallbackOk

def runProfileTimingTests : IO Unit := do
  testProfileTimingAndJvm
  testGoalProfilingUpgrades
  testProfileTimingWave1Regressions

end Test.ProfileTiming
