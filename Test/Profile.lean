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

namespace Test.Profile

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

private def testReviewRegressions : IO Unit := do
  -- 1. `jfrProbeJsonHasCpuTimeSample` (structured JFR JSON: valid frames, empty events, failed, empty frames, sibling events, malformed JSON)
  let jfrCpuValidJson :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"app/Foo\"},\"name\":\"bar\"}}]}}}]}}"
  let jfrCpuEmptyEvents := "{\"recording\":{\"events\":[]}}"
  let jfrCpuFailedJson :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"failed\":true,\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"app/Foo\"},\"name\":\"bar\"}}]}}}]}}"
  let jfrCpuEmptyFrames :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.CPUTimeSample\",\"values\":{\"stackTrace\":{\"frames\":[]}}}]}}"
  let jfrCpuLossOnly :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.CPUTimeSampleLoss\",\"values\":{\"lostSamples\":12}}]}}"
  let jfrExecOnly :=
    "{\"recording\":{\"events\":[{\"type\":\"jdk.ExecutionSample\",\"values\":{\"stackTrace\":{\"frames\":[{\"method\":{\"type\":{\"name\":\"app/Foo\"},\"name\":\"bar\"}}]}}}]}}"
  let jfrCpuProbeOk :=
    jfrProbeJsonHasCpuTimeSample jfrCpuValidJson &&
    !jfrProbeJsonHasCpuTimeSample jfrCpuEmptyEvents &&
    !jfrProbeJsonHasCpuTimeSample jfrCpuFailedJson &&
    !jfrProbeJsonHasCpuTimeSample jfrCpuEmptyFrames &&
    !jfrProbeJsonHasCpuTimeSample jfrCpuLossOnly &&
    !jfrProbeJsonHasCpuTimeSample jfrExecOnly &&
    !jfrProbeJsonHasCpuTimeSample "{not valid json" &&
    !jfrProbeJsonHasCpuTimeSample ""
  check "jfrProbeJsonHasCpuTimeSample validates non-failed jdk.CPUTimeSample with frames and rejects empty/failed/sibling/malformed JSON" jfrCpuProbeOk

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
  testReviewRegressions

private def testProfileWave1Regressions : IO Unit := do
  -- 1. CaptureNoteMeta: addWarning dedup/trim/empty, multi-rep merge, zero-sample gating, clamping, 0.00% omission
  let mWarn := ({} : CaptureNoteMeta)
    |>.addWarning ""
    |>.addWarning "   \t  "
    |>.addWarning "  warnA  "
    |>.addWarning "warnA"
    |>.addWarning "warnB"
    |>.addWarning " warnB "
  let rep0 : CaptureNoteMeta := {
    warnings           := #["warnA"]
    zeroSampleNote?    := some "jfr captured 0 cpu samples"
    jfrFallbackReason? := some "async-profiler not found"
    jfrNativeWeight    := 0
    jfrTotalWeight     := 100
  }
  let rep1 : CaptureNoteMeta := {
    warnings           := #["warnA", "warnB"]
    jfrNativeWeight    := 80
    jfrTotalWeight     := 100
  }
  let merged := rep0.merge rep1
  let mergedRendered := merged.render 200
  let expectedMerged :=
    some "warnA; warnB; async-profiler not found (using JFR fallback); 40.00% of samples were in native JNI/FFI frames invisible to JFR (install async-profiler for mixed Java+native stacks)"
  let zeroRendered := rep0.render 0
  let clampMeta : CaptureNoteMeta := { jfrNativeWeight := 500, jfrTotalWeight := 100 }
  let clampRendered := clampMeta.render 100
  let tinyNatNoFb : CaptureNoteMeta := { jfrNativeWeight := 1, jfrTotalWeight := 100000 }
  let tinyNatWithFb : CaptureNoteMeta := {
    jfrFallbackReason? := some "async-profiler not found"
    jfrNativeWeight := 1
    jfrTotalWeight := 100000
  }
  let noteMetaOk :=
    mWarn.warnings == #["warnA", "warnB"] &&
    mergedRendered == expectedMerged &&
    zeroRendered == some "warnA; jfr captured 0 cpu samples; async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)" &&
    (clampRendered.map (·.contains "100.00%") |>.getD false) &&
    !(clampRendered.map (·.contains "500.00%") |>.getD true) &&
    tinyNatNoFb.render 100000 == none &&
    tinyNatWithFb.render 100000 == some "async-profiler not found (using JFR fallback; native JNI/FFI frames are invisible to JFR)" &&
    !(tinyNatWithFb.render 100000 |>.map (·.contains "0.00%") |>.getD true)
  check "CaptureNoteMeta addWarning, multi-rep merge, zero-sample suppression, natBps<=10000 clamp, and 0.00% omission" noteMetaOk

  -- 2. isSamplyUnavailableErr & isPerfUnavailableErr inspect ONLY stderr (never stdout) and respect wrote/timeout
  let stdoutOnlyErr : ExecResult := {
    status := .exited 1, timedOut := false, wallNs := 1,
    stdoutTruncated := false, stderrTruncated := false,
    stdoutBytes := "Permission denied".toUTF8,
    stderrBytes := ByteArray.empty
  }
  let stderrPermErr : ExecResult := {
    status := .exited 1, timedOut := false, wallNs := 1,
    stdoutTruncated := false, stderrTruncated := false,
    stdoutBytes := ByteArray.empty,
    stderrBytes := "Permission denied".toUTF8
  }
  let timedOutErr : ExecResult := { stderrPermErr with timedOut := true }
  let spawnFailErr : ExecResult := {
    status := .spawnFailed 2, timedOut := false, wallNs := 0,
    stdoutTruncated := false, stderrTruncated := false,
    stdoutBytes := ByteArray.empty, stderrBytes := ByteArray.empty
  }
  let unavailOk :=
    !isSamplyUnavailableErr stdoutOnlyErr false &&
    !isSamplyUnavailableErr stdoutOnlyErr true &&
    isSamplyUnavailableErr stderrPermErr false &&
    !isSamplyUnavailableErr stderrPermErr true &&
    !isSamplyUnavailableErr timedOutErr false &&
    isSamplyUnavailableErr spawnFailErr false &&
    !isPerfUnavailableErr stdoutOnlyErr false &&
    !isPerfUnavailableErr stdoutOnlyErr true &&
    isPerfUnavailableErr stderrPermErr false &&
    !isPerfUnavailableErr stderrPermErr true &&
    !isPerfUnavailableErr timedOutErr false &&
    isPerfUnavailableErr spawnFailErr false
  check "isSamplyUnavailableErr and isPerfUnavailableErr ignore stdout, require wrote=false, and respect timeout/spawnErrno" unavailOk

  -- 3. boundedCacheInsert: in-place update at cap, clear on overflow, maxEntries=0 -> empty
  let c0 : Std.HashMap String Nat := {}
  let c1 := boundedCacheInsert c0 "a" 1 2
  let c2 := boundedCacheInsert c1 "b" 2 2
  let cUpd := boundedCacheInsert c2 "a" 99 2
  let cOver := boundedCacheInsert cUpd "c" 3 2
  let cZero := boundedCacheInsert c2 "x" 7 0
  let cacheOk :=
    c2.size == 2 &&
    cUpd.size == 2 && cUpd.get? "a" == some 99 && cUpd.get? "b" == some 2 &&
    cOver.size == 1 && cOver.get? "c" == some 3 && cOver.get? "a" == none && cOver.get? "b" == none &&
    cZero.isEmpty
  check "boundedCacheInsert updates in-place at cap, clears on overflow, and returns empty for maxEntries=0" cacheOk

  -- 4. isSharedLibFileName
  let sharedLibOk :=
    isSharedLibFileName "libfoo.dylib" &&
    isSharedLibFileName "/opt/lib/libfoo.so" &&
    isSharedLibFileName "/usr/lib/libfoo.so.1" &&
    isSharedLibFileName "libfoo.so.1.2.3" &&
    isSharedLibFileName "foo.dll" &&
    isSharedLibFileName "libfoo.jnilib" &&
    isSharedLibFileName "foo.bundle" &&
    isSharedLibFileName "LIBFOO.DYLIB" &&
    !isSharedLibFileName "libjni.tmp" &&
    isSharedLibFileName "libjni.tmp" (allowTmp := true) &&
    !isSharedLibFileName "App.java" &&
    !isSharedLibFileName "mod.py" &&
    !isSharedLibFileName ".so.1" &&
    !isSharedLibFileName "foo.so.abc" &&
    !isSharedLibFileName ""
  check "isSharedLibFileName classifies shared libs (.dylib/.so/.so.N/.dll/.jnilib/.bundle/.tmp) and rejects source files" sharedLibOk

  -- 5. looksLikePerfScriptBytes (via loadProfileFile): >64 '#' header comment lines vs non-perf text
  IO.FS.withTempDir fun tmpDir => do
    let tmpAbs ← IO.FS.realPath tmpDir
    let mut headerLines := ""
    for i in 0...<80 do
      headerLines := headerLines ++ s!"# perf header line {i}: metadata\n"
    let perfContent := headerLines ++ "\n" ++
      "mybin 1234 10.001000: 1000000 cpu-clock:\n" ++
      "\t    7f0000001000 hot_fn+0x10 (/tmp/mybin)\n" ++
      "\t    7f0000002000 main+0x20 (/tmp/mybin)\n"
    let perfPath := (tmpAbs / "many_headers.perf").toString
    let foldedPath := (tmpAbs / "plain_folded.txt").toString
    let prosePath := (tmpAbs / "non_perf.txt").toString
    IO.FS.writeFile ⟨perfPath⟩ perfContent
    IO.FS.writeFile ⟨foldedPath⟩ "main;hot_fn 10\n"
    IO.FS.writeFile ⟨prosePath⟩ "just plain text\nnot a perf script\n"
    let perfCpuOk ← match ← loadProfileFile perfPath (makeOwnershipFn ["hot_fn"]) with
      | .ok ir => pure (totalSelfNs ir.cctNodes == 1000000 && ir.symbols.any fun s => s.name == "hot_fn" && s.isOwned)
      | .error _ => pure false
    let perfDetectOk ← match ← loadProfileFile perfPath defaultSymbolIsOwned none #[] #[] .alloc with
      | .error e => pure (e.contains "perf script profiles only support")
      | .ok _    => pure false
    let foldedDetectOk ← match ← loadProfileFile foldedPath defaultSymbolIsOwned none #[] #[] .alloc with
      | .error e => pure (e.contains "folded stack profiles only support")
      | .ok _    => pure false
    let proseDetectOk ← match ← loadProfileFile prosePath defaultSymbolIsOwned none #[] #[] .alloc with
      | .error e => pure (e.contains "folded stack profiles only support")
      | .ok _    => pure false
    check "looksLikePerfScriptBytes detects perf script after >64 '#' comment header lines and rejects non-perf text"
      (perfCpuOk && perfDetectOk && foldedDetectOk && proseDetectOk)

def runProfileTests : IO Unit := do
  testProfile
  testProfileWave1Regressions

end Test.Profile
