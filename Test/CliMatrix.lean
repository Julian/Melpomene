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

namespace Test.CliMatrix

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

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

def runCliMatrixTests : IO Unit := do
  testCliSimplification
  testMultiCellProbeAndOverrides

end Test.CliMatrix
