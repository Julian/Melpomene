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

namespace Test.Config

open Melpomene.Exec Melpomene.Config Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling Melpomene.Git Melpomene.Suite Melpomene.Format Melpomene.Store Melpomene.Runtime Melpomene.Doctor Test.Common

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

private def testConfigDoctorFormatRegressions : IO Unit := do
  -- 1. Exec.unwrapEnvLauncher / Doctor.unwrapEnvLauncher comprehensive POSIX/BSD/GNU coverage
  let unwrapCases : Array (Array String × Array String) := #[
    (#["env", "-u", "FOO", "python3", "a.py"], #["python3", "a.py"]),
    (#["/usr/bin/env", "--unset=FOO", "python3"], #["python3"]),
    (#["env", "--unset", "FOO", "python3"], #["python3"]),
    (#["env", "-C", "/tmp", "python3"], #["python3"]),
    (#["env", "--chdir", "/tmp", "python3"], #["python3"]),
    (#["/usr/bin/env", "-S", "python3 -O", "script.py"], #["python3", "-O", "script.py"]),
    (#["env", "-iS", "FOO=1 java -jar a.jar"], #["java", "-jar", "a.jar"]),
    (#["env", "--split-string=java -Xmx1g", "Main"], #["java", "-Xmx1g", "Main"]),
    -- `-uS` passes `S` as the argument to `-u` (must NOT trigger `-S`!)
    (#["env", "-uS", "python3", "a.py"], #["python3", "a.py"]),
    (#["env", "-uS", "python3 -O", "a.py"], #["python3 -O", "a.py"]),
    (#["env", "-P", "/usr/bin", "python3"], #["python3"]),
    (#["env", "-a", "myname", "python3"], #["python3"]),
    (#["env", "--argv0", "myname", "python3"], #["python3"]),
    (#["env", "-", "python3"], #["python3"]),
    (#["env", "--", "python3"], #["python3"]),
    (#["env", "FOO=1", "--", "python3"], #["--", "python3"]),
    (#["env", "--", "FOO=1", "python3"], #["python3"]),
    (#["env", "FOO=1", "-u", "BAR", "python3"], #["-u", "BAR", "python3"]),
    (#["/usr/bin/env", "A=1", "env", "-u", "B", "C=2", "python3", "run.py"], #["python3", "run.py"]),
    (#["venv", "python3"], #["venv", "python3"]),
    (#["/usr/local/bin/myenv", "python3"], #["/usr/local/bin/myenv", "python3"]),
    (#["env", "-u"], #[]),
    (#["env", "-S"], #[]),
    (#["env", "--split-string"], #[])
  ]
  let mut unwrapOk := true
  for (inp, exp) in unwrapCases do
    let gotExec := Melpomene.Exec.unwrapEnvLauncher inp
    let gotDoc := Melpomene.Doctor.unwrapEnvLauncher inp
    if gotExec != exp || gotDoc != exp then
      IO.eprintln s!"  unwrapEnvLauncher mismatch on {repr inp}: exec={repr gotExec} doc={repr gotDoc} exp={repr exp}"
      unwrapOk := false
  check "Exec.unwrapEnvLauncher and Doctor.unwrapEnvLauncher handle -u/--unset/-C/--chdir/-S/-iS/--split-string/-uS/-P/-a/--argv0/-/--/env-assignments/nested/non-env/truncated"
    unwrapOk

  -- 2. Doctor findConfiguredJavaExe? (via benchUsesJava + runDoctorReport) with env -S, {harness_root}, and {runtime_exe}
  IO.FS.withTempDir fun rawDir => do
    let dir ← IO.FS.realPath rawDir
    let fakeJdkBin := dir / "custom_jdk" / "bin"
    IO.FS.createDirAll fakeJdkBin
    let fakeJava := fakeJdkBin / "java"
    let fakeJfr := fakeJdkBin / "jfr"
    IO.FS.writeFile fakeJava "#!/bin/sh\necho 'openjdk version \"21.0.0-meltest\"' >&2\nexit 0\n"
    IO.FS.writeFile fakeJfr "#!/bin/sh\nexit 0\n"
    let _ ← execTimed #["/bin/chmod", "+x", fakeJava.toString, fakeJfr.toString] "" 5000
    -- Case A: env -S + {harness_root}
    let cfgA? ← parseTomlString
      "[[benchmarks]]\nid = \"j_env_s\"\ncommand = \"/usr/bin/env -S \\\"FOO=1 {harness_root}/custom_jdk/bin/java -Xmx1g\\\" Main\"\n"
      "doc_a.toml"
    let docAOk ← match cfgA? with
      | .error _ => pure false
      | .ok c0 =>
        match ← c0.expandPlaceholders dir.toString with
        | .error _ => pure false
        | .ok c =>
          let usesOk := match c.benchmarks.head? with | some b => benchUsesJava c b | none => false
          let rep ← runDoctorReport (some c) dir.toString (runNoise := false)
          let jfrHit := rep.checks.any fun chk =>
            chk.name == "jfr" && chk.status == .ok && chk.detail.contains fakeJfr.toString
          pure (usesOk && jfrHit)
    -- Case B: {runtime_exe} inside env -S where neither unexpanded command nor raw alias matches `isJavaCommand`
    let aliasValB := "/usr/bin/env -S FOO=1 '{harness_root}/custom_jdk/bin/java' -Xms64m"
    let cfgB : Config := {
      repoRoot := dir.toString
      runtimeAliases := [("my_jdk_wrap", aliasValB)]
      benchmarks := [{
        id := "j_rtexe"
        command := "/usr/bin/env -S \"BAR=1 {runtime_exe} -Xmx1g\" Main"
        runtimes := ["my_jdk_wrap"]
      }]
    }
    let docBOk ← do
      let rawNotJava := !isJavaCommand #[s!"/usr/bin/env -S FOO=1 '{dir}/custom_jdk/bin/java' -Xms64m"]
      let usesOk := match cfgB.benchmarks.head? with | some b => benchUsesJava cfgB b | none => false
      let rep ← runDoctorReport (some cfgB) dir.toString (runNoise := false)
      let jfrHit := rep.checks.any fun chk =>
        chk.name == "jfr" && chk.status == .ok && chk.detail.contains fakeJfr.toString
      pure (rawNotJava && usesOk && jfrHit)
    -- Case C: structured command runtime wrapping /usr/bin/env -S ... {harness_root}/custom_jdk/bin/java
    let cfgC? ← parseTomlString (
      "[runtimes.wrap_jdk]\nexe = \"/usr/bin/env\"\nargs = [\"-S\", \"BAZ=1 {harness_root}/custom_jdk/bin/java\"]\n" ++
      "[[benchmarks]]\nid = \"j_wrap\"\ncommand = \"{runtime} Main\"\nruntimes = [\"wrap_jdk\"]\n")
      "doc_c.toml"
    let docCOk ← match cfgC? with
      | .error _ => pure false
      | .ok c0 =>
        match ← c0.expandPlaceholders dir.toString with
        | .error _ => pure false
        | .ok c =>
          let usesOk := match c.benchmarks.head? with | some b => benchUsesJava c b | none => false
          let rep ← runDoctorReport (some c) dir.toString (runNoise := false)
          let jfrHit := rep.checks.any fun chk =>
            chk.name == "jfr" && chk.status == .ok && chk.detail.contains fakeJfr.toString
          pure (usesOk && jfrHit)
    check "Doctor resolves configured Java/JFR exe through env -S, {harness_root}, and {runtime_exe}"
      (docAOk && docBOk && docCOk)

  -- 3. Config.parsePercentToBps + TOML asBps? round-half-up parity & boundary rejections
  let pctValid : Array (String × Nat) := #[
    ("0", 0),
    ("3", 300),
    ("0.5", 50),
    ("1.234", 123),
    ("1.23499", 123),
    ("1.235", 124),
    ("1.005", 101),
    ("0.005", 1),
    ("0.004999", 0),
    ("1000000000000", 100000000000000),
    ("1000000000000.00", 100000000000000)
  ]
  let pctInvalid : Array String := #[
    "-0.0", "-1", "+1", ".5", "1.", "1.5%", "1e2", "1000000000001", "1000000000000.01", ""
  ]
  let pctDirectOk :=
    pctValid.all (fun (s, exp) => parsePercentToBps s == some exp) &&
    pctInvalid.all (fun s => parsePercentToBps s == none)
  let toml1005 ← parseTomlString "[objectives]\nrope_percent = 1.005\n" "p1.toml"
  let toml1235 ← parseTomlString "[objectives]\nrope_percent = 1.235\n" "p2.toml"
  let toml0005 ← parseTomlString "[objectives]\nrope_percent = 0.005\n" "p3.toml"
  let toml0004 ← parseTomlString "[objectives]\nrope_percent = 0.004999\n" "p4.toml"
  let tomlNegZero ← parseTomlString "[objectives]\nrope_percent = -0.0\n" "p5.toml"
  let tomlNegOne ← parseTomlString "[objectives]\nrope_percent = -1\n" "p6.toml"
  let tomlOver1 ← parseTomlString "[objectives]\nrope_percent = 1000000000001\n" "p7.toml"
  let tomlOver2 ← parseTomlString "[objectives]\nrope_percent = 1000000000000.01\n" "p8.toml"
  let tomlBpsOk :=
    (match toml1005 with | .ok c => c.ropeBps == 101 | .error _ => false) &&
    (match toml1235 with | .ok c => c.ropeBps == 124 | .error _ => false) &&
    (match toml0005 with | .ok c => c.ropeBps == 1 | .error _ => false) &&
    (match toml0004 with | .ok c => c.ropeBps == 0 | .error _ => false) &&
    !tomlNegZero.isOk && !tomlNegOne.isOk && !tomlOver1.isOk && !tomlOver2.isOk
  check "Config.parsePercentToBps and TOML asBps? round-half-up identically and reject -0.0/negative/overflow/malformed inputs"
    (pctDirectOk && tomlBpsOk)

  -- 4. Unified MEL_SUITE_* / MEL_TIMING_FD env governance across all manifest sections
  let tunableKeys := #["MEL_SUITE_SEED", "MEL_SUITE_TARGET_MS", "MEL_SUITE_WARMUP_MS"]
  let reservedKeys := #[
    "MEL_SUITE_WORKER", "MEL_SUITE_FILTER", "MEL_SUITE_PROTOCOL",
    "MEL_SUITE_JIT", "MEL_SUITE_LIST", "MEL_SUITE_OUT", "MEL_TIMING_FD"
  ]
  let directPolicyOk :=
    tunableKeys.all (fun k => (disallowedUserEnvVar? k true).isNone && (disallowedUserEnvVar? k false).isSome) &&
    reservedKeys.all (fun k => (disallowedUserEnvVar? k true).isSome && (disallowedUserEnvVar? k false).isSome)
  let okEnvToml :=
    "[env]\nMEL_SUITE_SEED = \"1\"\nMEL_SUITE_TARGET_MS = \"50\"\nMEL_SUITE_WARMUP_MS = \"10\"\n" ++
    "[runtimes.py]\nexe = \"python3\"\nenv = { MEL_SUITE_SEED = \"2\", MEL_SUITE_TARGET_MS = \"60\", MEL_SUITE_WARMUP_MS = \"20\" }\n" ++
    "[matrix.env]\nMEL_SUITE_SEED = [\"3\"]\nMEL_SUITE_TARGET_MS = [\"70\"]\nMEL_SUITE_WARMUP_MS = [\"30\"]\n" ++
    "[[benchmarks]]\nid = \"b1\"\ncommand = \"{runtime} a.py\"\nruntimes = [\"py\"]\n" ++
    "env = { MEL_SUITE_SEED = \"4\", MEL_SUITE_TARGET_MS = \"80\", MEL_SUITE_WARMUP_MS = \"40\" }\n" ++
    "[benchmarks.matrix.env]\nMEL_SUITE_SEED = [\"5\"]\nMEL_SUITE_TARGET_MS = [\"90\"]\nMEL_SUITE_WARMUP_MS = [\"50\"]\n"
  let okEnvParsed ← parseTomlString okEnvToml "ok_env.toml"
  let mut badEnvAllRejected := true
  for rk in reservedKeys do
    let badCases : Array String := #[
      s!"[env]\n{rk} = \"1\"\n",
      s!"[[benchmarks]]\nid = \"b\"\ncommand = \"echo ok\"\nenv = \{ {rk} = \"1\" }\n",
      s!"[runtimes.py]\nexe = \"python3\"\nenv = \{ {rk} = \"1\" }\n",
      s!"[matrix.env]\n{rk} = [\"1\"]\n",
      s!"[[benchmarks]]\nid = \"b\"\ncommand = \"echo ok\"\n[benchmarks.matrix.env]\n{rk} = [\"1\"]\n",
      s!"[[verify]]\ncommand = \"echo ok\"\nenv = \{ {rk} = \"1\" }\n",
      s!"[[benchmarks]]\nid = \"b\"\nsuite = true\ncommand = \"echo ok\"\nseed_env = [\"{rk}\"]\n"
    ]
    for bt in badCases do
      match ← parseTomlString bt "bad_env.toml" with
      | .ok _ =>
        IO.eprintln s!"  expected reserved key {rk} rejection for:\n{bt}"
        badEnvAllRejected := false
      | .error e =>
        if !e.contains rk || e.contains "non-suite" then
          IO.eprintln s!"  unexpected error for reserved key {rk}: {e}"
          badEnvAllRejected := false
  for tk in tunableKeys do
    let badVerify := s!"[[verify]]\ncommand = \"echo ok\"\nenv = \{ {tk} = \"1\" }\n"
    let badSeedEnv := s!"[[benchmarks]]\nid = \"b\"\nsuite = true\ncommand = \"echo ok\"\nseed_env = [\"{tk}\"]\n"
    for bt in #[badVerify, badSeedEnv] do
      match ← parseTomlString bt "bad_v.toml" with
      | .ok _ =>
        IO.eprintln s!"  expected {tk} rejection in [[verify]].env / seed_env"
        badEnvAllRejected := false
      | .error e =>
        if !e.contains tk || e.contains "non-suite" then
          IO.eprintln s!"  unexpected error for {tk} in verify/seed_env: {e}"
          badEnvAllRejected := false
  check "Unified MEL_SUITE_* / MEL_TIMING_FD governance accepts tunable keys in bench/runtime/matrix env and rejects reserved keys everywhere plus all MEL_SUITE_* in verify/seed_env"
    (directPolicyOk && okEnvParsed.isOk && badEnvAllRejected)

  -- 5. Config.containsPlaceholder in TOML validation (ignores POSIX ${var} syntax)
  let phDirectOk :=
    containsPlaceholder "echo {runtime}" "runtime" &&
    !containsPlaceholder "echo ${runtime}" "runtime" &&
    !containsPlaceholder "echo ${mode}" "mode" &&
    !containsPlaceholder "echo ${input:-ok}" "input" &&
    containsPlaceholder "echo ${foo}{runtime}" "runtime"
  let badRtShell ← parseTomlString
    "[[benchmarks]]\nid = \"b\"\ncommand = \"echo ${runtime}\"\nruntimes = [\"python3\"]\n" "ph1.toml"
  let badMatShell ← parseTomlString
    "[[benchmarks]]\nid = \"b\"\ncommand = \"echo ${mode}\"\n[benchmarks.matrix]\nmode = [\"fast\", \"slow\"]\n" "ph2.toml"
  let okVerifyShell ← parseTomlString
    "[[verify]]\ncommand = \"echo ${input:-ok}\"\n" "ph3.toml"
  let badVerifyInput ← parseTomlString
    "[[verify]]\ncommand = \"echo {input}\"\n" "ph4.toml"
  check "Config.containsPlaceholder distinguishes {name} from POSIX ${name} in runtimes, matrix axes, and [[verify]] validation"
    (phDirectOk && !badRtShell.isOk && !badMatShell.isOk && okVerifyShell.isOk && !badVerifyInput.isOk)

  -- 6. Format.renderAlignedTableLines: 0 rows, empty cols, minWidth, maxWidth? < header.length, >48 truncation, right-align truncation
  let emptyRows := renderAlignedTableLines "  " #[{ header := "A", values := #["x"] }] 0
  let emptyCols := renderAlignedTableLines "  " #[] 2
  let minWLines := renderAlignedTableLines "" #[
    { header := "ID", values := #["a"], align := .left, minWidth := 8 },
    { header := "N", values := #["7"], align := .right, minWidth := 5 }
  ] 1
  let hdrClampLines := renderAlignedTableLines "" #[
    { header := "BenchmarkName", values := #["short", "very_long_benchmark_identifier"], align := .left, maxWidth? := some 5 }
  ] 2
  let longStr60 := String.ofList (List.replicate 60 'z')
  let trunc48Lines := renderAlignedTableLines "" #[
    { header := "Cell", values := #[longStr60], align := .left, maxWidth? := some 48 }
  ] 1
  let rightTruncLines := renderAlignedTableLines "" #[
    { header := "Val", values := #["42", "1234567890"], align := .right, maxWidth? := some 6 }
  ] 2
  let tableOk :=
    emptyRows.isEmpty &&
    emptyCols.isEmpty &&
    minWLines == #["ID            N", "a             7"] &&
    hdrClampLines.size == 3 &&
    hdrClampLines[0]! == "BenchmarkName" &&
    hdrClampLines[1]! == "short        " &&
    hdrClampLines[2]!.length == 13 && hdrClampLines[2]!.endsWith "..." &&
    trunc48Lines.size == 2 &&
    trunc48Lines[1]!.length == 48 && trunc48Lines[1]!.endsWith "..." &&
    rightTruncLines == #["   Val", "    42", "123..."]
  check "Format.renderAlignedTableLines handles 0 rows, empty cols, minWidth, maxWidth?<header.length clamp, >48 truncation, and right-align truncation"
    tableOk

def runConfigTests : IO Unit := do
  testConfig
  testStats
  testScaling
  testConfigDoctorFormatRegressions

end Test.Config
