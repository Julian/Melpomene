import Lake
open Lake DSL System

def strictWarnings : Bool :=
  get_config? wfail == some "true"

def sanitizeCompileFlags : Array String :=
  match get_config? sanitize with
  | some "ubsan" => #["-g", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-fstack-protector-strong"]
  | some "asan"  => #["-g", "-fsanitize=address", "-fno-omit-frame-pointer"]
  | some "all"   => #["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-fstack-protector-strong"]
  | _            => #[]

def sanitizeLinkFlags : Array String :=
  match get_config? sanitizeLink with
  | some lib => if lib.isEmpty then #[] else #[lib]
  | none =>
    match get_config? sanitize with
    | some "ubsan" => #["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    | some "asan"  => #["-fsanitize=address"]
    | some "all"   => #["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    | _            => #[]

def validVersionChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '-' || c == '+' || c == '_'

package «Melpomene» where
  leanOptions := if strictWarnings then #[⟨`warningAsError, true⟩] else #[]
  moreLinkArgs := sanitizeLinkFlags

require zip from git
  "https://github.com/kim-em/lean-zip" @ "master"

require Cli from git
  "https://github.com/leanprover/lean4-cli" @ "v4.38.0-rc2"

extern_lib libmel_exec pkg := do
  let envVersion? ← IO.getEnv "MEL_VERSION"
  let version? := (get_config? version).orElse fun _ => envVersion?
  let versionFlags ← match version? with
    | none | some "" => pure #[]
    | some v =>
      if v.toList.all validVersionChar then
        pure #[s!"-DMEL_VERSION=\"{v}\""]
      else
        error s!"invalid version '{v}': expected characters in [A-Za-z0-9._+-]"
  let src ← inputTextFile (pkg.dir / "c_shim" / "mel_exec.c")
  let lean ← getLeanInstall
  let cc := (← IO.getEnv "MEL_CC").getD ((← IO.getEnv "LEAN_CC").getD "cc")
  let obj ← buildO (pkg.buildDir / "c_shim" / "mel_exec.o") src
    #["-I", lean.includeDir.toString]
    (#["-O2", "-Wall", "-Wextra", "-Werror", "-std=c99", "-fPIC"] ++ versionFlags ++ sanitizeCompileFlags) cc
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mel_exec") #[obj]

lean_lib «Melpomene» where
  roots := #[
    `Melpomene.Exec,
    `Melpomene.Config,
    `Melpomene.Stats,
    `Melpomene.Profile,
    `Melpomene.Scaling,
    `Melpomene.Git,
    `Melpomene.Suite,
    `Melpomene.Format,
    `Melpomene.Store,
    `Melpomene.Runtime,
    `Melpomene.Cli
  ]

lean_lib «MelpomeneProofs» where
  roots := #[`Melpomene.Proofs]

@[default_target]
lean_exe «mel» where
  root := `Melpomene.Main

@[test_driver]
lean_exe «mel-test» where
  root := `Test.Main

lean_exe «mel-bench» where
  root := `Bench.Main
