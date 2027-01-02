import Cli
import Melpomene.Version
import Melpomene.Config
import Melpomene.Runtime
import Melpomene.Doctor
import Melpomene.Cli.Common
import Melpomene.Cli.Diagnose
import Melpomene.Cli.Compare
import Melpomene.Cli.Probe
import Melpomene.Cli.Store

open _root_.Cli

namespace Melpomene.Cli

open Melpomene.Config Melpomene.Runtime Melpomene.Doctor

def runDoctor (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then
    IO.eprintln s!"error: {e}"
    return 1
  if let .error e := ← checkExplicitConfigExists p then
    IO.eprintln s!"error: {e}"
    return 1
  let explicitCfg? := p.flag? "config" |>.map (·.as! String)
  let (anchor, cfgPath?, _) ← resolveConfigAnchorAndPath explicitCfg?
  let hasCfgFile ← match cfgPath? with
    | some _ => pure true
    | none   => (System.FilePath.mk anchor / "melpomene.toml").pathExists
  let cfg? : Option Config ←
    if !hasCfgFile then pure none
    else
      match ← loadConfig cfgPath? anchor with
      | .ok c    => pure (some c)
      | .error e => IO.eprintln s!"error: {e}"; return 1
  let rep ← runDoctorReport cfg? anchor (!p.hasFlag "no-noise")
  renderDoctorReport rep (isJsonMode p)
  return 0

def mkDoctorCmd (pre : CliPreparse) : Cmd :=
  let run := runDoctor pre
  `[Cli|
    doctor VIA run;
    "Inspect host environment, installed profilers/demanglers, manifest FFI coverage, and machine noise floor."
    FLAGS:
      "no-noise";            "Skip the ~200 ms CPU jitter noise-floor probe."
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml (auto-discovered if present)."
  ]

private def runRoot (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 0

private def versionExtension (ver : String) : Extension := {
  extend := fun cmd =>
    cmd.update
      (version? := some ver)
      (flags := cmd.flags.map fun f =>
        if f.longName == "version" then { f with shortName? := some "V" } else f)
}

def mkMelCmd (version : String) (pre : CliPreparse := {}) : Cmd :=
  let doctorCmd := mkDoctorCmd pre
  let diagnoseCmd := mkDiagnoseCmd pre
  let probeCmd := mkProbeCmd pre
  let compareCmd := mkCompareCmd pre
  let storeCmd := mkStoreCmd pre
  `[Cli|
    mel VIA runRoot; ["0.0.0-dev"]
    "Formally grounded performance advisor & verification CLI."
    SUBCOMMANDS:
      doctorCmd;
      diagnoseCmd;
      probeCmd;
      compareCmd;
      storeCmd
    EXTENSIONS:
      versionExtension version;
      helpSubCommand
  ]

private def cmdValueFlags (cmd : Cmd) : Array String := Id.run do
  let mut out : Array String := #[]
  for f in cmd.meta.flags do
    if !f.isParamless then
      let longTok := s!"--{f.longName}"
      if !out.contains longTok then out := out.push longTok
      if let some sn := f.shortName? then
        let shortTok := s!"-{sn}"
        if !out.contains shortTok then out := out.push shortTok
  return out

private def diagnoseValueFlags : Array String := cmdValueFlags (mkDiagnoseCmd {})
private def compareValueFlags  : Array String := cmdValueFlags (mkCompareCmd {})
private def probeValueFlags    : Array String := cmdValueFlags (mkProbeCmd {})

private structure SubcmdPreparseSpec where
  prefixTokens     : List String
  valueFlags       : Array String
  repeatableExtras : Array String := #[]
  repeatableSides  : Bool := false

private def resolveSubcmdPreparseSpec (args : List String) :
    Option (SubcmdPreparseSpec × List String) :=
  match args with
  | "diagnose" :: rest =>
    some ({
      prefixTokens := ["diagnose"], valueFlags := diagnoseValueFlags,
      repeatableExtras := #["--extra"], repeatableSides := false
    }, rest)
  | "compare" :: rest =>
    some ({
      prefixTokens := ["compare"], valueFlags := compareValueFlags,
      repeatableExtras := #["--extra", "--base-extra", "--cand-extra"],
      repeatableSides := true
    }, rest)
  | "probe" :: rest =>
    some ({
      prefixTokens := ["probe"], valueFlags := probeValueFlags,
      repeatableExtras := #["--extra", "--base-extra", "--cand-extra"],
      repeatableSides := true
    }, rest)
  | _ => none

private def matchRepeatableFlag? (flags : Array String) (tok : String) :
    Option (String × Option String) :=
  flags.findSome? fun f =>
    if tok == f then some (f, none)
    else if tok.startsWith (f ++ "=") then some (f, some (tok.drop (f.length + 1)).copy)
    else none

private def sideRepeatableFlags : Array String :=
  #["--base-args", "--cand-args", "--base-env", "--cand-env"]

/-- Single-pass subcommand-aware CLI pre-parser:
    - Uses each subcommand's exact value-taking flag set (never unioned across subcommands).
    - Splits `-- <suiteArgs...>` on suite-capable subcommands (`diagnose`, `compare`, `probe`)
      only at a real `--` (never when `--` is a flag's value).
    - Coalesces repeatable `--extra`/`--base-extra`/`--cand-extra` flags for subcommands that
      accept them, emitting coalesced pairs before remaining flags so trailing missing-value
      flags (e.g. `--bench`, `--reps`, `--base-args`) never swallow `--extra` as their value.
    - Extracts repeatable `--base-args`/`--cand-args`/`--base-env`/`--cand-env` losslessly into
      `CliPreparse` ONLY on `compare` and `probe` (leaving trailing missing-value flags untouched
      for `lean4-cli`, and leaving them untouched on other subcommands so `lean4-cli` rejects them). -/
def preparseCliArgs (args : List String) : List String × CliPreparse :=
  match resolveSubcmdPreparseSpec args with
  | none => (args, {})
  | some (spec, rest) => Id.run do
    let mut restOut : Array String := #[]
    let mut suitePassArgs : Array String := #[]
    let mut baseArgsRaw : Array String := #[]
    let mut candArgsRaw : Array String := #[]
    let mut baseEnvRaw : Array String := #[]
    let mut candEnvRaw : Array String := #[]
    let mut extraVals : Std.HashMap String (Array String) := {}
    let mut missingExtraFlags : Array String := #[]
    let mut expectVal := false
    let mut xs := rest
    while !xs.isEmpty do
      let tok := xs.head!
      xs := xs.tail!
      if expectVal then
        restOut := restOut.push tok
        expectVal := false
        continue
      if tok == "--" then
        suitePassArgs := xs.toArray
        break
      let mut handled := false
      if spec.repeatableSides then
        if let some (sf, inline?) := matchRepeatableFlag? sideRepeatableFlags tok then
          handled := true
          let mut captured? : Option String := none
          match inline? with
          | some v => captured? := some v
          | none   =>
            match xs with
            | v :: tail => xs := tail; captured? := some v
            | []        => restOut := restOut.push tok
          if let some v := captured? then
            match sf with
            | "--base-args" => baseArgsRaw := baseArgsRaw.push v
            | "--cand-args" => candArgsRaw := candArgsRaw.push v
            | "--base-env"  => baseEnvRaw := baseEnvRaw.push v
            | "--cand-env"  => candEnvRaw := candEnvRaw.push v
            | _             => pure ()
      if !handled && !spec.repeatableExtras.isEmpty then
        if let some (ef, inline?) := matchRepeatableFlag? spec.repeatableExtras tok then
          handled := true
          match inline? with
          | some v =>
            extraVals := extraVals.insert ef ((extraVals.getD ef #[]).push v)
          | none =>
            match xs with
            | v :: tail =>
              xs := tail
              extraVals := extraVals.insert ef ((extraVals.getD ef #[]).push v)
            | [] =>
              missingExtraFlags := missingExtraFlags.push tok
      if !handled then
        restOut := restOut.push tok
        expectVal := spec.valueFlags.contains tok
    let mut finalOut : Array String := spec.prefixTokens.toArray
    for ef in spec.repeatableExtras do
      let collected := extraVals.getD ef #[]
      if !collected.isEmpty then
        finalOut := finalOut.push ef |>.push (String.intercalate "," collected.toList)
    finalOut := finalOut ++ restOut ++ missingExtraFlags
    return (finalOut.toList, {
      suitePassArgs, baseArgsRaw, candArgsRaw, baseEnvRaw, candEnvRaw
    })

def runCli (args : List String) : IO UInt32 := do
  let version := Melpomene.buildVersion
  let (melArgs, pre) := preparseCliArgs args
  try
    (mkMelCmd version pre).validate melArgs
  finally
    releaseUvUseLocks

end Melpomene.Cli
