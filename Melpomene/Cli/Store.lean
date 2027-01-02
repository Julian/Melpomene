import Cli
import Lean.Data.Json
import Melpomene.Git
import Melpomene.Format
import Melpomene.Store
import Melpomene.Runtime
import Melpomene.Cli.Common

open _root_.Cli

namespace Melpomene.Cli

open Lean Melpomene.Git Melpomene.Format Melpomene.Store Melpomene.Runtime

def runStoreCache (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then IO.eprintln s!"error: {e}"; return 1
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  if p.hasFlag "clean" then
    let ((removed, freedBytes), wtRemoved, wtFreedBytes) ←
      match ← cleanWarmWorktreeCacheAfter anchor (cleanUvVenvCache anchor) with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok x    => pure x
    if isJsonMode p then
      IO.println <| (Json.mkObj [
        ("command", Json.str "store"), ("action", Json.str "cache_clean"),
        ("removed", toJson removed), ("freed_bytes", toJson freedBytes),
        ("worktrees_removed", toJson wtRemoved), ("worktrees_freed_bytes", toJson wtFreedBytes)
      ]).pretty
    else
      IO.println s!"Cleaned {removed} cached uv {plural removed "virtualenv" "virtualenvs"} (freed {fmtBytes freedBytes})."
      if wtRemoved > 0 then
        IO.println s!"Cleaned {wtRemoved} warm {plural wtRemoved "worktree" "worktrees"} (freed {fmtBytes wtFreedBytes})."
    return 0
  else
    let venvs ← match ← listUvVenvCache anchor with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok xs   => pure xs
    let worktrees ← match ← listWarmWorktreeCache anchor with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok xs   => pure xs
    let totalBytes := venvs.foldl (fun acc v => acc + v.sizeBytes) 0
    let wtTotalBytes := worktrees.foldl (fun acc w => acc + w.sizeBytes) 0
    if isJsonMode p then
      let arr := venvs.map fun v => Json.mkObj [
        ("name", Json.str v.name), ("path", Json.str v.path),
        ("ready", Json.bool v.ready), ("size_bytes", toJson v.sizeBytes)
      ]
      let wtArr := worktrees.map fun w =>
        let base : List (String × Json) := [
          ("name", Json.str w.name), ("path", Json.str w.path),
          ("ready", Json.bool w.ready), ("size_bytes", toJson w.sizeBytes)
        ]
        let shaField := match w.headSha? with
          | some sha => [("head_sha", Json.str sha)]
          | none     => []
        Json.mkObj (base ++ shaField)
      IO.println <| (Json.mkObj [
        ("command", Json.str "store"), ("action", Json.str "cache_list"),
        ("count", toJson venvs.size), ("total_bytes", toJson totalBytes),
        ("venvs", Json.arr arr),
        ("worktree_count", toJson worktrees.size), ("worktree_bytes", toJson wtTotalBytes),
        ("worktrees", Json.arr wtArr)
      ]).pretty
    else
      if venvs.isEmpty then
        IO.println "No cached uv virtualenvs in .melpomene/venvs/."
      else
        IO.println s!"Cached uv virtualenvs ({venvs.size}, total {fmtBytes totalBytes}):"
        for v in venvs do
          let st := if v.ready then "ready" else "incomplete"
          IO.println s!"  {v.name} ({fmtBytes v.sizeBytes}, {st})"
      if !worktrees.isEmpty then
        IO.println s!"Warm worktrees ({worktrees.size}, total {fmtBytes wtTotalBytes}):"
        for w in worktrees do
          let st := match w.headSha? with
            | some sha => s!"ready @ {sha.take 7}"
            | none     => "stale"
          IO.println s!"  {w.name} ({fmtBytes w.sizeBytes}, {st})"
    return 0

def runStoreList (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then IO.eprintln s!"error: {e}"; return 1
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  match ← listBaselinesWithDiagnostics anchor with
  | .error e                     => IO.eprintln s!"error: {e}"; return 1
  | .ok (snaps, skippedCorrupt)  => printBaselineList snaps (isJsonMode p) skippedCorrupt; return 0

def runStoreShow (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then IO.eprintln s!"error: {e}"; return 1
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let name := (p.positionalArg! "name").as! String
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match ← loadBaseline anchor name with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok snap =>
    if filter?.isSome && !snap.suiteMode then
      IO.eprintln "error: --filter requires a suite baseline snapshot"
      return 1
    printBaselineShow snap filter? (isJsonMode p); return 0

def runStoreDiff (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then IO.eprintln s!"error: {e}"; return 1
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let baseName := (p.positionalArg! "base").as! String
  let candName := (p.positionalArg! "cand").as! String
  let filter? ← match parseFilterFlag p with
    | .ok f    => pure f
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let a ← match ← loadBaseline anchor baseName with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let b ← match ← loadBaseline anchor candName with
    | .ok x    => pure x
    | .error e => IO.eprintln s!"error: {e}"; return 1
  match diffBaselines a b filter? with
  | .error e  => IO.eprintln s!"error: {e}"; return 1
  | .ok rep   => printBaselineDiff rep (p.hasFlag "verbose") (isJsonMode p); return 0

def runStoreDelete (pre : CliPreparse) (p : Parsed) : IO UInt32 := do
  if let .error e := rejectSuitePassArgs pre then IO.eprintln s!"error: {e}"; return 1
  if let .error e := ← checkExplicitConfigExists p then IO.eprintln s!"error: {e}"; return 1
  let anchor ← cfgAnchorForIO p
  let name := (p.positionalArg! "name").as! String
  match ← deleteBaseline anchor name with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok ()   =>
    if isJsonMode p then
      IO.println <| (Json.mkObj [("command", Json.str "store"), ("action", Json.str "delete"),
                                 ("deleted", Json.str name)]).pretty
    else
      IO.println s!"Deleted baseline '{name}'."
    return 0

def mkStoreCmd (pre : CliPreparse) : Cmd :=
  let runList := runStoreList pre
  let runShow := runStoreShow pre
  let runDiff := runStoreDiff pre
  let runDelete := runStoreDelete pre
  let runCache := runStoreCache pre
  let storeListCmd : Cmd := `[Cli|
    list VIA runList;
    "List saved baseline snapshots in .melpomene/baselines/."
    FLAGS:
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
  ]
  let storeShowCmd : Cmd := `[Cli|
    "show" VIA runShow;
    "Inspect a saved baseline snapshot."
    FLAGS:
      k, filter : String;    "Filter suite cases by comma-separated OR / +-AND / !exclude substrings."
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
    ARGS:
      name : String; "Saved baseline name."
  ]
  let storeDiffCmd : Cmd := `[Cli|
    diff VIA runDiff;
    "Offline comparison between two saved baseline snapshots (not an interleaved A/B certification)."
    FLAGS:
      k, filter : String;    "Filter suite cases by comma-separated OR / +-AND / !exclude substrings."
      v, verbose;            "Print full matched per-case table."
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
    ARGS:
      base : String; "Baseline snapshot name."
      cand : String; "Candidate snapshot name."
  ]
  let storeDeleteCmd : Cmd := `[Cli|
    delete VIA runDelete;
    "Delete a saved baseline snapshot."
    FLAGS:
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
    ARGS:
      name : String; "Saved baseline name."
  ]
  let storeCacheCmd : Cmd := `[Cli|
    cache VIA runCache;
    "Inspect or clean (--clean) cached uv virtualenvs and warm worktrees in .melpomene/."
    FLAGS:
      clean;                 "Remove all cached uv virtualenvs and warm worktrees."
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
  ]
  `[Cli|
    store VIA runList;
    "Inspect saved baselines in .melpomene/baselines/ (default: list) and manage cached uv virtualenvs and warm worktrees."
    FLAGS:
      format : OutputFormat; "Output format (text or json)."
      json;                  "Shorthand for --format json."
      config : String;       "Path to melpomene.toml."
    SUBCOMMANDS:
      storeListCmd;
      storeShowCmd;
      storeDiffCmd;
      storeDeleteCmd;
      storeCacheCmd
  ]

end Melpomene.Cli
