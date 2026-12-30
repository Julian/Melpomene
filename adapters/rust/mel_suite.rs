//! Zero-dependency, `#![forbid(unsafe_code)]` Melpomene Worker Protocol v1 adapter for Rust.
//!
//! Drop this file into your benchmark crate (`mod mel_suite;`) and compose cases directly:
//! ```ignore
//! mod mel_suite;
//! use mel_suite::{CaseOpts, RunOut, Suite};
//!
//! fn main() {
//!     let mut s = Suite::new();
//!     s.case("parse", CaseOpts::default(), || RunOut::parity("ok"));
//!     s.run_main();
//! }
//! ```
//!
//! Hygiene note: Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs inside
//! benchmark cases to stderr (`eprintln!`) rather than stdout (`println!`).
#![forbid(unsafe_code)]
#![allow(dead_code)]

use std::collections::HashSet;
use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::time::Instant;

#[derive(Default, Clone)]
pub struct CaseOpts {
    pub group: Option<String>,
    pub cold: bool,
    pub iters: Option<u64>,
    pub min_iters: Option<u64>,
    pub max_iters: Option<u64>,
    pub warmup_iters: Option<u64>,
    pub max_warmup_ms: Option<u64>,
    pub rounds: Option<u64>,
    pub target_ms: Option<u64>,
    /// Single-line pre-serialized JSON object string for static per-case `extra_info`.
    pub extra_info_json: Option<String>,
    /// Single-line pre-serialized JSON object string for static per-case `diagnostics`.
    pub diagnostics_json: Option<String>,
}

#[derive(Default, Clone)]
pub struct RunOut {
    pub parity: Option<String>,
    /// Optional single-line pre-serialized JSON object string for `extra_info`.
    pub extra_info_json: Option<String>,
    /// Optional single-line pre-serialized JSON object string for non-gating `diagnostics`.
    pub diagnostics_json: Option<String>,
}

impl RunOut {
    pub fn parity(s: impl Into<String>) -> Self {
        Self { parity: Some(s.into()), extra_info_json: None, diagnostics_json: None }
    }
    pub fn with_diagnostics_json(mut self, json_obj: impl Into<String>) -> Self {
        self.diagnostics_json = Some(json_obj.into());
        self
    }
    pub fn with_extra_info_json(mut self, json_obj: impl Into<String>) -> Self {
        self.extra_info_json = Some(json_obj.into());
        self
    }
}

struct CaseEntry {
    id: String,
    group: String,
    skipped: Option<String>,
    opts: CaseOpts,
    func: Option<Box<dyn FnMut() -> RunOut>>,
}

#[derive(Default)]
pub struct Suite {
    cases: Vec<CaseEntry>,
    seen: HashSet<String>,
}

fn default_group(id: &str) -> String {
    let mut best = id.len();
    for sep in &["[", "::"] {
        if let Some(pos) = id.find(sep) {
            if pos > 0 && pos < best {
                best = pos;
            }
        }
    }
    id[..best].to_string()
}

fn validate_raw_json_obj(field: &str, raw: &str) -> String {
    let trimmed = raw.trim();
    assert!(!trimmed.is_empty(), "{} JSON must be non-empty", field);
    assert!(
        !trimmed.contains('\n') && !trimmed.contains('\r'),
        "{} JSON must be single-line (no newlines)",
        field
    );
    trimmed.to_string()
}

impl Suite {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn case<F>(&mut self, id: impl Into<String>, opts: CaseOpts, func: F)
    where
        F: FnMut() -> RunOut + 'static,
    {
        let id = id.into();
        assert!(self.seen.insert(id.clone()), "duplicate suite case id: {}", id);
        let group = opts.group.clone().unwrap_or_else(|| default_group(&id));
        self.cases.push(CaseEntry { id, group, skipped: None, opts, func: Some(Box::new(func)) });
    }

    pub fn skip(&mut self, id: impl Into<String>, reason: impl Into<String>, opts: CaseOpts) {
        let id = id.into();
        assert!(self.seen.insert(id.clone()), "duplicate suite case id: {}", id);
        let group = opts.group.clone().unwrap_or_else(|| default_group(&id));
        let reason_str = reason.into();
        let reason_final = if reason_str.is_empty() { "skipped".to_string() } else { reason_str };
        self.cases.push(CaseEntry {
            id,
            group,
            skipped: Some(reason_final),
            opts,
            func: None,
        });
    }

    pub fn run_main(mut self) {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut out = io::BufWriter::new(stdout.lock());
        for line in stdin.lock().lines() {
            let line = line.expect("stdin read error");
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            match extract_json_str(trimmed, "cmd").as_deref() {
                Some("init") => {
                    let mut buf = String::from("{\"protocol\":1,\"cases\":[");
                    for (i, c) in self.cases.iter().enumerate() {
                        if i > 0 {
                            buf.push(',');
                        }
                        buf.push_str("{\"id\":");
                        push_json_str(&mut buf, &c.id);
                        buf.push_str(",\"group\":");
                        push_json_str(&mut buf, &c.group);
                        if let Some(ref r) = c.skipped {
                            buf.push_str(",\"skipped\":");
                            push_json_str(&mut buf, r);
                        }
                        if c.opts.cold {
                            buf.push_str(",\"cold\":true");
                        }
                        if let Some(v) = c.opts.iters { buf.push_str(&format!(",\"iters\":{v}")); }
                        if let Some(v) = c.opts.min_iters { buf.push_str(&format!(",\"min_iters\":{v}")); }
                        if let Some(v) = c.opts.max_iters { buf.push_str(&format!(",\"max_iters\":{v}")); }
                        if let Some(v) = c.opts.warmup_iters { buf.push_str(&format!(",\"warmup_iters\":{v}")); }
                        if let Some(v) = c.opts.max_warmup_ms { buf.push_str(&format!(",\"max_warmup_ms\":{v}")); }
                        if let Some(v) = c.opts.rounds { buf.push_str(&format!(",\"rounds\":{v}")); }
                        if let Some(v) = c.opts.target_ms { buf.push_str(&format!(",\"target_ms\":{v}")); }
                        if let Some(ref ei) = c.opts.extra_info_json {
                            let clean = validate_raw_json_obj("extra_info", ei);
                            buf.push_str(",\"extra_info\":");
                            buf.push_str(&clean);
                        }
                        if let Some(ref d) = c.opts.diagnostics_json {
                            let clean = validate_raw_json_obj("diagnostics", d);
                            buf.push_str(",\"diagnostics\":");
                            buf.push_str(&clean);
                        }
                        buf.push('}');
                    }
                    buf.push_str("]}\n");
                    out.write_all(buf.as_bytes()).expect("stdout write error");
                    out.flush().expect("stdout flush error");
                }
                Some("run") => {
                    let idx = extract_json_u64(trimmed, "idx").expect("missing idx") as usize;
                    let iters = extract_json_u64(trimmed, "iters").expect("missing iters");
                    assert!(iters >= 1, "invalid iters: {}", iters);
                    let entry = self.cases.get_mut(idx).expect("case idx out of range");
                    let func = entry.func.as_mut().expect("cannot run skipped case");
                    let t0 = Instant::now();
                    let mut last = RunOut::default();
                    for _ in 0..iters {
                        last = black_box(func());
                    }
                    let total_ns = t0.elapsed().as_nanos() as u64;
                    let mut buf = format!("{{\"iters\":{iters},\"total_ns\":{total_ns}");
                    if let Some(ref p) = last.parity {
                        buf.push_str(",\"parity\":");
                        push_json_str(&mut buf, p);
                    }
                    if let Some(ref ei) = last.extra_info_json.as_ref().or(entry.opts.extra_info_json.as_ref()) {
                        let clean = validate_raw_json_obj("extra_info", ei);
                        buf.push_str(",\"extra_info\":");
                        buf.push_str(&clean);
                    }
                    if let Some(ref d) = last.diagnostics_json {
                        let clean = validate_raw_json_obj("diagnostics", d);
                        buf.push_str(",\"diagnostics\":");
                        buf.push_str(&clean);
                    }
                    buf.push_str("}\n");
                    out.write_all(buf.as_bytes()).expect("stdout write error");
                    out.flush().expect("stdout flush error");
                }
                Some("quit") => return,
                other => panic!("unknown worker command: {:?}", other),
            }
        }
    }
}

fn push_json_str(buf: &mut String, s: &str) {
    buf.push('"');
    for ch in s.chars() {
        match ch {
            '"' => buf.push_str("\\\""),
            '\\' => buf.push_str("\\\\"),
            '\n' => buf.push_str("\\n"),
            '\r' => buf.push_str("\\r"),
            '\t' => buf.push_str("\\t"),
            c if (c as u32) < 0x20 => buf.push_str(&format!("\\u{:04x}", c as u32)),
            c => buf.push(c),
        }
    }
    buf.push('"');
}

fn parse_json_string_at(s: &str, start: usize) -> Option<(String, usize)> {
    let bytes = s.as_bytes();
    if bytes.get(start) != Some(&b'"') {
        return None;
    }
    let mut out = String::new();
    let mut chars = s[start + 1..].char_indices();
    while let Some((off, c)) = chars.next() {
        match c {
            '"' => return Some((out, start + 1 + off + 1)),
            '\\' => match chars.next()?.1 {
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                '/' => out.push('/'),
                'b' => out.push('\u{0008}'),
                'f' => out.push('\u{000c}'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                'u' => {
                    let mut hex = String::with_capacity(4);
                    for _ in 0..4 {
                        hex.push(chars.next()?.1);
                    }
                    let cp = u32::from_str_radix(&hex, 16).ok()?;
                    out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                }
                other => out.push(other),
            },
            c => out.push(c),
        }
    }
    None
}

fn skip_ws(s: &str, mut i: usize) -> usize {
    let b = s.as_bytes();
    while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
        i += 1;
    }
    i
}

fn skip_json_value(s: &str, start: usize) -> Option<usize> {
    let i = skip_ws(s, start);
    let b = s.as_bytes();
    let first = *b.get(i)?;
    match first {
        b'"' => parse_json_string_at(s, i).map(|(_, next)| next),
        b'{' | b'[' => {
            let mut depth = 0usize;
            let mut j = i;
            while j < b.len() {
                match b[j] {
                    b'"' => j = parse_json_string_at(s, j)?.1,
                    b'{' | b'[' => { depth += 1; j += 1; }
                    b'}' | b']' => {
                        depth -= 1;
                        j += 1;
                        if depth == 0 {
                            return Some(j);
                        }
                    }
                    _ => j += 1,
                }
            }
            None
        }
        _ => {
            let mut j = i;
            while j < b.len() && !matches!(b[j], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
                j += 1;
            }
            Some(j)
        }
    }
}

/// Top-level JSON object scanner that respects string literals and nested `{}`/`[]`.
fn find_json_field<'a>(line: &'a str, target_key: &str) -> Option<&'a str> {
    let mut i = skip_ws(line, 0);
    if line.as_bytes().get(i) != Some(&b'{') {
        return None;
    }
    i = skip_ws(line, i + 1);
    while i < line.len() {
        if line.as_bytes()[i] == b'}' {
            return None;
        }
        let (key, after_key) = parse_json_string_at(line, i)?;
        let colon = skip_ws(line, after_key);
        if line.as_bytes().get(colon) != Some(&b':') {
            return None;
        }
        let val_start = skip_ws(line, colon + 1);
        if key == target_key {
            return Some(&line[val_start..]);
        }
        let after_val = skip_json_value(line, val_start)?;
        i = skip_ws(line, after_val);
        if line.as_bytes().get(i) == Some(&b',') {
            i = skip_ws(line, i + 1);
        }
    }
    None
}

fn extract_json_str(line: &str, key: &str) -> Option<String> {
    let val = find_json_field(line, key)?;
    parse_json_string_at(val, 0).map(|(s, _)| s)
}

fn extract_json_u64(line: &str, key: &str) -> Option<u64> {
    let val = find_json_field(line, key)?;
    let digits: String = val.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}
