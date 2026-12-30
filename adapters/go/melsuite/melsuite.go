// Package melsuite is a zero-dependency Melpomene Worker Protocol v1 adapter for Go.
//
// Hygiene note: Worker Protocol v1 frames JSONL on stdout. Route any diagnostic logs
// inside benchmark cases to os.Stderr rather than os.Stdout.
package melsuite

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"strings"
	"time"
)

type CaseOpts struct {
	Group       string
	Cold        bool
	Iters       int
	MinIters    int
	MaxIters    int
	WarmupIters *int
	MaxWarmupMs int
	Rounds      int
	TargetMs    int
	ExtraInfo   any
	Diagnostics map[string]any
}

type RunOut struct {
	Parity      any
	ExtraInfo   any
	Diagnostics map[string]any
}

type caseEntry struct {
	meta map[string]any
	fn   func() RunOut
}

type Suite struct {
	cases []caseEntry
	seen  map[string]struct{}
}

func New() *Suite {
	return &Suite{seen: make(map[string]struct{})}
}

func defaultGroup(id string) string {
	best := len(id)
	for _, sep := range []string{"[", "::"} {
		if idx := strings.Index(id, sep); idx > 0 && idx < best {
			best = idx
		}
	}
	if best < len(id) {
		return id[:best]
	}
	return id
}

func (s *Suite) Case(id string, opts CaseOpts, fn func() RunOut) {
	if _, dup := s.seen[id]; dup {
		panic(fmt.Sprintf("duplicate suite case id: %q", id))
	}
	s.seen[id] = struct{}{}
	grp := opts.Group
	if grp == "" {
		grp = defaultGroup(id)
	}
	meta := map[string]any{"id": id, "group": grp}
	if opts.Cold {
		meta["cold"] = true
	}
	if opts.Iters > 0 {
		meta["iters"] = opts.Iters
	}
	if opts.MinIters > 0 {
		meta["min_iters"] = opts.MinIters
	}
	if opts.MaxIters > 0 {
		meta["max_iters"] = opts.MaxIters
	}
	if opts.WarmupIters != nil {
		meta["warmup_iters"] = *opts.WarmupIters
	}
	if opts.MaxWarmupMs > 0 {
		meta["max_warmup_ms"] = opts.MaxWarmupMs
	}
	if opts.Rounds > 0 {
		meta["rounds"] = opts.Rounds
	}
	if opts.TargetMs > 0 {
		meta["target_ms"] = opts.TargetMs
	}
	if opts.ExtraInfo != nil {
		meta["extra_info"] = opts.ExtraInfo
	}
	if opts.Diagnostics != nil {
		meta["diagnostics"] = opts.Diagnostics
	}
	s.cases = append(s.cases, caseEntry{meta: meta, fn: fn})
}

func (s *Suite) Skip(id, reason string, opts CaseOpts) {
	if _, dup := s.seen[id]; dup {
		panic(fmt.Sprintf("duplicate suite case id: %q", id))
	}
	s.seen[id] = struct{}{}
	grp := opts.Group
	if grp == "" {
		grp = defaultGroup(id)
	}
	if reason == "" {
		reason = "skipped"
	}
	meta := map[string]any{"id": id, "group": grp, "skipped": reason}
	if opts.ExtraInfo != nil {
		meta["extra_info"] = opts.ExtraInfo
	}
	if opts.Diagnostics != nil {
		meta["diagnostics"] = opts.Diagnostics
	}
	s.cases = append(s.cases, caseEntry{meta: meta})
}

type workerReq struct {
	Cmd   string `json:"cmd"`
	Idx   *int   `json:"idx"`
	Iters *int   `json:"iters"`
	Phase string `json:"phase"`
}

func writeReply(enc *json.Encoder, v any) {
	if err := enc.Encode(v); err != nil {
		fmt.Fprintf(os.Stderr, "melsuite: failed to encode JSON reply: %v\n", err)
		os.Exit(2)
	}
}

func (s *Suite) RunMain() {
	sc := bufio.NewScanner(os.Stdin)
	sc.Buffer(make([]byte, 64*1024), 4*1024*1024)
	enc := json.NewEncoder(os.Stdout)
	enc.SetEscapeHTML(false)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var req workerReq
		if err := json.Unmarshal([]byte(line), &req); err != nil {
			fmt.Fprintf(os.Stderr, "melsuite: invalid JSON request: %v\n", err)
			os.Exit(2)
		}
		switch req.Cmd {
		case "init":
			metas := make([]map[string]any, len(s.cases))
			for i, c := range s.cases {
				metas[i] = c.meta
			}
			writeReply(enc, map[string]any{
				"protocol":     1,
				"cases":        metas,
				"capabilities": []string{"gc"},
			})
		case "gc":
			runtime.GC()
			writeReply(enc, map[string]any{"ok": true})
		case "run":
			if req.Idx == nil || *req.Idx < 0 || *req.Idx >= len(s.cases) {
				fmt.Fprintf(os.Stderr, "melsuite: case idx out of range: %v\n", req.Idx)
				os.Exit(2)
			}
			if req.Iters == nil || *req.Iters < 1 {
				fmt.Fprintf(os.Stderr, "melsuite: invalid iters: %v\n", req.Iters)
				os.Exit(2)
			}
			idx := *req.Idx
			iters := *req.Iters
			c := s.cases[idx]
			if c.fn == nil {
				fmt.Fprintf(os.Stderr, "melsuite: cannot run skipped case %v\n", c.meta["id"])
				os.Exit(2)
			}
			t0 := time.Now()
			var last RunOut
			for i := 0; i < iters; i++ {
				last = c.fn()
			}
			dt := time.Since(t0).Nanoseconds()
			rep := map[string]any{
				"iters":    iters,
				"total_ns": dt,
			}
			if last.Parity != nil {
				rep["parity"] = last.Parity
			}
			if last.ExtraInfo != nil {
				rep["extra_info"] = last.ExtraInfo
			}
			if last.Diagnostics != nil {
				rep["diagnostics"] = last.Diagnostics
			}
			writeReply(enc, rep)
		case "quit":
			return
		default:
			fmt.Fprintf(os.Stderr, "melsuite: unknown command %q\n", req.Cmd)
			os.Exit(2)
		}
	}
	if err := sc.Err(); err != nil {
		fmt.Fprintf(os.Stderr, "melsuite: stdin read error: %v\n", err)
		os.Exit(2)
	}
}
