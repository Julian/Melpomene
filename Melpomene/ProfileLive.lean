import Std.Data.HashMap
import Melpomene.Exec
import Melpomene.ProfileTiming
import Melpomene.ProfileCore
import Melpomene.ProfileImport

namespace Melpomene.Profile

open Melpomene.Exec Melpomene.ProfileTiming

/-!
# Live Profiler Backends & Multi-Rep Orchestration

Live CPU profiling across Python (CPython 3.15 Tachyon `--gecko` with `[READY, DONE]` attach
and pure-stdlib `ITIMER_PROF` fallback), JVM (`async-profiler` native agent and built-in JDK
Flight Recorder with Linux JDK 25+ `jdk.CPUTimeSample` probing), and native profilers
(`samply` using outer FIFO monitoring on both macOS and Linux so `samply` launches target
binaries directly without SIP interference, Linux `perf`, and Apple `xctrace`).
-/

inductive ProfilerOpt where
  | auto | samply | perf | xctrace | python | jvm | jfr | asprof | none
  deriving BEq, Inhabited

def ProfilerOpt.asStr : ProfilerOpt → String
  | .auto    => "auto"
  | .samply  => "samply"
  | .perf    => "perf"
  | .xctrace => "xctrace"
  | .python  => "python"
  | .jvm     => "jvm"
  | .jfr     => "jfr"
  | .asprof  => "asprof"
  | .none    => "none"

inductive ProfilerSubBackend where
  | pyTachyon
  | pyItimer
  | jvmAsprof
  | jvmJfr
  deriving BEq, Repr, Inhabited

def ProfilerSubBackend.asStr : ProfilerSubBackend → String
  | .pyTachyon => "python/tachyon"
  | .pyItimer  => "python/itimer"
  | .jvmAsprof => "jvm/asprof"
  | .jvmJfr    => "jvm/jfr"

def ProfilerSubBackend.fallback? : ProfilerSubBackend → Option ProfilerSubBackend
  | .pyTachyon => some .pyItimer
  | .jvmAsprof => some .jvmJfr
  | .pyItimer | .jvmJfr => none

def ProfilerSubBackend.profilerOpt : ProfilerSubBackend → ProfilerOpt
  | .pyTachyon | .pyItimer => .python
  | .jvmAsprof             => .asprof
  | .jvmJfr                => .jfr

/-- Family backend opt used to lock a paired probe or multi-rep capture to `sub` while still
    preserving symmetric fallback semantics (`.unavailable` vs `.failed`) for fallback-capable
    sub-backends (`pyTachyon`, `jvmAsprof`). -/
def ProfilerSubBackend.lockOpt : ProfilerSubBackend → ProfilerOpt
  | .pyTachyon | .pyItimer => .python
  | .jvmAsprof | .jvmJfr   => .jvm

/-- Lock a flexible backend request (`auto`, `python`, `jvm`) to the captured backend or
    sub-backend family for subsequent captures (multi-rep, per-case, paired probe, scaling). -/
def ProfilerOpt.lockAfterCapture (requested captured : ProfilerOpt)
    (sub? : Option ProfilerSubBackend) : ProfilerOpt :=
  if requested == .auto || requested == .python || requested == .jvm then
    (sub?.map ProfilerSubBackend.lockOpt).getD captured
  else captured

inductive LiveCaptureResult where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (note? : Option String := none)
      (subBackend? : Option ProfilerSubBackend := none) (steadyScoped : Bool := false)
  | unavailable (reason : String)
  | failed (err : String)

private def isPyVersionSuffix (s : String) : Bool :=
  let digits := s.toList.takeWhile Char.isDigit
  let rest := s.toList.dropWhile Char.isDigit
  !digits.isEmpty && rest.all (fun c => c == 't' || c == 'd')

/-- True when `cmdArgv[0]` invokes a Python interpreter (`python`, `python3`, `python3.15t`, `pypy3`, ...). -/
def isPythonCommand (cmdArgv : Array String) : Bool :=
  match cmdArgv[0]? with
  | none => false
  | some exe =>
    let base := (System.FilePath.mk exe).fileName.getD exe
    base == "python" || base == "python3" || base == "python3t" || base == "pypy" || base == "pypy3" ||
    (base.startsWith "python3." && isPyVersionSuffix (base.drop 8).toString) ||
    (base.startsWith "pypy3." && isPyVersionSuffix (base.drop 6).toString)

private structure PyInvocation where
  pyExe      : String
  pyFlags    : Array String
  mode       : String
  target     : String
  targetArgs : Array String

private def parsePythonInvocation (cmdArgv : Array String) : Option PyInvocation := Id.run do
  if !isPythonCommand cmdArgv || cmdArgv.size < 2 then return none
  let pyExe := cmdArgv[0]!
  let mut flags : Array String := #[]
  let mut i : Nat := 1
  while i < cmdArgv.size do
    let tok := cmdArgv[i]!
    if tok == "-m" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "module", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-c" then
      if i + 1 >= cmdArgv.size then return none
      return some { pyExe, pyFlags := flags, mode := "code", target := cmdArgv[i + 1]!,
                    targetArgs := cmdArgv.extract (i + 2) cmdArgv.size }
    else if tok == "-X" || tok == "-W" || tok == "--check-hash-based-pycs" then
      if i + 1 >= cmdArgv.size then return none
      flags := flags.push tok |>.push cmdArgv[i + 1]!
      i := i + 2
    else if tok == "-B" || tok == "-E" || tok == "-I" || tok == "-O" || tok == "-OO" ||
            tok == "-P" || tok == "-S" || tok == "-s" || tok == "-u" || tok == "-v" ||
            tok == "-q" || tok == "-b" || tok == "-bb" || tok == "-d" || tok == "-R" ||
            tok.startsWith "-X" || tok.startsWith "-W" || tok.startsWith "--check-hash-based-pycs=" then
      flags := flags.push tok
      i := i + 1
    else if tok == "-" || tok.startsWith "-" then
      return none
    else
      return some { pyExe, pyFlags := flags, mode := "script", target := tok,
                    targetArgs := cmdArgv.extract (i + 1) cmdArgv.size }
  return none

/-- Pure-stdlib Python `ITIMER_PROF` CPU sampler (single-thread main-frame sampling) emitting
    Firefox Profiler JSON calibrated to `time.process_time()` so sample weights reflect true
    CPU milliseconds on both macOS (~325 Hz kernel tick) and Linux (~1000 Hz) unprivileged.
    When `MEL_PY_PROF_TIMING=1` is set, exposes an inheritable in-process `MEL_TIMING_FD` pipe
    and supports repeatable `READY`/`DONE` pause/resume pairs so multi-case suites accumulate
    samples and CPU calibration strictly inside active timed windows. -/
private def melPyProfScript : String :=
  "import atexit, json, os, runpy, select, signal, sys, threading, time, types\n" ++
  "_out = os.environ.pop('MEL_PY_PROF_OUT')\n" ++
  "_timing = os.environ.pop('MEL_PY_PROF_TIMING', '') == '1'\n" ++
  "_scoped_out = os.environ.pop('MEL_PY_PROF_SCOPED_OUT', '')\n" ++
  "_self = os.path.abspath(__file__)\n" ++
  "_counts, _total = {}, 0\n" ++
  "_scounts, _stotal = {}, 0\n" ++
  "_all_ticks = 0\n" ++
  "_flushed = _in_handler = False\n" ++
  "_t0 = time.process_time()\n" ++
  "_r_fd = _w_fd = _r_orig = _w_orig = -1\n" ++
  "_r_id = _w_id = None\n" ++
  "_ctl_lock = threading.Lock()\n" ++
  "_ctl_thread = None\n" ++
  "_ctl_buf = bytearray()\n" ++
  "_ctl_over = _ctl_has_nul = _ctl_eof = False\n" ++
  "_saw_ready = _active = False\n" ++
  "_seg_start = 0.0\n" ++
  "_active_cpu = 0.0\n" ++
  "def _fd_id(fd):\n" ++
  "    try:\n" ++
  "        st = os.fstat(fd)\n" ++
  "        return (st.st_dev, st.st_ino)\n" ++
  "    except OSError:\n" ++
  "        return None\n" ++
  "def _handle_ctl_line(raw, now):\n" ++
  "    global _saw_ready, _active, _seg_start, _active_cpu\n" ++
  "    if len(raw) > 64 or b'\\x00' in raw:\n" ++
  "        return\n" ++
  "    if raw.endswith(b'\\r'):\n" ++
  "        raw = raw[:-1]\n" ++
  "    if raw == b'READY' and not _active:\n" ++
  "        _seg_start = now\n" ++
  "        _active = True\n" ++
  "        _saw_ready = True\n" ++
  "    elif raw == b'DONE' and _active:\n" ++
  "        if now > _seg_start:\n" ++
  "            _active_cpu += (now - _seg_start)\n" ++
  "        _active = False\n" ++
  "def _drain_ctl_locked(max_bytes=262144):\n" ++
  "    global _ctl_over, _ctl_has_nul, _ctl_eof\n" ++
  "    if _ctl_eof or _r_fd < 0:\n" ++
  "        return\n" ++
  "    if _r_id is not None and _fd_id(_r_fd) != _r_id:\n" ++
  "        _ctl_eof = True\n" ++
  "        return\n" ++
  "    rem = max_bytes\n" ++
  "    while rem > 0:\n" ++
  "        try:\n" ++
  "            chunk = os.read(_r_fd, min(4096, rem))\n" ++
  "        except BlockingIOError:\n" ++
  "            break\n" ++
  "        except OSError:\n" ++
  "            _ctl_eof = True\n" ++
  "            break\n" ++
  "        if not chunk:\n" ++
  "            _ctl_eof = True\n" ++
  "            break\n" ++
  "        rem -= len(chunk)\n" ++
  "        now = time.process_time()\n" ++
  "        parts = chunk.split(b'\\n')\n" ++
  "        if len(parts) == 1:\n" ++
  "            p0 = parts[0]\n" ++
  "            if not _ctl_over and not _ctl_has_nul:\n" ++
  "                if b'\\x00' in p0:\n" ++
  "                    _ctl_has_nul = True\n" ++
  "                    _ctl_buf.clear()\n" ++
  "                elif len(_ctl_buf) + len(p0) > 64:\n" ++
  "                    _ctl_over = True\n" ++
  "                    _ctl_buf.clear()\n" ++
  "                else:\n" ++
  "                    _ctl_buf.extend(p0)\n" ++
  "        else:\n" ++
  "            first = parts[0]\n" ++
  "            if not _ctl_over and not _ctl_has_nul and b'\\x00' not in first and len(_ctl_buf) + len(first) <= 64:\n" ++
  "                _ctl_buf.extend(first)\n" ++
  "                _handle_ctl_line(bytes(_ctl_buf), now)\n" ++
  "            _ctl_buf.clear()\n" ++
  "            _ctl_over = _ctl_has_nul = False\n" ++
  "            for mid in parts[1:-1]:\n" ++
  "                _handle_ctl_line(mid, now)\n" ++
  "            tail = parts[-1]\n" ++
  "            if tail:\n" ++
  "                if b'\\x00' in tail:\n" ++
  "                    _ctl_has_nul = True\n" ++
  "                elif len(tail) > 64:\n" ++
  "                    _ctl_over = True\n" ++
  "                else:\n" ++
  "                    _ctl_buf.extend(tail)\n" ++
  "def _watch_ctl():\n" ++
  "    try:\n" ++
  "        poller = select.poll() if hasattr(select, 'poll') else None\n" ++
  "        if poller is not None:\n" ++
  "            poller.register(_r_fd, select.POLLIN)\n" ++
  "        while not _ctl_eof and not _flushed:\n" ++
  "            if _r_id is not None and _fd_id(_r_fd) != _r_id:\n" ++
  "                break\n" ++
  "            if poller is not None:\n" ++
  "                ready = poller.poll(50)\n" ++
  "                if any(ev & select.POLLNVAL for _, ev in ready):\n" ++
  "                    break\n" ++
  "            else:\n" ++
  "                ready, _, _ = select.select([_r_fd], [], [], 0.05)\n" ++
  "            if ready:\n" ++
  "                with _ctl_lock:\n" ++
  "                    _drain_ctl_locked()\n" ++
  "    except (OSError, ValueError):\n" ++
  "        pass\n" ++
  "def _atfork_before():\n" ++
  "    _ctl_lock.acquire()\n" ++
  "def _atfork_parent():\n" ++
  "    _ctl_lock.release()\n" ++
  "def _atfork_child():\n" ++
  "    global _ctl_lock, _ctl_thread, _ctl_eof, _flushed, _r_fd, _w_fd\n" ++
  "    try:\n" ++
  "        signal.setitimer(signal.ITIMER_PROF, 0)\n" ++
  "        signal.signal(signal.SIGPROF, signal.SIG_IGN)\n" ++
  "    except Exception:\n" ++
  "        pass\n" ++
  "    _flushed = True\n" ++
  "    _ctl_eof = True\n" ++
  "    _ctl_thread = None\n" ++
  "    _ctl_lock = threading.Lock()\n" ++
  "    if _r_orig >= 0 and _r_id is not None and _fd_id(_r_orig) == _r_id:\n" ++
  "        try: os.close(_r_orig)\n" ++
  "        except OSError: pass\n" ++
  "    _r_fd = _w_fd = -1\n" ++
  "if hasattr(os, 'register_at_fork'):\n" ++
  "    os.register_at_fork(before=_atfork_before, after_in_parent=_atfork_parent, after_in_child=_atfork_child)\n" ++
  "if _timing:\n" ++
  "    _r_fd, _w_fd = os.pipe()\n" ++
  "    os.set_blocking(_r_fd, False)\n" ++
  "    _r_orig, _w_orig = _r_fd, _w_fd\n" ++
  "    _r_id, _w_id = _fd_id(_r_orig), _fd_id(_w_orig)\n" ++
  "    os.set_inheritable(_w_fd, True)\n" ++
  "    os.environ['MEL_TIMING_FD'] = str(_w_fd)\n" ++
  "    _ctl_thread = threading.Thread(target=_watch_ctl, daemon=True)\n" ++
  "    _ctl_thread.start()\n" ++
  "def _handler(_sig, frame):\n" ++
  "    global _total, _stotal, _all_ticks, _in_handler\n" ++
  "    if _flushed or _in_handler:\n" ++
  "        return\n" ++
  "    _in_handler = True\n" ++
  "    try:\n" ++
  "        if _timing:\n" ++
  "            if not _ctl_lock.acquire(False):\n" ++
  "                return\n" ++
  "            try:\n" ++
  "                _drain_ctl_locked(65536)\n" ++
  "                saw, act = _saw_ready, _active\n" ++
  "            finally:\n" ++
  "                _ctl_lock.release()\n" ++
  "            _all_ticks += 1\n" ++
  "            if saw and not act:\n" ++
  "                return\n" ++
  "        else:\n" ++
  "            _all_ticks += 1\n" ++
  "            saw = act = False\n" ++
  "        stk = []\n" ++
  "        f = frame\n" ++
  "        while f is not None:\n" ++
  "            c = f.f_code\n" ++
  "            fn = c.co_filename\n" ++
  "            if fn != _self:\n" ++
  "                nm = getattr(c, 'co_qualname', None) or c.co_name\n" ++
  "                stk.append((nm, fn, f.f_lineno))\n" ++
  "            f = f.f_back\n" ++
  "        while stk and (stk[-1][1] == '<frozen runpy>' or stk[-1][1].endswith('/runpy.py') or stk[-1][1].endswith('\\\\runpy.py')):\n" ++
  "            stk.pop()\n" ++
  "        if _timing and act:\n" ++
  "            _stotal += 1\n" ++
  "            if stk:\n" ++
  "                k = tuple(reversed(stk))\n" ++
  "                _scounts[k] = _scounts.get(k, 0) + 1\n" ++
  "        elif not (_timing and saw):\n" ++
  "            _total += 1\n" ++
  "            if stk:\n" ++
  "                k = tuple(reversed(stk))\n" ++
  "                _counts[k] = _counts.get(k, 0) + 1\n" ++
  "    finally:\n" ++
  "        _in_handler = False\n" ++
  "def _flush():\n" ++
  "    global _flushed, _active, _active_cpu\n" ++
  "    if _flushed:\n" ++
  "        return\n" ++
  "    _flushed = True\n" ++
  "    signal.setitimer(signal.ITIMER_PROF, 0)\n" ++
  "    signal.signal(signal.SIGPROF, signal.SIG_IGN)\n" ++
  "    if _timing:\n" ++
  "        if _w_orig >= 0 and _w_id is not None and _fd_id(_w_orig) == _w_id:\n" ++
  "            try: os.close(_w_orig)\n" ++
  "            except OSError: pass\n" ++
  "        if _ctl_thread is not None:\n" ++
  "            _ctl_thread.join(timeout=0.5)\n" ++
  "        with _ctl_lock:\n" ++
  "            _drain_ctl_locked()\n" ++
  "            saw, act, act_cpu, seg_s = _saw_ready, _active, _active_cpu, _seg_start\n" ++
  "            if act:\n" ++
  "                now = time.process_time()\n" ++
  "                if now > seg_s:\n" ++
  "                    act_cpu += (now - seg_s)\n" ++
  "                _active = False\n" ++
  "                _active_cpu = act_cpu\n" ++
  "        if (_ctl_thread is None or not _ctl_thread.is_alive()) and _r_orig >= 0 and _r_id is not None and _fd_id(_r_orig) == _r_id:\n" ++
  "            try: os.close(_r_orig)\n" ++
  "            except OSError: pass\n" ++
  "    else:\n" ++
  "        saw, act_cpu = False, 0.0\n" ++
  "    total_cpu_ms = max(0.001, (time.process_time() - _t0) * 1000.0)\n" ++
  "    use_steady = _timing and saw\n" ++
  "    if use_steady:\n" ++
  "        use_counts, use_total = _scounts, _stotal\n" ++
  "        if _all_ticks > 0:\n" ++
  "            interval_ms = total_cpu_ms / _all_ticks\n" ++
  "        elif use_total > 0 and act_cpu > 0.0:\n" ++
  "            interval_ms = (act_cpu * 1000.0) / use_total\n" ++
  "        else:\n" ++
  "            interval_ms = 1.0\n" ++
  "    else:\n" ++
  "        use_counts, use_total = _counts, _total\n" ++
  "        interval_ms = (total_cpu_ms / use_total) if use_total > 0 else 1.0\n" ++
  "    strs, str_idx = [], {}\n" ++
  "    def istr(s):\n" ++
  "        i = str_idx.get(s)\n" ++
  "        if i is None:\n" ++
  "            i = len(strs); strs.append(s); str_idx[s] = i\n" ++
  "        return i\n" ++
  "    func_idx, fn_name, fn_file, fn_line = {}, [], [], []\n" ++
  "    frame_idx, fr_func, fr_line = {}, [], []\n" ++
  "    stack_idx, st_frame, st_pref = {}, [], []\n" ++
  "    s_stack, s_weight = [], []\n" ++
  "    for stk, w in use_counts.items():\n" ++
  "        pref = None\n" ++
  "        for nm, fn, ln in stk:\n" ++
  "            fk = (nm, fn)\n" ++
  "            fi = func_idx.get(fk)\n" ++
  "            if fi is None:\n" ++
  "                fi = len(fn_name); func_idx[fk] = fi\n" ++
  "                fn_name.append(istr(nm)); fn_file.append(istr(fn)); fn_line.append(ln)\n" ++
  "            frk = (fi, ln)\n" ++
  "            fri = frame_idx.get(frk)\n" ++
  "            if fri is None:\n" ++
  "                fri = len(fr_func); frame_idx[frk] = fri\n" ++
  "                fr_func.append(fi); fr_line.append(ln)\n" ++
  "            sk = (pref, fri)\n" ++
  "            si = stack_idx.get(sk)\n" ++
  "            if si is None:\n" ++
  "                si = len(st_frame); stack_idx[sk] = si\n" ++
  "                st_frame.append(fri); st_pref.append(pref)\n" ++
  "            pref = si\n" ++
  "        if pref is not None:\n" ++
  "            s_stack.append(pref); s_weight.append(w)\n" ++
  "    payload = {\n" ++
  "        'meta': {'interval': interval_ms},\n" ++
  "        'threads': [{\n" ++
  "            'stringArray': strs,\n" ++
  "            'funcTable': {'name': fn_name, 'fileName': fn_file, 'lineNumber': fn_line},\n" ++
  "            'frameTable': {'func': fr_func, 'line': fr_line},\n" ++
  "            'stackTable': {'frame': st_frame, 'prefix': st_pref},\n" ++
  "            'samples': {'stack': s_stack, 'weight': s_weight},\n" ++
  "        }],\n" ++
  "    }\n" ++
  "    with open(_out, 'w', encoding='utf-8') as fh:\n" ++
  "        json.dump(payload, fh)\n" ++
  "    if use_steady and _scoped_out:\n" ++
  "        with open(_scoped_out, 'w', encoding='utf-8') as sf:\n" ++
  "            sf.write('1')\n" ++
  "_mode, _target, _args = sys.argv[1], sys.argv[2], sys.argv[3:]\n" ++
  "if sys.path and os.path.abspath(sys.path[0]) == os.path.dirname(_self):\n" ++
  "    sys.path.pop(0)\n" ++
  "_allow_path0 = (not getattr(sys.flags, 'safe_path', False)) and (not sys.flags.isolated)\n" ++
  "atexit.register(_flush)\n" ++
  "signal.signal(signal.SIGPROF, _handler)\n" ++
  "signal.siginterrupt(signal.SIGPROF, False)\n" ++
  "signal.setitimer(signal.ITIMER_PROF, 0.001, 0.001)\n" ++
  "try:\n" ++
  "    if _mode == 'script':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, os.path.dirname(os.path.realpath(_target)))\n" ++
  "        sys.argv = [_target, *_args]\n" ++
  "        runpy.run_path(_target, run_name='__main__')\n" ++
  "    elif _mode == 'module':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, os.getcwd())\n" ++
  "        sys.argv = [_target, *_args]\n" ++
  "        runpy.run_module(_target, run_name='__main__', alter_sys=True)\n" ++
  "    elif _mode == 'code':\n" ++
  "        if _allow_path0:\n" ++
  "            sys.path.insert(0, '')\n" ++
  "        sys.argv = ['-c', *_args]\n" ++
  "        _mod = types.ModuleType('__main__')\n" ++
  "        _mod.__dict__['__builtins__'] = __builtins__\n" ++
  "        sys.modules['__main__'] = _mod\n" ++
  "        exec(compile(_target, '<string>', 'exec'), _mod.__dict__, _mod.__dict__)\n" ++
  "finally:\n" ++
  "    _flush()\n"

/-- CPython 3.15 Tachyon steady-state attach wrapper: spawns the target Python command with an
    inheritable `MEL_TIMING_FD` pipe, attaches `SampleProfiler` immediately on startup (before
    `READY` to eliminate post-`READY` attach blind-spots), wraps `GeckoCollector` in a
    non-aggregating `_GatedCollector` whose `running` property and `collect()` gate dynamically
    on `state['active']` (eliminating `collector.running` TOCTOU and cross-window sample leaks),
    scales `collector.last_sample_time` to summed active window duration, and exports Gecko JSON. -/
private def melTachyonAttachScript : String :=
  "import os, subprocess, sys, threading, time\n" ++
  "from profiling.sampling.sample import GeckoCollector, SampleProfiler\n" ++
  "out_path = os.environ.pop('MEL_TACHYON_OUT')\n" ++
  "scoped_path = os.environ.pop('MEL_TACHYON_SCOPED_OUT', '')\n" ++
  "status_path = os.environ.pop('MEL_TACHYON_STATUS_OUT', '')\n" ++
  "def _write_status(msg):\n" ++
  "    if status_path:\n" ++
  "        try:\n" ++
  "            with open(status_path, 'w', encoding='utf-8') as sf:\n" ++
  "                sf.write(msg)\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "cmd = sys.argv[1:]\n" ++
  "r_fd, w_fd = os.pipe()\n" ++
  "os.set_inheritable(w_fd, True)\n" ++
  "child_env = dict(os.environ)\n" ++
  "child_env['MEL_TIMING_FD'] = str(w_fd)\n" ++
  "proc = subprocess.Popen(cmd, env=child_env, pass_fds=(w_fd,))\n" ++
  "os.close(w_fd)\n" ++
  "collector = GeckoCollector(200)\n" ++
  "cond = threading.Condition()\n" ++
  "state = {'active': False, 'eof': False, 'saw_ready': False, 'active_ms': 0.0, 'seg_start': 0.0}\n" ++
  "class _GatedCollector:\n" ++
  "    def __init__(self, inner):\n" ++
  "        self._inner = inner\n" ++
  "        self.aggregating = False\n" ++
  "    @property\n" ++
  "    def running(self):\n" ++
  "        return state['active'] and not state['eof']\n" ++
  "    @running.setter\n" ++
  "    def running(self, _val):\n" ++
  "        pass\n" ++
  "    def __getattr__(self, name):\n" ++
  "        return getattr(self._inner, name)\n" ++
  "    def collect(self, stack_frames, timestamps_us=None):\n" ++
  "        if state['active']:\n" ++
  "            if timestamps_us is not None:\n" ++
  "                try:\n" ++
  "                    self._inner.collect(stack_frames, timestamps_us)\n" ++
  "                except TypeError:\n" ++
  "                    self._inner.collect(stack_frames)\n" ++
  "            else:\n" ++
  "                self._inner.collect(stack_frames)\n" ++
  "    def collect_failed_sample(self):\n" ++
  "        if state['active']:\n" ++
  "            self._inner.collect_failed_sample()\n" ++
  "gated = _GatedCollector(collector)\n" ++
  "def _watch():\n" ++
  "    buf = bytearray()\n" ++
  "    over = False\n" ++
  "    has_nul = False\n" ++
  "    try:\n" ++
  "        while True:\n" ++
  "            chunk = os.read(r_fd, 256)\n" ++
  "            if not chunk:\n" ++
  "                break\n" ++
  "            now_ms = time.monotonic() * 1000.0\n" ++
  "            for b in chunk:\n" ++
  "                if b == 10:\n" ++
  "                    if not over and not has_nul:\n" ++
  "                        body = bytes(buf)\n" ++
  "                        if body.endswith(b'\\r'):\n" ++
  "                            body = body[:-1]\n" ++
  "                        with cond:\n" ++
  "                            if body == b'READY':\n" ++
  "                                if not state['active']:\n" ++
  "                                    state['active'] = True\n" ++
  "                                    state['saw_ready'] = True\n" ++
  "                                    state['seg_start'] = now_ms\n" ++
  "                                    cond.notify_all()\n" ++
  "                            elif body == b'DONE':\n" ++
  "                                if state['active']:\n" ++
  "                                    state['active_ms'] += max(0.0, now_ms - state['seg_start'])\n" ++
  "                                    state['active'] = False\n" ++
  "                                    cond.notify_all()\n" ++
  "                    buf.clear()\n" ++
  "                    over = False\n" ++
  "                    has_nul = False\n" ++
  "                elif b == 0:\n" ++
  "                    has_nul = True\n" ++
  "                    buf.clear()\n" ++
  "                elif over:\n" ++
  "                    pass\n" ++
  "                elif len(buf) >= 64:\n" ++
  "                    buf.clear()\n" ++
  "                    over = True\n" ++
  "                else:\n" ++
  "                    buf.append(b)\n" ++
  "    except BaseException:\n" ++
  "        pass\n" ++
  "    finally:\n" ++
  "        now_ms = time.monotonic() * 1000.0\n" ++
  "        with cond:\n" ++
  "            if state['active']:\n" ++
  "                state['active_ms'] += max(0.0, now_ms - state['seg_start'])\n" ++
  "                state['active'] = False\n" ++
  "            state['eof'] = True\n" ++
  "            cond.notify_all()\n" ++
  "        try: os.close(r_fd)\n" ++
  "        except OSError: pass\n" ++
  "t = threading.Thread(target=_watch, daemon=True)\n" ++
  "t.start()\n" ++
  "profiler = None\n" ++
  "rc = 0\n" ++
  "def _child_exiting():\n" ++
  "    if proc.poll() is not None or state['eof']:\n" ++
  "        return True\n" ++
  "    try:\n" ++
  "        proc.wait(timeout=0.15)\n" ++
  "        return True\n" ++
  "    except subprocess.TimeoutExpired:\n" ++
  "        return False\n" ++
  "try:\n" ++
  "    # Attach immediately after spawn (before READY) so _PyRuntime discovery finishes during\n" ++
  "    # child startup/warmup and zero samples are lost at the start of [READY, DONE].\n" ++
  "    attach_deadline = time.monotonic() + 2.0\n" ++
  "    while profiler is None:\n" ++
  "        if proc.poll() is not None or state['eof']:\n" ++
  "            break\n" ++
  "        try:\n" ++
  "            profiler = SampleProfiler(proc.pid, 200, all_threads=True, native=True)\n" ++
  "            break\n" ++
  "        except Exception:\n" ++
  "            if time.monotonic() >= attach_deadline:\n" ++
  "                if _child_exiting():\n" ++
  "                    break\n" ++
  "                _write_status('attach_failed')\n" ++
  "                raise\n" ++
  "            time.sleep(0.005)\n" ++
  "    while profiler is not None:\n" ++
  "        with cond:\n" ++
  "            while not state['active'] and not state['eof']:\n" ++
  "                cond.wait(timeout=0.05)\n" ++
  "                if proc.poll() is not None and not state['active']:\n" ++
  "                    break\n" ++
  "            if not state['active']:\n" ++
  "                if state['eof'] or proc.poll() is not None:\n" ++
  "                    break\n" ++
  "                continue\n" ++
  "        try:\n" ++
  "            profiler.sample(gated, duration_sec=None)\n" ++
  "        except (Exception, SystemExit):\n" ++
  "            if _child_exiting():\n" ++
  "                break\n" ++
  "            _write_status('attach_failed')\n" ++
  "            raise\n" ++
  "except BaseException:\n" ++
  "    if proc.poll() is None:\n" ++
  "        try: proc.terminate()\n" ++
  "        except OSError: pass\n" ++
  "        try: proc.wait(timeout=2.0)\n" ++
  "        except BaseException:\n" ++
  "            try: proc.kill()\n" ++
  "            except OSError: pass\n" ++
  "            try: proc.wait()\n" ++
  "            except BaseException: pass\n" ++
  "    raise\n" ++
  "finally:\n" ++
  "    rc = proc.wait()\n" ++
  "    t.join(timeout=1.0)\n" ++
  "if rc != 0:\n" ++
  "    _write_status(f'child_failed:{rc}')\n" ++
  "    raise SystemExit(rc)\n" ++
  "if not state['saw_ready']:\n" ++
  "    _write_status('no_ready')\n" ++
  "    raise SystemExit(2)\n" ++
  "if collector.sample_count > 0 and state['active_ms'] > 0.0:\n" ++
  "    collector.last_sample_time = state['active_ms']\n" ++
  "collector.export(out_path)\n" ++
  "if scoped_path:\n" ++
  "    with open(scoped_path, 'w', encoding='utf-8') as sf:\n" ++
  "        sf.write('1')\n"

/-- Unified outcome shared by all live capture backends (`python`, `jvm`, `samply`, `perf`,
    `xctrace`), distinguishing target benchmark crashes/timeouts (never double-run under fallback
    backends) from profiler unavailability or OS permission denials. -/
private inductive CaptureOutcome where
  | captured (profiler : ProfilerOpt) (ir : ProfileIR) (note? : Option String := none)
      (subBackend? : Option ProfilerSubBackend := none) (steadyScoped : Bool := false)
  | targetFailed (err : String)
  | unavailable (reason : String)

private def CaptureOutcome.toLiveResult (failOnUnavailable : Bool) :
    CaptureOutcome → LiveCaptureResult
  | .captured p ir note? sub? isScoped => .captured p ir note? sub? isScoped
  | .targetFailed err                  => .failed err
  | .unavailable reason                =>
    if failOnUnavailable then .failed reason else .unavailable reason

private def fileHasNonZeroBytes (p : String) : IO Bool := do
  try
    let md ← System.FilePath.metadata ⟨p⟩
    return md.type == .file && md.byteSize > 0
  catch _ => return false

private abbrev LiveCaptureFn :=
  String → Array String → (String → Option String → Bool) → Nat → String →
    Array (String × String) → Array String → Bool → Nat → Option String → ProfileEvent →
    IO CaptureOutcome

/-- Fast (~40 ms) probe checking whether CPython 3.15 Tachyon (`profiling.sampling`) is both
    installed and permitted by OS memory-access policy (avoiding running a long suite twice on
    unprivileged macOS where `task_for_pid` is denied, and letting us distinguish target crashes
    from profiler unavailability). Runs in the target `cwd` so relative interpreter paths resolve
    identically to the benchmark command. -/
def probeTachyonPermitted (pyExe : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  let probeScript := (tmpAbs / "tach_probe.py").toString
  let probeOut := (tmpAbs / "tach_probe.json").toString
  IO.FS.writeFile ⟨probeScript⟩ "sum(range(50000))\n"
  let r ← execTimed #[pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a",
                      "-r", "5khz", "-o", probeOut, probeScript] cwd 5000 env unsetEnv
  return r.succeeded && (← System.FilePath.pathExists ⟨probeOut⟩)

/-- `subLock?`: `none` tries CPython 3.15 Tachyon (`--native --all-threads`, using steady-state
    `[READY, DONE]` attach when `timingScope` is active and OS permissions allow) then falls back
    to in-process `ITIMER_PROF` with repeatable `READY`/`DONE` toggling; `some .pyTachyon` requires
    Tachyon; `some .pyItimer` runs `ITIMER_PROF` directly so multi-rep and base/cand never mix modes.
    Never silently double-runs a benchmark whose target process itself exited non-zero or timed out. -/
private def captureWithPython (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat) (cwd : String) (env : Array (String × String))
    (subLock? : Option ProfilerSubBackend := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[]) (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (event : ProfileEvent := .cpu) : IO CaptureOutcome := do
  if event != .cpu then
    return .unavailable s!"python profiler only supports --profile-event cpu (got '{event.asStr}')"
  let pyLock? : Option Bool ← match subLock? with
    | none            => pure none
    | some .pyTachyon => pure (some true)
    | some .pyItimer  => pure (some false)
    | some other      =>
      return .unavailable s!"python profiler cannot satisfy sub-backend '{other.asStr}'"
  let some inv := parsePythonInvocation cmdArgv
    | return .unavailable "python profiler requires a Python command (<python> [flags] <script|-m mod|-c code> ...)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tachPath := (tmpAbs / "tachyon_profile.json").toString
      let itimerPath := (tmpAbs / "itimer_profile.json").toString
      let scopedPath := (tmpAbs / "steady.scoped").toString
      let statusPath := (tmpAbs / "tach.status").toString
      let canTachyon := inv.pyFlags.isEmpty && (inv.mode == "script" || inv.mode == "module")
      let tryTachyon := (pyLock? == some true) || (pyLock? != some false && canTachyon)
      if tryTachyon && canTachyon then
        let permitted ← probeTachyonPermitted inv.pyExe tmpAbs cwd env unsetEnv
        if permitted then
          if timingScope then
            let attachScript := (tmpAbs / "mel_tachyon_attach.py").toString
            IO.FS.writeFile ⟨attachScript⟩ melTachyonAttachScript
            let tachArgv := #[inv.pyExe, attachScript] ++ cmdArgv
            let cleanT := env.filter fun (k, _) =>
              k != "MEL_TACHYON_OUT" && k != "MEL_TACHYON_SCOPED_OUT" && k != "MEL_TACHYON_STATUS_OUT"
            let tEnv := cleanT.push ("MEL_TACHYON_OUT", tachPath)
              |>.push ("MEL_TACHYON_SCOPED_OUT", scopedPath)
              |>.push ("MEL_TACHYON_STATUS_OUT", statusPath)
            let rt ← execTimed tachArgv cwd timeoutMs tEnv unsetEnv (minStackBytes := minStackBytes) (stdinFile? := stdinFile?)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              let wasScoped ← System.FilePath.pathExists ⟨scopedPath⟩
              match ← loadProfileFile tachPath isOwnedFn none unsetEnv env with
              | .ok ir =>
                let note? :=
                  if totalSelfNs ir.cctNodes == 0 then
                    some "python tachyon captured 0 samples in [READY, DONE] window"
                  else none
                return .captured .python ir note? (some .pyTachyon) wasScoped
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              if ← System.FilePath.pathExists ⟨scopedPath⟩ then
                try IO.FS.removeFile ⟨scopedPath⟩ catch _ => pure ()
              let statusStr ←
                if ← System.FilePath.pathExists ⟨statusPath⟩ then
                  try IO.FS.readFile ⟨statusPath⟩ catch _ => pure ""
                else pure ""
              let statusTrim := statusStr.trimAscii.toString
              if rt.timedOut || statusTrim.startsWith "child_failed:" then
                return .targetFailed s!"python profile capture failed {rt.errSummary}"
              if statusTrim == "attach_failed" || statusTrim == "no_ready" then
                if pyLock? == some true then
                  return .unavailable s!"python tachyon steady-state attach unavailable ({statusTrim})"
              else
                return .targetFailed s!"python tachyon steady-state attach failed {rt.errSummary}"
          else
            let tachArgv :=
              #[inv.pyExe, "-m", "profiling.sampling", "run", "--gecko", "--native", "-a", "-r", "5khz", "-o", tachPath] ++
              (if inv.mode == "module" then #["-m", inv.target] else #[inv.target]) ++ inv.targetArgs
            let rt ← execTimed tachArgv cwd timeoutMs env unsetEnv (minStackBytes := minStackBytes) (stdinFile? := stdinFile?)
            if rt.succeeded && (← System.FilePath.pathExists ⟨tachPath⟩) then
              match ← loadProfileFile tachPath isOwnedFn none unsetEnv env with
              | .ok ir =>
                let note? :=
                  if totalSelfNs ir.cctNodes == 0 then
                    some "python tachyon captured 0 samples (command may have exited faster than the sampling interval)"
                  else none
                return .captured .python ir note? (some .pyTachyon) false
              | .error e =>
                return .targetFailed s!"failed to load python tachyon profile: {e}"
            else
              -- Since `probeTachyonPermitted` already verified Tachyon works, a non-zero target
              -- exit or timeout is a real benchmark failure rather than backend unavailability.
              return .targetFailed s!"python profile capture failed {rt.errSummary}"
        else if pyLock? == some true then
          return .unavailable "python tachyon backend is unavailable or lacks OS permissions"
      else if pyLock? == some true then
        return .unavailable "python tachyon backend is unavailable for commands with interpreter flags or -c"
      let scriptPath := (tmpAbs / "mel_py_prof.py").toString
      IO.FS.writeFile ⟨scriptPath⟩ melPyProfScript
      let itimerArgv := #[inv.pyExe] ++ inv.pyFlags ++ #[scriptPath, inv.mode, inv.target] ++ inv.targetArgs
      let cleanEnv := env.filter fun (k, _) =>
        k != "MEL_PY_PROF_OUT" && k != "MEL_PY_PROF_TIMING" && k != "MEL_PY_PROF_SCOPED_OUT"
      let pyEnv :=
        let e1 := cleanEnv.push ("MEL_PY_PROF_OUT", itimerPath)
        if timingScope then
          e1.push ("MEL_PY_PROF_TIMING", "1") |>.push ("MEL_PY_PROF_SCOPED_OUT", scopedPath)
        else e1
      let pyUnset := unsetEnv ++ (if timingScope then #[] else #["MEL_PY_PROF_TIMING", "MEL_PY_PROF_SCOPED_OUT"])
      let r ← execTimed itimerArgv cwd timeoutMs pyEnv pyUnset (minStackBytes := minStackBytes) (stdinFile? := stdinFile?)
      if !r.succeeded then
        return .targetFailed s!"python profile capture failed {r.errSummary}"
      if !(← System.FilePath.pathExists ⟨itimerPath⟩) then
        return .targetFailed s!"python profiler exited cleanly but did not write '{itimerPath}'"
      let wasScoped ← System.FilePath.pathExists ⟨scopedPath⟩
      match ← loadProfileFile itimerPath isOwnedFn none unsetEnv env with
      | .ok ir =>
        let note? :=
          if totalSelfNs ir.cctNodes == 0 then
            if wasScoped then
              some "python sampler captured 0 samples in [READY, DONE] window (steady-state window may be shorter than the 1 ms sampling interval)"
            else
              some "python sampler captured 0 samples (command may have exited faster than the sampling interval)"
          else none
        return .captured .python ir note? (some .pyItimer) wasScoped
      | .error e => return .targetFailed s!"failed to load python profile: {e}"
  catch e =>
    return .unavailable s!"python profiler workspace error: {e}"

private def mkJfrConfigXml (desc : String)
    (events : List (String × List (String × String))) : String :=
  let evXml := events.map fun (evName, settings) =>
    let stXml := settings.map fun (k, v) => s!"    <setting name=\"{k}\">{v}</setting>\n"
    s!"  <event name=\"{evName}\">\n{String.join stXml}  </event>\n"
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  s!"<configuration version=\"2.0\" label=\"Melpomene\" description=\"{desc}\" provider=\"Melpomene\">\n" ++
  String.join evXml ++
  "</configuration>\n"

/-- Minimal JFC configuration enabling 1 ms `jdk.ExecutionSample` and `jdk.NativeMethodSample`
    without `jdk.CPUTimeSample` (avoiding macOS VM warnings on unsupported Linux-only events). -/
private def melJfrConfigXml : String :=
  mkJfrConfigXml "Melpomene 1ms CPU sampling" [
    ("jdk.ExecutionSample", [("enabled", "true"), ("period", "1 ms")]),
    ("jdk.NativeMethodSample", [("enabled", "true"), ("period", "1 ms")])
  ]

/-- Minimal JFC configuration enabling ONLY Linux JDK 25+ `jdk.CPUTimeSample` (JEP 509,
    1ms throttle with stack traces), omitting `jdk.ExecutionSample` so samples are never
    double-counted. -/
private def melJfrCpuTimeConfigXml : String :=
  mkJfrConfigXml "Melpomene 1ms CPU-time sampling" [
    ("jdk.CPUTimeSample", [("enabled", "true"), ("stackTrace", "true"), ("throttle", "1ms")])
  ]

/-- Minimal JFC configuration enabling lock-contention events (`jdk.JavaMonitorEnter` and
    `jdk.ThreadPark`, threshold 10 us). -/
private def melJfrLockConfigXml : String :=
  mkJfrConfigXml "Melpomene lock contention profiling" [
    ("jdk.JavaMonitorEnter", [("enabled", "true"), ("stackTrace", "true"), ("threshold", "10 us")]),
    ("jdk.ThreadPark", [("enabled", "true"), ("stackTrace", "true"), ("threshold", "10 us")])
  ]

/-- Minimal JFC configuration enabling throttled heap allocation sampling (`jdk.ObjectAllocationSample`,
    available on JDK 16+). -/
private def melJfrAllocConfigXml : String :=
  mkJfrConfigXml "Melpomene allocation profiling" [
    ("jdk.ObjectAllocationSample", [("enabled", "true"), ("stackTrace", "true"), ("throttle", "1000/s")])
  ]

/-- Build `-agentpath:libasyncProfiler=<opts>` option string for `event` and output `jfrPath`. -/
def asprofAgentOpts (event : ProfileEvent) (jfrPath : String) : String :=
  match event with
  | .cpu   => s!"start,event=cpu,interval=1ms,file={jfrPath}"
  | .wall  => s!"start,event=wall,interval=1ms,file={jfrPath}"
  | .lock  => s!"start,event=lock,lock=10us,file={jfrPath}"
  | .alloc => s!"start,event=alloc,alloc=512k,file={jfrPath}"

private def sanitizeJvmProbeEnv (env : Array (String × String)) (unsetEnv : Array String) :
    Array (String × String) × Array String :=
  (env.filter fun (k, _) =>
      k != "JAVA_TOOL_OPTIONS" && k != "_JAVA_OPTIONS" && k != "JDK_JAVA_OPTIONS",
   unsetEnv ++ #["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"])

private def melCpuProbeJavaSource : String :=
  "public class MelCpuProbe {\n" ++
  "  public static volatile long sink;\n" ++
  "  public static void main(String[] args) {\n" ++
  "    long end = System.nanoTime() + 35_000_000L;\n" ++
  "    long acc = 0;\n" ++
  "    while (System.nanoTime() < end) {\n" ++
  "      for (int i = 0; i < 1000; i++) acc = acc * 31 + i;\n" ++
  "    }\n" ++
  "    sink = acc;\n" ++
  "  }\n" ++
  "}\n"

/-- Pure predicate evaluating Linux JDK 25+ `jdk.CPUTimeSample` probe outputs: rejects JVM
    diagnostics reporting unsupported/denied CPU-time sampling or timer creation failures,
    and requires `jfr summary` to report a strictly positive `jdk.CPUTimeSample` event count. -/
def jfrProbeSupportsCpuTimeSample (javaOut sumOut : String) : Bool :=
  let lo := javaOut.toLower
  if lo.contains "not supported" ||
     lo.contains "permission denied" ||
     lo.contains "operation not permitted" ||
     lo.contains "timer_create failed" ||
     lo.contains "failed to set timer" ||
     lo.contains "failed to create timer" ||
     lo.contains "cannot create timer" then
    false
  else
    (sumOut.splitOn "\n").any fun line =>
      let toks := ((line.trimAscii.toString.splitOn " ").flatMap (·.splitOn "\t")).filter (!·.isEmpty)
      toks[0]? == some "jdk.CPUTimeSample" && (toks[1]?.bind String.toNat?).getD 0 > 0

private def hasJvmtiSpecialChars (s : String) (forAsprof : Bool := false) : Bool :=
  s.any fun c =>
    c == ',' || c == '=' || c == '"' || c == '\'' ||
    c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
    (forAsprof && c == '%')

private def isAsprofInitError (r : ExecResult) : Bool :=
  let msg := r.stderr ++ "\n" ++ r.stdout
  msg.contains "libasyncProfiler" ||
  msg.contains "Could not find agent library" ||
  msg.contains "agent library failed to init" ||
  msg.contains "Agent_OnLoad"

/-- Fast (~80 ms) probe verifying that `libasyncProfiler` and `-XX:+DebugNonSafepoints` load
    cleanly on this JVM/arch/OS for `event` and write a non-empty `.jfr` file BEFORE launching
    the user benchmark (avoiding double-running a crashing Java benchmark during fallback).
    Strips `JAVA_TOOL_OPTIONS`/`_JAVA_OPTIONS`/`JDK_JAVA_OPTIONS` so target agent flags cannot
    poison the probe. -/
def probeAsprofAgent (javaExe agentLib : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String)
    (event : ProfileEvent := .cpu) : IO Bool := do
  let probeJfr := (tmpAbs / "asprof_probe.jfr").toString
  if hasJvmtiSpecialChars probeJfr true || hasJvmtiSpecialChars agentLib true then
    return false
  let (probeEnv, probeUnset) := sanitizeJvmProbeEnv env unsetEnv
  let r ← execTimed #[javaExe, "-XX:+UnlockDiagnosticVMOptions", "-XX:+DebugNonSafepoints",
                      s!"-agentpath:{agentLib}={asprofAgentOpts event probeJfr}",
                      "-version"] cwd 10000 probeEnv probeUnset
  return r.succeeded && (← fileHasNonZeroBytes probeJfr)

private initialize jfrCpuTimeProbeCacheRef :
    IO.Ref (Std.HashMap (String × String × String × Array (String × String) × Array String) Bool) ← IO.mkRef {}

/-- Fast probe on Linux checking whether the target JVM supports JEP 509 `jdk.CPUTimeSample`
    (JDK 25+ kernel CPU-timer sampling) by executing a tiny ~35 ms CPU-burning single-file
    Java probe (`MelCpuProbe.java`, no `javac` needed on JDK 11+) and confirming strictly
    positive `jdk.CPUTimeSample` counts via `jfr summary`. Strips `JAVA_TOOL_OPTIONS` /
    `_JAVA_OPTIONS` / `JDK_JAVA_OPTIONS` so target agent/debugger flags cannot poison the probe,
    caches per `(javaExe, cwd, jfrBin, probeEnv, probeUnset)`, and returns `false` immediately
    on macOS/Windows (0 ms). -/
def probeJfrCpuTimeSample (javaExe jfrBin : String) (tmpAbs : System.FilePath)
    (cwd : String) (env : Array (String × String)) (unsetEnv : Array String) : IO Bool := do
  if System.Platform.isOSX || System.Platform.isWindows then
    return false
  let (probeEnv, probeUnset) := sanitizeJvmProbeEnv env unsetEnv
  let cacheKey := (javaExe, cwd, jfrBin, probeEnv, probeUnset)
  if let some cached := (← jfrCpuTimeProbeCacheRef.get).get? cacheKey then
    return cached
  let probeJfr := (tmpAbs / "probe_cputime.jfr").toString
  let probeJfc := (tmpAbs / "probe_cputime.jfc").toString
  let probeJava := (tmpAbs / "MelCpuProbe.java").toString
  if hasJvmtiSpecialChars probeJfr false || hasJvmtiSpecialChars probeJfc false then
    return false
  IO.FS.writeFile ⟨probeJfc⟩ melJfrCpuTimeConfigXml
  IO.FS.writeFile ⟨probeJava⟩ melCpuProbeJavaSource
  let r ← execTimed #[javaExe, "-Xlog:jfr+startup=warning,jfr+system=debug",
                      s!"-XX:StartFlightRecording=filename={probeJfr},dumponexit=true,settings={probeJfc}",
                      probeJava] cwd 5000 probeEnv probeUnset
  let supported ←
    if !r.succeeded || !(← fileHasNonZeroBytes probeJfr) then
      pure false
    else
      let combined := r.stderr ++ "\n" ++ r.stdout
      let (jfrEnv, jfrUnset) := sanitizeJfrEnv env unsetEnv
      let sumR ← execTimed #[jfrBin, "summary", probeJfr] "" 5000 jfrEnv jfrUnset
      pure (sumR.succeeded && jfrProbeSupportsCpuTimeSample combined sumR.stdout)
  jfrCpuTimeProbeCacheRef.modify (·.insert cacheKey supported)
  return supported

/-- Live JVM profiling supporting `async-profiler` (`cpu`, `wall`, `lock`, `alloc` with
    `-agentpath:libasyncProfiler`, `DebugNonSafepoints`, and an upfront load probe) and built-in
    JDK Flight Recorder (`cpu`, `lock`, `alloc`, auto-selecting `jdk.CPUTimeSample` on Linux
    JDK 25+ for `cpu`), both exporting JFR decoded via `decodeJfrFileWithMeta` and scoped to
    `[READY, DONE]` windows via `execTimedMaybeFifo` when `timingScope = true`. Emits an explicit
    note whenever JFR fallback hides native JNI/FFI frames (`jdk.NativeMethodSample`). -/
private def captureWithJvm (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat) (cwd : String) (env : Array (String × String))
    (subLock? : Option ProfilerSubBackend := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[]) (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (event : ProfileEvent := .cpu) : IO CaptureOutcome := do
  if !isJavaCommand cmdArgv || cmdArgv.isEmpty then
    return .unavailable "jvm profiler requires a java command"
  let (forceAsprof, forceJfr) ← match subLock? with
    | none            => pure (false, false)
    | some .jvmAsprof => pure (true, false)
    | some .jvmJfr    => pure (false, true)
    | some other      =>
      return .unavailable s!"jvm profiler cannot satisfy sub-backend '{other.asStr}'"
  let some jfrBin ← findJdkTool (some cmdArgv[0]!) "jfr" cwd env unsetEnv
    | return .unavailable "JDK 'jfr' tool not found (checked sibling of java, JAVA_HOME, /usr/libexec/java_home, and PATH)"
  let agentLib? ← if forceJfr then pure none else findAsprofAgent env unsetEnv cwd
  if forceAsprof && agentLib?.isNone then
    return .unavailable "async-profiler native agent (libasyncProfiler) not found"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let runOneJvm (useAsprof : Bool) (agentLib : String) (fallbackReason? : Option String) : IO CaptureOutcome := do
        let jfrPath := (tmpAbs / (if useAsprof then "asprof.jfr" else "jfr.jfr")).toString
        let jfcPath := (tmpAbs / "mel.jfc").toString
        if hasJvmtiSpecialChars jfrPath useAsprof then
          return .unavailable s!"temporary JFR path '{jfrPath}' contains characters unsupported by JVM option syntax"
        if useAsprof && hasJvmtiSpecialChars agentLib true then
          return .unavailable s!"async-profiler agent path '{agentLib}' contains characters unsupported by -agentpath"
        if !useAsprof && hasJvmtiSpecialChars jfcPath false then
          return .unavailable s!"temporary JFC path '{jfcPath}' contains characters unsupported by -XX:StartFlightRecording"
        let flags : Array String ←
          if useAsprof then
            pure #["-XX:+UnlockDiagnosticVMOptions", "-XX:+DebugNonSafepoints",
                   s!"-agentpath:{agentLib}={asprofAgentOpts event jfrPath}"]
          else
            let jfcXml ← match event with
              | .wall =>
                return .unavailable "JDK JFR does not support --profile-event wall (off-CPU/wall sampling); install async-profiler"
              | .cpu =>
                let useCpuTime ← probeJfrCpuTimeSample cmdArgv[0]! jfrBin tmpAbs cwd env unsetEnv
                pure (if useCpuTime then melJfrCpuTimeConfigXml else melJfrConfigXml)
              | .lock  => pure melJfrLockConfigXml
              | .alloc => pure melJfrAllocConfigXml
            IO.FS.writeFile ⟨jfcPath⟩ jfcXml
            pure #["-Xlog:jfr+startup=error",
                   s!"-XX:StartFlightRecording=filename={jfrPath},dumponexit=true,settings={jfcPath}"]
        let jvmArgv := #[cmdArgv[0]!] ++ flags ++ cmdArgv.extract 1 cmdArgv.size
        let (r, windows) ← match ← execTimedMaybeFifo tmpAbs timingScope
            (fun f? => match f? with | some f => f.wrapArgv jvmArgv | none => jvmArgv)
            cwd timeoutMs env unsetEnv minStackBytes stdinFile? with
          | .ok x    => pure x
          | .error e => return .unavailable s!"jvm timing FIFO error: {e}"
        let wroteJfr ← fileHasNonZeroBytes jfrPath
        if !r.succeeded then
          if useAsprof && !r.timedOut && !wroteJfr && isAsprofInitError r then
            return .unavailable s!"async-profiler agent failed to initialize {r.errSummary}"
          return .targetFailed s!"jvm profile capture failed {r.errSummary}"
        if !wroteJfr then
          if useAsprof then
            return .unavailable s!"async-profiler exited cleanly but did not write '{jfrPath}'"
          return .targetFailed s!"jfr exited cleanly but did not write '{jfrPath}'"
        let epochWs? := TimingWindow.toEpochIntervals? windows
        let (ir, nativeW) ← match ← decodeJfrFileWithMeta jfrBin jfrPath isOwnedFn timeoutMs env unsetEnv epochWs? event with
          | .ok x    => pure x
          | .error e => return .targetFailed e
        let wasScoped := epochWs?.isSome
        let label := if useAsprof then "asprof" else "jfr"
        let totW := totalSelfNs ir.cctNodes
        let zeroNote? :=
          if totW == 0 then
            if wasScoped then
              some s!"{label} captured 0 {event.asStr} samples in [READY, DONE] window"
            else
              some s!"{label} captured 0 {event.asStr} samples"
          else none
        let jfrNativeNote? : Option String :=
          if useAsprof || event != .cpu then none
          else if nativeW > 0 && totW > 0 then
            let natBps := divRoundBps nativeW totW
            let pfx := match fallbackReason? with
              | some reason => s!"{reason} (using JFR fallback); "
              | none        => "JFR: "
            some s!"{pfx}{fmtBpsPct natBps} of samples were in native JNI/FFI frames invisible to JFR (install async-profiler for mixed Java+native stacks)"
          else match fallbackReason? with
            | some reason => some s!"{reason} (using JFR fallback; native JNI/FFI frames are invisible to JFR)"
            | none        => none
        let note? := joinNotes? [zeroNote?, jfrNativeNote?]
        return .captured (if useAsprof then .asprof else .jfr) ir note?
          (some (if useAsprof then .jvmAsprof else .jvmJfr)) wasScoped
      if forceAsprof then
        let some agentLib := agentLib?
          | return .unavailable "async-profiler native agent (libasyncProfiler) not found"
        if !(← probeAsprofAgent cmdArgv[0]! agentLib tmpAbs cwd env unsetEnv event) then
          return .unavailable s!"async-profiler agent '{agentLib}' failed initialization probe on this JVM/host"
        runOneJvm true agentLib none
      else if forceJfr then
        runOneJvm false "" none
      else
        match agentLib? with
        | some agentLib =>
          if ← probeAsprofAgent cmdArgv[0]! agentLib tmpAbs cwd env unsetEnv event then
            match ← runOneJvm true agentLib none with
            | .unavailable r => runOneJvm false "" (some s!"async-profiler unavailable ({r})")
            | other          => return other
          else
            runOneJvm false "" (some "async-profiler initialization probe failed")
        | none =>
          runOneJvm false "" (some "async-profiler not found")
  catch e =>
    return .unavailable s!"jvm profiler workspace error: {e}"

/-- Classify `samply record` failures caused by OS/SIP/permission unavailability (allowing `.auto`
    to fall through to `xctrace`/`perf`) rather than target benchmark crashes or timeouts. -/
def isSamplyUnavailableErr (r : ExecResult) (wroteProfile : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else if wroteProfile then false
  else
    let msg := r.stderr ++ "\n" ++ r.stdout
    msg.contains "task_for_pid" || msg.contains "not permitted" ||
    msg.contains "Operation not permitted" || msg.contains "Permission denied" ||
    msg.contains "Hardened Runtime" || msg.contains "could not attach" ||
    msg.contains "perf_event_paranoid" ||
    msg.contains "Could not obtain the root task" ||
    msg.contains "cannot profile system commands" ||
    msg.contains "DYLD_INSERT_LIBRARIES" ||
    msg.contains "Unexpected Shutdown message for root task"

private def captureWithSamply : LiveCaptureFn := fun samplyBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope minStackBytes stdinFile? event => do
  if event != .cpu && !(event == .wall && System.Platform.isOSX) then
    return .unavailable (if event == .wall then
      "samply wall-clock sampling is only supported on macOS (Linux samply captures on-CPU samples; use JVM async-profiler for wall sampling on Linux)"
      else s!"samply does not support --profile-event {event.asStr}")
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let profPath := (tmpAbs / "profile.json.gz").toString
      let runAttempt (presym : Bool) : IO (Except String (ExecResult × Array TimingWindow)) := do
        let baseFlags : Array String :=
          if presym then #[samplyBin, "record", "--save-only", "--unstable-presymbolicate", "-o", profPath, "--"]
          else #[samplyBin, "record", "--save-only", "-o", profPath, "--"]
        -- Wrap OUTSIDE `samply` (never around `cmdArgv`) so `/bin/sh` opens fd 3, exports
        -- `MEL_TIMING_FD=3`, and `exec`s `samply`; `samply` then launches `cmdArgv` directly
        -- with `DYLD_INSERT_LIBRARIES` (zero macOS SIP conflict) while supporting repeatable
        -- multi-window `[READY, DONE]` pairs on both macOS and Linux.
        execTimedMaybeFifo tmpAbs timingScope
          (fun f? => match f? with
            | some f => f.wrapArgv (baseFlags ++ cmdArgv)
            | none   => baseFlags ++ cmdArgv)
          cwd timeoutMs env unsetEnv minStackBytes stdinFile?
      let (r1, ws1) ← match ← runAttempt true with
        | .ok x    => pure x
        | .error e => return .unavailable s!"samply timing FIFO error: {e}"
      let mut usedPresym := true
      let (r, windows) ←
        if r1.spawnErrno == 0 && !r1.timedOut && r1.exitCode != 0 &&
           r1.stderr.contains "unstable-presymbolicate" then
          usedPresym := false
          match ← runAttempt false with
          | .ok x    => pure x
          | .error e => return .unavailable s!"samply timing FIFO error: {e}"
        else pure (r1, ws1)
      let wroteProfile ← fileHasNonZeroBytes profPath
      if !r.succeeded then
        if isSamplyUnavailableErr r wroteProfile then
          return .unavailable s!"samply capture unavailable {r.errSummary}"
        return .targetFailed s!"samply capture failed {r.errSummary}"
      if !wroteProfile then
        return .unavailable s!"samply exited cleanly but did not write '{profPath}'"
      let epochWs? := TimingWindow.toEpochIntervals? windows
      match ← loadFirefoxProfileWithSidecar profPath isOwnedFn epochWs? none event with
      | .error e => return .targetFailed s!"failed to load samply profile: {e}"
      | .ok (ir0, wasScoped) =>
        let ir ← demangleProfileIR ir0 isOwnedFn unsetEnv env
        let presymNote? :=
          if !usedPresym then some "samply lacks --unstable-presymbolicate; native frames may be unsymbolicated"
          else none
        let zeroNote? :=
          if wasScoped && totalSelfNs ir.cctNodes == 0 then
            some "samply captured 0 samples in [READY, DONE] window"
          else none
        let note? := match presymNote?, zeroNote? with
          | some a, some b => some s!"{a}; {b}"
          | some a, none   => some a
          | none, some b   => some b
          | none, none     => none
        return .captured .samply ir note? none wasScoped
  catch e =>
    return .unavailable s!"samply workspace error: {e}"

private def isPerfClockIdError (r : ExecResult) : Bool :=
  r.spawnErrno == 0 && !r.timedOut && r.exitCode != 0 &&
  (r.stderr.contains "unknown switch `k'" ||
   r.stderr.contains "unknown switch 'k'" ||
   r.stderr.contains "invalid clockid" ||
   r.stderr.contains "clockid" ||
   r.stderr.contains "CLOCK_MONOTONIC" ||
   r.stderr.contains "--clockid")

private def isPerfUnavailableErr (r : ExecResult) (wroteData : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else if wroteData then false
  else
    let msg := r.stderr ++ "\n" ++ r.stdout
    msg.contains "perf_event_paranoid" || msg.contains "Permission denied" ||
    msg.contains "Permission error" || msg.contains "Operation not permitted" ||
    msg.contains "not permitted" || msg.contains "perf_event_open" ||
    msg.contains "Access to performance monitoring" || msg.contains "not supported" ||
    msg.contains "You may not have permission"

private def captureWithPerf : LiveCaptureFn := fun perfBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope minStackBytes stdinFile? event => do
  if event != .cpu then
    return .unavailable s!"perf backend currently only supports --profile-event cpu (got '{event.asStr}')"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let perfData := (tmpAbs / "perf.data").toString
      let scriptOut := (tmpAbs / "perf.script").toString
      let runPerf (useClockMono useFifo : Bool) : IO (Except String (ExecResult × Array TimingWindow)) := do
        let clockArgs : Array String := if useClockMono then #["-k", "CLOCK_MONOTONIC"] else #[]
        let baseFlags := #[perfBin, "record", "-e", "cpu-clock", "-F", "999", "-g"] ++ clockArgs ++ #["-o", perfData, "--"]
        execTimedMaybeFifo tmpAbs useFifo
          (fun f? => baseFlags ++ match f? with | some f => f.wrapArgv cmdArgv | none => cmdArgv)
          cwd timeoutMs env unsetEnv minStackBytes stdinFile?
      let (r1, ws1) ← match ← runPerf timingScope timingScope with
        | .ok x    => pure x
        | .error e => return .unavailable s!"perf timing FIFO error: {e}"
      let mut clockFallbackNote? : Option String := none
      let (r, windows) ←
        if timingScope && isPerfClockIdError r1 then
          clockFallbackNote? := some "perf lacks -k CLOCK_MONOTONIC; showing full-run profile"
          match ← runPerf false false with
          | .ok x    => pure x
          | .error e => return .unavailable s!"perf retry error: {e}"
        else pure (r1, ws1)
      let wroteData ← fileHasNonZeroBytes perfData
      if !r.succeeded then
        if isPerfUnavailableErr r wroteData then
          return .unavailable s!"perf record unavailable {r.errSummary}"
        return .targetFailed s!"perf record failed {r.errSummary}"
      let scr ← execTimedToFile #[perfBin, "script", "-i", perfData, "-F", "comm,pid,time,period,event,ip,sym,dso"]
        scriptOut "" timeoutMs #[] unsetEnv
      if !scr.succeeded then
        return .unavailable s!"perf script failed {scr.errSummary}"
      let raw ← try IO.FS.readBinFile ⟨scriptOut⟩
        catch e => return .targetFailed s!"failed to read perf script output: {e}"
      let monoWs? := TimingWindow.toMonoOffsetWindows? windows
      let (ir0, dsoHints) := importPerfScriptWithDsos (String.fromUTF8Lossy raw) 1000000 isOwnedFn monoWs?
      let ir ← demangleProfileIRWithHints ir0 isOwnedFn (some dsoHints) unsetEnv env
      let wasScoped := monoWs?.isSome
      let note? := match clockFallbackNote? with
        | some n => some n
        | none   =>
          if wasScoped && totalSelfNs ir.cctNodes == 0 then
            some "perf captured 0 samples in [READY, DONE] window"
          else none
      return .captured .perf ir note? none wasScoped
  catch e =>
    return .unavailable s!"perf workspace error: {e}"

private def isXctraceUnavailableErr (r : ExecResult) (wroteTrace : Bool) : Bool :=
  if r.timedOut then false
  else if r.spawnErrno != 0 then true
  else
    let msg := r.stderr ++ "\n" ++ r.stdout
    if msg.contains "exited with" then false
    else
      msg.contains "Developer mode" || msg.contains "DevToolsSecurity" ||
      msg.contains "not authorized" || msg.contains "Cannot record" ||
      msg.contains "Recording failed" || msg.contains "Run issues were detected" ||
      msg.contains "xcrun: error" || msg.contains "xcode-select" ||
      msg.contains "Unable to locate" || msg.contains "requires Xcode" ||
      msg.contains "permission to run" || msg.contains "Instruments Analysis Core" ||
      (!wroteTrace && msg.contains "Path not found")

private def dedupTargetEnv (env : Array (String × String)) :
    Array (String × String) := Id.run do
  let mut idxByKey : Std.HashMap String Nat := {}
  let mut out : Array (String × String) := #[]
  for (k, v) in env do
    if Process.Env.isValidKey k && Process.Env.isValidValue v && k != "MEL_TIMING_FD" then
      match idxByKey.get? k with
      | some idx => out := out.set! idx (k, v)
      | none =>
        idxByKey := idxByKey.insert k out.size
        out := out.push (k, v)
  return out

private def captureWithXctrace : LiveCaptureFn := fun xctraceBin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope minStackBytes stdinFile? event => do
  if event != .cpu then
    return .unavailable s!"xctrace backend currently only supports --profile-event cpu (got '{event.asStr}')"
  -- Fail fast on older Xcode (< 26) or CLT-only macOS where `xctrace show` is absent.
  let probe ← execTimed #[xctraceBin, "help", "show"] "" 10000 #[] unsetEnv
  if !probe.succeeded then
    return .unavailable "xctrace 'show' is unavailable (requires Xcode 26+; install samply or upgrade Xcode)"
  try
    IO.FS.withTempDir fun tmpDir => do
      let tmpAbs ← IO.FS.realPath tmpDir
      let tracePath := (tmpAbs / "profile.trace").toString
      -- Resolve relative paths against `cwd` and bare command names via `env` PATH so Instruments
      -- XPC always receives an absolute executable path without losing venv symlinks.
      let launchArgv ←
        if cmdArgv.isEmpty then pure cmdArgv
        else
          let exe0 := cmdArgv[0]!
          if exe0.contains '/' then
            if !exe0.startsWith "/" then do
              let baseDir ← if cwd.isEmpty then IO.currentDir else IO.FS.realPath ⟨cwd⟩
              pure (cmdArgv.set! 0 (baseDir / exe0).toString)
            else pure cmdArgv
          else
            match ← findInEnvPath exe0 cwd env unsetEnv with
            | some resolved => pure (cmdArgv.set! 0 resolved)
            | none          => pure cmdArgv
      let absIn? ← match stdinFile? with
        | none   => pure none
        | some p =>
          let a ← try pure (← IO.FS.realPath ⟨p⟩).toString catch _ => pure p
          pure (some a)
      let targetEnvArgs : Array String := Id.run do
        let mut args : Array String := #[]
        for (k, v) in dedupTargetEnv env do
          args := args.push "--env" |>.push s!"{k}={v}"
        return args
      let buildRecArgv (fifo? : Option TimingFifoHandle) : Array String :=
        match fifo? with
        | some fifo =>
          #[xctraceBin, "record", "--template", "Time Profiler", "--no-prompt",
            "--output", tracePath, "--target-stdout", "/dev/null"] ++ targetEnvArgs ++
          #["--launch", "--"] ++ fifo.wrapArgv launchArgv (redirectStdin? := absIn?)
        | none =>
          let stdinArgs := match absIn? with
            | none   => (#[] : Array String)
            | some a => #["--target-stdin", a]
          #[xctraceBin, "record", "--template", "Time Profiler", "--no-prompt",
            "--output", tracePath] ++ stdinArgs ++ #["--target-stdout", "/dev/null"] ++ targetEnvArgs ++
          #["--launch", "--"] ++ launchArgv
      let (r, windows) ← match ← execTimedMaybeFifo tmpAbs timingScope buildRecArgv
          cwd timeoutMs env unsetEnv minStackBytes none with
        | .ok x    => pure x
        | .error e => return .unavailable s!"xctrace timing FIFO error: {e}"
      let wroteTrace ← System.FilePath.pathExists ⟨tracePath⟩
      if !r.succeeded then
        if isXctraceUnavailableErr r wroteTrace then
          return .unavailable s!"xctrace record unavailable {r.errSummary}"
        return .targetFailed s!"xctrace record failed {r.errSummary}"
      if !wroteTrace then
        return .unavailable s!"xctrace exited cleanly but did not write '{tracePath}'"
      let runShow (range? : Option OffsetWindow) (idx : Nat) : IO (Except String ProfileIR) := do
        let jsonPath := (tmpAbs / s!"calltree_{idx}.json").toString
        let rangeArgs : Array String := match range? with
          | none   => #[]
          | some w => #["--time-start", s!"{w.startNs}ns", "--time-end", s!"{w.endNs}ns"]
        let showArgv := #[xctraceBin, "show", tracePath, "--track", "Time Profiler",
                          "--calltree", "Profile", "--include-source-info", "--format", "json"] ++ rangeArgs
        let sh ← execTimedToFile showArgv jsonPath "" timeoutMs #[] unsetEnv
        if !sh.succeeded then
          return .error s!"xctrace show failed {sh.errSummary}"
        let raw ← try IO.FS.readBinFile ⟨jsonPath⟩
          catch e => return .error s!"failed to read xctrace calltree JSON: {e}"
        match importXctraceShowJson (String.fromUTF8Lossy raw) isOwnedFn with
        | .ok ir   => return .ok ir
        | .error e => return .error s!"failed to parse xctrace calltree JSON: {e}"
      let offsets? : Option (Array OffsetWindow) ←
        if windows.isEmpty then pure none
        else do
          let tocPath := (tmpAbs / "toc.xml").toString
          let tocRes ← execTimedToFile #[xctraceBin, "export", "--input", tracePath, "--toc"]
            tocPath "" (min timeoutMs 30000) #[] unsetEnv
          if !tocRes.succeeded then pure none
          else
            let tocBytes ← try IO.FS.readBinFile ⟨tocPath⟩ catch _ => pure ByteArray.empty
            let tocXml := String.fromUTF8Lossy tocBytes
            match parseXctraceTocStartEpochNs? tocXml with
            | none => pure none
            | some startEpochNs =>
              let durNs? := parseXctraceTocDurationNs? tocXml
              let offs := epochWindowsToOffsetWindows startEpochNs
                (windows.map fun w => (w.startEpochNs, w.endEpochNs)) durNs?
              pure (if offs.isEmpty then none else some offs)
      match offsets? with
      | some offsets =>
        let posOffsets := offsets.filter fun w => w.startNs < w.endNs
        if posOffsets.isEmpty then
          return .captured .xctrace emptyProfileIR
            (some "xctrace captured 0 samples in [READY, DONE] window") none true
        let (showOffsets, bridgedGaps) := coalesceOffsetWindowsForXctrace posOffsets 1_000_000 32
        let mut irs : Array ProfileIR := Array.mkEmpty showOffsets.size
        for h : idx in [0:showOffsets.size] do
          match ← runShow (some showOffsets[idx]) idx with
          | .ok ir   => irs := irs.push ir
          | .error e => return .targetFailed e
        let merged := match irs.toList with
          | [single] => single
          | _        => mergeProfileIRs irs
        let ir ← demangleProfileIR merged isOwnedFn unsetEnv env
        let coalesceNote? :=
          if bridgedGaps then
            let rawSpanNs := posOffsets.foldl (fun acc w => acc + (w.endNs - w.startNs)) 0
            let showSpanNs := showOffsets.foldl (fun acc w => acc + (w.endNs - w.startNs)) 0
            let bridgedNs := showSpanNs - rawSpanNs
            let fmtSpan (ns : Nat) : String :=
              if ns >= 1_000_000_000 then
                let cs := (ns + 5_000_000) / 10_000_000
                s!"{cs / 100}.{if cs % 100 < 10 then "0" else ""}{cs % 100} s"
              else if ns >= 1_000_000 then
                let cm := (ns + 5_000) / 10_000
                s!"{cm / 100}.{if cm % 100 < 10 then "0" else ""}{cm % 100} ms"
              else if ns >= 1_000 then s!"{(ns + 500) / 1_000} us"
              else s!"{ns} ns"
            let pctStr :=
              if showSpanNs > 0 && bridgedNs > 0 then
                s!", +{fmtSpan bridgedNs} ({fmtBpsPct (divRoundBps bridgedNs showSpanNs)}) untimed gaps bridged"
              else ""
            some s!"xctrace coalesced {posOffsets.size} [READY, DONE] windows into {showOffsets.size} spans{pctStr}"
          else none
        let emptyNote? :=
          if totalSelfNs ir.cctNodes == 0 then
            some "xctrace captured 0 samples in [READY, DONE] window"
          else none
        let note? := match coalesceNote?, emptyNote? with
          | some a, some b => some s!"{a}; {b}"
          | some a, none   => some a
          | none, some b   => some b
          | none, none     => none
        return .captured .xctrace ir note? none true
      | none =>
        let ir0 ← match ← runShow none 0 with
          | .ok ir   => pure ir
          | .error e => return .targetFailed e
        let ir ← demangleProfileIR ir0 isOwnedFn unsetEnv env
        let note? :=
          if !windows.isEmpty then
            some "xctrace steady-state window could not be aligned with trace TOC; showing full trace"
          else if totalSelfNs ir.cctNodes == 0 then
            some "xctrace captured 0 samples (command may have exited faster than the 1 ms sampling interval)"
          else none
        return .captured .xctrace ir note? none false
  catch e =>
    return .unavailable s!"xctrace workspace error: {e}"

private def liveBackends : List (ProfilerOpt × LiveCaptureFn) := [
  (.samply, captureWithSamply),
  (.perf, captureWithPerf),
  (.xctrace, captureWithXctrace)
]

private def captureNativeAuto (cmdArgv : Array String) (isOwnedFn : String → Option String → Bool)
    (timeoutMs : Nat) (cwd : String) (env : Array (String × String))
    (unsetEnv : Array String := #[]) (timingScope : Bool := false)
    (priorErrs : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (event : ProfileEvent := .cpu) : IO LiveCaptureResult := do
  let mut errs := priorErrs
  for (opt, fn) in liveBackends do
    if let some bin ← findInEnvPath opt.asStr "" #[] unsetEnv then
      match ← fn bin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope minStackBytes stdinFile? event with
      | .captured p ir note? sub? isScoped => return .captured p ir note? sub? isScoped
      | .targetFailed err                  => return .failed err
      | .unavailable reason                => errs := errs.push reason
  if !errs.isEmpty then
    let joined := String.intercalate "; " errs.toList
    return .unavailable s!"live capture skipped ({joined}; pass --profiler samply|perf|xctrace|python|jvm|jfr|asprof to fail hard or {offlineFlagHint})"
  return .unavailable s!"neither 'samply', 'perf', nor 'xctrace' found in PATH; install samply or pass {offlineFlagHint}"

/-- Live-profile `cmdArgv` with `python`, `jvm` (`asprof`/`jfr`), `samply`, `perf`, or `xctrace`
    for profiling channel `event` (`cpu`, `wall`, `lock`, `alloc`).
    In `.auto` mode (when `allowLangAuto = true`), Python commands prefer the Python profiler
    (Tachyon `--gecko` with unprivileged `ITIMER_PROF` fallback) and Java commands prefer the JVM
    profiler (`async-profiler` with built-in JDK `jfr` fallback) before native profilers; passing
    `allowLangAuto = false` goes straight to native auto (useful for cross-language paired probes).
    When `failOnUnavailable = false`, backend unavailability degrades to `.unavailable` instead of
    `.failed` (while target crashes/timeouts still return `.failed`). -/
def captureLiveProfile (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (timeoutMs : Nat := 120000) (cwd : String := "")
    (env : Array (String × String) := #[]) (subLock? : Option ProfilerSubBackend := none)
    (timingScope : Bool := false) (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (allowLangAuto : Bool := true)
    (failOnUnavailable : Bool := true) (event : ProfileEvent := .cpu) : IO LiveCaptureResult := do
  if cmdArgv.isEmpty then
    return .failed "cannot profile empty command"
  let runOne (opt : ProfilerOpt) (fn : LiveCaptureFn) : IO LiveCaptureResult := do
    if let some other := subLock? then
      return .failed s!"profiler '{opt.asStr}' cannot satisfy sub-backend '{other.asStr}'"
    let name := opt.asStr
    match ← findInEnvPath name "" #[] unsetEnv with
    | none =>
      let msg := s!"profiler '{name}' not found in PATH"
      return if failOnUnavailable then .failed msg else .unavailable msg
    | some bin =>
      let out ← fn bin cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope minStackBytes stdinFile? event
      return out.toLiveResult failOnUnavailable
  let allowSubFallback := (subLock?.bind ProfilerSubBackend.fallback?).isSome
  match backend with
  | .none => return .unavailable "live profiling disabled"
  | .python =>
    let out ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env subLock? timingScope unsetEnv minStackBytes stdinFile? event
    return out.toLiveResult (failOnUnavailable && !allowSubFallback)
  | .jvm =>
    let out ← captureWithJvm cmdArgv isOwnedFn timeoutMs cwd env subLock? timingScope unsetEnv minStackBytes stdinFile? event
    return out.toLiveResult (failOnUnavailable && !allowSubFallback)
  | .jfr =>
    match subLock? with
    | none | some .jvmJfr =>
      let out ← captureWithJvm cmdArgv isOwnedFn timeoutMs cwd env (some .jvmJfr) timingScope unsetEnv minStackBytes stdinFile? event
      return out.toLiveResult failOnUnavailable
    | some other =>
      return .failed s!"profiler 'jfr' cannot satisfy sub-backend '{other.asStr}'"
  | .asprof =>
    match subLock? with
    | none | some .jvmAsprof =>
      let out ← captureWithJvm cmdArgv isOwnedFn timeoutMs cwd env (some .jvmAsprof) timingScope unsetEnv minStackBytes stdinFile? event
      return out.toLiveResult failOnUnavailable
    | some other =>
      return .failed s!"profiler 'asprof' cannot satisfy sub-backend '{other.asStr}'"
  | .samply  => runOne .samply captureWithSamply
  | .perf    => runOne .perf captureWithPerf
  | .xctrace => runOne .xctrace captureWithXctrace
  | .auto =>
    -- When a sub-backend lock is explicitly requested under `.auto`, enforce it strictly and
    -- never fall through to an unrelated native profiler.
    if let some sub := subLock? then
      let out ← match sub with
        | .pyTachyon | .pyItimer =>
          captureWithPython cmdArgv isOwnedFn timeoutMs cwd env (some sub) timingScope unsetEnv minStackBytes stdinFile? event
        | .jvmAsprof | .jvmJfr =>
          captureWithJvm cmdArgv isOwnedFn timeoutMs cwd env (some sub) timingScope unsetEnv minStackBytes stdinFile? event
      return out.toLiveResult false
    let mut errs : Array String := #[]
    if allowLangAuto then
      if isPythonCommand cmdArgv then
        match ← captureWithPython cmdArgv isOwnedFn timeoutMs cwd env none timingScope unsetEnv minStackBytes stdinFile? event with
        | .captured p ir note? sub? isScoped => return .captured p ir note? sub? isScoped
        | .targetFailed err                  => return .failed err
        | .unavailable err                   => errs := errs.push err
        -- Never silently fall through from `python` to native profilers (e.g. macOS `samply`
        -- capturing CPython C frames) when a non-CPU event was requested and unavailable on Python.
        if event != .cpu then
          return .unavailable (String.intercalate "; " errs.toList)
      else if isJavaCommand cmdArgv then
        match ← captureWithJvm cmdArgv isOwnedFn timeoutMs cwd env none timingScope unsetEnv minStackBytes stdinFile? event with
        | .captured p ir note? sub? isScoped => return .captured p ir note? sub? isScoped
        | .targetFailed err                  => return .failed err
        | .unavailable err                   => errs := errs.push err
        -- Never silently fall through from `java` to native CPU profilers when a JVM-specific
        -- non-CPU event (`wall`/`lock`/`alloc`) was explicitly requested and unavailable on JVM.
        if event != .cpu then
          return .unavailable (String.intercalate "; " errs.toList)
    captureNativeAuto cmdArgv isOwnedFn timeoutMs cwd env unsetEnv timingScope errs offlineFlagHint minStackBytes stdinFile? event

/-- True when a single semicolon-delimited profiler note clause reports 0 captured samples. -/
def isZeroSampleNoteClause (clause : String) : Bool :=
  clause.contains "captured 0 samples" ||
  (clause.contains "captured 0 " && clause.contains " samples")

/-- Drop stale zero-sample note clauses when the merged multi-rep profile captured samples,
    preserving any other diagnostic clauses (such as JFR fallback / native-FFI warnings). -/
def filterMergedNote (merged : ProfileIR) (note? : Option String) : Option String :=
  match note? with
  | none => none
  | some msg =>
    if totalSelfNs merged.cctNodes == 0 then some msg
    else
      let kept := (msg.splitOn "; ").filter fun c =>
        let t := c.trimAscii.toString
        !t.isEmpty && !isZeroSampleNoteClause t
      if kept.isEmpty then none else some (String.intercalate "; " kept)

/-- Merge rep notes across a multi-rep capture without losing an earlier JFR fallback prefix
    when later locked reps emit plain `"JFR: ..."` native-visibility notes or zero-sample notes. -/
def mergeRepNotes (prev? next? : Option String) : Option String :=
  match prev?, next? with
  | none, n => n
  | p, none => p
  | some p, some n =>
    let pClauses := (p.splitOn "; ").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let nClauses := (n.splitOn "; ").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let fallbackPfx? := pClauses.find? fun c => c.contains "using JFR fallback"
    let nHasFallback := nClauses.any fun c => c.contains "using JFR fallback"
    let nAllZero := !nClauses.isEmpty && nClauses.all isZeroSampleNoteClause
    let pHasNonZero := pClauses.any (!isZeroSampleNoteClause ·)
    if nAllZero && pHasNonZero then
      some p
    else match fallbackPfx? with
      | some fb =>
        if nHasFallback then some n
        else
          let fbShort :=
            match fb.splitOn " (using JFR fallback" with
            | head :: _ => s!"{head} (using JFR fallback)"
            | []        => fb
          let rewritten := nClauses.map fun c =>
            if c.startsWith "JFR: " then (c.drop 5).toString else c
          some (String.intercalate "; " (fbShort :: rewritten))
      | none => some n

/-- Capture `reps` (≥ 1) live profiles with the same backend and locked sub-backend,
    merge their CCTs via `mergeProfileIRs`, and normalize back to per-run nanoseconds.
    Rejects mixed steady-state/whole-process reps rather than blending incompatible scopes. -/
def captureLiveProfileMulti (cmdArgv : Array String)
    (isOwnedFn : String → Option String → Bool := defaultSymbolIsOwned)
    (backend : ProfilerOpt := .auto) (reps : Nat := 1) (timeoutMs : Nat := 120000)
    (cwd : String := "") (env : Array (String × String) := #[])
    (subLock? : Option ProfilerSubBackend := none) (timingScope : Bool := false)
    (unsetEnv : Array String := #[])
    (offlineFlagHint : String := "--profile <file>") (minStackBytes : Nat := 0)
    (stdinFile? : Option String := none) (allowLangAuto : Bool := true)
    (failOnUnavailable : Bool := true) (event : ProfileEvent := .cpu) : IO LiveCaptureResult := do
  let n := max 1 reps
  let firstRes ← captureLiveProfile cmdArgv isOwnedFn backend timeoutMs cwd env subLock? timingScope unsetEnv offlineFlagHint minStackBytes stdinFile? allowLangAuto failOnUnavailable event
  if n == 1 then return firstRes
  match firstRes with
  | .unavailable r => return .unavailable r
  | .failed e      => return .failed e
  | .captured opt ir0 note0 sub0? scoped0 =>
    let mut irs : Array ProfileIR := #[ir0]
    let mut lastNote := note0
    let repBackend : ProfilerOpt := backend.lockAfterCapture opt sub0?
    let repFailOnUnavail := failOnUnavailable && backend != .auto
    for _ in [1:n] do
      let nextRes ← captureLiveProfile cmdArgv isOwnedFn repBackend timeoutMs cwd env sub0? timingScope unsetEnv offlineFlagHint minStackBytes stdinFile? allowLangAuto repFailOnUnavail event
      match nextRes with
      | .captured _ irK noteK _ scopedK =>
        if scopedK != scoped0 then
          if !failOnUnavailable || backend == .auto then
            return .captured opt (scaleProfileIR (mergeProfileIRs irs) irs.size)
              (some s!"stopped after {irs.size}/{n} captures: inconsistent [READY, DONE] scoping") sub0? scoped0
          else
            return .failed s!"capture {irs.size + 1}/{n} had inconsistent [READY, DONE] scoping"
        irs := irs.push irK
        lastNote := mergeRepNotes lastNote noteK
      | .failed err =>
        return .failed err
      | .unavailable r =>
        if !failOnUnavailable || backend == .auto then
          return .captured opt (scaleProfileIR (mergeProfileIRs irs) irs.size)
            (some s!"stopped after {irs.size}/{n} captures: {r}") sub0? scoped0
        else
          return .failed r
    let merged := scaleProfileIR (mergeProfileIRs irs) irs.size
    return .captured opt merged (filterMergedNote merged lastNote) sub0? scoped0

end Melpomene.Profile
