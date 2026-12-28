#if defined(__linux__)
#define _GNU_SOURCE
#define MEL_HAVE_WAIT4 1
#elif defined(__APPLE__)
#define _DARWIN_C_SOURCE
#define MEL_HAVE_WAIT4 1
#elif defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__DragonFly__)
#define _BSD_SOURCE
#define MEL_HAVE_WAIT4 1
#elif defined(__NetBSD__)
#define _NETBSD_SOURCE
#define MEL_HAVE_WAIT4 1
#else
#define _XOPEN_SOURCE 700
#define MEL_HAVE_WAIT4 0
#endif

#include <lean/lean.h>

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#if !defined(__APPLE__)
#include <poll.h>
#endif
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#if defined(__linux__)
#include <stdio.h>
#endif
#include <stdlib.h>
#include <string.h>
#if MEL_HAVE_WAIT4
#include <sys/resource.h>
#endif
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <Availability.h>
#include <crt_externs.h>
#include <libproc.h>
#include <mach/mach.h>
#include <mach/mach_time.h>
#include <mach/task_policy.h>
#include <pthread/qos.h>
#include <spawn.h>
#include <sys/attr.h>
#include <sys/event.h>
#if defined(RUSAGE_INFO_V6)
#include <sys/sysctl.h>
#endif
#define MEL_ENVIRON (*_NSGetEnviron())
#else
extern char **environ;
#define MEL_ENVIRON environ
#endif

#if defined(__linux__)
#include <linux/fs.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#endif

#define MAX_CAPTURE_BYTES (4u * 1024u * 1024u)
#define MAX_CTL_DRAIN_PER_CALL (64u * 1024u)
#define MAX_IO_DRAIN_PER_CALL (64u * 1024u)
#define MEL_WIRE_INTS 7
#define MEL_WIRE_NATS 10
#define MEL_TIMING_CHILD_FD 3

static uint64_t mono_ns(void) {
    struct timespec ts;
#if defined(__linux__) && defined(CLOCK_MONOTONIC_RAW)
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0)
        return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
#elif defined(__APPLE__) && defined(CLOCK_UPTIME_RAW)
    if (clock_gettime(CLOCK_UPTIME_RAW, &ts) == 0)
        return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
#endif
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0)
        return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
    return 0;
}

#if defined(__APPLE__)
static pthread_once_t g_tb_once = PTHREAD_ONCE_INIT;
static mach_timebase_info_data_t g_tb = {1, 1};
#if defined(RUSAGE_INFO_V6)
static int g_hetero_cores = 0;
#endif

static void init_tb(void) {
    mach_timebase_info(&g_tb);
    if (g_tb.denom == 0) { g_tb.numer = 1; g_tb.denom = 1; }
#if defined(RUSAGE_INFO_V6)
    int nlevels = 0;
    size_t sz = sizeof(nlevels);
    if (sysctlbyname("hw.nperflevels", &nlevels, &sz, NULL, 0) == 0 && nlevels > 1)
        g_hetero_cores = 1;
#endif
}

static uint64_t mach_to_ns(uint64_t ticks) {
    (void)pthread_once(&g_tb_once, init_tb);
    return (uint64_t)(((__uint128_t)ticks * g_tb.numer) / g_tb.denom);
}

#if defined(RUSAGE_INFO_V6)
static int is_hetero_cores(void) {
    (void)pthread_once(&g_tb_once, init_tb);
    return g_hetero_cores;
}
#endif

typedef struct {
    uint64_t user_ns;
    uint64_t sys_ns;
    uint64_t peak_mem_bytes;
    uint64_t instructions;
    uint64_t cycles;
    uint64_t p_instructions;
    uint64_t p_cycles;
    int has_pcore;
} darwin_rusage_t;

static int query_darwin_rusage(pid_t pid, darwin_rusage_t *out) {
    memset(out, 0, sizeof(*out));
    if (pid <= 0) return 0;
#if defined(RUSAGE_INFO_V6)
    struct rusage_info_v6 ri6;
    memset(&ri6, 0, sizeof(ri6));
    if (proc_pid_rusage(pid, RUSAGE_INFO_V6, (rusage_info_t *)&ri6) == 0) {
        out->user_ns = mach_to_ns(ri6.ri_user_time + ri6.ri_child_user_time);
        out->sys_ns = mach_to_ns(ri6.ri_system_time + ri6.ri_child_system_time);
        out->peak_mem_bytes = ri6.ri_lifetime_max_phys_footprint;
        out->instructions = ri6.ri_instructions;
        out->cycles = ri6.ri_cycles;
        if (is_hetero_cores()) {
            out->has_pcore = 1;
            out->p_instructions = ri6.ri_pinstructions;
            out->p_cycles = ri6.ri_pcycles;
        }
        return 1;
    }
#endif
    struct rusage_info_v4 ri4;
    memset(&ri4, 0, sizeof(ri4));
    if (proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&ri4) == 0) {
        out->user_ns = mach_to_ns(ri4.ri_user_time + ri4.ri_child_user_time);
        out->sys_ns = mach_to_ns(ri4.ri_system_time + ri4.ri_child_system_time);
        out->peak_mem_bytes = ri4.ri_lifetime_max_phys_footprint;
        out->instructions = ri4.ri_instructions;
        out->cycles = ri4.ri_cycles;
        return 1;
    }
    return 0;
}
#endif

static pthread_once_t g_parent_init_once = PTHREAD_ONCE_INIT;

/* Promote current process/thread to Apple Silicon Performance cores and clear process-level
   background throttling (`PRIO_DARWIN_BG`). Never calls `setpriority(PRIO_DARWIN_THREAD, ...)`
   unconditionally because on XNU doing so zeroes thread QoS and causes subsequent
   `pthread_set_qos_class_self_np()` calls to fail with EPERM. */
static void promote_darwin_pcores(void) {
#if defined(__APPLE__)
    errno = 0;
    int pprio = getpriority(PRIO_DARWIN_PROCESS, 0);
    if (errno == 0 && pprio > 0)
        (void)setpriority(PRIO_DARWIN_PROCESS, 0, 0);
    errno = 0;
    int tprio = getpriority(PRIO_DARWIN_THREAD, 0);
    if (errno == 0 && tprio > 0)
        (void)setpriority(PRIO_DARWIN_THREAD, 0, 0);
    task_category_policy_data_t cpol;
    cpol.role = TASK_FOREGROUND_APPLICATION;
    (void)task_policy_set(mach_task_self(), TASK_CATEGORY_POLICY,
                          (task_policy_t)&cpol, TASK_CATEGORY_POLICY_COUNT);
    struct task_qos_policy qpol;
    qpol.task_latency_qos_tier = LATENCY_QOS_TIER_0;
    qpol.task_throughput_qos_tier = THROUGHPUT_QOS_TIER_0;
    (void)task_policy_set(mach_task_self(), TASK_BASE_QOS_POLICY,
                          (task_policy_t)&qpol, TASK_QOS_POLICY_COUNT);
    (void)pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
}

static void init_parent_runtime(void) {
    (void)signal(SIGPIPE, SIG_IGN);
    promote_darwin_pcores();
}

static void ensure_parent_runtime(void) {
    (void)pthread_once(&g_parent_init_once, init_parent_runtime);
}

/* Initialize parent P-core QoS / SIGPIPE hygiene once and report whether this host has
   heterogeneous Apple Silicon performance levels (so Lean can launch workers via taskpolicy). */
LEAN_EXPORT lean_obj_res lean_mel_prepare_pcores(void) {
    ensure_parent_runtime();
    uint8_t hetero = 0;
#if defined(__APPLE__) && defined(RUSAGE_INFO_V6)
    hetero = is_hetero_cores() ? 1 : 0;
#endif
    return lean_io_result_mk_ok(lean_box(hetero));
}

static int make_pipe_cloexec(int p[2]) {
#if defined(__linux__)
    return pipe2(p, O_CLOEXEC);
#else
    if (pipe(p) != 0) return -1;
    for (int i = 0; i < 2; i++) {
        int fl = fcntl(p[i], F_GETFD, 0);
        if (fl >= 0) (void)fcntl(p[i], F_SETFD, fl | FD_CLOEXEC);
    }
    return 0;
#endif
}

static void set_nonblock(int fd) {
    if (fd < 0) return;
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

static int ensure_fd_ge(int *fd, int min_fd) {
    if (*fd < 0 || *fd >= min_fd) return 0;
    int m = fcntl(*fd, F_DUPFD_CLOEXEC, min_fd);
    if (m < 0) return -1;
    close(*fd);
    *fd = m;
    return 0;
}

typedef struct {
    char line[64];
    size_t len;
    int overflow;
    int saw_ready;
    int saw_done;
    uint64_t ready_ns;
    uint64_t done_ns;
} ctl_t;

static void ctl_handle_line(ctl_t *c, uint64_t now) {
    if (!c->overflow) {
        size_t n = c->len;
        while (n > 0 && c->line[n - 1] == '\r') n--;
        if (!c->saw_ready && n == 5 && memcmp(c->line, "READY", 5) == 0) {
            c->saw_ready = 1;
            c->ready_ns = now;
        } else if (c->saw_ready && !c->saw_done && n == 4 && memcmp(c->line, "DONE", 4) == 0) {
            c->saw_done = 1;
            c->done_ns = now;
        }
    }
    c->len = 0;
    c->overflow = 0;
}

static void drain_ctl_nb(int fd, ctl_t *c, int *open_flag) {
    if (!*open_flag) return;
    char tmp[256];
    size_t total = 0;
    while (total < MAX_CTL_DRAIN_PER_CALL) {
        ssize_t r = read(fd, tmp, sizeof(tmp));
        if (r > 0) {
            total += (size_t)r;
            uint64_t now = mono_ns();
            for (ssize_t i = 0; i < r; i++) {
                if (tmp[i] == '\n') {
                    ctl_handle_line(c, now);
                } else if (c->len < sizeof(c->line)) {
                    c->line[c->len++] = tmp[i];
                } else {
                    c->overflow = 1;
                }
            }
        } else if (r == 0) {
            *open_flag = 0;
            return;
        } else if (errno == EINTR) {
            continue;
        } else {
            if (errno != EAGAIN && errno != EWOULDBLOCK) *open_flag = 0;
            return;
        }
    }
}

typedef struct { char *data; size_t len, cap; int truncated; } buf_t;

static void buf_append(buf_t *b, const char *src, size_t n) {
    if (b->len >= MAX_CAPTURE_BYTES) { b->truncated = 1; return; }
    size_t keep = MAX_CAPTURE_BYTES - b->len;
    if (n > keep) { n = keep; b->truncated = 1; }
    if (b->len + n > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 4096;
        while (ncap < b->len + n) ncap *= 2;
        if (ncap > MAX_CAPTURE_BYTES) ncap = MAX_CAPTURE_BYTES;
        char *p = (char *)realloc(b->data, ncap);
        if (!p) { b->truncated = 1; return; }
        b->data = p; b->cap = ncap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
}

static void drain_nb_cap(int fd, buf_t *b, int *open_flag, size_t max_bytes) {
    if (!*open_flag) return;
    char tmp[4096];
    size_t drained = 0;
    while (drained < max_bytes) {
        size_t want = max_bytes - drained;
        if (want > sizeof(tmp)) want = sizeof(tmp);
        ssize_t r = read(fd, tmp, want);
        if (r > 0) {
            drained += (size_t)r;
            buf_append(b, tmp, (size_t)r);
        } else if (r == 0) {
            *open_flag = 0;
            return;
        } else if (errno == EINTR) {
            continue;
        } else {
            if (errno != EAGAIN && errno != EWOULDBLOCK) *open_flag = 0;
            return;
        }
    }
}

static void drain_nb(int fd, buf_t *b, int *open_flag) {
    drain_nb_cap(fd, b, open_flag, MAX_IO_DRAIN_PER_CALL);
}

static lean_object *mk_byte_array(const char *data, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (data && len > 0) memcpy(lean_sarray_cptr(ba), data, len);
    return ba;
}

static lean_obj_res mk_wire(int64_t ints[MEL_WIRE_INTS], uint64_t nats[MEL_WIRE_NATS], buf_t *ob, buf_t *eb) {
    lean_object *ia = lean_alloc_array(MEL_WIRE_INTS, MEL_WIRE_INTS);
    for (size_t i = 0; i < MEL_WIRE_INTS; i++) lean_array_set_core(ia, i, lean_int64_to_int(ints[i]));
    lean_object *na = lean_alloc_array(MEL_WIRE_NATS, MEL_WIRE_NATS);
    for (size_t i = 0; i < MEL_WIRE_NATS; i++) lean_array_set_core(na, i, lean_uint64_to_nat(nats[i]));
    lean_object *wire = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(wire, 0, ia);
    lean_ctor_set(wire, 1, na);
    lean_ctor_set(wire, 2, mk_byte_array(ob->data, ob->len));
    lean_ctor_set(wire, 3, mk_byte_array(eb->data, eb->len));
    free(ob->data); free(eb->data);
    return lean_io_result_mk_ok(wire);
}

#if !defined(__APPLE__)
static void write_errno_and_exit(int fd, int e) {
    ssize_t r;
    do { r = write(fd, &e, sizeof(e)); } while (r < 0 && errno == EINTR);
    (void)r;
    _exit(127);
}
#endif

#if defined(__APPLE__)
static const char *lookup_env_path(char **envp) {
    char **e = envp ? envp : MEL_ENVIRON;
    if (e) {
        for (size_t i = 0; e[i] != NULL; i++) {
            if (strncmp(e[i], "PATH=", 5) == 0) return e[i] + 5;
        }
    }
    return "/usr/bin:/bin";
}

/* Validate `cwd` and resolve `exe` against child `envp`'s `PATH` (returning an exact errno).
   Used both to pre-validate before `/usr/sbin/taskpolicy -a --` (which otherwise exits 66) AND
   when `use_tp == 0` with overridden `envp` so child `PATH` overrides/unsets are honored
   (since Darwin `posix_spawnp` searches the calling process's `environ`, not `envp`).
   When `out_resolved != NULL` and `exe` contains no `/`, stores a heap-allocated path containing
   `/` (caller frees) on success. */
static int darwin_resolve_exec(const char *exe, const char *cwd, char **envp, char **out_resolved) {
    if (out_resolved) *out_resolved = NULL;
    int cwd_fd = AT_FDCWD;
    if (cwd) {
#if defined(O_SEARCH)
        int cflags = O_SEARCH | O_DIRECTORY | O_CLOEXEC;
#else
        int cflags = O_RDONLY | O_DIRECTORY | O_CLOEXEC;
#endif
        cwd_fd = open(cwd, cflags);
        if (cwd_fd < 0) return errno;
    }
    int rc = 0;
    if (!exe || exe[0] == '\0') {
        rc = ENOENT;
    } else if (strchr(exe, '/') != NULL) {
        struct stat st;
        if (fstatat(cwd_fd, exe, &st, 0) != 0) rc = errno;
        else if (S_ISDIR(st.st_mode)) rc = EACCES;
        else if (faccessat(cwd_fd, exe, X_OK, 0) != 0) rc = errno;
    } else {
        const char *path_env = lookup_env_path(envp);
        size_t elen = strlen(exe);
        int found = 0;
        int saw_eacces = 0;
        const char *p = path_env;
        for (;;) {
            const char *colon = strchr(p, ':');
            size_t dlen = colon ? (size_t)(colon - p) : strlen(p);
            size_t need = (dlen == 0 ? 1 : dlen) + 1 + elen + 1;
            char stack_buf[512];
            char *cand = (need <= sizeof(stack_buf)) ? stack_buf : (char *)malloc(need);
            if (!cand) { rc = ENOMEM; break; }
            if (dlen == 0) {
                cand[0] = '.';
                cand[1] = '/';
                memcpy(cand + 2, exe, elen + 1);
            } else {
                memcpy(cand, p, dlen);
                cand[dlen] = '/';
                memcpy(cand + dlen + 1, exe, elen + 1);
            }
            struct stat st;
            if (fstatat(cwd_fd, cand, &st, 0) == 0) {
                if (!S_ISDIR(st.st_mode) && faccessat(cwd_fd, cand, X_OK, 0) == 0) {
                    found = 1;
                    if (out_resolved) {
                        if (cand != stack_buf) {
                            *out_resolved = cand;
                            cand = NULL;
                        } else {
                            char *dup = (char *)malloc(need);
                            if (!dup) { rc = ENOMEM; found = 0; }
                            else { memcpy(dup, cand, need); *out_resolved = dup; }
                        }
                    }
                } else if (S_ISDIR(st.st_mode) || errno == EACCES) {
                    saw_eacces = 1;
                }
            }
            if (cand && cand != stack_buf) free(cand);
            if (found || rc != 0) break;
            if (!colon) break;
            p = colon + 1;
        }
        if (rc == 0 && !found) rc = saw_eacces ? EACCES : ENOENT;
    }
    if (cwd_fd >= 0 && cwd_fd != AT_FDCWD) close(cwd_fd);
    return rc;
}

static void kq_del_read(int kq, int fd) {
    struct kevent d;
    EV_SET(&d, (uintptr_t)fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    (void)kevent(kq, &d, 1, NULL, 0, NULL);
}

/* Async-signal-safe macOS process spawn using `posix_spawn` (zero `fork()`, zero post-fork Mach
   MIG RPCs). On heterogeneous Apple Silicon hosts, launches through Apple's documented
   `/usr/sbin/taskpolicy -a --` (which calls `posix_spawn(POSIX_SPAWN_SETEXEC)` in-place under
   the same PID with application P-core scheduling policy that survives exec for all binaries). */
static int darwin_spawn_child(
    char **argv,
    size_t argc,
    const char *cwd,
    char **envp,
    int *stdout_fd,
    int *stderr_fd,
    int *timing_fd,
    pid_t *out_pid
) {
    int use_tp = 0;
#if defined(RUSAGE_INFO_V6)
    if (is_hetero_cores() && strcmp(argv[0], "/usr/sbin/taskpolicy") != 0 &&
        access("/usr/sbin/taskpolicy", X_OK) == 0) {
        use_tp = 1;
    }
#endif
    char *resolved_exe = NULL;
    if (use_tp) {
        int pre_err = darwin_resolve_exec(argv[0], cwd, envp, NULL);
        if (pre_err != 0) return pre_err;
    } else if (envp != NULL && strchr(argv[0], '/') == NULL) {
        int res_err = darwin_resolve_exec(argv[0], cwd, envp, &resolved_exe);
        if (res_err != 0) return res_err;
    }

    int min_fd = MEL_TIMING_CHILD_FD + 1;
    if (ensure_fd_ge(stdout_fd, min_fd) ||
        ensure_fd_ge(stderr_fd, min_fd) ||
        (timing_fd && *timing_fd >= 0 && ensure_fd_ge(timing_fd, min_fd))) {
        int e = errno;
        free(resolved_exe);
        return e;
    }

    posix_spawnattr_t attr;
    posix_spawn_file_actions_t fa;
    int rc = posix_spawnattr_init(&attr);
    if (rc != 0) {
        free(resolved_exe);
        return rc;
    }
    rc = posix_spawn_file_actions_init(&fa);
    if (rc != 0) {
        posix_spawnattr_destroy(&attr);
        free(resolved_exe);
        return rc;
    }

    short flags = POSIX_SPAWN_SETSID | POSIX_SPAWN_SETSIGDEF | POSIX_SPAWN_CLOEXEC_DEFAULT;
    sigset_t sigdef;
    sigemptyset(&sigdef);
    sigaddset(&sigdef, SIGPIPE);
    if ((rc = posix_spawnattr_setflags(&attr, flags)) != 0 ||
        (rc = posix_spawnattr_setsigdefault(&attr, &sigdef)) != 0) {
        goto done;
    }
    if (cwd) {
#if defined(__MAC_OS_X_VERSION_MIN_REQUIRED) && __MAC_OS_X_VERSION_MIN_REQUIRED >= 260000
        rc = posix_spawn_file_actions_addchdir(&fa, cwd);
#else
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
        rc = posix_spawn_file_actions_addchdir_np(&fa, cwd);
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
#endif
        if (rc != 0) goto done;
    }
    if ((rc = posix_spawn_file_actions_addopen(&fa, STDIN_FILENO, "/dev/null", O_RDONLY, 0)) != 0 ||
        (rc = posix_spawn_file_actions_adddup2(&fa, *stdout_fd, STDOUT_FILENO)) != 0 ||
        (rc = posix_spawn_file_actions_adddup2(&fa, *stderr_fd, STDERR_FILENO)) != 0) {
        goto done;
    }
    if (timing_fd && *timing_fd >= 0) {
        if ((rc = posix_spawn_file_actions_adddup2(&fa, *timing_fd, MEL_TIMING_CHILD_FD)) != 0)
            goto done;
    }

    char **use_env = envp ? envp : MEL_ENVIRON;
    if (use_tp) {
        char **tp_argv = (char **)calloc(argc + 4, sizeof(char *));
        if (!tp_argv) { rc = ENOMEM; goto done; }
        tp_argv[0] = "/usr/sbin/taskpolicy";
        tp_argv[1] = "-a";
        tp_argv[2] = "--";
        for (size_t i = 0; i < argc; i++) tp_argv[3 + i] = argv[i];
        tp_argv[3 + argc] = NULL;
        rc = posix_spawn(out_pid, tp_argv[0], &fa, &attr, tp_argv, use_env);
        free(tp_argv);
    } else {
        /* When `resolved_exe` is non-NULL it contains `/`, so `posix_spawnp` uses it verbatim
           (honoring child `envp`'s `PATH`) while preserving `/bin/sh` fallback on `ENOEXEC`. */
        rc = posix_spawnp(out_pid, resolved_exe ? resolved_exe : argv[0], &fa, &attr, argv, use_env);
    }

done:
    free(resolved_exe);
    posix_spawn_file_actions_destroy(&fa);
    posix_spawnattr_destroy(&attr);
    return rc;
}
#endif

static int check_exited(pid_t pid, int *exited, uint64_t *end_ns) {
    siginfo_t si;
    memset(&si, 0, sizeof(si));
    int w = waitid(P_PID, (id_t)pid, &si, WEXITED | WNOWAIT | WNOHANG);
    if ((w == 0 && si.si_pid == pid) || (w < 0 && errno != EINTR)) {
        *exited = 1;
        *end_ns = mono_ns();
        return 1;
    }
    return 0;
}

static int handle_timeout(pid_t pid, uint64_t start_ns, uint64_t timeout_ms,
                          int64_t *timed_out, int *exited, uint64_t *end_ns) {
    if (timeout_ms == 0 || *timed_out) return 0;
    uint64_t now = mono_ns();
    if (now < start_ns || (now - start_ns) / 1000000ull < timeout_ms) return 0;
    /* Re-check exit status before declaring timeout to avoid racing a clean exit. */
    if (check_exited(pid, exited, end_ns)) return 1;
    *timed_out = 1;
    (void)kill(-pid, SIGKILL);
    (void)kill(pid, SIGKILL);
    return 0;
}

static uint64_t remaining_timeout_ms(uint64_t start_ns, uint64_t timeout_ms, uint64_t cap_ms) {
    uint64_t now = mono_ns();
    uint64_t elapsed_ms = (now >= start_ns) ? ((now - start_ns) / 1000000ull) : 0;
    if (elapsed_ms >= timeout_ms) return 0;
    uint64_t rem = timeout_ms - elapsed_ms;
    return (rem < cap_ms) ? rem : cap_ms;
}

static int lean_cstr_no_nul(b_lean_obj_arg s, const char **out_ptr, size_t *out_len) {
    const char *p = lean_string_cstr(s);
    size_t sz = lean_string_size(s);
    if (sz == 0) return 0;
    size_t len = strlen(p);
    if (len != sz - 1) return 0;
    *out_ptr = p;
    *out_len = len;
    return 1;
}

LEAN_EXPORT lean_obj_res lean_mel_is_executable(b_lean_obj_arg path_str) {
    const char *p = NULL;
    size_t len = 0;
    if (!lean_cstr_no_nul(path_str, &p, &len) || len == 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    struct stat st;
    uint8_t ok = (stat(p, &st) == 0 && !S_ISDIR(st.st_mode) && access(p, X_OK) == 0) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(ok));
}

/* Change mode bits on `name` inside `parent_fd` without following symlinks, verifying the target
   matches `want_dir ? S_ISDIR : S_ISREG`. On Linux uses `O_PATH | O_NOFOLLOW` + `/proc/self/fd`. */
static int chmod_entry_nofollow(int parent_fd, const char *name, mode_t add_bits,
                                int want_dir, int *out_enoent) {
    *out_enoent = 0;
#if defined(__linux__) && defined(O_PATH)
    int pfd = openat(parent_fd, name, O_PATH | O_NOFOLLOW | O_CLOEXEC);
    if (pfd < 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    struct stat st;
    if (fstat(pfd, &st) != 0 || (want_dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode))) {
        close(pfd);
        return -1;
    }
    char fdpath[64];
    (void)snprintf(fdpath, sizeof(fdpath), "/proc/self/fd/%d", pfd);
    int rc = chmod(fdpath, (st.st_mode & 07777) | add_bits);
    close(pfd);
    return rc;
#else
    struct stat st;
    if (fstatat(parent_fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    if (want_dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode)) return -1;
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    int cflags = AT_SYMLINK_NOFOLLOW;
#else
    int cflags = 0;
#endif
    if (fchmodat(parent_fd, name, (st.st_mode & 07777) | add_bits, cflags) != 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    return 0;
#endif
}

/* Open `name` inside `parent_fd` as a real directory without following symlinks, restoring owner
   `0700` permissions when needed so read-only build outputs can be traversed and cleaned. */
static int open_dir_nofollow_writable(int parent_fd, const char *name, int *out_enoent) {
    *out_enoent = 0;
    int fd = openat(parent_fd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0 && errno == EACCES) {
        if (chmod_entry_nofollow(parent_fd, name, 0700, 1, out_enoent) != 0) {
            return -1;
        }
        fd = openat(parent_fd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    }
    if (fd < 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISDIR(st.st_mode)) {
        close(fd);
        return -1;
    }
    if ((st.st_mode & 0700) != 0700) {
        if (fchmod(fd, (st.st_mode & 07777) | 0700) != 0) {
            close(fd);
            return -1;
        }
    }
    return fd;
}

/* Safely unlink a symlink at path components `comps_arr` under `wt_root`, traversing every
   intermediate directory with `O_DIRECTORY | O_NOFOLLOW` so a swapped parent symlink can never
   escape `wt_root`. */
LEAN_EXPORT lean_obj_res lean_mel_unlink_symlink_safe(
    b_lean_obj_arg wt_root_str,
    b_lean_obj_arg comps_arr
) {
    const char *wt_root = NULL;
    size_t wt_len = 0;
    size_t n_comps = lean_array_size(comps_arr);
    if (!lean_cstr_no_nul(wt_root_str, &wt_root, &wt_len) ||
        wt_len == 0 || (wt_len > 1 && wt_root[wt_len - 1] == '/') ||
        n_comps == 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    for (size_t i = 0; i < n_comps; i++) {
        const char *comp = NULL;
        size_t clen = 0;
        if (!lean_cstr_no_nul(lean_array_get_core(comps_arr, i), &comp, &clen) ||
            clen == 0 || strchr(comp, '/') != NULL ||
            strcmp(comp, ".") == 0 || strcmp(comp, "..") == 0) {
            return lean_io_result_mk_ok(lean_box(0));
        }
    }

    int enoent = 0;
    int dirfd = open_dir_nofollow_writable(AT_FDCWD, wt_root, &enoent);
    if (dirfd < 0) {
        return lean_io_result_mk_ok(lean_box(enoent ? 1 : 0));
    }

    for (size_t i = 0; i + 1 < n_comps; i++) {
        const char *comp = lean_string_cstr(lean_array_get_core(comps_arr, i));
        int next_enoent = 0;
        int nextfd = open_dir_nofollow_writable(dirfd, comp, &next_enoent);
        close(dirfd);
        if (nextfd < 0) {
            return lean_io_result_mk_ok(lean_box(next_enoent ? 1 : 0));
        }
        dirfd = nextfd;
    }

    const char *leaf = lean_string_cstr(lean_array_get_core(comps_arr, n_comps - 1));
    struct stat st;
    uint8_t ok = 0;
    if (fstatat(dirfd, leaf, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        ok = (errno == ENOENT) ? 1 : 0;
    } else if (S_ISLNK(st.st_mode)) {
        ok = (unlinkat(dirfd, leaf, 0) == 0 || errno == ENOENT) ? 1 : 0;
    }
    close(dirfd);
    return lean_io_result_mk_ok(lean_box(ok));
}

static int chmod_dir_nofollow_rec(int cur_fd, int depth) {
    if (depth > 128) {
        close(cur_fd);
        return 0;
    }
    DIR *d = fdopendir(cur_fd);
    if (!d) {
        close(cur_fd);
        return 0;
    }
    int dfd = dirfd(d);
    int ok = 1;
    for (;;) {
        errno = 0;
        struct dirent *ent = readdir(d);
        if (!ent) {
            if (errno != 0) ok = 0;
            break;
        }
        const char *name = ent->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        struct stat st;
        if (fstatat(dfd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
            if (errno != ENOENT) ok = 0;
            continue;
        }
        if (S_ISLNK(st.st_mode)) continue;
        if (S_ISDIR(st.st_mode)) {
            int sub_enoent = 0;
            int subfd = open_dir_nofollow_writable(dfd, name, &sub_enoent);
            if (subfd >= 0) {
                if (!chmod_dir_nofollow_rec(subfd, depth + 1)) ok = 0;
            } else if (!sub_enoent) {
                ok = 0;
            }
        } else if (S_ISREG(st.st_mode) && (st.st_mode & 0600) != 0600) {
            int ffd = openat(dfd, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
            if (ffd >= 0) {
                struct stat st2;
                if (fstat(ffd, &st2) == 0 && S_ISREG(st2.st_mode)) {
                    if (fchmod(ffd, (st2.st_mode & 07777) | 0600) != 0) ok = 0;
                } else {
                    ok = 0;
                }
                close(ffd);
            } else if (errno == EACCES) {
                int f_enoent = 0;
                if (chmod_entry_nofollow(dfd, name, 0600, 0, &f_enoent) != 0 && !f_enoent) {
                    ok = 0;
                }
            } else if (errno != ENOENT) {
                ok = 0;
            }
        }
    }
    closedir(d);
    return ok;
}

/* Recursively restore owner `rwx`/`rw` permissions inside `root` without ever following or
   chmodding symlinks (avoids BSD `chmod -R` touching symlink targets). */
LEAN_EXPORT lean_obj_res lean_mel_chmod_tree_nofollow(b_lean_obj_arg root_str) {
    const char *root = NULL;
    size_t root_len = 0;
    if (!lean_cstr_no_nul(root_str, &root, &root_len)) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (root_len == 0 || (root_len > 1 && root[root_len - 1] == '/')) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    int enoent = 0;
    int rootfd = open_dir_nofollow_writable(AT_FDCWD, root, &enoent);
    if (rootfd < 0) return lean_io_result_mk_ok(lean_box(enoent ? 1 : 0));
    uint8_t ok = chmod_dir_nofollow_rec(rootfd, 0) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(ok));
}

/* O(1) preflight check: verify `src_dir` and `dst_parent` reside on the same filesystem AND that
   the filesystem actually supports Copy-on-Write clones (prevents macOS `cp -c` silent deep-copy
   fallback across volumes and Linux `cp --reflink=always` skeleton/error storms on ext4/tmpfs). */
LEAN_EXPORT lean_obj_res lean_mel_supports_cow_clone(
    b_lean_obj_arg src_dir_str,
    b_lean_obj_arg dst_parent_str
) {
    const char *src_dir = NULL;
    const char *dst_parent = NULL;
    size_t src_len = 0, dst_len = 0;
    if (!lean_cstr_no_nul(src_dir_str, &src_dir, &src_len) ||
        !lean_cstr_no_nul(dst_parent_str, &dst_parent, &dst_len) ||
        src_len == 0 || dst_len == 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    struct stat st_src, st_dst;
    if (stat(src_dir, &st_src) != 0 || !S_ISDIR(st_src.st_mode)) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (stat(dst_parent, &st_dst) != 0 || !S_ISDIR(st_dst.st_mode)) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (st_src.st_dev != st_dst.st_dev) {
        return lean_io_result_mk_ok(lean_box(0));
    }
#if defined(__APPLE__)
    struct attrlist al;
    memset(&al, 0, sizeof(al));
    al.bitmapcount = ATTR_BIT_MAP_COUNT;
    al.volattr = ATTR_VOL_INFO | ATTR_VOL_CAPABILITIES;
    struct {
        uint32_t length;
        vol_capabilities_attr_t caps;
    } buf;
    memset(&buf, 0, sizeof(buf));
    if (getattrlist(dst_parent, &al, &buf, sizeof(buf), 0) == 0) {
        uint32_t valid = buf.caps.valid[VOL_CAPABILITIES_INTERFACES];
        uint32_t cap   = buf.caps.capabilities[VOL_CAPABILITIES_INTERFACES];
        if ((valid & VOL_CAP_INT_CLONE) && (cap & VOL_CAP_INT_CLONE)) {
            return lean_io_result_mk_ok(lean_box(1));
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
#elif defined(__linux__) && defined(FICLONE)
    int dfd = open(dst_parent, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dfd < 0) return lean_io_result_mk_ok(lean_box(0));
    unsigned long long pid_u = (unsigned long long)getpid();
    char n1[112], n2[112];
    int fd1 = -1, fd2 = -1;
    for (unsigned attempt = 0; attempt < 16; attempt++) {
        unsigned long long ns_u = (unsigned long long)mono_ns();
        (void)snprintf(n1, sizeof(n1), ".mel_cow_src_%llu_%llu_%u", pid_u, ns_u, attempt);
        (void)snprintf(n2, sizeof(n2), ".mel_cow_dst_%llu_%llu_%u", pid_u, ns_u, attempt);
        fd1 = openat(dfd, n1, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
        if (fd1 < 0) {
            if (errno == EEXIST) continue;
            break;
        }
        fd2 = openat(dfd, n2, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
        if (fd2 < 0) {
            int e = errno;
            close(fd1); fd1 = -1;
            (void)unlinkat(dfd, n1, 0);
            if (e == EEXIST) continue;
            break;
        }
        break;
    }
    if (fd1 < 0 || fd2 < 0) {
        if (fd1 >= 0) { close(fd1); (void)unlinkat(dfd, n1, 0); }
        close(dfd);
        return lean_io_result_mk_ok(lean_box(0));
    }
    const char byte = 'x';
    ssize_t w;
    do { w = write(fd1, &byte, 1); } while (w < 0 && errno == EINTR);
    uint8_t ok = (w == 1 && ioctl(fd2, FICLONE, fd1) == 0) ? 1 : 0;
    close(fd2);
    close(fd1);
    (void)unlinkat(dfd, n2, 0);
    (void)unlinkat(dfd, n1, 0);
    close(dfd);
    return lean_io_result_mk_ok(lean_box(ok));
#else
    return lean_io_result_mk_ok(lean_box(0));
#endif
}

/* Build a child envp array in the parent merging `environ` with pre-deduplicated `"KEY=VAL"`
   overrides and bare `"KEY"` unsets from Lean's `encodeExecEnv`. Caller frees the returned array. */
static char **build_child_envp(b_lean_obj_arg env_arr, int *out_err) {
    *out_err = 0;
    size_t n_ov = lean_array_size(env_arr);
    if (n_ov == 0) return NULL;
    for (size_t j = 0; j < n_ov; j++) {
        const char *ov = NULL;
        size_t olen = 0;
        if (!lean_cstr_no_nul(lean_array_get_core(env_arr, j), &ov, &olen)) {
            *out_err = EINVAL;
            return NULL;
        }
    }

    char **cur_env = MEL_ENVIRON;
    size_t n_base = 0;
    if (cur_env) {
        while (cur_env[n_base] != NULL) n_base++;
    }
    char **envp = (char **)calloc(n_base + n_ov + 1, sizeof(char *));
    if (!envp) { *out_err = ENOMEM; return NULL; }

    size_t out = 0;
    for (size_t i = 0; i < n_base; i++) {
        char *entry = cur_env[i];
        const char *eq = strchr(entry, '=');
        size_t klen = eq ? (size_t)(eq - entry) : strlen(entry);
        int overridden = 0;
        for (size_t j = 0; j < n_ov; j++) {
            const char *ov = lean_string_cstr(lean_array_get_core(env_arr, j));
            const char *oeq = strchr(ov, '=');
            size_t oklen = oeq ? (size_t)(oeq - ov) : strlen(ov);
            if (oklen == klen && memcmp(entry, ov, klen) == 0) {
                overridden = 1;
                break;
            }
        }
        if (!overridden) envp[out++] = entry;
    }
    for (size_t j = 0; j < n_ov; j++) {
        const char *ov = lean_string_cstr(lean_array_get_core(env_arr, j));
        const char *oeq = strchr(ov, '=');
        if (oeq && oeq != ov) envp[out++] = (char *)ov;
    }
    envp[out] = NULL;
    return envp;
}

LEAN_EXPORT lean_obj_res lean_mel_exec(
    b_lean_obj_arg argv_arr,
    b_lean_obj_arg cwd_str,
    b_lean_obj_arg out_path_str,
    b_lean_obj_arg env_arr,
    uint64_t timeout_ms,
    uint8_t enable_timing
) {
    /* ints: exitCode, timedOut, spawnErrno, outTrunc, errTrunc, sawReady, hasPCoreCounters */
    ensure_parent_runtime();
    int64_t ints[MEL_WIRE_INTS] = {-1, 0, 0, 0, 0, 0, 0};
    /* nats: wallNs, userNs, sysNs, peakMemBytes, steadyWallNs, startupWallNs,
             instructions, cycles, pCoreInstructions, pCoreCycles */
    uint64_t nats[MEL_WIRE_NATS] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    buf_t ob = {0}, eb = {0};

    size_t argc = lean_array_size(argv_arr);
    if (argc == 0) { ints[2] = EINVAL; return mk_wire(ints, nats, &ob, &eb); }

    const char *cwd = NULL;
    size_t cwd_len = 0;
    const char *out_path = NULL;
    size_t out_path_len = 0;
    if (!lean_cstr_no_nul(cwd_str, &cwd, &cwd_len) ||
        !lean_cstr_no_nul(out_path_str, &out_path, &out_path_len)) {
        ints[2] = EINVAL;
        return mk_wire(ints, nats, &ob, &eb);
    }
    if (cwd_len == 0) cwd = NULL;
    if (out_path_len == 0) out_path = NULL;

    char **argv = (char **)calloc(argc + 1, sizeof(char *));
    if (!argv) { ints[2] = ENOMEM; return mk_wire(ints, nats, &ob, &eb); }
    for (size_t i = 0; i < argc; i++) {
        const char *arg = NULL;
        size_t alen = 0;
        if (!lean_cstr_no_nul(lean_array_get_core(argv_arr, i), &arg, &alen)) {
            ints[2] = EINVAL;
            free(argv);
            return mk_wire(ints, nats, &ob, &eb);
        }
        argv[i] = (char *)arg;
    }

    int env_err = 0;
    char **child_envp = build_child_envp(env_arr, &env_err);
    if (env_err != 0) {
        ints[2] = env_err;
        free(argv);
        return mk_wire(ints, nats, &ob, &eb);
    }

    int out_p[2] = {-1,-1}, err_p[2] = {-1,-1}, ctl_p[2] = {-1,-1};
    int out_fd = -1;
#if !defined(__APPLE__)
    int exec_p[2] = {-1,-1};
#endif
    if (make_pipe_cloexec(err_p)) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }
#if !defined(__APPLE__)
    if (make_pipe_cloexec(exec_p)) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }
#endif
    if (enable_timing && make_pipe_cloexec(ctl_p)) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }
    if (out_path) {
        /* Stream stdout directly to file when out_path is non-empty, bypassing MAX_CAPTURE_BYTES. */
        do {
            out_fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
        } while (out_fd < 0 && errno == EINTR);
        if (out_fd < 0) {
            ints[2] = errno;
            free(argv); free(child_envp);
            goto close_pipes;
        }
    } else if (make_pipe_cloexec(out_p)) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }

    pid_t pid = -1;
    uint64_t start_ns = 0;
#if defined(__APPLE__)
    int *target_out_ptr = out_path ? &out_fd : &out_p[1];
    int *ctl_w_ptr = enable_timing ? &ctl_p[1] : NULL;
    start_ns = mono_ns();
    int sp_rc = darwin_spawn_child(argv, argc, cwd, child_envp, target_out_ptr, &err_p[1], ctl_w_ptr, &pid);
    free(argv);
    free(child_envp);
    if (out_fd >= 0) { close(out_fd); out_fd = -1; }
    if (out_p[1] >= 0) { close(out_p[1]); out_p[1] = -1; }
    close(err_p[1]); err_p[1] = -1;
    if (ctl_p[1] >= 0) { close(ctl_p[1]); ctl_p[1] = -1; }
    if (sp_rc != 0) {
        ints[2] = sp_rc;
        goto close_pipes;
    }
#else
    pid = fork();
    if (pid < 0) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }

    if (pid == 0) {
        (void)signal(SIGPIPE, SIG_DFL);
        (void)setsid();
        if (cwd && chdir(cwd) != 0) write_errno_and_exit(exec_p[1], errno);
        if (child_envp) MEL_ENVIRON = child_envp;
        int target_out = out_path ? out_fd : out_p[1];
        int min_fd = MEL_TIMING_CHILD_FD + 1;
        if (ensure_fd_ge(&target_out, min_fd) || ensure_fd_ge(&err_p[1], min_fd) ||
            ensure_fd_ge(&exec_p[1], min_fd))
            write_errno_and_exit(exec_p[1], errno);
        if (enable_timing && ensure_fd_ge(&ctl_p[1], MEL_TIMING_CHILD_FD))
            write_errno_and_exit(exec_p[1], errno);
        int d1, d2;
        do { d1 = dup2(target_out, STDOUT_FILENO); } while (d1 < 0 && errno == EINTR);
        if (d1 < 0) write_errno_and_exit(exec_p[1], errno);
        do { d2 = dup2(err_p[1], STDERR_FILENO); } while (d2 < 0 && errno == EINTR);
        if (d2 < 0) write_errno_and_exit(exec_p[1], errno);
        if (enable_timing) {
            if (ctl_p[1] == MEL_TIMING_CHILD_FD) {
                /* POSIX dup2(fd, fd) does not clear FD_CLOEXEC; clear explicitly. */
                if (fcntl(MEL_TIMING_CHILD_FD, F_SETFD, 0) != 0)
                    write_errno_and_exit(exec_p[1], errno);
            } else {
                int d3;
                do { d3 = dup2(ctl_p[1], MEL_TIMING_CHILD_FD); } while (d3 < 0 && errno == EINTR);
                if (d3 < 0) write_errno_and_exit(exec_p[1], errno);
            }
        }
        int dn;
        do { dn = open("/dev/null", O_RDONLY | O_CLOEXEC); } while (dn < 0 && errno == EINTR);
        if (dn < 0) write_errno_and_exit(exec_p[1], errno);
        if (dn == STDIN_FILENO) {
            if (fcntl(STDIN_FILENO, F_SETFD, 0) != 0)
                write_errno_and_exit(exec_p[1], errno);
        } else {
            int d0;
            do { d0 = dup2(dn, STDIN_FILENO); } while (d0 < 0 && errno == EINTR);
            if (d0 < 0) write_errno_and_exit(exec_p[1], errno);
            close(dn);
        }
        execvp(argv[0], argv);
        write_errno_and_exit(exec_p[1], errno);
    }

    free(argv);
    free(child_envp);
    if (out_fd >= 0) { close(out_fd); out_fd = -1; }
    if (out_p[1] >= 0) { close(out_p[1]); out_p[1] = -1; }
    close(err_p[1]); err_p[1] = -1;
    close(exec_p[1]); exec_p[1] = -1;
    if (ctl_p[1] >= 0) { close(ctl_p[1]); ctl_p[1] = -1; }

    /* Synchronize start_ns with execvp(2): exec_p[1] has FD_CLOEXEC so EOF fires right at execve,
       or sizeof(int) bytes arrive immediately on pre-exec failure. */
    int child_err = 0;
    size_t err_got = 0;
    while (err_got < sizeof(child_err)) {
        ssize_t er = read(exec_p[0], ((char *)&child_err) + err_got, sizeof(child_err) - err_got);
        if (er > 0) err_got += (size_t)er;
        else if (er == 0) break;
        else if (errno != EINTR) break;
    }
    if (err_got == sizeof(child_err)) ints[2] = child_err;
    start_ns = mono_ns();
#endif

    set_nonblock(out_p[0]);
    set_nonblock(err_p[0]);
    set_nonblock(ctl_p[0]);

    int out_open = (out_p[0] >= 0) ? 1 : 0, err_open = 1, ctl_open = (ctl_p[0] >= 0) ? 1 : 0;
    int exited = (ints[2] != 0) ? 1 : 0;
    uint64_t end_ns = exited ? start_ns : 0;
    ctl_t ctl;
    memset(&ctl, 0, sizeof(ctl));

#if defined(__APPLE__)
    int kq = exited ? -1 : kqueue();
    if (kq >= 0) {
        (void)fcntl(kq, F_SETFD, FD_CLOEXEC);
        struct kevent evs[4];
        int nevs = 0;
        EV_SET(&evs[nevs++], (uintptr_t)pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
        if (ctl_open) EV_SET(&evs[nevs++], (uintptr_t)ctl_p[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
        if (out_open) EV_SET(&evs[nevs++], (uintptr_t)out_p[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
        EV_SET(&evs[nevs++], (uintptr_t)err_p[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
        for (int i = 0; i < nevs; i++) {
            int kr;
            do { kr = kevent(kq, &evs[i], 1, NULL, 0, NULL); } while (kr < 0 && errno == EINTR);
            if (kr < 0) {
                if (i == 0 && errno == ESRCH) {
                    exited = 1; end_ns = mono_ns();
                } else {
                    close(kq);
                    kq = -1;
                }
                break;
            }
        }
    }
    while (!exited) {
        if (handle_timeout(pid, start_ns, timeout_ms, &ints[1], &exited, &end_ns)) break;
        if (kq >= 0) {
            struct kevent fired[8];
            uint64_t wait_ms = (timeout_ms > 0 && !ints[1])
                ? remaining_timeout_ms(start_ns, timeout_ms, 10) : 10;
            struct timespec ts = {0, (long)(wait_ms * 1000000ull)};
            int nev = kevent(kq, NULL, 0, fired, 8, &ts);
            if (nev < 0) {
                if (errno != EINTR) {
                    close(kq);
                    kq = -1;
                }
            } else {
                /* Process timing control events first so stdout bursts do not delay READY/DONE timestamps. */
                for (int i = 0; i < nev; i++) {
                    if (ctl_open && fired[i].filter == EVFILT_READ && (int)fired[i].ident == ctl_p[0]) {
                        drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
                        if (!ctl_open) kq_del_read(kq, ctl_p[0]);
                    }
                }
                for (int i = 0; i < nev; i++) {
                    if (fired[i].filter == EVFILT_PROC) { exited = 1; end_ns = mono_ns(); }
                    else if (out_open && (int)fired[i].ident == out_p[0]) {
                        drain_nb(out_p[0], &ob, &out_open);
                        if (!out_open) kq_del_read(kq, out_p[0]);
                    } else if (err_open && (int)fired[i].ident == err_p[0]) {
                        drain_nb(err_p[0], &eb, &err_open);
                        if (!err_open) kq_del_read(kq, err_p[0]);
                    }
                }
            }
        } else {
            drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
            drain_nb(out_p[0], &ob, &out_open);
            drain_nb(err_p[0], &eb, &err_open);
            struct timespec sl = {0, 1000000};
            nanosleep(&sl, NULL);
        }
        if (!exited) (void)check_exited(pid, &exited, &end_ns);
    }
    if (kq >= 0) close(kq);
#else
    int pidfd = -1;
#if defined(__linux__) && defined(SYS_pidfd_open)
    if (!exited) {
        pidfd = (int)syscall(SYS_pidfd_open, pid, 0u);
        if (pidfd >= 0) {
            int fl = fcntl(pidfd, F_GETFD, 0);
            if (fl >= 0) (void)fcntl(pidfd, F_SETFD, fl | FD_CLOEXEC);
        }
    }
#endif
    while (!exited) {
        if (handle_timeout(pid, start_ns, timeout_ms, &ints[1], &exited, &end_ns)) break;
        struct pollfd pfds[4]; int nfds = 0;
        int pidfd_idx = -1;
        if (pidfd >= 0) { pidfd_idx = nfds; pfds[nfds].fd = pidfd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (ctl_open) { pfds[nfds].fd = ctl_p[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (out_open) { pfds[nfds].fd = out_p[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (err_open) { pfds[nfds].fd = err_p[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (nfds > 0) {
            uint64_t cap_ms = (pidfd >= 0) ? 100 : 10;
            int poll_ms = (timeout_ms > 0 && !ints[1])
                ? (int)remaining_timeout_ms(start_ns, timeout_ms, cap_ms) : (int)cap_ms;
            int pr = poll(pfds, (nfds_t)nfds, poll_ms);
            if (pr > 0) {
                /* Process timing control events first so stdout bursts do not delay READY/DONE timestamps. */
                drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
                if (pidfd_idx >= 0 && pfds[pidfd_idx].revents != 0) {
                    if (!check_exited(pid, &exited, &end_ns)) {
                        close(pidfd); pidfd = -1;
                    }
                }
                drain_nb(out_p[0], &ob, &out_open);
                drain_nb(err_p[0], &eb, &err_open);
            } else if (pr < 0 && errno != EINTR) {
                struct timespec sl = {0, 1000000};
                nanosleep(&sl, NULL);
            }
        } else {
            struct timespec sl = {0, 100000}; nanosleep(&sl, NULL);
        }
        if (!exited && pidfd < 0) (void)check_exited(pid, &exited, &end_ns);
    }
    if (pidfd >= 0) close(pidfd);
#endif
    /* Drain bounded control events immediately at exit, then reap/sweep the process group BEFORE
       the bounded final stdout/stderr flush so a flooding grandchild can never block kill(-pid). */
    drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
    uint64_t end_clamped = (end_ns >= start_ns) ? end_ns : start_ns;
    nats[0] = end_clamped - start_ns;
    if (ctl.saw_ready) {
        uint64_t r_ns = (ctl.ready_ns < start_ns) ? start_ns
                      : ((ctl.ready_ns > end_clamped) ? end_clamped : ctl.ready_ns);
        uint64_t s_end = ctl.saw_done
            ? ((ctl.done_ns < r_ns) ? r_ns : ((ctl.done_ns > end_clamped) ? end_clamped : ctl.done_ns))
            : end_clamped;
        ints[5] = 1;
        nats[4] = s_end - r_ns;
        nats[5] = r_ns - start_ns;
    }

#if defined(__APPLE__)
    darwin_rusage_t dru;
    if (query_darwin_rusage(pid, &dru)) {
        nats[1] = dru.user_ns;
        nats[2] = dru.sys_ns;
        nats[3] = dru.peak_mem_bytes;
        nats[6] = dru.instructions;
        nats[7] = dru.cycles;
        if (dru.has_pcore) {
            ints[6] = 1;
            nats[8] = dru.p_instructions;
            nats[9] = dru.p_cycles;
        }
    }
#endif

    /* Kill any detached grandchildren still in the child's process group before reaping `pid`
       (while `pid` is still a zombie so its pgid cannot be recycled). */
    (void)kill(-pid, SIGKILL);
    if (ints[1]) (void)kill(pid, SIGKILL);

    int st = 0;
    pid_t wr;
#if MEL_HAVE_WAIT4
    struct rusage ru;
    memset(&ru, 0, sizeof(ru));
    do { wr = wait4(pid, &st, 0, &ru); } while (wr < 0 && errno == EINTR);
#else
    do { wr = waitpid(pid, &st, 0); } while (wr < 0 && errno == EINTR);
#endif
    if (ints[2] == 0) {
        /* Bounded final flush of bytes already buffered in the kernel pipes after the process group is gone. */
        size_t final_cap = ints[1] ? MAX_IO_DRAIN_PER_CALL : (MAX_CAPTURE_BYTES + MAX_IO_DRAIN_PER_CALL);
        drain_nb_cap(out_p[0], &ob, &out_open, final_cap);
        drain_nb_cap(err_p[0], &eb, &err_open, final_cap);
#if MEL_HAVE_WAIT4
        if (nats[1] == 0) nats[1] = (uint64_t)ru.ru_utime.tv_sec * 1000000000ull + (uint64_t)ru.ru_utime.tv_usec * 1000ull;
        if (nats[2] == 0) nats[2] = (uint64_t)ru.ru_stime.tv_sec * 1000000000ull + (uint64_t)ru.ru_stime.tv_usec * 1000ull;
        if (nats[3] == 0) {
#if defined(__APPLE__)
            nats[3] = (uint64_t)ru.ru_maxrss;
#else
            nats[3] = (uint64_t)ru.ru_maxrss * 1024ull;
#endif
        }
#endif
        if (wr < 0) ints[0] = -1;
        else ints[0] = WIFEXITED(st) ? WEXITSTATUS(st) : (WIFSIGNALED(st) ? -WTERMSIG(st) : -1);
    }
    ints[3] = ob.truncated;
    ints[4] = eb.truncated;

close_pipes:
    if (out_fd >= 0) close(out_fd);
    if (out_p[0] >= 0) close(out_p[0]);
    if (out_p[1] >= 0) close(out_p[1]);
    if (err_p[0] >= 0) close(err_p[0]);
    if (err_p[1] >= 0) close(err_p[1]);
#if !defined(__APPLE__)
    if (exec_p[0] >= 0) close(exec_p[0]);
    if (exec_p[1] >= 0) close(exec_p[1]);
#endif
    if (ctl_p[0] >= 0) close(ctl_p[0]);
    if (ctl_p[1] >= 0) close(ctl_p[1]);
    return mk_wire(ints, nats, &ob, &eb);
}

/* Query live child rusage telemetry
   `[peakMemBytes, instructions, cycles, pCoreInstructions, pCoreCycles, hasPCore]` on macOS
   for persistent worker processes (returns zeros on non-Apple or inaccessible PIDs). */
LEAN_EXPORT lean_obj_res lean_mel_pid_rusage(uint32_t pid) {
    uint64_t out[6] = {0, 0, 0, 0, 0, 0};
#if defined(__APPLE__)
    if (pid > 0 && pid <= (uint32_t)INT32_MAX) {
        darwin_rusage_t dru;
        if (query_darwin_rusage((pid_t)pid, &dru)) {
            out[0] = dru.peak_mem_bytes;
            out[1] = dru.instructions;
            out[2] = dru.cycles;
            if (dru.has_pcore) {
                out[3] = dru.p_instructions;
                out[4] = dru.p_cycles;
                out[5] = 1;
            }
        }
    }
#else
    (void)pid;
#endif
    lean_object *arr = lean_alloc_array(6, 6);
    for (int i = 0; i < 6; i++) {
        lean_array_set_core(arr, (size_t)i, lean_uint64_to_nat(out[i]));
    }
    return lean_io_result_mk_ok(arr);
}

#ifndef MEL_VERSION
#define MEL_VERSION "0.0.0-dev"
#endif

LEAN_EXPORT lean_obj_res lean_mel_build_version(void) {
    return lean_io_result_mk_ok(lean_mk_string(MEL_VERSION));
}
