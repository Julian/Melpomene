#if defined(__linux__)
#define _GNU_SOURCE
#elif defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#endif

#include <lean/lean.h>

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/resource.h>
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
#include <sys/sysctl.h>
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
#define MEL_STR_IMPL(x) #x
#define MEL_STR(x) MEL_STR_IMPL(x)
#define MEL_TIMING_CHILD_FD 3
#define MEL_TIMING_ENV_VAL "MEL_TIMING_FD=" MEL_STR(MEL_TIMING_CHILD_FD)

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
    if (b->len + n + 1 > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 4096;
        while (ncap < b->len + n + 1) ncap *= 2;
        if (ncap > MAX_CAPTURE_BYTES + 1) ncap = MAX_CAPTURE_BYTES + 1;
        char *p = (char *)realloc(b->data, ncap);
        if (!p) { b->truncated = 1; return; }
        b->data = p; b->cap = ncap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    b->data[b->len] = '\0';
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

/* Pre-validate `cwd` and `argv[0]` in the parent so `spawnErrno` stays accurate even when
   Apple Silicon runs via `/usr/sbin/taskpolicy -a --` (which otherwise exits 66 on ENOENT). */
static int darwin_preflight_exec(const char *exe, const char *cwd, char **envp) {
    int cwd_fd = AT_FDCWD;
    if (cwd) {
        cwd_fd = open(cwd, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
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
                } else if (S_ISDIR(st.st_mode) || errno == EACCES) {
                    saw_eacces = 1;
                }
            }
            if (cand != stack_buf) free(cand);
            if (found) break;
            if (!colon) break;
            p = colon + 1;
        }
        if (rc == 0 && !found) rc = saw_eacces ? EACCES : ENOENT;
    }
    if (cwd_fd >= 0 && cwd_fd != AT_FDCWD) close(cwd_fd);
    return rc;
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
    int *stdin_fd,
    int *stdout_fd,
    int *stderr_fd,
    int *timing_fd,
    pid_t *out_pid
) {
    int pre_err = darwin_preflight_exec(argv[0], cwd, envp);
    if (pre_err != 0) return pre_err;

    int min_fd = (timing_fd && *timing_fd >= 0) ? (MEL_TIMING_CHILD_FD + 1) : 3;
    if (min_fd < 4) min_fd = 4;
    if ((stdin_fd && *stdin_fd >= 0 && ensure_fd_ge(stdin_fd, min_fd)) ||
        ensure_fd_ge(stdout_fd, min_fd) ||
        ensure_fd_ge(stderr_fd, min_fd) ||
        (timing_fd && *timing_fd >= 0 && ensure_fd_ge(timing_fd, min_fd))) {
        return errno;
    }

    posix_spawnattr_t attr;
    posix_spawn_file_actions_t fa;
    int rc = posix_spawnattr_init(&attr);
    if (rc != 0) return rc;
    rc = posix_spawn_file_actions_init(&fa);
    if (rc != 0) {
        posix_spawnattr_destroy(&attr);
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
    if (stdin_fd && *stdin_fd >= 0) {
        rc = posix_spawn_file_actions_adddup2(&fa, *stdin_fd, STDIN_FILENO);
    } else {
        rc = posix_spawn_file_actions_addopen(&fa, STDIN_FILENO, "/dev/null", O_RDONLY, 0);
    }
    if (rc != 0) goto done;
    if ((rc = posix_spawn_file_actions_adddup2(&fa, *stdout_fd, STDOUT_FILENO)) != 0 ||
        (rc = posix_spawn_file_actions_adddup2(&fa, *stderr_fd, STDERR_FILENO)) != 0) {
        goto done;
    }
    if (timing_fd && *timing_fd >= 0) {
        if ((rc = posix_spawn_file_actions_adddup2(&fa, *timing_fd, MEL_TIMING_CHILD_FD)) != 0)
            goto done;
    }

    char **use_env = envp ? envp : MEL_ENVIRON;
    int use_tp = 0;
#if defined(RUSAGE_INFO_V6)
    if (is_hetero_cores() && strcmp(argv[0], "/usr/sbin/taskpolicy") != 0 &&
        access("/usr/sbin/taskpolicy", X_OK) == 0) {
        use_tp = 1;
    }
#endif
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
        rc = posix_spawnp(out_pid, argv[0], &fa, &attr, argv, use_env);
    }

done:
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
    (void)killpg(pid, SIGKILL);
    (void)kill(pid, SIGKILL);
    return 0;
}

LEAN_EXPORT lean_obj_res lean_mel_is_executable(b_lean_obj_arg path_str) {
    const char *p = lean_string_cstr(path_str);
    struct stat st;
    uint8_t ok = (p[0] != '\0' && stat(p, &st) == 0 && !S_ISDIR(st.st_mode) && access(p, X_OK) == 0) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(ok));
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

/* Change mode bits on `name` inside `parent_fd` without following symlinks, verifying the target
   matches `want_dir ? S_ISDIR : S_ISREG`. On Linux uses `O_PATH | O_NOFOLLOW` + `/proc/self/fd`. */
static int chmod_entry_nofollow(int parent_fd, const char *name, mode_t add_bits,
                                int want_dir, int *out_enoent) {
    *out_enoent = 0;
#if defined(__APPLE__)
    struct stat st;
    if (fstatat(parent_fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    if (want_dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode)) return -1;
    if (fchmodat(parent_fd, name, (st.st_mode & 07777) | add_bits, AT_SYMLINK_NOFOLLOW) != 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    return 0;
#elif defined(__linux__) && defined(O_PATH)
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
    if (fchmodat(parent_fd, name, (st.st_mode & 07777) | add_bits, 0) != 0) {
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
    struct stat st;
    if (fstatat(parent_fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        if (errno == ENOENT) *out_enoent = 1;
        return -1;
    }
    if (!S_ISDIR(st.st_mode)) return -1;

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

/* Validate that `rel` is a non-empty relative path with no leading/trailing `/`, no `//`,
   and no `.` or `..` components. */
static int validate_rel_path(const char *rel) {
    if (rel[0] == '\0' || rel[0] == '/') return 0;
    const char *p = rel;
    for (;;) {
        const char *slash = strchr(p, '/');
        size_t len = slash ? (size_t)(slash - p) : strlen(p);
        if (len == 0 || (len == 1 && p[0] == '.') || (len == 2 && p[0] == '.' && p[1] == '.')) {
            return 0;
        }
        if (!slash) return 1;
        p = slash + 1;
    }
}

/* Safely unlink a symlink at `rel_path` under `wt_root`, traversing every intermediate directory
   with `O_DIRECTORY | O_NOFOLLOW` so a swapped parent symlink can never escape `wt_root`. */
LEAN_EXPORT lean_obj_res lean_mel_unlink_symlink_safe(
    b_lean_obj_arg wt_root_str,
    b_lean_obj_arg rel_path_str
) {
    const char *wt_root = NULL;
    const char *rel = NULL;
    size_t wt_len = 0, rel_len = 0;
    if (!lean_cstr_no_nul(wt_root_str, &wt_root, &wt_len) ||
        !lean_cstr_no_nul(rel_path_str, &rel, &rel_len)) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    /* Reject trailing `/` on `wt_root` (when len > 1) because POSIX dereferences symlinks before `/`. */
    if (wt_len == 0 || (wt_len > 1 && wt_root[wt_len - 1] == '/') || !validate_rel_path(rel)) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    int enoent = 0;
    int dirfd = open_dir_nofollow_writable(AT_FDCWD, wt_root, &enoent);
    if (dirfd < 0) {
        return lean_io_result_mk_ok(lean_box(enoent ? 1 : 0));
    }

    const char *p = rel;
    uint8_t ok = 0;
    for (;;) {
        const char *slash = strchr(p, '/');
        size_t len = slash ? (size_t)(slash - p) : strlen(p);
        char *comp = (char *)malloc(len + 1);
        if (!comp) {
            close(dirfd);
            return lean_io_result_mk_ok(lean_box(0));
        }
        memcpy(comp, p, len);
        comp[len] = '\0';

        if (slash) {
            int next_enoent = 0;
            int nextfd = open_dir_nofollow_writable(dirfd, comp, &next_enoent);
            free(comp);
            close(dirfd);
            if (nextfd < 0) {
                return lean_io_result_mk_ok(lean_box(next_enoent ? 1 : 0));
            }
            dirfd = nextfd;
            p = slash + 1;
        } else {
            struct stat st;
            if (fstatat(dirfd, comp, &st, AT_SYMLINK_NOFOLLOW) != 0) {
                ok = (errno == ENOENT) ? 1 : 0;
            } else if (S_ISLNK(st.st_mode)) {
                ok = (unlinkat(dirfd, comp, 0) == 0 || errno == ENOENT) ? 1 : 0;
            } else {
                ok = 0;
            }
            free(comp);
            close(dirfd);
            return lean_io_result_mk_ok(lean_box(ok));
        }
    }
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
    unsigned long long ns_u = (unsigned long long)mono_ns();
    char n1[96], n2[96];
    (void)snprintf(n1, sizeof(n1), ".mel_cow_src_%llu_%llu", pid_u, ns_u);
    (void)snprintf(n2, sizeof(n2), ".mel_cow_dst_%llu_%llu", pid_u, ns_u);
    int fd1 = openat(dfd, n1, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd1 < 0) {
        close(dfd);
        return lean_io_result_mk_ok(lean_box(0));
    }
    int fd2 = openat(dfd, n2, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd2 < 0) {
        close(fd1);
        (void)unlinkat(dfd, n1, 0);
        close(dfd);
        return lean_io_result_mk_ok(lean_box(0));
    }
    const char byte = 'x';
    ssize_t w = write(fd1, &byte, 1);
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

/* Return POSIX permission bits (`st_mode & 07777`) via `lstat` (or `0xFFFFFFFF` on error). */
LEAN_EXPORT lean_obj_res lean_mel_lstat_mode(b_lean_obj_arg path_str) {
    const char *p = NULL;
    size_t len = 0;
    if (!lean_cstr_no_nul(path_str, &p, &len) || len == 0) {
        return lean_io_result_mk_ok(lean_box_uint32(0xFFFFFFFFu));
    }
    struct stat st;
    if (lstat(p, &st) != 0) {
        return lean_io_result_mk_ok(lean_box_uint32(0xFFFFFFFFu));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(st.st_mode & 07777)));
}

/* Build a new envp array in the parent (async-signal-safe before fork) merging `environ` with
   `"KEY=VAL"` overrides and bare `"KEY"` unsets from `env_arr`, plus an optional final `extra_env`
   entry (`"KEY=VAL"` or bare `"KEY"` unset) that always takes highest precedence.
   Caller frees the returned pointer array. */
static char **build_child_envp(b_lean_obj_arg env_arr, const char *extra_env, int *out_err) {
    *out_err = 0;
    size_t n_ov = lean_array_size(env_arr);
    if (n_ov == 0 && !extra_env) return NULL;

    size_t extra_klen = 0;
    const char *extra_eq = NULL;
    if (extra_env) {
        extra_eq = strchr(extra_env, '=');
        extra_klen = extra_eq ? (size_t)(extra_eq - extra_env) : strlen(extra_env);
    }

    char **cur_env = MEL_ENVIRON;
    size_t n_base = 0;
    if (cur_env) {
        while (cur_env[n_base] != NULL) n_base++;
    }
    char **envp = (char **)calloc(n_base + n_ov + (extra_env ? 1 : 0) + 1, sizeof(char *));
    if (!envp) { *out_err = ENOMEM; return NULL; }

    size_t out = 0;
    for (size_t i = 0; i < n_base; i++) {
        char *entry = cur_env[i];
        const char *eq = strchr(entry, '=');
        size_t klen = eq ? (size_t)(eq - entry) : strlen(entry);
        int overridden = 0;
        if (extra_klen > 0 && extra_klen == klen && memcmp(entry, extra_env, klen) == 0) {
            overridden = 1;
        }
        for (size_t j = 0; !overridden && j < n_ov; j++) {
            const char *ov = lean_string_cstr(lean_array_get_core(env_arr, j));
            const char *oeq = strchr(ov, '=');
            size_t oklen = oeq ? (size_t)(oeq - ov) : strlen(ov);
            if (oklen == 0) continue;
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
        if (!oeq || oeq == ov) continue; /* bare "KEY" unsets only */
        size_t oklen = (size_t)(oeq - ov);
        if (extra_klen > 0 && extra_klen == oklen && memcmp(ov, extra_env, oklen) == 0) {
            continue;
        }
        /* Keep only if no later set or unset entry targets the same key. */
        int dup_later = 0;
        for (size_t k = j + 1; k < n_ov; k++) {
            const char *ov2 = lean_string_cstr(lean_array_get_core(env_arr, k));
            const char *oeq2 = strchr(ov2, '=');
            size_t oklen2 = oeq2 ? (size_t)(oeq2 - ov2) : strlen(ov2);
            if (oklen2 == 0) continue;
            if (oklen2 == oklen && memcmp(ov, ov2, oklen) == 0) {
                dup_later = 1;
                break;
            }
        }
        if (!dup_later) envp[out++] = (char *)ov;
    }
    if (extra_env && extra_eq && extra_klen > 0) {
        envp[out++] = (char *)extra_env;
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
    char **argv = (char **)calloc(argc + 1, sizeof(char *));
    if (!argv) { ints[2] = ENOMEM; return mk_wire(ints, nats, &ob, &eb); }
    for (size_t i = 0; i < argc; i++) argv[i] = (char *)lean_string_cstr(lean_array_get_core(argv_arr, i));

    const char *timing_env = NULL;
    if (enable_timing) {
        timing_env = MEL_TIMING_ENV_VAL;
    } else if (getenv("MEL_TIMING_FD") != NULL || lean_array_size(env_arr) > 0) {
        /* Never leak an inherited or user-spoofed MEL_TIMING_FD when timing pipe is disabled. */
        timing_env = "MEL_TIMING_FD";
    }
    int env_err = 0;
    char **child_envp = build_child_envp(env_arr, timing_env, &env_err);
    if (env_err != 0) {
        ints[2] = env_err;
        free(argv);
        return mk_wire(ints, nats, &ob, &eb);
    }
    const char *cwd = lean_string_cstr(cwd_str);
    if (cwd[0] == '\0') cwd = NULL;
    const char *out_path = lean_string_cstr(out_path_str);
    if (out_path[0] == '\0') out_path = NULL;

    int out_p[2] = {-1,-1}, err_p[2] = {-1,-1}, exec_p[2] = {-1,-1}, ctl_p[2] = {-1,-1};
    int out_fd = -1;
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
    int sp_rc = darwin_spawn_child(argv, argc, cwd, child_envp, NULL, target_out_ptr, &err_p[1], ctl_w_ptr, &pid);
    free(argv);
    free(child_envp);
    if (out_fd >= 0) { close(out_fd); out_fd = -1; }
    if (out_p[1] >= 0) { close(out_p[1]); out_p[1] = -1; }
    if (err_p[1] >= 0) { close(err_p[1]); err_p[1] = -1; }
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
        int min_fd = enable_timing ? (MEL_TIMING_CHILD_FD + 1) : 3;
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

    if (out_p[0] >= 0) (void)fcntl(out_p[0], F_SETFL, fcntl(out_p[0], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(err_p[0], F_SETFL, fcntl(err_p[0], F_GETFL, 0) | O_NONBLOCK);
    if (ctl_p[0] >= 0) (void)fcntl(ctl_p[0], F_SETFL, fcntl(ctl_p[0], F_GETFL, 0) | O_NONBLOCK);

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
            if (kr < 0 && i == 0 && errno == ESRCH) {
                exited = 1; end_ns = mono_ns();
                break;
            }
        }
    }
    while (!exited) {
        if (handle_timeout(pid, start_ns, timeout_ms, &ints[1], &exited, &end_ns)) break;
        if (kq >= 0) {
            struct kevent fired[8];
            struct timespec ts = {0, 10000000};
            int nev = kevent(kq, NULL, 0, fired, 8, &ts);
            /* Process timing control events first so stdout bursts do not delay READY/DONE timestamps. */
            for (int i = 0; i < nev; i++) {
                if (ctl_open && fired[i].filter == EVFILT_READ && (int)fired[i].ident == ctl_p[0]) {
                    drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
                    if (!ctl_open) { struct kevent d; EV_SET(&d, (uintptr_t)ctl_p[0], EVFILT_READ, EV_DELETE, 0, 0, NULL); (void)kevent(kq, &d, 1, NULL, 0, NULL); }
                }
            }
            for (int i = 0; i < nev; i++) {
                if (fired[i].filter == EVFILT_PROC) { exited = 1; end_ns = mono_ns(); }
                else if (out_open && (int)fired[i].ident == out_p[0]) {
                    drain_nb(out_p[0], &ob, &out_open);
                    if (!out_open) { struct kevent d; EV_SET(&d, (uintptr_t)out_p[0], EVFILT_READ, EV_DELETE, 0, 0, NULL); (void)kevent(kq, &d, 1, NULL, 0, NULL); }
                } else if (err_open && (int)fired[i].ident == err_p[0]) {
                    drain_nb(err_p[0], &eb, &err_open);
                    if (!err_open) { struct kevent d; EV_SET(&d, (uintptr_t)err_p[0], EVFILT_READ, EV_DELETE, 0, 0, NULL); (void)kevent(kq, &d, 1, NULL, 0, NULL); }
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
            int poll_ms = (pidfd >= 0) ? 100 : 10;
            if (pidfd >= 0 && timeout_ms > 0 && !ints[1]) {
                uint64_t now = mono_ns();
                uint64_t elapsed_ms = (now >= start_ns) ? ((now - start_ns) / 1000000ull) : 0;
                if (elapsed_ms >= timeout_ms) poll_ms = 0;
                else {
                    uint64_t rem = timeout_ms - elapsed_ms;
                    if (rem < (uint64_t)poll_ms) poll_ms = (int)rem;
                }
            }
            if (poll(pfds, (nfds_t)nfds, poll_ms) > 0) {
                /* Process timing control events first so stdout bursts do not delay READY/DONE timestamps. */
                drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
                if (pidfd_idx >= 0 && pfds[pidfd_idx].revents != 0) {
                    if (!check_exited(pid, &exited, &end_ns)) {
                        close(pidfd); pidfd = -1;
                    }
                }
                drain_nb(out_p[0], &ob, &out_open);
                drain_nb(err_p[0], &eb, &err_open);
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
#if defined(RUSAGE_INFO_V6)
    struct rusage_info_v6 ri6; memset(&ri6, 0, sizeof(ri6));
    if (proc_pid_rusage(pid, RUSAGE_INFO_V6, (rusage_info_t *)&ri6) == 0) {
        nats[1] = mach_to_ns(ri6.ri_user_time + ri6.ri_child_user_time);
        nats[2] = mach_to_ns(ri6.ri_system_time + ri6.ri_child_system_time);
        nats[3] = ri6.ri_lifetime_max_phys_footprint;
        if (ints[2] == 0) {
            nats[6] = ri6.ri_instructions;
            nats[7] = ri6.ri_cycles;
            if (is_hetero_cores()) {
                ints[6] = 1;
                nats[8] = ri6.ri_pinstructions;
                nats[9] = ri6.ri_pcycles;
            }
        }
    } else
#endif
    {
        struct rusage_info_v4 ri; memset(&ri, 0, sizeof(ri));
        if (proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&ri) == 0) {
            nats[1] = mach_to_ns(ri.ri_user_time + ri.ri_child_user_time);
            nats[2] = mach_to_ns(ri.ri_system_time + ri.ri_child_system_time);
            nats[3] = ri.ri_lifetime_max_phys_footprint;
            if (ints[2] == 0) {
                nats[6] = ri.ri_instructions;
                nats[7] = ri.ri_cycles;
            }
        }
    }
#endif

    /* Kill any detached grandchildren still in the child's process group before reaping `pid`
       (while `pid` is still a zombie so its pgid cannot be recycled). */
    (void)kill(-pid, SIGKILL);
    if (ints[1]) (void)kill(pid, SIGKILL);

    int st = 0; struct rusage ru; memset(&ru, 0, sizeof(ru));
    pid_t wr;
    do { wr = wait4(pid, &st, 0, &ru); } while (wr < 0 && errno == EINTR);
    /* Bounded final flush of bytes already buffered in the kernel pipes after the process group is gone. */
    size_t final_cap = ints[1] ? MAX_IO_DRAIN_PER_CALL : (MAX_CAPTURE_BYTES + MAX_IO_DRAIN_PER_CALL);
    drain_nb_cap(out_p[0], &ob, &out_open, final_cap);
    drain_nb_cap(err_p[0], &eb, &err_open, final_cap);
    if (nats[1] == 0) nats[1] = (uint64_t)ru.ru_utime.tv_sec * 1000000000ull + (uint64_t)ru.ru_utime.tv_usec * 1000ull;
    if (nats[2] == 0) nats[2] = (uint64_t)ru.ru_stime.tv_sec * 1000000000ull + (uint64_t)ru.ru_stime.tv_usec * 1000ull;
    if (nats[3] == 0) {
#if defined(__APPLE__)
        nats[3] = (uint64_t)ru.ru_maxrss;
#else
        nats[3] = (uint64_t)ru.ru_maxrss * 1024ull;
#endif
    }
    if (ints[2] == 0) {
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
    if (exec_p[0] >= 0) close(exec_p[0]);
    if (exec_p[1] >= 0) close(exec_p[1]);
    if (ctl_p[0] >= 0) close(ctl_p[0]);
    if (ctl_p[1] >= 0) close(ctl_p[1]);
    return mk_wire(ints, nats, &ob, &eb);
}

LEAN_EXPORT lean_obj_res lean_mel_getpid(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)getpid()));
}

LEAN_EXPORT lean_obj_res lean_mel_stderr_isatty(void) {
    return lean_io_result_mk_ok(lean_box(isatty(STDERR_FILENO) ? 1 : 0));
}

/* Query live child rusage telemetry
   `[peakMemBytes, instructions, cycles, pCoreInstructions, pCoreCycles, hasPCore]` on macOS
   for persistent worker processes (returns zeros on non-Apple or inaccessible PIDs). */
LEAN_EXPORT lean_obj_res lean_mel_pid_rusage(uint32_t pid) {
    uint64_t out[6] = {0, 0, 0, 0, 0, 0};
#if defined(__APPLE__)
    if (pid > 0 && pid <= (uint32_t)INT32_MAX) {
        int got_v6 = 0;
#ifdef RUSAGE_INFO_V6
        struct rusage_info_v6 ri6;
        memset(&ri6, 0, sizeof(ri6));
        if (proc_pid_rusage((int)pid, RUSAGE_INFO_V6, (rusage_info_t *)&ri6) == 0) {
            out[0] = ri6.ri_lifetime_max_phys_footprint;
            out[1] = ri6.ri_instructions;
            out[2] = ri6.ri_cycles;
            if (is_hetero_cores()) {
                out[3] = ri6.ri_pinstructions;
                out[4] = ri6.ri_pcycles;
                out[5] = 1;
            }
            got_v6 = 1;
        }
#endif
        if (!got_v6) {
            struct rusage_info_v4 ri4;
            memset(&ri4, 0, sizeof(ri4));
            if (proc_pid_rusage((int)pid, RUSAGE_INFO_V4, (rusage_info_t *)&ri4) == 0) {
                out[0] = ri4.ri_lifetime_max_phys_footprint;
                out[1] = ri4.ri_instructions;
                out[2] = ri4.ri_cycles;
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

/* ============================================================================
   Parent-timeout-enforced session-isolated worker process handle for {py_suite}
   ============================================================================ */

#define WORKER_MAX_STDERR (64u * 1024u)

typedef struct {
    pid_t pid;
    int in_fd;
    int out_fd;
    int err_fd;
    int reaped;
    int exit_code;
    buf_t out_buf;
    char *err_ring;
    size_t err_pos;
    size_t err_len;
    int err_wrapped;
} mel_worker_t;

static lean_external_class *g_worker_class = NULL;
static pthread_once_t g_worker_class_once = PTHREAD_ONCE_INIT;

#define WORKER_MAX_DRAIN_PER_CALL (64 * 1024)

/* Retain the most recent WORKER_MAX_STDERR bytes of stderr in a circular ring buffer so a
   Python crash traceback at the tail is never lost behind >64 KiB of earlier warnings. */
static void worker_err_append(mel_worker_t *w, const char *src, size_t n) {
    if (n == 0) return;
    if (!w->err_ring) {
        w->err_ring = (char *)malloc(WORKER_MAX_STDERR);
        if (!w->err_ring) return;
    }
    if (n >= WORKER_MAX_STDERR) {
        memcpy(w->err_ring, src + (n - WORKER_MAX_STDERR), WORKER_MAX_STDERR);
        w->err_pos = 0;
        w->err_len = WORKER_MAX_STDERR;
        w->err_wrapped = 1;
        return;
    }
    size_t first = WORKER_MAX_STDERR - w->err_pos;
    if (first > n) first = n;
    memcpy(w->err_ring + w->err_pos, src, first);
    if (n > first) {
        memcpy(w->err_ring, src + first, n - first);
    }
    w->err_pos = (w->err_pos + n) % WORKER_MAX_STDERR;
    if (w->err_len + n >= WORKER_MAX_STDERR) {
        w->err_len = WORKER_MAX_STDERR;
        w->err_wrapped = 1;
    } else {
        w->err_len += n;
    }
}

static lean_object *worker_err_to_byte_array(const mel_worker_t *w) {
    if (!w || !w->err_ring || w->err_len == 0) return mk_byte_array(NULL, 0);
    lean_object *ba = lean_alloc_sarray(1, w->err_len, w->err_len);
    uint8_t *dst = lean_sarray_cptr(ba);
    if (!w->err_wrapped) {
        memcpy(dst, w->err_ring, w->err_len);
    } else {
        size_t tail = WORKER_MAX_STDERR - w->err_pos;
        memcpy(dst, w->err_ring + w->err_pos, tail);
        if (w->err_pos > 0) memcpy(dst + tail, w->err_ring, w->err_pos);
    }
    return ba;
}

static void worker_drain_err_cap(mel_worker_t *w, size_t max_bytes) {
    if (w->err_fd < 0) return;
    char tmp[4096];
    size_t drained = 0;
    while (drained < max_bytes) {
        size_t want = max_bytes - drained;
        if (want > sizeof(tmp)) want = sizeof(tmp);
        ssize_t r = read(w->err_fd, tmp, want);
        if (r > 0) {
            drained += (size_t)r;
            worker_err_append(w, tmp, (size_t)r);
        } else if (r == 0) {
            close(w->err_fd);
            w->err_fd = -1;
            return;
        } else if (errno == EINTR) {
            continue;
        } else {
            if (errno != EAGAIN && errno != EWOULDBLOCK) {
                close(w->err_fd);
                w->err_fd = -1;
            }
            return;
        }
    }
}

static void worker_drain_err(mel_worker_t *w) {
    worker_drain_err_cap(w, WORKER_MAX_DRAIN_PER_CALL);
}

static void worker_reap(mel_worker_t *w, uint64_t grace_ms) {
    if (w->in_fd >= 0) { close(w->in_fd); w->in_fd = -1; }
    /* Close stdout read end before the grace loop so a worker writing to a full stdout pipe
       receives EPIPE/SIGPIPE promptly instead of stalling for the full grace_ms. */
    if (w->out_fd >= 0) { close(w->out_fd); w->out_fd = -1; }
    if (!w->reaped && w->pid > 0) {
        int exited = 0;
        if (grace_ms > 0) {
            uint64_t start = mono_ns();
            for (;;) {
                worker_drain_err(w);
                siginfo_t si;
                memset(&si, 0, sizeof(si));
                int wr = waitid(P_PID, (id_t)w->pid, &si, WEXITED | WNOWAIT | WNOHANG);
                if ((wr == 0 && si.si_pid == w->pid) || (wr < 0 && errno != EINTR)) {
                    exited = 1;
                    break;
                }
                uint64_t now = mono_ns();
                uint64_t elapsed_ms = (now >= start) ? ((now - start) / 1000000ull) : 0;
                if (elapsed_ms >= grace_ms) break;
                uint64_t rem = grace_ms - elapsed_ms;
                int pms = rem < 10 ? (int)rem : 10;
                if (w->err_fd >= 0) {
                    struct pollfd pfd;
                    pfd.fd = w->err_fd;
                    pfd.events = POLLIN;
                    pfd.revents = 0;
                    (void)poll(&pfd, 1, pms);
                } else {
                    struct timespec sl;
                    sl.tv_sec = 0;
                    sl.tv_nsec = (long)pms * 1000000L;
                    nanosleep(&sl, NULL);
                }
            }
        }
        /* Always sweep the child's entire session/process group BEFORE waitpid() reaps `w->pid`
           so orphaned grandchildren cannot leak or hold stderr open, and pgid cannot be recycled. */
        (void)kill(-w->pid, SIGKILL);
        if (!exited) (void)kill(w->pid, SIGKILL);
        int st = 0;
        pid_t wp;
        do { wp = waitpid(w->pid, &st, 0); } while (wp < 0 && errno == EINTR);
        if (wp < 0) w->exit_code = -1;
        else w->exit_code = WIFEXITED(st) ? WEXITSTATUS(st) : (WIFSIGNALED(st) ? -WTERMSIG(st) : -1);
        w->reaped = 1;
    }
    worker_drain_err_cap(w, WORKER_MAX_STDERR * 2u);
    if (w->out_fd >= 0) { close(w->out_fd); w->out_fd = -1; }
    if (w->err_fd >= 0) { close(w->err_fd); w->err_fd = -1; }
}

static void worker_finalize(void *ptr) {
    mel_worker_t *w = (mel_worker_t *)ptr;
    if (!w) return;
    worker_reap(w, 0);
    free(w->out_buf.data);
    free(w->err_ring);
    free(w);
}

static void worker_foreach(void *ptr, b_lean_obj_arg fn) {
    (void)ptr;
    (void)fn;
}

static void init_worker_class(void) {
    g_worker_class = lean_register_external_class(worker_finalize, worker_foreach);
}

static lean_obj_res worker_io_err(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

LEAN_EXPORT lean_obj_res lean_mel_worker_spawn(
    b_lean_obj_arg argv_arr,
    b_lean_obj_arg cwd_str,
    b_lean_obj_arg env_arr
) {
    ensure_parent_runtime();
    (void)pthread_once(&g_worker_class_once, init_worker_class);

    size_t argc = lean_array_size(argv_arr);
    if (argc == 0) return worker_io_err("worker argv must be non-empty");
    char **argv = (char **)calloc(argc + 1, sizeof(char *));
    if (!argv) return worker_io_err("out of memory allocating worker argv");
    for (size_t i = 0; i < argc; i++) {
        argv[i] = (char *)lean_string_cstr(lean_array_get_core(argv_arr, i));
    }
    int env_err = 0;
    char **child_envp = build_child_envp(env_arr, "MEL_TIMING_FD", &env_err);
    if (env_err != 0) {
        free(argv);
        return worker_io_err("failed to build worker environment");
    }
    const char *cwd = lean_string_cstr(cwd_str);
    if (cwd[0] == '\0') cwd = NULL;

    int in_p[2] = {-1,-1}, out_p[2] = {-1,-1}, err_p[2] = {-1,-1}, exec_p[2] = {-1,-1};
    if (make_pipe_cloexec(in_p) || make_pipe_cloexec(out_p) || make_pipe_cloexec(err_p)) {
        int e = errno;
        free(argv); free(child_envp);
        for (int i = 0; i < 2; i++) {
            if (in_p[i] >= 0) close(in_p[i]);
            if (out_p[i] >= 0) close(out_p[i]);
            if (err_p[i] >= 0) close(err_p[i]);
        }
        char msg[160];
        snprintf(msg, sizeof(msg), "worker pipe failed: %s", strerror(e));
        return worker_io_err(msg);
    }

    pid_t pid = -1;
#if defined(__APPLE__)
    (void)exec_p;
    int sp_rc = darwin_spawn_child(argv, argc, cwd, child_envp, &in_p[0], &out_p[1], &err_p[1], NULL, &pid);
    free(argv);
    free(child_envp);
    close(in_p[0]);
    close(out_p[1]);
    close(err_p[1]);
    if (sp_rc != 0) {
        close(in_p[1]); close(out_p[0]); close(err_p[0]);
        char msg[200];
        snprintf(msg, sizeof(msg), "worker exec failed (errno=%d): %s", sp_rc, strerror(sp_rc));
        return worker_io_err(msg);
    }
#else
    if (make_pipe_cloexec(exec_p)) {
        int e = errno;
        free(argv); free(child_envp);
        for (int i = 0; i < 2; i++) {
            if (in_p[i] >= 0) close(in_p[i]);
            if (out_p[i] >= 0) close(out_p[i]);
            if (err_p[i] >= 0) close(err_p[i]);
            if (exec_p[i] >= 0) close(exec_p[i]);
        }
        char msg[160];
        snprintf(msg, sizeof(msg), "worker pipe failed: %s", strerror(e));
        return worker_io_err(msg);
    }

    pid = fork();
    if (pid < 0) {
        int e = errno;
        free(argv); free(child_envp);
        for (int i = 0; i < 2; i++) {
            close(in_p[i]); close(out_p[i]); close(err_p[i]); close(exec_p[i]);
        }
        char msg[160];
        snprintf(msg, sizeof(msg), "worker fork failed: %s", strerror(e));
        return worker_io_err(msg);
    }

    if (pid == 0) {
        (void)signal(SIGPIPE, SIG_DFL);
        (void)setsid();
        if (cwd && chdir(cwd) != 0) write_errno_and_exit(exec_p[1], errno);
        if (child_envp) MEL_ENVIRON = child_envp;
        if (ensure_fd_ge(&in_p[0], 3) || ensure_fd_ge(&out_p[1], 3) ||
            ensure_fd_ge(&err_p[1], 3) || ensure_fd_ge(&exec_p[1], 3))
            write_errno_and_exit(exec_p[1], errno);
        int d;
        do { d = dup2(in_p[0], STDIN_FILENO); } while (d < 0 && errno == EINTR);
        if (d < 0) write_errno_and_exit(exec_p[1], errno);
        do { d = dup2(out_p[1], STDOUT_FILENO); } while (d < 0 && errno == EINTR);
        if (d < 0) write_errno_and_exit(exec_p[1], errno);
        do { d = dup2(err_p[1], STDERR_FILENO); } while (d < 0 && errno == EINTR);
        if (d < 0) write_errno_and_exit(exec_p[1], errno);
        execvp(argv[0], argv);
        write_errno_and_exit(exec_p[1], errno);
    }

    free(argv);
    free(child_envp);
    close(in_p[0]);
    close(out_p[1]);
    close(err_p[1]);
    close(exec_p[1]);

    int child_err = 0;
    size_t err_got = 0;
    while (err_got < sizeof(child_err)) {
        ssize_t er = read(exec_p[0], ((char *)&child_err) + err_got, sizeof(child_err) - err_got);
        if (er > 0) err_got += (size_t)er;
        else if (er == 0) break;
        else if (errno != EINTR) break;
    }
    close(exec_p[0]);

    if (err_got == sizeof(child_err)) {
        close(in_p[1]); close(out_p[0]); close(err_p[0]);
        int st = 0;
        pid_t wp;
        do { wp = waitpid(pid, &st, 0); } while (wp < 0 && errno == EINTR);
        (void)wp;
        char msg[200];
        snprintf(msg, sizeof(msg), "worker exec failed (errno=%d): %s", child_err, strerror(child_err));
        return worker_io_err(msg);
    }
#endif

    (void)fcntl(in_p[1], F_SETFL, fcntl(in_p[1], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(out_p[0], F_SETFL, fcntl(out_p[0], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(err_p[0], F_SETFL, fcntl(err_p[0], F_GETFL, 0) | O_NONBLOCK);

    mel_worker_t *w = (mel_worker_t *)calloc(1, sizeof(mel_worker_t));
    if (!w) {
        close(in_p[1]); close(out_p[0]); close(err_p[0]);
        (void)kill(-pid, SIGKILL);
        (void)kill(pid, SIGKILL);
        int st = 0;
        while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
        return worker_io_err("out of memory allocating worker handle");
    }
    w->pid = pid;
    w->in_fd = in_p[1];
    w->out_fd = out_p[0];
    w->err_fd = err_p[0];
    w->reaped = 0;
    w->exit_code = -1;
    return lean_io_result_mk_ok(lean_alloc_external(g_worker_class, w));
}

LEAN_EXPORT lean_obj_res lean_mel_worker_pid(b_lean_obj_arg handle) {
    mel_worker_t *w = (mel_worker_t *)lean_get_external_data(handle);
    uint32_t p = (!w || w->reaped || w->pid <= 0) ? 0u : (uint32_t)w->pid;
    return lean_io_result_mk_ok(lean_box_uint32(p));
}

LEAN_EXPORT lean_obj_res lean_mel_worker_write_line(
    b_lean_obj_arg handle,
    b_lean_obj_arg line_str,
    uint64_t timeout_ms
) {
    mel_worker_t *w = (mel_worker_t *)lean_get_external_data(handle);
    if (!w || w->reaped || w->in_fd < 0) return lean_io_result_mk_ok(lean_box(0));

    const char *src = lean_string_cstr(line_str);
    size_t slen = lean_string_size(line_str);
    if (slen > 0 && src[slen - 1] == '\0') slen--;
    size_t total = slen + 1; /* include trailing '\n' */
    size_t sent = 0;
    uint64_t start = mono_ns();
    const char nl = '\n';

    while (sent < total) {
        const char *chunk = (sent < slen) ? (src + sent) : &nl;
        size_t clen = (sent < slen) ? (slen - sent) : 1;
        ssize_t wr = write(w->in_fd, chunk, clen);
        if (wr > 0) {
            sent += (size_t)wr;
            continue;
        }
        if (wr < 0 && errno == EINTR) continue;
        if (wr < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            worker_drain_err(w);
            int pms = 50;
            if (timeout_ms > 0) {
                uint64_t now = mono_ns();
                uint64_t el = (now >= start) ? ((now - start) / 1000000ull) : 0;
                if (el >= timeout_ms) return lean_io_result_mk_ok(lean_box(0));
                uint64_t rem = timeout_ms - el;
                if (rem < (uint64_t)pms) pms = (int)rem;
            }
            struct pollfd pfds[2];
            int nfds = 0;
            pfds[nfds].fd = w->in_fd; pfds[nfds].events = POLLOUT; pfds[nfds].revents = 0; nfds++;
            if (w->err_fd >= 0) {
                pfds[nfds].fd = w->err_fd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++;
            }
            (void)poll(pfds, (nfds_t)nfds, pms);
            worker_drain_err(w);
            continue;
        }
        return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_ok(lean_box(1));
}

static lean_obj_res mk_read_line_res(uint32_t status, const char *data, size_t len) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32(status));
    lean_ctor_set(pair, 1, mk_byte_array(data, len));
    return lean_io_result_mk_ok(pair);
}

/* Line-framed stdout buffer allows 4 KiB read headroom above MAX_CAPTURE_BYTES so a valid
   line <= MAX_CAPTURE_BYTES never loses bytes belonging to the subsequent line in the same read(). */
#define WORKER_OUT_HARD_CAP (MAX_CAPTURE_BYTES + 4096)

static void worker_out_append(buf_t *b, const char *src, size_t n) {
    if (n == 0 || b->truncated) return;
    if (b->len >= WORKER_OUT_HARD_CAP) { b->truncated = 1; return; }
    size_t avail = WORKER_OUT_HARD_CAP - b->len;
    if (n > avail) { n = avail; b->truncated = 1; }
    size_t need = b->len + n + 1;
    if (need > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 4096;
        while (ncap < need) ncap *= 2;
        if (ncap > WORKER_OUT_HARD_CAP + 1) ncap = WORKER_OUT_HARD_CAP + 1;
        char *p = (char *)realloc(b->data, ncap);
        if (!p) { b->truncated = 1; return; }
        b->data = p;
        b->cap = ncap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    b->data[b->len] = '\0';
}

/* Status codes: 0 = line read, 1 = EOF, 2 = timeout, 3 = line exceeded MAX_CAPTURE_BYTES. */
LEAN_EXPORT lean_obj_res lean_mel_worker_read_line(
    b_lean_obj_arg handle,
    uint64_t timeout_ms
) {
    mel_worker_t *w = (mel_worker_t *)lean_get_external_data(handle);
    if (!w) return mk_read_line_res(1u, NULL, 0);
    uint64_t start = mono_ns();

    for (;;) {
        if (w->out_buf.len > 0) {
            char *nl = (char *)memchr(w->out_buf.data, '\n', w->out_buf.len);
            if (nl) {
                size_t line_len = (size_t)(nl - w->out_buf.data);
                size_t rest = w->out_buf.len - (line_len + 1);
                if (line_len > MAX_CAPTURE_BYTES) {
                    if (rest > 0) memmove(w->out_buf.data, nl + 1, rest);
                    w->out_buf.len = rest;
                    w->out_buf.truncated = 0;
                    if (w->out_buf.data) w->out_buf.data[rest] = '\0';
                    return mk_read_line_res(3u, NULL, 0);
                }
                size_t trim_len = line_len;
                while (trim_len > 0 && w->out_buf.data[trim_len - 1] == '\r') trim_len--;
                lean_obj_res res = mk_read_line_res(0u, w->out_buf.data, trim_len);
                if (rest > 0) memmove(w->out_buf.data, nl + 1, rest);
                w->out_buf.len = rest;
                if (w->out_buf.data) w->out_buf.data[rest] = '\0';
                return res;
            }
            if (w->out_buf.len > MAX_CAPTURE_BYTES || w->out_buf.truncated) {
                w->out_buf.len = 0;
                w->out_buf.truncated = 0;
                return mk_read_line_res(3u, NULL, 0);
            }
        } else if (w->out_buf.truncated) {
            w->out_buf.truncated = 0;
            return mk_read_line_res(3u, NULL, 0);
        }
        if (w->out_fd < 0) {
            if (w->out_buf.len > 0) {
                if (w->out_buf.len > MAX_CAPTURE_BYTES) {
                    w->out_buf.len = 0;
                    w->out_buf.truncated = 0;
                    return mk_read_line_res(3u, NULL, 0);
                }
                size_t trim_len = w->out_buf.len;
                while (trim_len > 0 && w->out_buf.data[trim_len - 1] == '\r') trim_len--;
                lean_obj_res res = mk_read_line_res(0u, w->out_buf.data, trim_len);
                w->out_buf.len = 0;
                return res;
            }
            return mk_read_line_res(1u, NULL, 0);
        }
        int pms = 100;
        if (timeout_ms > 0) {
            uint64_t now = mono_ns();
            uint64_t el = (now >= start) ? ((now - start) / 1000000ull) : 0;
            if (el >= timeout_ms) {
                worker_drain_err(w);
                return mk_read_line_res(2u, NULL, 0);
            }
            uint64_t rem = timeout_ms - el;
            if (rem < (uint64_t)pms) pms = (int)rem;
        }
        struct pollfd pfds[2];
        int nfds = 0;
        pfds[nfds].fd = w->out_fd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++;
        if (w->err_fd >= 0) {
            pfds[nfds].fd = w->err_fd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++;
        }
        (void)poll(pfds, (nfds_t)nfds, pms);
        worker_drain_err(w);
        char tmp[4096];
        size_t out_drained = 0;
        while (out_drained < MAX_IO_DRAIN_PER_CALL) {
            size_t want = MAX_IO_DRAIN_PER_CALL - out_drained;
            if (want > sizeof(tmp)) want = sizeof(tmp);
            ssize_t r = read(w->out_fd, tmp, want);
            if (r > 0) {
                out_drained += (size_t)r;
                worker_out_append(&w->out_buf, tmp, (size_t)r);
                if (memchr(tmp, '\n', (size_t)r) || w->out_buf.len > MAX_CAPTURE_BYTES || w->out_buf.truncated) break;
            } else if (r == 0) {
                close(w->out_fd);
                w->out_fd = -1;
                break;
            } else if (errno == EINTR) {
                continue;
            } else {
                if (errno != EAGAIN && errno != EWOULDBLOCK) {
                    close(w->out_fd);
                    w->out_fd = -1;
                }
                break;
            }
        }
    }
}

LEAN_EXPORT lean_obj_res lean_mel_worker_close(
    b_lean_obj_arg handle,
    uint64_t grace_ms
) {
    mel_worker_t *w = (mel_worker_t *)lean_get_external_data(handle);
    if (!w) {
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_int64_to_int(-1));
        lean_ctor_set(pair, 1, mk_byte_array(NULL, 0));
        return lean_io_result_mk_ok(pair);
    }
    worker_reap(w, grace_ms);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_int64_to_int(w->exit_code));
    lean_ctor_set(pair, 1, worker_err_to_byte_array(w));
    return lean_io_result_mk_ok(pair);
}

/* ============================================================================
   Atomic locked file publication & advisory flock handles for Store / uv venvs
   ============================================================================ */

static lean_obj_res mk_atomic_write_res(uint32_t code, const char *msg) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32(code));
    lean_ctor_set(pair, 1, lean_mk_string(msg ? msg : ""));
    return lean_io_result_mk_ok(pair);
}

/* Atomically write `content` to `dir_path/file_name` under an exclusive `flock(dirfd, LOCK_EX)`:
   - Never follows a symlinked `dir_path` or `file_name` and refuses non-regular targets.
   - When `overwrite == 0`, uses atomic kernel-enforced `linkat` + `unlinkat` (returning code 1
     on `EEXIST` so concurrent `--save` runs without `--overwrite` can never clobber each other).
   - Return codes: 0 = ok, 1 = already exists, 2 = non-regular target, 3 = I/O error. */
LEAN_EXPORT lean_obj_res lean_mel_write_file_atomic(
    b_lean_obj_arg dir_str,
    b_lean_obj_arg name_str,
    b_lean_obj_arg content_ba,
    uint8_t overwrite
) {
    const char *dir_path = NULL;
    const char *file_name = NULL;
    size_t dir_len = 0, name_len = 0;
    if (!lean_cstr_no_nul(dir_str, &dir_path, &dir_len) ||
        !lean_cstr_no_nul(name_str, &file_name, &name_len) ||
        dir_len == 0 || name_len == 0 ||
        (dir_len > 1 && dir_path[dir_len - 1] == '/') ||
        strchr(file_name, '/') != NULL ||
        strcmp(file_name, ".") == 0 || strcmp(file_name, "..") == 0) {
        return mk_atomic_write_res(3u, "invalid directory or filename");
    }

    int dirfd = open(dir_path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (dirfd < 0) {
        return mk_atomic_write_res(3u, strerror(errno));
    }
    int fl;
    do { fl = flock(dirfd, LOCK_EX); } while (fl < 0 && errno == EINTR);
    if (fl < 0) {
        int e = errno;
        close(dirfd);
        return mk_atomic_write_res(3u, strerror(e));
    }

    uint32_t code = 0u;
    char errbuf[160] = {0};
    struct stat st;
    if (fstatat(dirfd, file_name, &st, AT_SYMLINK_NOFOLLOW) == 0) {
        if (!S_ISREG(st.st_mode)) {
            code = 2u;
            snprintf(errbuf, sizeof(errbuf), "non-regular target");
            goto unlock;
        }
        if (!overwrite) {
            code = 1u;
            snprintf(errbuf, sizeof(errbuf), "already exists");
            goto unlock;
        }
    } else if (errno != ENOENT) {
        code = 3u;
        snprintf(errbuf, sizeof(errbuf), "%s", strerror(errno));
        goto unlock;
    }

    char tmp_name[256];
    int tfd = -1;
    unsigned long long pid_u = (unsigned long long)getpid();
    for (unsigned attempt = 0; attempt < 32; attempt++) {
        unsigned long long ns_u = (unsigned long long)mono_ns();
        int n = snprintf(tmp_name, sizeof(tmp_name), ".%s.%llu.%llu.%u.tmp",
                         file_name, pid_u, ns_u, attempt);
        if (n < 0 || (size_t)n >= sizeof(tmp_name)) {
            (void)snprintf(tmp_name, sizeof(tmp_name), ".mel.%llu.%llu.%u.tmp",
                           pid_u, ns_u, attempt);
        }
        tfd = openat(dirfd, tmp_name, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0644);
        if (tfd >= 0) break;
        if (errno != EEXIST) {
            code = 3u;
            snprintf(errbuf, sizeof(errbuf), "%s", strerror(errno));
            goto unlock;
        }
    }
    if (tfd < 0) {
        code = 3u;
        snprintf(errbuf, sizeof(errbuf), "failed to allocate unique temp file");
        goto unlock;
    }

    const uint8_t *data = lean_sarray_cptr(content_ba);
    size_t total = lean_sarray_size(content_ba);
    size_t written = 0;
    while (written < total) {
        ssize_t wr = write(tfd, data + written, total - written);
        if (wr > 0) written += (size_t)wr;
        else if (wr < 0 && errno == EINTR) continue;
        else {
            int e = errno;
            close(tfd);
            (void)unlinkat(dirfd, tmp_name, 0);
            code = 3u;
            snprintf(errbuf, sizeof(errbuf), "%s", strerror(e));
            goto unlock;
        }
    }
    if (close(tfd) != 0) {
        int e = errno;
        (void)unlinkat(dirfd, tmp_name, 0);
        code = 3u;
        snprintf(errbuf, sizeof(errbuf), "%s", strerror(e));
        goto unlock;
    }

    if (!overwrite) {
        if (linkat(dirfd, tmp_name, dirfd, file_name, 0) == 0) {
            (void)unlinkat(dirfd, tmp_name, 0);
        } else {
            int le = errno;
            if (le == EEXIST) {
                (void)unlinkat(dirfd, tmp_name, 0);
                code = 1u;
                snprintf(errbuf, sizeof(errbuf), "already exists");
            } else if (le == EPERM || le == ENOTSUP || le == EOPNOTSUPP || le == EXDEV) {
                /* Filesystem disallows hard links: fall back under dirfd flock(LOCK_EX). */
                if (fstatat(dirfd, file_name, &st, AT_SYMLINK_NOFOLLOW) == 0) {
                    (void)unlinkat(dirfd, tmp_name, 0);
                    code = S_ISREG(st.st_mode) ? 1u : 2u;
                    snprintf(errbuf, sizeof(errbuf), "%s", code == 1u ? "already exists" : "non-regular target");
                } else if (errno == ENOENT && renameat(dirfd, tmp_name, dirfd, file_name) == 0) {
                    code = 0u;
                } else {
                    int re = errno;
                    (void)unlinkat(dirfd, tmp_name, 0);
                    code = 3u;
                    snprintf(errbuf, sizeof(errbuf), "%s", strerror(re));
                }
            } else {
                (void)unlinkat(dirfd, tmp_name, 0);
                code = 3u;
                snprintf(errbuf, sizeof(errbuf), "%s", strerror(le));
            }
        }
    } else {
        if (renameat(dirfd, tmp_name, dirfd, file_name) != 0) {
            int re = errno;
            (void)unlinkat(dirfd, tmp_name, 0);
            code = 3u;
            snprintf(errbuf, sizeof(errbuf), "%s", strerror(re));
        }
    }

unlock:
    (void)flock(dirfd, LOCK_UN);
    close(dirfd);
    return mk_atomic_write_res(code, errbuf);
}

typedef struct {
    int fd;
} mel_flock_t;

static lean_external_class *g_flock_class = NULL;
static pthread_once_t g_flock_class_once = PTHREAD_ONCE_INIT;

static void flock_finalize(void *ptr) {
    mel_flock_t *lk = (mel_flock_t *)ptr;
    if (!lk) return;
    if (lk->fd >= 0) {
        (void)flock(lk->fd, LOCK_UN);
        close(lk->fd);
        lk->fd = -1;
    }
    free(lk);
}

static void flock_foreach(void *ptr, b_lean_obj_arg fn) {
    (void)ptr;
    (void)fn;
}

static void init_flock_class(void) {
    g_flock_class = lean_register_external_class(flock_finalize, flock_foreach);
}

LEAN_EXPORT lean_obj_res lean_mel_flock_open(b_lean_obj_arg path_str) {
    (void)pthread_once(&g_flock_class_once, init_flock_class);
    const char *p = NULL;
    size_t len = 0;
    if (!lean_cstr_no_nul(path_str, &p, &len) || len == 0) {
        return worker_io_err("invalid lock file path");
    }
    int fd = open(p, O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC, 0644);
    if (fd < 0) {
        char msg[200];
        snprintf(msg, sizeof(msg), "failed to open lock '%s': %s", p, strerror(errno));
        return worker_io_err(msg);
    }
    int fl;
    do { fl = flock(fd, LOCK_EX); } while (fl < 0 && errno == EINTR);
    if (fl < 0) {
        int e = errno;
        close(fd);
        char msg[200];
        snprintf(msg, sizeof(msg), "failed to lock '%s': %s", p, strerror(e));
        return worker_io_err(msg);
    }
    mel_flock_t *lk = (mel_flock_t *)calloc(1, sizeof(mel_flock_t));
    if (!lk) {
        (void)flock(fd, LOCK_UN);
        close(fd);
        return worker_io_err("out of memory allocating lock handle");
    }
    lk->fd = fd;
    return lean_io_result_mk_ok(lean_alloc_external(g_flock_class, lk));
}

LEAN_EXPORT lean_obj_res lean_mel_flock_close(b_lean_obj_arg handle) {
    mel_flock_t *lk = (mel_flock_t *)lean_get_external_data(handle);
    if (lk && lk->fd >= 0) {
        (void)flock(lk->fd, LOCK_UN);
        close(lk->fd);
        lk->fd = -1;
    }
    return lean_io_result_mk_ok(lean_box(0));
}
