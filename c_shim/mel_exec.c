#if defined(__linux__)
#define _GNU_SOURCE
#elif defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif

#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <crt_externs.h>
#include <libproc.h>
#include <mach/mach_time.h>
#include <sys/event.h>
#define MEL_ENVIRON (*_NSGetEnviron())
#else
extern char **environ;
#define MEL_ENVIRON environ
#endif

#define MAX_CAPTURE_BYTES (4u * 1024u * 1024u)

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
static void init_tb(void) {
    mach_timebase_info(&g_tb);
    if (g_tb.denom == 0) { g_tb.numer = 1; g_tb.denom = 1; }
}
static uint64_t mach_to_ns(uint64_t ticks) {
    (void)pthread_once(&g_tb_once, init_tb);
    return (uint64_t)(((__uint128_t)ticks * g_tb.numer) / g_tb.denom);
}
#endif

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

static int ensure_above_2(int *fd) {
    if (*fd < 0 || *fd > 2) return 0;
    int m = fcntl(*fd, F_DUPFD_CLOEXEC, 3);
    if (m < 0) return -1;
    close(*fd);
    *fd = m;
    return 0;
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

static void drain_nb(int fd, buf_t *b, int *open_flag) {
    if (!*open_flag) return;
    char tmp[4096];
    for (;;) {
        ssize_t r = read(fd, tmp, sizeof(tmp));
        if (r > 0) buf_append(b, tmp, (size_t)r);
        else if (r == 0) { *open_flag = 0; return; }
        else if (errno == EINTR) continue;
        else { if (errno != EAGAIN && errno != EWOULDBLOCK) *open_flag = 0; return; }
    }
}

static lean_object *mk_byte_array(const char *data, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (data && len > 0) memcpy(lean_sarray_cptr(ba), data, len);
    return ba;
}

static lean_obj_res mk_wire(int64_t ints[5], uint64_t nats[4], buf_t *ob, buf_t *eb) {
    lean_object *ia = lean_alloc_array(5, 5);
    for (size_t i = 0; i < 5; i++) lean_array_set_core(ia, i, lean_int64_to_int(ints[i]));
    lean_object *na = lean_alloc_array(4, 4);
    for (size_t i = 0; i < 4; i++) lean_array_set_core(na, i, lean_uint64_to_nat(nats[i]));
    lean_object *wire = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(wire, 0, ia);
    lean_ctor_set(wire, 1, na);
    lean_ctor_set(wire, 2, mk_byte_array(ob->data, ob->len));
    lean_ctor_set(wire, 3, mk_byte_array(eb->data, eb->len));
    free(ob->data); free(eb->data);
    return lean_io_result_mk_ok(wire);
}

static void write_errno_and_exit(int fd, int e) {
    ssize_t r;
    do { r = write(fd, &e, sizeof(e)); } while (r < 0 && errno == EINTR);
    (void)r;
    _exit(127);
}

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

/* Build a new envp array in the parent (async-signal-safe before fork) merging
   `environ` with `"KEY=VAL"` overrides from `env_arr`. Caller frees the returned pointer array. */
static char **build_child_envp(b_lean_obj_arg env_arr, int *out_err) {
    *out_err = 0;
    size_t n_ov = lean_array_size(env_arr);
    if (n_ov == 0) return NULL;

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
            if (!oeq || oeq == ov) continue;
            size_t oklen = (size_t)(oeq - ov);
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
        if (!oeq || oeq == ov) continue;
        size_t oklen = (size_t)(oeq - ov);
        /* Keep the last occurrence if env_arr specifies the same key twice. */
        int dup_later = 0;
        for (size_t k = j + 1; k < n_ov; k++) {
            const char *ov2 = lean_string_cstr(lean_array_get_core(env_arr, k));
            const char *oeq2 = strchr(ov2, '=');
            if (!oeq2 || oeq2 == ov2) continue;
            if ((size_t)(oeq2 - ov2) == oklen && memcmp(ov, ov2, oklen) == 0) {
                dup_later = 1;
                break;
            }
        }
        if (!dup_later) envp[out++] = (char *)ov;
    }
    envp[out] = NULL;
    return envp;
}

LEAN_EXPORT lean_obj_res lean_mel_exec(
    b_lean_obj_arg argv_arr,
    b_lean_obj_arg cwd_str,
    b_lean_obj_arg out_path_str,
    b_lean_obj_arg env_arr,
    uint64_t timeout_ms
) {
    int64_t ints[5] = {-1, 0, 0, 0, 0}; /* exitCode, timedOut, spawnErrno, outTrunc, errTrunc */
    uint64_t nats[4] = {0, 0, 0, 0};    /* wallNs, userNs, sysNs, peakMemBytes */
    buf_t ob = {0}, eb = {0};

    size_t argc = lean_array_size(argv_arr);
    if (argc == 0) { ints[2] = EINVAL; return mk_wire(ints, nats, &ob, &eb); }
    char **argv = (char **)calloc(argc + 1, sizeof(char *));
    if (!argv) { ints[2] = ENOMEM; return mk_wire(ints, nats, &ob, &eb); }
    for (size_t i = 0; i < argc; i++) argv[i] = (char *)lean_string_cstr(lean_array_get_core(argv_arr, i));
    int env_err = 0;
    char **child_envp = build_child_envp(env_arr, &env_err);
    if (env_err != 0) {
        ints[2] = env_err;
        free(argv);
        return mk_wire(ints, nats, &ob, &eb);
    }
    const char *cwd = lean_string_cstr(cwd_str);
    if (cwd[0] == '\0') cwd = NULL;
    const char *out_path = lean_string_cstr(out_path_str);
    if (out_path[0] == '\0') out_path = NULL;

    int out_p[2] = {-1,-1}, err_p[2] = {-1,-1}, exec_p[2] = {-1,-1};
    int out_fd = -1;
    if (make_pipe_cloexec(err_p) || make_pipe_cloexec(exec_p)) {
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

    uint64_t start_ns = mono_ns();
    pid_t pid = fork();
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
        if (ensure_above_2(&target_out) || ensure_above_2(&err_p[1]) || ensure_above_2(&exec_p[1]))
            write_errno_and_exit(exec_p[1], errno);
        int d1, d2;
        do { d1 = dup2(target_out, STDOUT_FILENO); } while (d1 < 0 && errno == EINTR);
        if (d1 < 0) write_errno_and_exit(exec_p[1], errno);
        do { d2 = dup2(err_p[1], STDERR_FILENO); } while (d2 < 0 && errno == EINTR);
        if (d2 < 0) write_errno_and_exit(exec_p[1], errno);
        execvp(argv[0], argv);
        write_errno_and_exit(exec_p[1], errno);
    }

    free(argv);
    free(child_envp);
    if (out_fd >= 0) { close(out_fd); out_fd = -1; }
    if (out_p[1] >= 0) { close(out_p[1]); out_p[1] = -1; }
    close(err_p[1]); err_p[1] = -1;
    close(exec_p[1]); exec_p[1] = -1;
    if (out_p[0] >= 0) (void)fcntl(out_p[0], F_SETFL, fcntl(out_p[0], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(err_p[0], F_SETFL, fcntl(err_p[0], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(exec_p[0], F_SETFL, fcntl(exec_p[0], F_GETFL, 0) | O_NONBLOCK);

    int out_open = (out_p[0] >= 0) ? 1 : 0, err_open = 1, exited = 0;
    uint64_t end_ns = 0;

#if defined(__APPLE__)
    int kq = kqueue();
    if (kq >= 0) {
        (void)fcntl(kq, F_SETFD, FD_CLOEXEC);
        struct kevent evs[3];
        int nevs = 0;
        EV_SET(&evs[nevs++], (uintptr_t)pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
        if (out_open) EV_SET(&evs[nevs++], (uintptr_t)out_p[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
        EV_SET(&evs[nevs++], (uintptr_t)err_p[0], EVFILT_READ, EV_ADD, 0, 0, NULL);
        for (int i = 0; i < nevs; i++) {
            int kr;
            do { kr = kevent(kq, &evs[i], 1, NULL, 0, NULL); } while (kr < 0 && errno == EINTR);
            if (kr < 0 && i == 0 && errno == ESRCH) {
                exited = 1; end_ns = mono_ns();
            }
        }
    }
    while (!exited) {
        if (handle_timeout(pid, start_ns, timeout_ms, &ints[1], &exited, &end_ns)) break;
        if (kq >= 0) {
            struct kevent fired[4];
            struct timespec ts = {0, 10000000};
            int nev = kevent(kq, NULL, 0, fired, 4, &ts);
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
            drain_nb(out_p[0], &ob, &out_open);
            drain_nb(err_p[0], &eb, &err_open);
            struct timespec sl = {0, 1000000};
            nanosleep(&sl, NULL);
        }
        if (!exited) (void)check_exited(pid, &exited, &end_ns);
    }
    if (kq >= 0) close(kq);
#else
    while (!exited) {
        if (handle_timeout(pid, start_ns, timeout_ms, &ints[1], &exited, &end_ns)) break;
        struct pollfd pfds[2]; int nfds = 0;
        if (out_open) { pfds[nfds].fd = out_p[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (err_open) { pfds[nfds].fd = err_p[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
        if (nfds > 0) {
            if (poll(pfds, (nfds_t)nfds, 10) > 0) {
                drain_nb(out_p[0], &ob, &out_open);
                drain_nb(err_p[0], &eb, &err_open);
            }
        } else {
            struct timespec sl = {0, 100000}; nanosleep(&sl, NULL);
        }
        (void)check_exited(pid, &exited, &end_ns);
    }
#endif
    drain_nb(out_p[0], &ob, &out_open);
    drain_nb(err_p[0], &eb, &err_open);
    nats[0] = (end_ns >= start_ns) ? (end_ns - start_ns) : 0;

    int child_err = 0;
    ssize_t er;
    do { er = read(exec_p[0], &child_err, sizeof(child_err)); } while (er < 0 && errno == EINTR);
    if (er == (ssize_t)sizeof(child_err)) ints[2] = child_err;

#if defined(__APPLE__)
    struct rusage_info_v4 ri; memset(&ri, 0, sizeof(ri));
    if (proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&ri) == 0) {
        nats[1] = mach_to_ns(ri.ri_user_time + ri.ri_child_user_time);
        nats[2] = mach_to_ns(ri.ri_system_time + ri.ri_child_system_time);
        nats[3] = ri.ri_lifetime_max_phys_footprint;
    }
#endif

    int st = 0; struct rusage ru; memset(&ru, 0, sizeof(ru));
    pid_t wr;
    do { wr = wait4(pid, &st, 0, &ru); } while (wr < 0 && errno == EINTR);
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
    return mk_wire(ints, nats, &ob, &eb);
}
