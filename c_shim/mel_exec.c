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
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <crt_externs.h>
#include <libproc.h>
#include <mach/mach_time.h>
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
    if (make_pipe_cloexec(err_p) || make_pipe_cloexec(exec_p)) {
        ints[2] = errno;
        free(argv); free(child_envp);
        goto close_pipes;
    }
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
    uint64_t start_ns = mono_ns();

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
    drain_ctl_nb(ctl_p[0], &ctl, &ctl_open);
    drain_nb(out_p[0], &ob, &out_open);
    drain_nb(err_p[0], &eb, &err_open);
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

/* Query live child rusage telemetry `[peakMemBytes, cycles, pCoreCycles, hasPCore]` on macOS
   for persistent worker processes (returns zeros on non-Apple or inaccessible PIDs). */
LEAN_EXPORT lean_obj_res lean_mel_pid_rusage(uint32_t pid) {
    uint64_t out[4] = {0, 0, 0, 0};
#if defined(__APPLE__)
    if (pid > 0 && pid <= (uint32_t)INT32_MAX) {
        int got_v6 = 0;
#ifdef RUSAGE_INFO_V6
        struct rusage_info_v6 ri6;
        memset(&ri6, 0, sizeof(ri6));
        if (proc_pid_rusage((int)pid, RUSAGE_INFO_V6, (rusage_info_t *)&ri6) == 0) {
            out[0] = ri6.ri_lifetime_max_phys_footprint;
            out[1] = ri6.ri_cycles;
            if (is_hetero_cores()) {
                out[2] = ri6.ri_pcycles;
                out[3] = 1;
            }
            got_v6 = 1;
        }
#endif
        if (!got_v6) {
            struct rusage_info_v4 ri4;
            memset(&ri4, 0, sizeof(ri4));
            if (proc_pid_rusage((int)pid, RUSAGE_INFO_V4, (rusage_info_t *)&ri4) == 0) {
                out[0] = ri4.ri_lifetime_max_phys_footprint;
                out[1] = ri4.ri_cycles;
            }
        }
    }
#else
    (void)pid;
#endif
    lean_object *arr = lean_alloc_array(4, 4);
    for (int i = 0; i < 4; i++) {
        lean_array_set_core(arr, (size_t)i, lean_uint64_to_nat(out[i]));
    }
    return lean_io_result_mk_ok(arr);
}
