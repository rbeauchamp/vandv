#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#elif defined(__linux__)
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#endif
#include "vandv_posix.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <libproc.h>
#include <sys/mount.h>
#include <sys/sysctl.h>
#elif defined(__linux__)
#include <sys/vfs.h>
#endif
#ifndef VANDV_NO_LEAN_FFI
#include <lean/lean.h>
#endif
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif
extern char **environ;
static int vv_err(int code, int e, int *oe) { if (oe) { *oe = e; } return code; }
static int vv_ec(int e) { return e == ENOENT ? VV_ERR_NOT_FOUND : e == ELOOP ? VV_ERR_SYMLINK : VV_ERR_OS; }
static int vv_is_sym(const char *p) { struct stat st; return lstat(p, &st) == 0 && S_ISLNK(st.st_mode); }
static uint64_t vv_mono_ms(void) { struct timespec ts; return clock_gettime(CLOCK_MONOTONIC, &ts) == 0 ? (uint64_t)ts.tv_sec * 1000u + (uint64_t)(ts.tv_nsec / 1000000L) : 0u; }
static void vv_sleep_ms(uint64_t ms) { struct timespec ts = { (time_t)(ms / 1000u), (long)((ms % 1000u) * 1000000u) }; while (nanosleep(&ts, &ts) < 0 && errno == EINTR) {} }
static int vv_open_r(const char *p, int fl, mode_t m) { int fd; do { fd = open(p, fl, m); } while (fd < 0 && errno == EINTR); return fd; }
static int vv_strip(const char *p, char *buf, size_t cap, int *oe) {
  if (!p || !p[0]) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  size_t n = strlen(p); if (n >= cap) return vv_err(VV_ERR_OS, ENAMETOOLONG, oe);
  memcpy(buf, p, n + 1); while (n > 1 && buf[n - 1] == '/') buf[--n] = '\0';
  return VV_OK;
}
static int vv_strip_open(const char *path, int fl, mode_t m, int *out_fd, int *oe) {
  char norm[PATH_MAX]; int rc, fd, e;
  if ((rc = vv_strip(path, norm, sizeof(norm), oe)) != VV_OK) return rc;
  if ((fd = vv_open_r(norm, fl | O_NOFOLLOW | O_CLOEXEC, m)) >= 0) { *out_fd = fd; return VV_OK; }
  if ((e = errno) == EEXIST && (fl & O_EXCL) && vv_is_sym(norm)) return vv_err(VV_ERR_SYMLINK, ELOOP, oe);
  return ((fl & O_DIRECTORY) && e == ENOTDIR) ? (vv_is_sym(norm) ? vv_err(VV_ERR_SYMLINK, ELOOP, oe) : vv_err(VV_ERR_MODE_MISMATCH, e, oe)) : vv_err(vv_ec(e), e, oe);
}
static int vv_enforce_mode(int fd, int want_dir, mode_t mode, int *oe) {
  struct stat st;
  if (fstat(fd, &st) != 0) return vv_err(VV_ERR_OS, errno, oe);
  if ((want_dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode)) || st.st_uid != geteuid()) return vv_err(VV_ERR_MODE_MISMATCH, EPERM, oe);
  if ((st.st_mode & 07777) != mode && (fchmod(fd, mode) != 0 || fstat(fd, &st) != 0)) return vv_err(VV_ERR_OS, errno, oe);
  return (st.st_mode & 07777) == mode ? vv_err(VV_OK, 0, oe) : vv_err(VV_ERR_MODE_MISMATCH, EPERM, oe);
}
int vv_open_nofollow(const char *path, uint32_t flags, int *out_fd, int *oe) {
  int fd = -1, rc, fl, cr = (flags & VV_OPEN_CREATE_0600) != 0; struct stat st;
  if (!out_fd || (flags & ~7u) != 0 || (!cr && (flags & (VV_OPEN_EXCL | VV_OPEN_TRUNC)) != 0)) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  *out_fd = -1; fl = (cr ? (O_RDWR | O_CREAT | ((flags & VV_OPEN_EXCL) ? O_EXCL : 0)) : O_RDONLY) | O_NONBLOCK;
  if ((rc = vv_strip_open(path, fl, cr ? (mode_t)0600 : (mode_t)0, &fd, oe)) != VV_OK) return rc;
  if (cr) { if ((rc = vv_enforce_mode(fd, 0, 0600, oe)) != VV_OK) { close(fd); return rc; } }
  else if (fstat(fd, &st) != 0) { int e = errno; close(fd); return vv_err(VV_ERR_OS, e, oe); }
  else if (!S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode)) { close(fd); return vv_err(VV_ERR_MODE_MISMATCH, EPERM, oe); }
  if (fcntl(fd, F_SETFL, cr ? O_RDWR : O_RDONLY) != 0) { int e = errno; close(fd); return vv_err(VV_ERR_OS, e, oe); }
  if (cr && (flags & VV_OPEN_TRUNC)) { int trc; do { trc = ftruncate(fd, 0); } while (trc < 0 && errno == EINTR); if (trc != 0) { int e = errno; close(fd); return vv_err(VV_ERR_OS, e, oe); } }
  *out_fd = fd; return vv_err(VV_OK, 0, oe);
}
int vv_close_fd(int fd, int *oe) { return fd < 0 ? vv_err(VV_ERR_INVALID, EBADF, oe) : close(fd) == 0 ? vv_err(VV_OK, 0, oe) : vv_err(VV_ERR_OS, errno, oe); }
int vv_flock_fd(int fd, uint32_t op_flags, int *oe) {
  uint32_t m = op_flags & 15u; int op = (m == VV_FLOCK_SH) ? LOCK_SH : (m == VV_FLOCK_EX) ? LOCK_EX : (m == VV_FLOCK_UN) ? LOCK_UN : -1, rc;
  if (fd < 0 || (op_flags & ~31u) != 0 || op < 0) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  if (op_flags & VV_FLOCK_NB) op |= LOCK_NB;
  do { rc = flock(fd, op); } while (rc < 0 && errno == EINTR);
  return rc == 0 ? vv_err(VV_OK, 0, oe) : vv_err((errno == EWOULDBLOCK || errno == EAGAIN) ? VV_ERR_WOULDBLOCK : VV_ERR_OS, errno, oe);
}
int vv_lstat_path(const char *path, vv_stat_t *out_st, int *oe) {
  char norm[PATH_MAX]; struct stat st; int rc;
  if (!out_st) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  if ((rc = vv_strip(path, norm, sizeof(norm), oe)) != VV_OK) return rc;
  if (lstat(norm, &st) != 0) return vv_err(vv_ec(errno), errno, oe);
  out_st->dev = (uint64_t)st.st_dev; out_st->ino = (uint64_t)st.st_ino; out_st->size = st.st_size < 0 ? 0u : (uint64_t)st.st_size;
  out_st->mode = (uint32_t)(st.st_mode & 07777); out_st->uid = (uint32_t)st.st_uid; out_st->kind = S_ISLNK(st.st_mode) ? VV_KIND_SYMLINK : S_ISDIR(st.st_mode) ? VV_KIND_DIR : S_ISREG(st.st_mode) ? VV_KIND_FILE : VV_KIND_OTHER;
  return vv_err(VV_OK, 0, oe);
}
int vv_verify_fd_inode(int fd, const char *path, int *oe) {
  struct stat fst; vv_stat_t pst; int rc;
  if (fd < 0) return vv_err(VV_ERR_INVALID, EBADF, oe);
  if (fstat(fd, &fst) != 0) return vv_err(VV_ERR_OS, errno, oe);
  if ((rc = vv_lstat_path(path, &pst, oe)) != VV_OK) return rc;
  return pst.kind == VV_KIND_SYMLINK ? vv_err(VV_ERR_SYMLINK, ELOOP, oe) : ((uint64_t)fst.st_dev == pst.dev && (uint64_t)fst.st_ino == pst.ino) ? vv_err(VV_OK, 0, oe) : vv_err(VV_ERR_INODE_MISMATCH, ESTALE, oe);
}
int vv_mkdir_0700(const char *path, int exist_ok, int *oe) {
  char norm[PATH_MAX]; int rc, dfd = -1;
  if ((rc = vv_strip(path, norm, sizeof(norm), oe)) != VV_OK) return rc;
  if (mkdir(norm, 0700) != 0) { int e = errno; if (!(exist_ok && e == EEXIST)) return (e == EEXIST && vv_is_sym(norm)) ? vv_err(VV_ERR_SYMLINK, ELOOP, oe) : vv_err(vv_ec(e), e, oe); }
  if ((rc = vv_strip_open(norm, O_RDONLY | O_DIRECTORY | O_NONBLOCK, 0, &dfd, oe)) != VV_OK) return rc;
  rc = vv_enforce_mode(dfd, 1, 0700, oe); close(dfd); return rc;
}
int vv_resolve_confined(const char *root, const char *cand, char *out_path, size_t cap, int *oe) {
  char nr[PATH_MAX], nc[PATH_MAX], rr[PATH_MAX], rcand[PATH_MAX]; vv_stat_t st; size_t rl, cl; int rc;
  if (!out_path || cap == 0) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  if ((rc = vv_strip(root, nr, sizeof(nr), oe)) != VV_OK || (rc = vv_strip(cand, nc, sizeof(nc), oe)) != VV_OK) return rc;
  if (!realpath(nr, rr)) return vv_err(vv_ec(errno), errno, oe);
  if ((rc = vv_lstat_path(nc, &st, oe)) != VV_OK) return rc;
  if (st.kind == VV_KIND_SYMLINK) return vv_err(VV_ERR_SYMLINK, ELOOP, oe);
  if (!realpath(nc, rcand)) return vv_err(vv_ec(errno), errno, oe);
  if (strcmp(rr, "/") != 0 && !(strcmp(rcand, rr) == 0 || ((cl = strlen(rcand)) > (rl = strlen(rr)) && memcmp(rcand, rr, rl) == 0 && rcand[rl] == '/')))
    return vv_err(VV_ERR_OUTSIDE_ROOT, EACCES, oe);
  if ((cl = strlen(rcand)) >= cap) return vv_err(VV_ERR_OS, ENAMETOOLONG, oe);
  memcpy(out_path, rcand, cl + 1); return vv_err(VV_OK, 0, oe);
}
static int vv_sync_impl(int fd, int full_dir, int *oe) {
  int rc; if (fd < 0) return vv_err(VV_ERR_INVALID, EBADF, oe);
#if defined(__APPLE__)
  (void)full_dir;
  do { rc = fcntl(fd, F_FULLFSYNC); } while (rc < 0 && errno == EINTR);
  if (rc == 0) return vv_err(VV_OK, 0, oe);
  if (errno != ENOTSUP && errno != EINVAL && errno != ENOTTY) return vv_err(VV_ERR_OS, errno, oe);
  do { rc = fsync(fd); } while (rc < 0 && errno == EINTR);
#else
  do { rc = full_dir ? fsync(fd) : fdatasync(fd); } while (rc < 0 && errno == EINTR);
#endif
  return rc == 0 ? vv_err(VV_OK, 0, oe) : vv_err(VV_ERR_OS, errno, oe);
}
int vv_fsync_fd(int fd, int *oe) { return vv_sync_impl(fd, 0, oe); }
int vv_fsync_dir(const char *dir_path, int *oe) {
  int dfd = -1, rc, e = 0; if ((rc = vv_strip_open(dir_path, O_RDONLY | O_DIRECTORY | O_NONBLOCK, 0, &dfd, oe)) != VV_OK) return rc;
  rc = vv_sync_impl(dfd, 1, &e); close(dfd); return vv_err(rc, e, oe); }
int vv_is_local_linux_magic(uint64_t m) { return m == 0xEF53u || m == 0x58465342u || m == 0x9123683Eu || m == 0x01021994u || m == 0x794C7630u || m == 0x2FC12FC1u || m == 0xF2F52010u || m == 0xCA451A4Eu || m == 0x3153464Au || m == 0x858458F6u; }
int vv_check_local_fs(const char *path, int *oe) {
  struct statfs sfs; int fd = -1, rc, e = 0;
  if ((rc = vv_open_nofollow(path, VV_OPEN_RO, &fd, oe)) != VV_OK) return rc;
  rc = fstatfs(fd, &sfs); if (rc != 0) { e = errno; } close(fd);
  if (rc != 0) return vv_err(VV_ERR_OS, e, oe);
#if defined(__APPLE__)
  { static const char *const deny[] = {"nfs", "smbfs", "afpfs", "webdav", "macfuse", "osxfuse", "fusefs"};
    if ((sfs.f_flags & MNT_LOCAL) == 0) return vv_err(VV_ERR_NON_LOCAL_FS, EREMOTE, oe);
    for (size_t i = 0; i < sizeof(deny) / sizeof(deny[0]); i++) if (strcmp(sfs.f_fstypename, deny[i]) == 0) return vv_err(VV_ERR_NON_LOCAL_FS, EREMOTE, oe); }
#elif defined(__linux__)
  if (!vv_is_local_linux_magic((uint64_t)(uint32_t)sfs.f_type)) return vv_err(VV_ERR_NON_LOCAL_FS, ENOTSUP, oe);
#else
  return vv_err(VV_ERR_NON_LOCAL_FS, ENOTSUP, oe);
#endif
  return vv_err(VV_OK, 0, oe);
}
int vv_raise_nofile(uint64_t requested, uint64_t *out_limit, int *oe) {
  struct rlimit rl; rlim_t target = (rlim_t)requested, orig_cur;
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0) return vv_err(VV_ERR_OS, errno, oe);
  orig_cur = rl.rlim_cur; if (rl.rlim_max != RLIM_INFINITY && target > rl.rlim_max) target = rl.rlim_max;
#if defined(__APPLE__)
  { int maxf = 0; size_t sz = sizeof(maxf); if (sysctlbyname("kern.maxfilesperproc", &maxf, &sz, NULL, 0) == 0 && maxf > 0 && (rlim_t)maxf < target) target = (rlim_t)maxf; }
#endif
  if (orig_cur < target) {
    rl.rlim_cur = target;
    if (setrlimit(RLIMIT_NOFILE, &rl) != 0)
#if defined(__APPLE__) && defined(OPEN_MAX)
      if (!(errno == EINVAL && target > (rlim_t)OPEN_MAX && (orig_cur >= (rlim_t)OPEN_MAX ? (rl.rlim_cur = orig_cur, 1) : (rl.rlim_cur = (rlim_t)OPEN_MAX, setrlimit(RLIMIT_NOFILE, &rl) == 0))))
#endif
        return vv_err(VV_ERR_OS, errno, oe);
  }
  if (out_limit) { *out_limit = (uint64_t)rl.rlim_cur; } return vv_err(VV_OK, 0, oe);
}
static void vv_reap_pgid(pid_t pid, uint64_t grace_ms, int *exited, int *st, int *werr) {
  uint64_t t0 = vv_mono_ms(); (void)killpg(pid, SIGTERM);
  for (;; vv_sleep_ms(5)) {
    if (!*exited && !*werr) { pid_t w = waitpid(pid, st, WNOHANG); if (w == pid) { *exited = 1; } else if (w < 0 && errno != EINTR) { *werr = errno; break; } }
    if (((*exited || *werr) && killpg(pid, 0) < 0 && errno == ESRCH) || vv_mono_ms() - t0 >= grace_ms) break;
  }
  if ((*exited || *werr) && killpg(pid, 0) < 0 && errno == ESRCH) return;
  (void)killpg(pid, SIGKILL);
  while (!*exited && !*werr) { pid_t w = waitpid(pid, st, 0); if (w == pid) { *exited = 1; } else if (w < 0 && errno != EINTR) { *werr = errno; break; } }
  for (t0 = vv_mono_ms(); killpg(pid, 0) == 0 && vv_mono_ms() - t0 < 200u;) vv_sleep_ms(5);
}
static int vv_lift_fd(int fd) { return (fd >= 0 && fd < 3) ? fcntl(fd, F_DUPFD_CLOEXEC, 3) : fd; }
static int vv_child_setpgid(void) {
  pid_t me = getpid();
  for (int i = 0; i < 64; i++) {
    if (setpgid(0, 0) == 0) return 0;
    int e = errno; if (getpgrp() == me) { return 0; } if (e != EPERM) { return -1; }
    if (i >= 16) { struct timeval tv = { .tv_sec = 0, .tv_usec = 1000 }; (void)select(0, NULL, NULL, NULL, &tv); }
  }
  return getpgrp() == me ? 0 : -1;
}
int vv_run_pgid(const char *exe, char *const argv[], char *const envp[], const char *cwd, int out_fd, int err_fd, uint64_t timeout_ms, uint64_t grace_ms, vv_proc_result_t *res, int *oe) {
  int st = 0, exited = 0, timed_out = 0, werr = 0; pid_t pid; uint64_t t0;
  if (!exe || !exe[0] || !argv || !argv[0] || !res || out_fd < -1 || err_fd < -1) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  memset(res, 0, sizeof(*res));
  if ((pid = fork()) < 0) return vv_err(VV_ERR_OS, errno, oe);
  if (pid == 0) {
    int dn = vv_lift_fd(open("/dev/null", O_RDWR | O_CLOEXEC)), ofd = vv_lift_fd(out_fd), efd = vv_lift_fd(err_fd); char *empty_env[] = { NULL };
    if (vv_child_setpgid() != 0 || dn < 0 || (out_fd >= 0 && ofd < 0) || (err_fd >= 0 && efd < 0)) _exit(126);
    if (dup2(dn, STDIN_FILENO) < 0 || dup2(ofd >= 0 ? ofd : dn, STDOUT_FILENO) < 0 || dup2(efd >= 0 ? efd : dn, STDERR_FILENO) < 0) _exit(126);
    close(dn); if (ofd > 2 && ofd != efd) { close(ofd); } if (efd > 2) { close(efd); }
    (void)signal(SIGPIPE, SIG_DFL);
    if (cwd && cwd[0] && chdir(cwd) != 0) _exit(126);
    execve(exe, argv, envp ? envp : (environ ? environ : empty_env));
    _exit(errno == ENOENT ? 127 : 126);
  }
  (void)setpgid(pid, pid);
  for (t0 = vv_mono_ms();; vv_sleep_ms(5)) {
    pid_t w = waitpid(pid, &st, WNOHANG);
    if (w == pid) { exited = 1; if (killpg(pid, 0) == 0) { vv_reap_pgid(pid, grace_ms, &exited, &st, &werr); } break; }
    if (w < 0 && errno != EINTR) { werr = errno; vv_reap_pgid(pid, grace_ms, &exited, &st, &werr); break; }
    if (vv_mono_ms() - t0 >= timeout_ms) { timed_out = 1; vv_reap_pgid(pid, grace_ms, &exited, &st, &werr); break; }
  }
  if (werr || !exited) return vv_err(VV_ERR_OS, werr ? werr : ECHILD, oe);
  res->timed_out = timed_out; res->term_sig = WIFSIGNALED(st) ? WTERMSIG(st) : 0;
  res->exit_code = WIFEXITED(st) ? WEXITSTATUS(st) : WIFSIGNALED(st) ? 128 + res->term_sig : -1;
  return vv_err(timed_out ? VV_ERR_TIMEOUT : VV_OK, timed_out ? ETIMEDOUT : 0, oe);
}
void vv_caller_ids(uint32_t *out_pid, uint32_t *out_ppid, uint32_t *out_tty) {
  uint32_t fl = isatty(STDIN_FILENO) == 1 ? VV_TTY_STDIN : 0u;
  int fd = vv_open_r("/dev/tty", O_RDONLY | O_NOCTTY | O_CLOEXEC, 0);
  if (fd >= 0) { fl |= (isatty(fd) == 1 ? VV_TTY_CTRL : 0u); close(fd); }
  if (out_pid) { *out_pid = (uint32_t)getpid(); } if (out_ppid) { *out_ppid = (uint32_t)getppid(); } if (out_tty) { *out_tty = fl; }
}
#if defined(__linux__)
static ssize_t vv_read_proc(uint32_t pid, int is_cmd, char *buf, size_t cap, int *oe) {
  char p[64]; int fd, e = 0; ssize_t n;
  if (is_cmd) { snprintf(p, sizeof(p), "/proc/%u/cmdline", pid); } else { snprintf(p, sizeof(p), "/proc/%u/stat", pid); }
  if ((fd = vv_open_r(p, O_RDONLY | O_CLOEXEC, 0)) < 0) { vv_err(0, errno, oe); return -1; }
  do { n = read(fd, buf, cap - 1u); } while (n < 0 && errno == EINTR);
  if (n < 0) { e = errno; } close(fd);
  if (n >= 0) { buf[n] = '\0'; } else { vv_err(0, e, oe); } return n;
}
#endif
int vv_proc_info(uint32_t pid, uint32_t *out_ppid, char *comm_buf, size_t cap, int *oe) {
  if (pid == 0 || pid > (uint32_t)INT_MAX || !out_ppid || !comm_buf || cap == 0) return vv_err(VV_ERR_INVALID, EINVAL, oe);
  comm_buf[0] = '\0';
#if defined(__APPLE__)
  { int mib[4] = {CTL_KERN, KERN_PROC, KERN_PROC_PID, (int)pid}; struct kinfo_proc kp; size_t len = sizeof(kp); char pbuf[PROC_PIDPATHINFO_MAXSIZE];
    if (sysctl(mib, 4, &kp, &len, NULL, 0) != 0) return vv_err(VV_ERR_OS, errno, oe);
    if (len < sizeof(kp)) return vv_err(VV_ERR_NOT_FOUND, ESRCH, oe);
    *out_ppid = (uint32_t)kp.kp_eproc.e_ppid;
    snprintf(comm_buf, cap, "%s", proc_pidpath((int)pid, pbuf, sizeof(pbuf)) > 0 ? pbuf : kp.kp_proc.p_comm); }
#elif defined(__linux__)
  { char buf[4096], *lp, *rp, *p; ssize_t cn; uint64_t pp = 0; int e = 0;
    if (vv_read_proc(pid, 0, buf, sizeof(buf), &e) <= 0) return vv_err((e == ENOENT || e == ESRCH) ? VV_ERR_NOT_FOUND : VV_ERR_OS, e ? e : EIO, oe);
    if (!(lp = strchr(buf, '(')) || !(rp = strrchr(buf, ')')) || rp <= lp) return vv_err(VV_ERR_OS, EINVAL, oe);
    for (p = rp + 1; *p == ' '; p++) {} if (!*p || *p == '\n' || p[1] != ' ') { return vv_err(VV_ERR_OS, EINVAL, oe); }
    for (p += 2; *p == ' '; p++) {} if (*p < '0' || *p > '9') { return vv_err(VV_ERR_OS, EINVAL, oe); }
    for (; *p >= '0' && *p <= '9'; p++) { pp = pp * 10u + (uint64_t)(*p - '0'); if (pp > (uint64_t)INT_MAX) { return vv_err(VV_ERR_OS, EINVAL, oe); } }
    if (*p && *p != ' ' && *p != '\n') { return vv_err(VV_ERR_OS, EINVAL, oe); } *out_ppid = (uint32_t)pp;
    if ((cn = vv_read_proc(pid, 1, comm_buf, cap, NULL)) > 0) {
      while (cn > 0 && !comm_buf[cn - 1]) cn--;
      for (ssize_t i = 0; i < cn; i++) if (!comm_buf[i]) comm_buf[i] = ' ';
      comm_buf[cn] = '\0'; }
    if (!comm_buf[0]) { size_t cl = (size_t)(rp - lp - 1); if (cl >= cap) { cl = cap - 1; } memcpy(comm_buf, lp + 1, cl); comm_buf[cl] = '\0'; } }
#else
  return vv_err(VV_ERR_OS, ENOTSUP, oe);
#endif
  return vv_err(VV_OK, 0, oe);
}
#ifndef VANDV_NO_LEAN_FFI
static int vv_u32_fd(uint32_t fd) { return fd > (uint32_t)INT_MAX ? -1 : (int)fd; }
static int vv_opt_fd(uint32_t fd) { return fd == 0xFFFFFFFFu ? -1 : fd > (uint32_t)INT_MAX ? -2 : (int)fd; }
static uint64_t vv_pk(int st, int e) { return (((uint64_t)(uint32_t)st) << 32) | (uint32_t)e; }
static int vv_lstr(b_lean_obj_arg o, const char **s) { const char *c = lean_string_cstr(o); size_t z = lean_string_size(o); return (z && strlen(c) == z - 1) ? (*s = c, 1) : 0; }
static lean_obj_res vv_pair(lean_obj_arg a, lean_obj_arg b) { lean_object *p = lean_alloc_ctor(0, 2, 0); lean_ctor_set(p, 0, a); lean_ctor_set(p, 1, b); return p; }
static lean_obj_res vv_ok_c(int rc, int e) { return lean_io_result_mk_ok(lean_box_uint64(vv_pk(rc, e))); }
static lean_obj_res vv_ok_p(int rc, int e, lean_obj_arg v) { return lean_io_result_mk_ok(vv_pair(lean_box_uint64(vv_pk(rc, e)), v)); }
static lean_obj_res vv_lpath(b_lean_obj_arg p, int (*fn)(const char *, int *)) { const char *s; int e = 0; int rc = vv_lstr(p, &s) ? fn(s, &e) : vv_err(VV_ERR_INVALID, EINVAL, &e); return vv_ok_c(rc, e); }
static int vv_str_arr(b_lean_obj_arg arr, const char *head, char ***out, int *oe) {
  size_t n = lean_array_size(arr), off = head ? 1u : 0u; char **v = (char **)calloc(n + off + 1u, sizeof(char *));
  if (!v) return vv_err(VV_ERR_OS, ENOMEM, oe);
  if (head) v[0] = (char *)head;
  for (size_t i = 0; i < n; i++) { const char *t; if (!vv_lstr(lean_array_get_core(arr, i), &t)) { free(v); return vv_err(VV_ERR_INVALID, EINVAL, oe); } v[i + off] = (char *)t; }
  *out = v; return VV_OK;
}
LEAN_EXPORT lean_obj_res lean_vandv_open_nofollow(b_lean_obj_arg p, uint32_t fl) { const char *s; int fd = -1, e = 0; int rc = vv_lstr(p, &s) ? vv_open_nofollow(s, fl, &fd, &e) : vv_err(VV_ERR_INVALID, EINVAL, &e); return vv_ok_p(rc, e, lean_box_uint32((uint32_t)(fd < 0 ? 0 : fd))); }
LEAN_EXPORT lean_obj_res lean_vandv_close_fd(uint32_t fd) { int e = 0; int rc = vv_close_fd(vv_u32_fd(fd), &e); return vv_ok_c(rc, e); }
LEAN_EXPORT lean_obj_res lean_vandv_flock_fd(uint32_t fd, uint32_t op) { int e = 0; int rc = vv_flock_fd(vv_u32_fd(fd), op, &e); return vv_ok_c(rc, e); }
LEAN_EXPORT lean_obj_res lean_vandv_verify_fd_inode(uint32_t fd, b_lean_obj_arg p) { const char *s; int e = 0; int rc = vv_lstr(p, &s) ? vv_verify_fd_inode(vv_u32_fd(fd), s, &e) : vv_err(VV_ERR_INVALID, EINVAL, &e); return vv_ok_c(rc, e); }
LEAN_EXPORT lean_obj_res lean_vandv_mkdir_0700(b_lean_obj_arg p, uint8_t ok) { const char *s; int e = 0; int rc = vv_lstr(p, &s) ? vv_mkdir_0700(s, ok, &e) : vv_err(VV_ERR_INVALID, EINVAL, &e); return vv_ok_c(rc, e); }
LEAN_EXPORT lean_obj_res lean_vandv_lstat_path(b_lean_obj_arg p) {
  const char *s; vv_stat_t st = {0}; int e = 0; lean_object *a = lean_alloc_array(6, 6);
  int rc = vv_lstr(p, &s) ? vv_lstat_path(s, &st, &e) : vv_err(VV_ERR_INVALID, EINVAL, &e);
  uint64_t v[6] = { st.dev, st.ino, st.size, st.mode, st.uid, st.kind };
  for (size_t i = 0; i < 6; i++) { lean_array_set_core(a, i, lean_box_uint64(v[i])); } return vv_ok_p(rc, e, a); }
LEAN_EXPORT lean_obj_res lean_vandv_resolve_confined(b_lean_obj_arg r, b_lean_obj_arg c) { const char *rs, *cs; char out[PATH_MAX] = ""; int e = 0; int rc = (vv_lstr(r, &rs) && vv_lstr(c, &cs)) ? vv_resolve_confined(rs, cs, out, sizeof(out), &e) : vv_err(VV_ERR_INVALID, EINVAL, &e); return vv_ok_p(rc, e, lean_mk_string(out)); }
LEAN_EXPORT lean_obj_res lean_vandv_fsync_fd(uint32_t fd) { int e = 0; int rc = vv_fsync_fd(vv_u32_fd(fd), &e); return vv_ok_c(rc, e); }
LEAN_EXPORT lean_obj_res lean_vandv_fsync_dir(b_lean_obj_arg p) { return vv_lpath(p, vv_fsync_dir); }
LEAN_EXPORT lean_obj_res lean_vandv_check_local_fs(b_lean_obj_arg p) { return vv_lpath(p, vv_check_local_fs); }
LEAN_EXPORT lean_obj_res lean_vandv_raise_nofile(uint64_t req) { uint64_t lim = 0; int e = 0; int rc = vv_raise_nofile(req, &lim, &e); return vv_ok_p(rc, e, lean_box_uint64(lim)); }
LEAN_EXPORT lean_obj_res lean_vandv_run_pgid(b_lean_obj_arg exe, b_lean_obj_arg args, uint8_t inh, b_lean_obj_arg env, b_lean_obj_arg cwd, uint32_t out_fd, uint32_t err_fd, uint64_t tms, uint64_t gms) {
  const char *es = NULL, *cs = NULL; char **av = NULL, **ev = NULL; vv_proc_result_t r = {0}; int e = 0, rc;
  if (!vv_lstr(exe, &es) || !vv_lstr(cwd, &cs)) rc = vv_err(VV_ERR_INVALID, EINVAL, &e);
  else if ((rc = vv_str_arr(args, es, &av, &e)) == VV_OK && (inh || (rc = vv_str_arr(env, NULL, &ev, &e)) == VV_OK))
    rc = vv_run_pgid(es, av, ev, cs, vv_opt_fd(out_fd), vv_opt_fd(err_fd), tms, gms, &r, &e);
  free(av); free(ev); return vv_ok_p(rc, e, lean_box_uint64((((uint64_t)(uint32_t)r.exit_code) << 32) | (((uint64_t)(uint32_t)r.term_sig & 0xFFFFu) << 1) | (uint64_t)(r.timed_out ? 1u : 0u))); }
LEAN_EXPORT lean_obj_res lean_vandv_caller_ids(void) { uint32_t pid = 0, ppid = 0, tty = 0; vv_caller_ids(&pid, &ppid, &tty); return lean_io_result_mk_ok(vv_pair(lean_box_uint64(((uint64_t)pid << 32) | ppid), lean_box_uint32(tty))); }
LEAN_EXPORT lean_obj_res lean_vandv_proc_info(uint32_t pid) { uint32_t pp = 0; char buf[PATH_MAX] = ""; int e = 0; int rc = vv_proc_info(pid, &pp, buf, sizeof(buf), &e); return vv_ok_p(rc, e, vv_pair(lean_box_uint32(pp), lean_mk_string(buf))); }
#endif
