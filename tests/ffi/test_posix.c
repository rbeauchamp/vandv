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
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

extern char **environ;

static void die(const char *msg, int line) {
  fprintf(stderr, "FAIL (line %d): %s (errno=%d)\n", line, msg, errno);
  exit(1);
}
#define CHECK(cond) do { if (!(cond)) die(#cond, __LINE__); } while (0)

static void join2(char *dst, size_t cap, const char *a, const char *b) {
  int n = snprintf(dst, cap, "%s/%s", a, b);
  CHECK(n > 0 && (size_t)n < cap);
}

static void append_suffix(char *dst, size_t cap, const char *a, const char *suffix) {
  int n = snprintf(dst, cap, "%s%s", a, suffix);
  CHECK(n > 0 && (size_t)n < cap);
}

static mode_t get_umask(void) {
  mode_t m = umask(0);
  umask(m);
  return m;
}

static int run_child_check(int (*fn)(const char *), const char *arg) {
  pid_t p = fork();
  CHECK(p >= 0);
  if (p == 0) _exit(fn(arg));
  int st = 0;
  while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
  return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static int child_flock_ro_contend(const char *path) {
  int fd = -1, e = 0;
  if (vv_open_nofollow(path, VV_OPEN_RO, &fd, &e) != VV_OK) return 10;
  int rc1 = vv_flock_fd(fd, VV_FLOCK_SH | VV_FLOCK_NB, &e);
  vv_close_fd(fd, &e);
  if (rc1 != VV_ERR_WOULDBLOCK) return 11;
  if (vv_open_nofollow(path, VV_OPEN_CREATE_0600, &fd, &e) != VV_OK) return 12;
  int rc2 = vv_flock_fd(fd, VV_FLOCK_EX | VV_FLOCK_NB, &e);
  vv_close_fd(fd, &e);
  return rc2 == VV_ERR_WOULDBLOCK ? 0 : 13;
}

static int child_flock_shared_ok_ex_blocked(const char *path) {
  int fd = -1, e = 0;
  if (vv_open_nofollow(path, VV_OPEN_RO, &fd, &e) != VV_OK) return 20;
  if (vv_flock_fd(fd, VV_FLOCK_SH | VV_FLOCK_NB, &e) != VV_OK) { vv_close_fd(fd, &e); return 21; }
  vv_close_fd(fd, &e);
  if (vv_open_nofollow(path, VV_OPEN_CREATE_0600, &fd, &e) != VV_OK) return 22;
  int rc = vv_flock_fd(fd, VV_FLOCK_EX | VV_FLOCK_NB, &e);
  vv_close_fd(fd, &e);
  return rc == VV_ERR_WOULDBLOCK ? 0 : 23;
}

static int child_flock_ex_ok(const char *path) {
  int fd = -1, e = 0;
  if (vv_open_nofollow(path, VV_OPEN_CREATE_0600, &fd, &e) != VV_OK) return 30;
  int rc = vv_flock_fd(fd, VV_FLOCK_EX | VV_FLOCK_NB, &e);
  vv_close_fd(fd, &e);
  return rc == VV_OK ? 0 : 31;
}

static int child_rlimit_test(const char *unused) {
  struct rlimit rl;
  uint64_t raised = 0, again = 0, kept = 0;
  int e = 0;
  (void)unused;
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0) return 40;
  if (rl.rlim_cur > 256u) {
    rl.rlim_cur = 256u;
    if (setrlimit(RLIMIT_NOFILE, &rl) != 0) return 41;
  }
  rlim_t low = rl.rlim_cur;
  if (vv_raise_nofile(65536u, &raised, &e) != VV_OK) return 42;
  if (raised < (uint64_t)low) return 43;
  if (rl.rlim_max == RLIM_INFINITY || rl.rlim_max > low) {
    if (raised <= (uint64_t)low) return 44;
  }
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0 || (uint64_t)rl.rlim_cur != raised) return 45;
  if (vv_raise_nofile(65536u, &again, &e) != VV_OK) return 49;
  if (again != raised) return 50;
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0 || (uint64_t)rl.rlim_cur != raised) return 51;
  if (vv_raise_nofile(128u, &kept, &e) != VV_OK) return 46;
  if (kept != raised) return 47;
  if (getrlimit(RLIMIT_NOFILE, &rl) != 0 || (uint64_t)rl.rlim_cur != raised) return 48;
  return 0;
}

static uint64_t mono_ms_now(void) {
  struct timespec ts;
  return clock_gettime(CLOCK_MONOTONIC, &ts) == 0 ? (uint64_t)ts.tv_sec * 1000u + (uint64_t)(ts.tv_nsec / 1000000L) : 0u;
}

static int child_waitpid_echild_test(const char *base) {
  vv_proc_result_t res;
  int e = 0;
  char *argv_ok[] = { "/bin/sh", "-c", "exit 0", NULL };
  if (signal(SIGCHLD, SIG_IGN) == SIG_ERR) return 60;
  uint64_t t0 = mono_ms_now();
  int rc = vv_run_pgid("/bin/sh", argv_ok, NULL, base, -1, -1, 5000u, 100u, &res, &e);
  uint64_t dt = mono_ms_now() - t0;
  if (rc != VV_ERR_OS || e != ECHILD) return 61;
  if (res.timed_out != 0) return 62;
  if (dt >= 2000u) return 63;
  return 0;
}

static void test_modes_and_umask(const char *base) {
  char dir1[PATH_MAX], dir2[PATH_MAX], file1[PATH_MAX], file2[PATH_MAX], weakf[PATH_MAX], weakd[PATH_MAX], fifo_p[PATH_MAX];
  struct stat st;
  int fd = -1, e = 0;
  mode_t orig = umask(0022);

  join2(dir1, sizeof(dir1), base, "d0700");
  CHECK(vv_mkdir_0700(dir1, 0, &e) == VV_OK);
  CHECK(get_umask() == 0022);
  CHECK(lstat(dir1, &st) == 0 && S_ISDIR(st.st_mode) && (st.st_mode & 07777) == 0700);
  CHECK(vv_mkdir_0700(dir1, 0, &e) == VV_ERR_OS && e == EEXIST);
  CHECK(vv_mkdir_0700(dir1, 1, &e) == VV_OK);

  join2(file1, sizeof(file1), dir1, "f0600");
  CHECK(vv_open_nofollow(file1, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd, &e) == VV_OK && fd >= 0);
  CHECK(get_umask() == 0022);
  CHECK(fstat(fd, &st) == 0 && S_ISREG(st.st_mode) && (st.st_mode & 07777) == 0600);
  CHECK(write(fd, "payload", 7) == 7);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(vv_open_nofollow(file1, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd, &e) == VV_ERR_OS && e == EEXIST);
  CHECK(vv_open_nofollow(file1, VV_OPEN_RO | VV_OPEN_EXCL, &fd, &e) == VV_ERR_INVALID);
  CHECK(vv_open_nofollow(file1, VV_OPEN_RO | VV_OPEN_TRUNC, &fd, &e) == VV_ERR_INVALID);
  CHECK(vv_open_nofollow(file1, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_OK && fd >= 0);
  CHECK(fstat(fd, &st) == 0 && st.st_size == 0 && (st.st_mode & 07777) == 0600);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(vv_mkdir_0700(file1, 1, &e) == VV_ERR_MODE_MISMATCH);

  /* Non-regular file (FIFO) with CREATE_0600|TRUNC must fail closed with MODE_MISMATCH before any truncate. */
  join2(fifo_p, sizeof(fifo_p), dir1, "named.fifo");
  CHECK(mkfifo(fifo_p, 0600) == 0);
  CHECK(vv_open_nofollow(fifo_p, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_ERR_MODE_MISMATCH);
  CHECK(vv_open_nofollow(fifo_p, VV_OPEN_RO, &fd, &e) == VV_ERR_MODE_MISMATCH);
  CHECK(vv_check_local_fs(fifo_p, &e) == VV_ERR_MODE_MISMATCH);
  CHECK(vv_fsync_dir(fifo_p, &e) == VV_ERR_MODE_MISMATCH);
  CHECK(vv_open_nofollow(file1, VV_OPEN_RO, &fd, &e) == VV_OK && fd >= 0);
  CHECK((fcntl(fd, F_GETFL) & O_NONBLOCK) == 0 && (fcntl(fd, F_GETFD) & FD_CLOEXEC) != 0);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(vv_open_nofollow(dir1, VV_OPEN_RO, &fd, &e) == VV_OK && fd >= 0);
  CHECK((fcntl(fd, F_GETFL) & O_NONBLOCK) == 0 && (fcntl(fd, F_GETFD) & FD_CLOEXEC) != 0);
  CHECK(vv_close_fd(fd, &e) == VV_OK);

  /* Hostile umask stripping owner write bit must still yield exact 0700/0600 without mutating umask. */
  umask(0277);
  join2(dir2, sizeof(dir2), base, "d_hostile_umask");
  CHECK(vv_mkdir_0700(dir2, 0, &e) == VV_OK);
  CHECK(get_umask() == 0277);
  CHECK(lstat(dir2, &st) == 0 && (st.st_mode & 07777) == 0700);

  join2(file2, sizeof(file2), dir2, "f_hostile_umask");
  CHECK(vv_open_nofollow(file2, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && fd >= 0);
  CHECK(get_umask() == 0277);
  CHECK(fstat(fd, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(vv_close_fd(fd, &e) == VV_OK);

  /* Pre-existing weak permissions are tightened to 0700/0600. */
  umask(0022);
  join2(weakd, sizeof(weakd), base, "weak_dir");
  CHECK(mkdir(weakd, 0755) == 0);
  CHECK(vv_mkdir_0700(weakd, 1, &e) == VV_OK);
  CHECK(lstat(weakd, &st) == 0 && (st.st_mode & 07777) == 0700);

  join2(weakf, sizeof(weakf), weakd, "weak_file");
  int wfd = open(weakf, O_CREAT | O_RDWR, 0644);
  CHECK(wfd >= 0 && fchmod(wfd, 0644) == 0 && close(wfd) == 0);
  CHECK(vv_open_nofollow(weakf, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && fd >= 0);
  CHECK(fstat(fd, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(vv_close_fd(fd, &e) == VV_OK);

  umask(orig);
}

static void test_symlink_and_confinement(const char *base) {
  char root[PATH_MAX], outside[PATH_MAX], sibling[PATH_MAX], realdir[PATH_MAX];
  char okfile[PATH_MAX], secret[PATH_MAX], trap[PATH_MAX];
  char linkf[PATH_MAX], linkd[PATH_MAX], dangling[PATH_MAX], linkd_slash[PATH_MAX + 16], realdir_slash[PATH_MAX + 16];
  char via_linkd[PATH_MAX], dotdot[PATH_MAX + 64], missing[PATH_MAX], resolved[PATH_MAX];
  vv_stat_t vst;
  int fd = -1, e = 0;

  join2(root, sizeof(root), base, "confine");
  join2(outside, sizeof(outside), base, "outside");
  join2(sibling, sizeof(sibling), base, "confine-evil");
  CHECK(vv_mkdir_0700(root, 0, &e) == VV_OK);
  CHECK(vv_mkdir_0700(outside, 0, &e) == VV_OK);
  CHECK(vv_mkdir_0700(sibling, 0, &e) == VV_OK);
  join2(realdir, sizeof(realdir), root, "sub");
  CHECK(vv_mkdir_0700(realdir, 0, &e) == VV_OK);

  join2(okfile, sizeof(okfile), realdir, "ok.txt");
  CHECK(vv_open_nofollow(okfile, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && vv_close_fd(fd, &e) == VV_OK);
  join2(secret, sizeof(secret), outside, "secret.txt");
  CHECK(vv_open_nofollow(secret, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && vv_close_fd(fd, &e) == VV_OK);
  join2(trap, sizeof(trap), sibling, "trap.txt");
  CHECK(vv_open_nofollow(trap, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && vv_close_fd(fd, &e) == VV_OK);

  join2(linkf, sizeof(linkf), root, "link_file");
  join2(linkd, sizeof(linkd), root, "link_dir");
  join2(dangling, sizeof(dangling), root, "link_dangling");
  join2(missing, sizeof(missing), outside, "no_such_target");
  CHECK(symlink(secret, linkf) == 0);
  CHECK(symlink(outside, linkd) == 0);
  CHECK(symlink(missing, dangling) == 0);

  CHECK(vv_open_nofollow(linkf, VV_OPEN_RO, &fd, &e) == VV_ERR_SYMLINK);
  CHECK(vv_open_nofollow(linkf, VV_OPEN_CREATE_0600, &fd, &e) == VV_ERR_SYMLINK);
  CHECK(vv_open_nofollow(linkf, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_open_nofollow(dangling, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_mkdir_0700(linkf, 0, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_mkdir_0700(linkd, 0, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_mkdir_0700(dangling, 0, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_lstat_path(linkf, &vst, &e) == VV_OK && vst.kind == VV_KIND_SYMLINK);
  CHECK(vv_resolve_confined(root, linkf, resolved, sizeof(resolved), &e) == VV_ERR_SYMLINK);

  /* Trailing slash on symlinked directory must be stripped before lstat / O_NOFOLLOW. */
  append_suffix(linkd_slash, sizeof(linkd_slash), linkd, "/");
  CHECK(vv_lstat_path(linkd_slash, &vst, &e) == VV_OK && vst.kind == VV_KIND_SYMLINK);
  CHECK(vv_open_nofollow(linkd_slash, VV_OPEN_RO, &fd, &e) == VV_ERR_SYMLINK);
  CHECK(vv_open_nofollow(linkd_slash, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_mkdir_0700(linkd_slash, 0, &e) == VV_ERR_SYMLINK && e == ELOOP);
  CHECK(vv_mkdir_0700(linkd_slash, 1, &e) == VV_ERR_SYMLINK);
  CHECK(vv_resolve_confined(root, linkd_slash, resolved, sizeof(resolved), &e) == VV_ERR_SYMLINK);

  /* Intermediate symlink escape, .. traversal, and sibling prefix trick. */
  join2(via_linkd, sizeof(via_linkd), linkd, "secret.txt");
  CHECK(vv_resolve_confined(root, via_linkd, resolved, sizeof(resolved), &e) == VV_ERR_OUTSIDE_ROOT);
  append_suffix(dotdot, sizeof(dotdot), root, "/../outside/secret.txt");
  CHECK(vv_resolve_confined(root, dotdot, resolved, sizeof(resolved), &e) == VV_ERR_OUTSIDE_ROOT);
  CHECK(vv_resolve_confined(root, trap, resolved, sizeof(resolved), &e) == VV_ERR_OUTSIDE_ROOT);

  /* Valid confined paths (including trailing slash on real directory). */
  CHECK(vv_resolve_confined(root, okfile, resolved, sizeof(resolved), &e) == VV_OK);
  append_suffix(realdir_slash, sizeof(realdir_slash), realdir, "/");
  CHECK(vv_lstat_path(realdir_slash, &vst, &e) == VV_OK && vst.kind == VV_KIND_DIR);
  CHECK(vv_resolve_confined(root, realdir_slash, resolved, sizeof(resolved), &e) == VV_OK);

  /* Cold O_RDONLY probe on nonexistent path fails closed without creating the file. */
  join2(missing, sizeof(missing), root, "nonexistent.lock");
  CHECK(vv_open_nofollow(missing, VV_OPEN_RO, &fd, &e) == VV_ERR_NOT_FOUND);
  CHECK(vv_lstat_path(missing, &vst, &e) == VV_ERR_NOT_FOUND);
}

static void test_flock_and_inode_mismatch(const char *base) {
  char lockp[PATH_MAX], alt[PATH_MAX];
  int fd = -1, fd2 = -1, e = 0;
  join2(lockp, sizeof(lockp), base, "test.lock");
  join2(alt, sizeof(alt), base, "alt.lock");

  CHECK(vv_open_nofollow(lockp, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && fd >= 0);
  CHECK(vv_flock_fd(fd, VV_FLOCK_EX | VV_FLOCK_NB, &e) == VV_OK);
  CHECK(vv_verify_fd_inode(fd, lockp, &e) == VV_OK);

  /* Cross-process LOCK_EX contention. */
  CHECK(run_child_check(child_flock_ro_contend, lockp) == 0);

  /* Cross-process LOCK_SH compatibility + LOCK_EX blocking. */
  CHECK(vv_flock_fd(fd, VV_FLOCK_SH | VV_FLOCK_NB, &e) == VV_OK);
  CHECK(run_child_check(child_flock_shared_ok_ex_blocked, lockp) == 0);

  /* Unlock allows child LOCK_EX acquisition. */
  CHECK(vv_flock_fd(fd, VV_FLOCK_UN, &e) == VV_OK);
  CHECK(run_child_check(child_flock_ex_ok, lockp) == 0);

  /* Unlink + replace causes fstat != stat (inode mismatch). */
  CHECK(unlink(lockp) == 0);
  CHECK(vv_verify_fd_inode(fd, lockp, &e) == VV_ERR_NOT_FOUND);

  CHECK(vv_open_nofollow(lockp, VV_OPEN_CREATE_0600 | VV_OPEN_EXCL, &fd2, &e) == VV_OK && fd2 >= 0);
  CHECK(vv_verify_fd_inode(fd, lockp, &e) == VV_ERR_INODE_MISMATCH);
  CHECK(vv_verify_fd_inode(fd2, lockp, &e) == VV_OK);

  /* Replacing lockfile with symlink fails closed as symlink. */
  int alt_fd = -1;
  CHECK(vv_open_nofollow(alt, VV_OPEN_CREATE_0600, &alt_fd, &e) == VV_OK && vv_close_fd(alt_fd, &e) == VV_OK);
  CHECK(unlink(lockp) == 0 && symlink(alt, lockp) == 0);
  CHECK(vv_verify_fd_inode(fd2, lockp, &e) == VV_ERR_SYMLINK);

  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(vv_close_fd(fd2, &e) == VV_OK);
}

static void test_fsync_and_local_fs(const char *base) {
  char fp[PATH_MAX], linkd[PATH_MAX];
  int fd = -1, e = 0;
  join2(fp, sizeof(fp), base, "durable.dat");
  CHECK(vv_open_nofollow(fp, VV_OPEN_CREATE_0600, &fd, &e) == VV_OK && fd >= 0);
  CHECK(write(fd, "vandv\n", 6) == 6);
  CHECK(vv_fsync_fd(fd, &e) == VV_OK);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(vv_fsync_dir(base, &e) == VV_OK);
  CHECK(vv_fsync_dir(fp, &e) == VV_ERR_MODE_MISMATCH);

  join2(linkd, sizeof(linkd), base, "fsync_link");
  CHECK(symlink(base, linkd) == 0);
  CHECK(vv_fsync_dir(linkd, &e) == VV_ERR_SYMLINK);

  CHECK(vv_check_local_fs(base, &e) == VV_OK);
  CHECK(vv_check_local_fs(fp, &e) == VV_OK);
  CHECK(vv_check_local_fs(linkd, &e) == VV_ERR_SYMLINK);

  /* Linux filesystem magic classifier unit assertions (network & unknown fail closed). */
  CHECK(vv_is_local_linux_magic(0xEF53u) == 1);      /* EXT2/3/4 */
  CHECK(vv_is_local_linux_magic(0x58465342u) == 1);  /* XFS */
  CHECK(vv_is_local_linux_magic(0x9123683Eu) == 1);  /* BTRFS */
  CHECK(vv_is_local_linux_magic(0x01021994u) == 1);  /* TMPFS */
  CHECK(vv_is_local_linux_magic(0x794C7630u) == 1);  /* OVERLAYFS */
  CHECK(vv_is_local_linux_magic(0x6969u) == 0);      /* NFS_SUPER_MAGIC */
  CHECK(vv_is_local_linux_magic(0x517Bu) == 0);      /* SMB_SUPER_MAGIC */
  CHECK(vv_is_local_linux_magic(0xFE534D42u) == 0);  /* SMB2_MAGIC_NUMBER */
  CHECK(vv_is_local_linux_magic(0xFF534D42u) == 0);  /* CIFS_MAGIC_NUMBER */
  CHECK(vv_is_local_linux_magic(0x65735546u) == 0);  /* FUSE_SUPER_MAGIC */
  CHECK(vv_is_local_linux_magic(0xDEADBEEFu) == 0);  /* unknown */
}

static long read_pid_from_file(const char *path) {
  char buf[128];
  int fd = open(path, O_RDONLY);
  CHECK(fd >= 0);
  ssize_t n = read(fd, buf, sizeof(buf) - 1);
  close(fd);
  CHECK(n > 0);
  buf[n] = '\0';
  return strtol(buf, NULL, 10);
}

static void test_pgid_reaping_and_env(const char *base) {
  char outp[PATH_MAX], gc1p[PATH_MAX], gc2p[PATH_MAX];
  vv_proc_result_t res;
  int fd = -1, e = 0;

  /* 1. Normal execution with custom scrubbed envp and cwd. */
  join2(outp, sizeof(outp), base, "env_out.txt");
  CHECK(vv_open_nofollow(outp, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_OK);
  char *argv1[] = { "/bin/sh", "-c", "printf '%s' \"${GH_TOKEN:-scrubbed}\"", NULL };
  char *env1[] = { "PATH=/usr/bin:/bin", NULL };
  CHECK(setenv("GH_TOKEN", "should-not-leak", 1) == 0);
  CHECK(vv_run_pgid("/bin/sh", argv1, env1, base, -2, -1, 5000u, 200u, &res, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_run_pgid("/bin/sh", argv1, env1, base, -1, -2, 5000u, 200u, &res, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_run_pgid("/bin/sh", argv1, env1, base, INT_MIN, -1, 5000u, 200u, &res, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_run_pgid("/bin/sh", argv1, env1, base, fd, -1, 5000u, 200u, &res, &e) == VV_OK);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(res.timed_out == 0 && res.exit_code == 0 && res.term_sig == 0);
  {
    char buf[64] = "";
    int rfd = open(outp, O_RDONLY);
    CHECK(rfd >= 0);
    ssize_t n = read(rfd, buf, sizeof(buf) - 1);
    close(rfd);
    CHECK(n == 8 && strcmp(buf, "scrubbed") == 0);
  }
  CHECK(vv_open_nofollow(outp, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_OK);
  CHECK(vv_run_pgid("/bin/sh", argv1, NULL, base, fd, -1, 5000u, 200u, &res, &e) == VV_OK);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(res.timed_out == 0 && res.exit_code == 0 && res.term_sig == 0);
  {
    char buf[64] = "";
    int rfd = open(outp, O_RDONLY);
    CHECK(rfd >= 0);
    ssize_t n = read(rfd, buf, sizeof(buf) - 1);
    close(rfd);
    CHECK(n == 15 && strcmp(buf, "should-not-leak") == 0);
  }
  {
    char *argv_bare[] = { "sh", "-c", "exit 0", NULL };
    CHECK(vv_run_pgid("sh", argv_bare, NULL, base, -1, -1, 5000u, 200u, &res, &e) == VV_OK);
    CHECK(res.timed_out == 0 && res.exit_code == 127 && res.term_sig == 0);
  }
  CHECK(run_child_check(child_waitpid_echild_test, base) == 0);

  /* 2. Timeout + SIGTERM-ignoring child AND detached grandchild sleeper must BOTH be reaped. */
  join2(gc1p, sizeof(gc1p), base, "gc1.pid");
  CHECK(vv_open_nofollow(gc1p, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_OK);
  char *argv2[] = {
    "/bin/sh", "-c",
    "trap '' TERM; (trap '' TERM; exec sleep 60) </dev/null >/dev/null 2>&1 & echo $!; wait",
    NULL
  };
  CHECK(vv_run_pgid("/bin/sh", argv2, NULL, base, fd, -1, 300u, 100u, &res, &e) == VV_ERR_TIMEOUT);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(res.timed_out == 1 && res.term_sig == SIGKILL);
  long gp1 = read_pid_from_file(gc1p);
  CHECK(gp1 > 1);
  CHECK(kill((pid_t)gp1, 0) == -1 && errno == ESRCH);

  /* 3. Direct child exits 0 leaving detached orphan grandchild -> grandchild reaped immediately. */
  join2(gc2p, sizeof(gc2p), base, "gc2.pid");
  CHECK(vv_open_nofollow(gc2p, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &fd, &e) == VV_OK);
  char *argv3[] = {
    "/bin/sh", "-c",
    "(exec sleep 60) </dev/null >/dev/null 2>&1 & echo $!",
    NULL
  };
  CHECK(vv_run_pgid("/bin/sh", argv3, NULL, base, fd, -1, 5000u, 150u, &res, &e) == VV_OK);
  CHECK(vv_close_fd(fd, &e) == VV_OK);
  CHECK(res.timed_out == 0 && res.exit_code == 0);
  long gp2 = read_pid_from_file(gc2p);
  CHECK(gp2 > 1);
  CHECK(kill((pid_t)gp2, 0) == -1 && errno == ESRCH);
}

typedef struct {
  const char *exe;
  const char *cwd;
  int iters;
  int failed;
  int first_rc;
  int first_exit;
  int first_sig;
  int first_timed_out;
  int first_errno;
} mt_pgid_arg_t;

static void *mt_pgid_worker(void *arg) {
  mt_pgid_arg_t *a = (mt_pgid_arg_t *)arg;
  char *argv_true[] = { (char *)a->exe, NULL };
  for (int i = 0; i < a->iters; i++) {
    vv_proc_result_t res;
    int e = 0;
    int rc = vv_run_pgid(a->exe, argv_true, NULL, a->cwd, -1, -1, 5000u, 200u, &res, &e);
    if (rc != VV_OK || res.timed_out != 0 || res.term_sig != 0 || res.exit_code != 0) {
      if (a->failed == 0) {
        a->first_rc = rc;
        a->first_exit = res.exit_code;
        a->first_sig = res.term_sig;
        a->first_timed_out = res.timed_out;
        a->first_errno = e;
      }
      a->failed++;
    }
  }
  return NULL;
}

static void test_pgid_multithreaded(const char *base) {
  const char *exe = access("/usr/bin/true", X_OK) == 0 ? "/usr/bin/true" : "/bin/true";
  CHECK(access(exe, X_OK) == 0);
  pthread_t threads[4];
  mt_pgid_arg_t args[4];
  for (size_t i = 0; i < 4; i++) {
    args[i].exe = exe;
    args[i].cwd = base;
    args[i].iters = 50;
    args[i].failed = 0;
    args[i].first_rc = 0;
    args[i].first_exit = 0;
    args[i].first_sig = 0;
    args[i].first_timed_out = 0;
    args[i].first_errno = 0;
    CHECK(pthread_create(&threads[i], NULL, mt_pgid_worker, &args[i]) == 0);
  }
  for (size_t i = 0; i < 4; i++) {
    CHECK(pthread_join(threads[i], NULL) == 0);
    if (args[i].failed != 0) {
      fprintf(stderr, "mt_pgid thread %zu failed %d/50 (first: rc=%d exit=%d sig=%d timed_out=%d errno=%d)\n",
              i, args[i].failed, args[i].first_rc, args[i].first_exit,
              args[i].first_sig, args[i].first_timed_out, args[i].first_errno);
    }
    CHECK(args[i].failed == 0);
  }
}

static int child_null_environ_test(const char *unused) {
  char *buf = NULL;
  size_t len = 99u, count = 99u;
  int e = 0;
  (void)unused;
  environ = NULL;
  if (vv_ambient_env(&buf, &len, &count, &e) != VV_OK) return 70;
  if (buf != NULL || len != 0u || count != 0u) return 71;
  return 0;
}

static int find_nul_token(const char *buf, size_t len, const char *needle) {
  size_t pos = 0u;
  while (pos < len) {
    const char *z = (const char *)memchr(buf + pos, '\0', len - pos);
    size_t slen = z ? (size_t)(z - (buf + pos)) : (len - pos);
    if (strlen(needle) == slen && memcmp(buf + pos, needle, slen) == 0) return 1;
    if (!z) break;
    pos = (size_t)(z - buf) + 1u;
  }
  return 0;
}

static size_t count_nul_tokens(const char *buf, size_t len) {
  size_t count = 0u, pos = 0u;
  while (pos < len) {
    const char *z = (const char *)memchr(buf + pos, '\0', len - pos);
    count++;
    if (!z) break;
    pos = (size_t)(z - buf) + 1u;
  }
  return count;
}

static int nul_token_equals(const char *buf, size_t len, size_t want_idx, const char *want) {
  size_t idx = 0u, pos = 0u;
  while (pos < len) {
    const char *z = (const char *)memchr(buf + pos, '\0', len - pos);
    size_t slen = z ? (size_t)(z - (buf + pos)) : (len - pos);
    if (idx == want_idx) {
      return strlen(want) == slen && (slen == 0u || memcmp(buf + pos, want, slen) == 0);
    }
    idx++;
    if (!z) break;
    pos = (size_t)(z - buf) + 1u;
  }
  return 0;
}

static void check_live_child_argv(const char *exe, char *const cargv[], size_t want_argc, uint32_t self_pid, size_t bounded_fail_cap) {
  int out_pfd[2] = {-1, -1}, in_pfd[2] = {-1, -1};
  CHECK(pipe(out_pfd) == 0);
  CHECK(pipe(in_pfd) == 0);
  pid_t cp = fork();
  CHECK(cp >= 0);
  if (cp == 0) {
    close(out_pfd[0]);
    close(in_pfd[1]);
    if (dup2(in_pfd[0], STDIN_FILENO) < 0 || dup2(out_pfd[1], STDOUT_FILENO) < 0) _exit(126);
    close(in_pfd[0]);
    close(out_pfd[1]);
    char *cenv[] = {
      "VV_TEST_HOLD_ARGV=1",
      "VV_CANARY_ENV=MUST_NOT_LEAK_INTO_ARGV",
      "PATH=/usr/bin:/bin",
      NULL
    };
    execve(exe, cargv, cenv);
    _exit(127);
  }
  close(out_pfd[1]);
  close(in_pfd[0]);
  char ready = 0;
  ssize_t rn = read(out_pfd[0], &ready, 1);
  close(out_pfd[0]);
  CHECK(rn == 1 && ready == 'R');

  uint32_t c_ppid = 0u;
  char c_comm[PATH_MAX] = "";
  char *c_argv = NULL;
  size_t c_argv_len = 0u;
  int e = 0;
  CHECK(vv_proc_info((uint32_t)cp, &c_ppid, c_comm, sizeof(c_comm), &c_argv, &c_argv_len, &e) == VV_OK);
  CHECK(c_ppid == self_pid && c_comm[0] != '\0' && c_argv != NULL && c_argv_len > 0u);
  CHECK(count_nul_tokens(c_argv, c_argv_len) == want_argc);
  for (size_t i = 0u; i < want_argc; i++) {
    CHECK(nul_token_equals(c_argv, c_argv_len, i, cargv[i]) == 1);
  }
  CHECK(find_nul_token(c_argv, c_argv_len, "VV_TEST_HOLD_ARGV=1") == 0);
  CHECK(find_nul_token(c_argv, c_argv_len, "VV_CANARY_ENV=MUST_NOT_LEAK_INTO_ARGV") == 0);
  vv_free_buf(c_argv, c_argv_len);

  if (bounded_fail_cap > 0u) {
    char *ov_argv = NULL;
    size_t ov_len = 99u;
    int oe = 0;
    CHECK(vv_proc_info_bounded((uint32_t)cp, &c_ppid, c_comm, sizeof(c_comm), &ov_argv, &ov_len, bounded_fail_cap, &oe) == VV_ERR_OS);
    CHECK(oe == EOVERFLOW && ov_argv == NULL && ov_len == 0u);
  }

  close(in_pfd[1]);
  int wst = 0;
  while (waitpid(cp, &wst, 0) < 0 && errno == EINTR) {}
  CHECK(WIFEXITED(wst) && WEXITSTATUS(wst) == 0);
}

static void test_ambient_env(void) {
  char *buf = NULL;
  size_t len = 0u, count = 0u;
  int e = 0;
  CHECK(vv_ambient_env(NULL, &len, &count, &e) == VV_ERR_INVALID);
  CHECK(vv_ambient_env(&buf, NULL, &count, &e) == VV_ERR_INVALID);
  vv_free_buf(NULL, 0u);
  CHECK(setenv("VANDV_TEST_AMBIENT_SECRET", "in-memory-only-42", 1) == 0);
  CHECK(vv_ambient_env(&buf, &len, &count, &e) == VV_OK);
  CHECK(buf != NULL && len > 0u && count > 0u);
  CHECK(find_nul_token(buf, len, "VANDV_TEST_AMBIENT_SECRET=in-memory-only-42") == 1);
  vv_free_buf(buf, len);
  CHECK(run_child_check(child_null_environ_test, NULL) == 0);
}

static void test_rlimit_and_ancestry(const char *self_exe, const char *base) {
  uint32_t pid = 0, ppid = 0, tty = 0, obs_ppid = 0, grand_ppid = 0, init_ppid = 99u;
  char comm[PATH_MAX] = "", pcomm[PATH_MAX] = "", init_comm[PATH_MAX] = "";
  char *argv_buf = NULL, *p_argv_buf = NULL, *tiny_argv = NULL, *init_argv = NULL;
  size_t argv_len = 0u, p_argv_len = 0u, tiny_len = 99u, init_argv_len = 0u;
  int e = 0;

  CHECK(run_child_check(child_rlimit_test, NULL) == 0);

  vv_caller_ids(&pid, &ppid, &tty);
  CHECK(pid == (uint32_t)getpid());
  CHECK(ppid == (uint32_t)getppid());
  CHECK(((tty & VV_TTY_STDIN) != 0) == (isatty(STDIN_FILENO) == 1));

  CHECK(vv_proc_info(pid, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_OK);
  CHECK(obs_ppid == ppid && comm[0] != '\0' && argv_buf != NULL && argv_len > 0u);
  vv_free_buf(argv_buf, argv_len);
  argv_buf = NULL;
  CHECK(vv_proc_info(pid, &obs_ppid, comm, sizeof(comm), NULL, NULL, &e) == VV_OK);
  /* Bounded truncation must fail closed with VV_ERR_OS (EOVERFLOW), never returning partial argv as VV_OK. */
  CHECK(vv_proc_info_bounded(pid, &obs_ppid, comm, sizeof(comm), &tiny_argv, &tiny_len, 4u, &e) == VV_ERR_OS);
  CHECK(e == EOVERFLOW && tiny_argv == NULL && tiny_len == 0u);
  CHECK(vv_proc_info_bounded(pid, &obs_ppid, comm, sizeof(comm), &tiny_argv, &tiny_len, 0u, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info_bounded(pid, &obs_ppid, comm, sizeof(comm), &tiny_argv, &tiny_len, (size_t)VV_PROC_ARGV_MAX_CAP + 1u, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(pid, &obs_ppid, comm, sizeof(comm), NULL, &argv_len, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(pid, &obs_ppid, comm, sizeof(comm), &argv_buf, NULL, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(ppid, &grand_ppid, pcomm, sizeof(pcomm), &p_argv_buf, &p_argv_len, &e) == VV_OK);
  CHECK(pcomm[0] != '\0');
  vv_free_buf(p_argv_buf, p_argv_len);
  CHECK(vv_proc_info(1u, &init_ppid, init_comm, sizeof(init_comm), &init_argv, &init_argv_len, &e) == VV_OK);
  CHECK(init_ppid == 0u && init_comm[0] != '\0');
  vv_free_buf(init_argv, init_argv_len);
  CHECK(vv_proc_info(0u, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(0x80000000u, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(99999999u, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_ERR_NOT_FOUND);

  /* Exact argv boundaries across all 8 exec_path length modulos (normal, empty argv[0], empty argv[0..1], empty middle, envp isolation). */
  {
    char real_self[PATH_MAX], link_dir[PATH_MAX];
    CHECK(realpath(self_exe, real_self) != NULL);
    join2(link_dir, sizeof(link_dir), base, "argv-mod8");
    CHECK(vv_mkdir_0700(link_dir, 1, &e) == VV_OK);
    for (int pad = 0; pad < 8; pad++) {
      char link_p[PATH_MAX];
      int n = snprintf(link_p, sizeof(link_p), "%s/s%.*s", link_dir, pad, "aaaaaaaa");
      CHECK(n > 0 && (size_t)n < sizeof(link_p));
      CHECK(symlink(real_self, link_p) == 0);
      char *av_norm[] = { link_p, "arg with spaces", "A2", NULL };
      check_live_child_argv(link_p, av_norm, 3u, pid, 0u);
      char *av_emp0[] = { "", "-o", "pipefail", "/tmp/dir with spaces/claude", NULL };
      check_live_child_argv(link_p, av_emp0, 4u, pid, 0u);
      char *av_emp01[] = { "", "", "A2", NULL };
      check_live_child_argv(link_p, av_emp01, 3u, pid, 0u);
      char *av_mid[] = { link_p, "", "A2", NULL };
      check_live_child_argv(link_p, av_mid, 3u, pid, 0u);
    }

    /* >256 KiB multi-argument argv (~300 KiB, works on both macOS and Linux) captured in full; 256 KiB cap fails closed with EOVERFLOW. */
    {
      size_t chunk_len = 102400u;
      char *pad100k = (char *)malloc(chunk_len + 1u);
      CHECK(pad100k != NULL);
      memset(pad100k, 'x', chunk_len);
      pad100k[chunk_len] = '\0';
      char *av_300k[] = {
        real_self,
        "--rcfile", pad100k,
        "--rcfile", pad100k,
        "--rcfile", pad100k,
        "/tmp/after-300k/claude",
        NULL
      };
      check_live_child_argv(real_self, av_300k, 8u, pid, 262144u);
      free(pad100k);
    }

#if defined(__APPLE__)
    /* >256 KiB single argv[0] (270 KiB) captured in full on macOS; 256 KiB cap fails closed with EOVERFLOW. */
    {
      size_t huge_len = 276480u;
      char *pad270k = (char *)malloc(huge_len + 1u);
      CHECK(pad270k != NULL);
      memset(pad270k, 'z', huge_len);
      pad270k[huge_len] = '\0';
      char *av_270k[] = { pad270k, "/tmp/after-270k/claude", NULL };
      check_live_child_argv(real_self, av_270k, 2u, pid, 262144u);
      free(pad270k);
    }
#endif
  }

  /* Live /bin/sh process argv inspection with spaces and empty argv[0] + value-taking -o flag. */
  {
    char spaced_dir[PATH_MAX], script_p[PATH_MAX];
    join2(spaced_dir, sizeof(spaced_dir), base, "dir with spaces");
    CHECK(vv_mkdir_0700(spaced_dir, 1, &e) == VV_OK);
    join2(script_p, sizeof(script_p), spaced_dir, "claude");
    int sfd = -1;
    CHECK(vv_open_nofollow(script_p, VV_OPEN_CREATE_0600 | VV_OPEN_TRUNC, &sfd, &e) == VV_OK);
    const char *body = "#!/bin/sh\nprintf R\nread _done || true\n";
    CHECK(write(sfd, body, strlen(body)) == (ssize_t)strlen(body));
    CHECK(fchmod(sfd, 0700) == 0);
    CHECK(vv_close_fd(sfd, &e) == VV_OK);

    char *av_sh_norm[] = { "/bin/sh", script_p, "arg with spaces", NULL };
    check_live_child_argv("/bin/sh", av_sh_norm, 3u, pid, 0u);

    char *av_sh_emp0[] = { "", "-o", "errexit", script_p, "arg with spaces", NULL };
    check_live_child_argv("/bin/sh", av_sh_emp0, 5u, pid, 0u);
  }
}

static void test_zombie_and_exiting_proc_info(void) {
  uint32_t self_pid = (uint32_t)getpid();

  /* 1. Deterministic unwaited zombie child (SZOMB on macOS, 'Z' on Linux) via waitid(WNOWAIT). */
  {
    pid_t cp = fork();
    CHECK(cp >= 0);
    if (cp == 0) _exit(0);

    siginfo_t si;
    memset(&si, 0, sizeof(si));
    int wrc;
    do { wrc = waitid(P_PID, (id_t)cp, &si, WEXITED | WNOWAIT); } while (wrc < 0 && errno == EINTR);
    CHECK(wrc == 0);

    uint32_t obs_ppid = 99u;
    char comm[PATH_MAX] = "stale";
    char *argv_buf = NULL;
    size_t argv_len = 99u;
    int e = 0;
    CHECK(vv_proc_info((uint32_t)cp, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_ERR_NOT_FOUND);
    CHECK(e == ESRCH && obs_ppid == 0u && comm[0] == '\0' && argv_buf == NULL && argv_len == 0u);

    obs_ppid = 99u;
    snprintf(comm, sizeof(comm), "stale");
    e = 0;
    CHECK(vv_proc_info((uint32_t)cp, &obs_ppid, comm, sizeof(comm), NULL, NULL, &e) == VV_ERR_NOT_FOUND);
    CHECK(e == ESRCH && obs_ppid == 0u && comm[0] == '\0');

    obs_ppid = 99u;
    snprintf(comm, sizeof(comm), "stale");
    argv_buf = NULL;
    argv_len = 99u;
    e = 0;
    CHECK(vv_proc_info_bounded((uint32_t)cp, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, 4u, &e) == VV_ERR_NOT_FOUND);
    CHECK(e == ESRCH && obs_ppid == 0u && comm[0] == '\0' && argv_buf == NULL && argv_len == 0u);

    int wst = 0;
    while (waitpid(cp, &wst, 0) < 0 && errno == EINTR) {}
    CHECK(WIFEXITED(wst) && WEXITSTATUS(wst) == 0);

    obs_ppid = 99u;
    snprintf(comm, sizeof(comm), "stale");
    argv_buf = NULL;
    argv_len = 99u;
    e = 0;
    CHECK(vv_proc_info((uint32_t)cp, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e) == VV_ERR_NOT_FOUND);
    CHECK(obs_ppid == 0u && comm[0] == '\0' && argv_buf == NULL && argv_len == 0u);
  }

  /* 2. Rapidly exiting child transition race must never surface VV_ERR_OS (e.g. EINVAL). */
  for (int iter = 0; iter < 24; iter++) {
    pid_t cp = fork();
    CHECK(cp >= 0);
    if (cp == 0) _exit(0);

    int saw_not_found = 0;
    uint64_t t0 = mono_ms_now();
    while (mono_ms_now() - t0 < 2000u) {
      uint32_t obs_ppid = 0u;
      char comm[PATH_MAX] = "";
      char *argv_buf = NULL;
      size_t argv_len = 0u;
      int e = 0;
      int rc = vv_proc_info((uint32_t)cp, &obs_ppid, comm, sizeof(comm), &argv_buf, &argv_len, &e);
      if (rc == VV_OK) {
        CHECK(obs_ppid == self_pid);
        vv_free_buf(argv_buf, argv_len);
      } else {
        if (rc != VV_ERR_NOT_FOUND) {
          fprintf(stderr, "rapid-exit iter=%d unexpected rc=%d oe=%d (errno=%d)\n", iter, rc, e, errno);
        }
        CHECK(rc == VV_ERR_NOT_FOUND);
        CHECK((e == ESRCH || e == ENOENT) && obs_ppid == 0u && comm[0] == '\0' && argv_buf == NULL && argv_len == 0u);
        saw_not_found = 1;
        break;
      }
    }
    CHECK(saw_not_found == 1);

    int wst = 0;
    while (waitpid(cp, &wst, 0) < 0 && errno == EINTR) {}
    CHECK(WIFEXITED(wst) && WEXITSTATUS(wst) == 0);
  }
}

int main(int argc, char **argv) {
  if (getenv("VV_TEST_HOLD_ARGV") != NULL) {
    char ready = 'R', done = 0;
    if (write(STDOUT_FILENO, &ready, 1) != 1) return 1;
    if (read(STDIN_FILENO, &done, 1) < 0) return 0;
    return 0;
  }
  if (argc != 2 || !argv[1] || !argv[1][0]) {
    fprintf(stderr, "usage: %s <temp-dir>\n", argv[0]);
    return 2;
  }
  test_modes_and_umask(argv[1]);
  test_symlink_and_confinement(argv[1]);
  test_flock_and_inode_mismatch(argv[1]);
  test_fsync_and_local_fs(argv[1]);
  test_pgid_reaping_and_env(argv[1]);
  test_pgid_multithreaded(argv[1]);
  test_ambient_env();
  test_rlimit_and_ancestry(argv[0], argv[1]);
  test_zombie_and_exiting_proc_info();
  printf("test_posix (C/ASan+UBSan): all POSIX FFI checks passed\n");
  return 0;
}
