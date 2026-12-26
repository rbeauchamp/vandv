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
  CHECK(mkdir(weakd, 0755) == 0 && chmod(weakd, 0755) == 0);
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

static void test_rlimit_and_ancestry(void) {
  uint32_t pid = 0, ppid = 0, tty = 0, obs_ppid = 0, grand_ppid = 0;
  char comm[PATH_MAX] = "", pcomm[PATH_MAX] = "";
  int e = 0;

  CHECK(run_child_check(child_rlimit_test, NULL) == 0);

  vv_caller_ids(&pid, &ppid, &tty);
  CHECK(pid == (uint32_t)getpid());
  CHECK(ppid == (uint32_t)getppid());
  CHECK(((tty & VV_TTY_STDIN) != 0) == (isatty(STDIN_FILENO) == 1));

  CHECK(vv_proc_info(pid, &obs_ppid, comm, sizeof(comm), &e) == VV_OK);
  CHECK(obs_ppid == ppid && comm[0] != '\0');
  CHECK(vv_proc_info(ppid, &grand_ppid, pcomm, sizeof(pcomm), &e) == VV_OK);
  CHECK(pcomm[0] != '\0');
  CHECK(vv_proc_info(0u, &obs_ppid, comm, sizeof(comm), &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(0x80000000u, &obs_ppid, comm, sizeof(comm), &e) == VV_ERR_INVALID);
  CHECK(vv_proc_info(99999999u, &obs_ppid, comm, sizeof(comm), &e) == VV_ERR_NOT_FOUND);
}

int main(int argc, char **argv) {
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
  test_rlimit_and_ancestry();
  printf("test_posix (C/ASan+UBSan): all POSIX FFI checks passed\n");
  return 0;
}
