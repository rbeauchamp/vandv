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

static void open_sentinel_pipe(int pfd[2]) {
  CHECK(pipe(pfd) == 0);
  CHECK(fcntl(pfd[0], F_SETFD, FD_CLOEXEC) == 0);
  CHECK(fcntl(pfd[1], F_SETFD, FD_CLOEXEC) == 0);
  int fl = fcntl(pfd[0], F_GETFL);
  CHECK(fl >= 0);
  CHECK(fcntl(pfd[0], F_SETFL, fl | O_NONBLOCK) == 0);
}

static void assert_grandchild_pipe_reaped(int rfd) {
  char ch = '\0';
  ssize_t n;
  do { n = read(rfd, &ch, 1); } while (n < 0 && errno == EINTR);
  CHECK(n == 1 && ch == 'R');
  do { n = read(rfd, &ch, 1); } while (n < 0 && errno == EINTR);
  CHECK(n == 0);
}

static void test_pgid_reaping_and_env(const char *base) {
  char outp[PATH_MAX], fifo1[PATH_MAX], fifo2[PATH_MAX];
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
  join2(fifo1, sizeof(fifo1), base, "gc1.ready");
  CHECK(mkfifo(fifo1, 0600) == 0);
  {
    int pfd[2] = { -1, -1 };
    open_sentinel_pipe(pfd);
    char *argv2[] = {
      "/bin/sh", "-c",
      "trap '' TERM; (trap '' TERM; printf R >&2; printf '1\\n' >\"$1\"; exec sleep 60) </dev/null >/dev/null & exec 2>/dev/null; read _ <\"$1\"; wait",
      "sh", fifo1, NULL
    };
    CHECK(vv_run_pgid("/bin/sh", argv2, NULL, base, -1, pfd[1], 500u, 100u, &res, &e) == VV_ERR_TIMEOUT);
    CHECK(close(pfd[1]) == 0);
    CHECK(res.timed_out == 1 && res.term_sig == SIGKILL);
    assert_grandchild_pipe_reaped(pfd[0]);
    CHECK(close(pfd[0]) == 0);
    CHECK(unlink(fifo1) == 0);
  }

  /* 3. Direct child exits 0 leaving detached orphan grandchild -> grandchild reaped immediately. */
  join2(fifo2, sizeof(fifo2), base, "gc2.ready");
  CHECK(mkfifo(fifo2, 0600) == 0);
  {
    int pfd[2] = { -1, -1 };
    open_sentinel_pipe(pfd);
    char *argv3[] = {
      "/bin/sh", "-c",
      "(printf R >&2; printf '1\\n' >\"$1\"; exec sleep 60) </dev/null >/dev/null & exec 2>/dev/null; read _ <\"$1\"",
      "sh", fifo2, NULL
    };
    CHECK(vv_run_pgid("/bin/sh", argv3, NULL, base, -1, pfd[1], 5000u, 150u, &res, &e) == VV_OK);
    CHECK(close(pfd[1]) == 0);
    CHECK(res.timed_out == 0 && res.exit_code == 0);
    assert_grandchild_pipe_reaped(pfd[0]);
    CHECK(close(pfd[0]) == 0);
    CHECK(unlink(fifo2) == 0);
  }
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

static uint64_t splitmix64_next(uint64_t *state) {
  uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

static char *alloc_exact_copy(const void *src, size_t len) {
  if (len == 0u) return NULL;
  char *p = (char *)malloc(len);
  CHECK(p != NULL);
  memcpy(p, src, len);
  return p;
}

/* Independent RFC 3629 scalar-value decoder used as an external oracle for UTF-8 tests. */
static size_t ref_utf8_scalar_len(const uint8_t *b, size_t rem, uint32_t *out_cp) {
  if (!b || rem == 0u) return 0u;
  uint32_t b0 = b[0];
  uint32_t cp = 0u;
  uint32_t min_cp = 0u;
  size_t need = 0u;
  if ((b0 & 0x80u) == 0u) {
    cp = b0;
    need = 1u;
    min_cp = 0u;
  } else if ((b0 & 0xE0u) == 0xC0u) {
    cp = b0 & 0x1Fu;
    need = 2u;
    min_cp = 0x80u;
  } else if ((b0 & 0xF0u) == 0xE0u) {
    cp = b0 & 0x0Fu;
    need = 3u;
    min_cp = 0x800u;
  } else if ((b0 & 0xF8u) == 0xF0u) {
    cp = b0 & 0x07u;
    need = 4u;
    min_cp = 0x10000u;
  } else {
    return 0u;
  }
  if (rem < need) return 0u;
  for (size_t k = 1u; k < need; k++) {
    uint32_t ck = b[k];
    if (ck < 0x80u || ck > 0xBFu) return 0u;
    cp = (cp << 6) | (ck & 0x3Fu);
  }
  if (cp < min_cp || cp > 0x10FFFFu || (cp >= 0xD800u && cp <= 0xDFFFu)) return 0u;
  if (out_cp) *out_cp = cp;
  return need;
}

static int ref_is_valid_utf8(const char *s, size_t n) {
  if (n == 0u) return 1;
  if (!s) return 0;
  const uint8_t *b = (const uint8_t *)s;
  size_t i = 0u;
  while (i < n) {
    size_t step = ref_utf8_scalar_len(b + i, n - i, NULL);
    if (step == 0u) return 0;
    i += step;
  }
  return 1;
}

static int ref_matches_lossy_utf8(const char *in, size_t n, const char *san, size_t san_len) {
  if (san_len != n) return 0;
  if (n == 0u) return san == NULL;
  if (!in || !san || san[san_len] != '\0') return 0;
  const uint8_t *b = (const uint8_t *)in;
  size_t i = 0u;
  while (i < n) {
    size_t step = ref_utf8_scalar_len(b + i, n - i, NULL);
    if (step > 0u) {
      if (memcmp(san + i, in + i, step) != 0) return 0;
      i += step;
    } else {
      if (san[i] != '?') return 0;
      i++;
    }
  }
  return 1;
}

static void check_utf8_valid_seq(const uint8_t *seq, size_t len) {
  char *exact = alloc_exact_copy(seq, len);
  CHECK(ref_utf8_scalar_len((const uint8_t *)exact, len, NULL) == len);
  CHECK(vv_utf8_char_len((const uint8_t *)exact, len) == len);
  CHECK(vv_is_valid_utf8(exact, len) == 1);
  char *san = NULL;
  size_t san_len = 99u;
  int e = -1;
  CHECK(vv_sanitize_utf8_lossy(exact, len, &san, &san_len, &e) == VV_OK);
  CHECK(e == 0 && san != NULL && san_len == len && san[san_len] == '\0');
  CHECK(memcmp(san, exact, len) == 0);
  CHECK(ref_is_valid_utf8(san, san_len) == 1);
  CHECK(ref_matches_lossy_utf8(exact, len, san, san_len) == 1);
  vv_free_buf(san, san_len);
  free(exact);
}

static void check_utf8_invalid_seq(const uint8_t *seq, size_t len, const char *want_san, size_t want_len) {
  char *exact = alloc_exact_copy(seq, len);
  CHECK(ref_is_valid_utf8(exact, len) == 0);
  CHECK(vv_is_valid_utf8(exact, len) == 0);
  char *san = NULL;
  size_t san_len = 99u;
  int e = -1;
  CHECK(vv_sanitize_utf8_lossy(exact, len, &san, &san_len, &e) == VV_OK);
  CHECK(e == 0 && san != NULL && san_len == want_len && san[san_len] == '\0');
  CHECK(ref_is_valid_utf8(san, san_len) == 1);
  CHECK(ref_matches_lossy_utf8(exact, len, san, san_len) == 1);
  if (want_san != NULL) {
    CHECK(memcmp(san, want_san, want_len) == 0);
  }
  vv_free_buf(san, san_len);
  free(exact);
}

static void test_utf8_validation_and_sanitization(void) {
  char sentinel = 0;
  char *san = &sentinel;
  size_t san_len = 99u;
  int e = -1;

  /* Empty / NULL / invalid argument contracts. */
  CHECK(vv_utf8_char_len(NULL, 0u) == 0u);
  CHECK(vv_utf8_char_len(NULL, 4u) == 0u);
  CHECK(vv_utf8_char_len((const uint8_t *)"A", 0u) == 0u);
  CHECK(vv_is_valid_utf8(NULL, 0u) == 1);
  CHECK(vv_is_valid_utf8("", 0u) == 1);
  CHECK(vv_is_valid_utf8(NULL, 1u) == 0);
  CHECK(vv_sanitize_utf8_lossy(NULL, 0u, &san, &san_len, &e) == VV_OK && san == NULL && san_len == 0u && e == 0);
  san = &sentinel; san_len = 99u; e = -1;
  CHECK(vv_sanitize_utf8_lossy("", 0u, &san, &san_len, &e) == VV_OK && san == NULL && san_len == 0u && e == 0);
  san = &sentinel; san_len = 99u; e = -1;
  CHECK(vv_sanitize_utf8_lossy(NULL, 1u, &san, &san_len, &e) == VV_ERR_INVALID && san == NULL && san_len == 0u && e == EINVAL);
  CHECK(vv_sanitize_utf8_lossy("a", 1u, NULL, &san_len, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_sanitize_utf8_lossy("a", 1u, &san, NULL, &e) == VV_ERR_INVALID && e == EINVAL);
  san = &sentinel; san_len = 99u; e = -1;
  CHECK(vv_sanitize_utf8_lossy("a", SIZE_MAX, &san, &san_len, &e) == VV_ERR_OS && san == NULL && san_len == 0u && e == EOVERFLOW);

  /* Valid RFC 3629 boundary scalar values (1, 2, 3, and 4 bytes). */
  {
    const uint8_t u0000[] = { 0x00u };
    const uint8_t u007f[] = { 0x7Fu };
    const uint8_t u0080[] = { 0xC2u, 0x80u };
    const uint8_t u07ff[] = { 0xDFu, 0xBFu };
    const uint8_t u0800[] = { 0xE0u, 0xA0u, 0x80u };
    const uint8_t u0fff[] = { 0xE0u, 0xBFu, 0xBFu };
    const uint8_t u1000[] = { 0xE1u, 0x80u, 0x80u };
    const uint8_t ud7ff[] = { 0xEDu, 0x9Fu, 0xBFu };
    const uint8_t ue000[] = { 0xEEu, 0x80u, 0x80u };
    const uint8_t uffff[] = { 0xEFu, 0xBFu, 0xBFu };
    const uint8_t u10000[] = { 0xF0u, 0x90u, 0x80u, 0x80u };
    const uint8_t u3ffff[] = { 0xF0u, 0xBFu, 0xBFu, 0xBFu };
    const uint8_t u40000[] = { 0xF1u, 0x80u, 0x80u, 0x80u };
    const uint8_t ufffff[] = { 0xF3u, 0xBFu, 0xBFu, 0xBFu };
    const uint8_t u100000[] = { 0xF4u, 0x80u, 0x80u, 0x80u };
    const uint8_t u10ffff[] = { 0xF4u, 0x8Fu, 0xBFu, 0xBFu };
    check_utf8_valid_seq(u0000, sizeof(u0000));
    check_utf8_valid_seq(u007f, sizeof(u007f));
    check_utf8_valid_seq(u0080, sizeof(u0080));
    check_utf8_valid_seq(u07ff, sizeof(u07ff));
    check_utf8_valid_seq(u0800, sizeof(u0800));
    check_utf8_valid_seq(u0fff, sizeof(u0fff));
    check_utf8_valid_seq(u1000, sizeof(u1000));
    check_utf8_valid_seq(ud7ff, sizeof(ud7ff));
    check_utf8_valid_seq(ue000, sizeof(ue000));
    check_utf8_valid_seq(uffff, sizeof(uffff));
    check_utf8_valid_seq(u10000, sizeof(u10000));
    check_utf8_valid_seq(u3ffff, sizeof(u3ffff));
    check_utf8_valid_seq(u40000, sizeof(u40000));
    check_utf8_valid_seq(ufffff, sizeof(ufffff));
    check_utf8_valid_seq(u100000, sizeof(u100000));
    check_utf8_valid_seq(u10ffff, sizeof(u10ffff));
  }

  /* Standalone continuation bytes 0x80..0xBF. */
  for (uint32_t b = 0x80u; b <= 0xBFu; b++) {
    uint8_t seq[1] = { (uint8_t)b };
    CHECK(vv_utf8_char_len(seq, 1u) == 0u);
    check_utf8_invalid_seq(seq, 1u, "?", 1u);
  }

  /* Overlong 2-byte sequences (0xC0..0xC1). */
  for (uint32_t b0 = 0xC0u; b0 <= 0xC1u; b0++) {
    uint8_t s_lo[2] = { (uint8_t)b0, 0x80u };
    uint8_t s_hi[2] = { (uint8_t)b0, 0xBFu };
    CHECK(vv_utf8_char_len(s_lo, 2u) == 0u);
    CHECK(vv_utf8_char_len(s_hi, 2u) == 0u);
    check_utf8_invalid_seq(s_lo, 2u, "??", 2u);
    check_utf8_invalid_seq(s_hi, 2u, "??", 2u);
  }

  /* Overlong 3-byte sequences (0xE0 with 0x80..0x9F). */
  for (uint32_t b1 = 0x80u; b1 <= 0x9Fu; b1++) {
    uint8_t seq[3] = { 0xE0u, (uint8_t)b1, 0x80u };
    CHECK(vv_utf8_char_len(seq, 3u) == 0u);
    check_utf8_invalid_seq(seq, 3u, "???", 3u);
  }

  /* UTF-16 surrogates (0xED with 0xA0..0xBF, U+D800..U+DFFF). */
  for (uint32_t b1 = 0xA0u; b1 <= 0xBFu; b1++) {
    uint8_t seq_lo[3] = { 0xEDu, (uint8_t)b1, 0x80u };
    uint8_t seq_hi[3] = { 0xEDu, (uint8_t)b1, 0xBFu };
    CHECK(vv_utf8_char_len(seq_lo, 3u) == 0u);
    CHECK(vv_utf8_char_len(seq_hi, 3u) == 0u);
    check_utf8_invalid_seq(seq_lo, 3u, "???", 3u);
    check_utf8_invalid_seq(seq_hi, 3u, "???", 3u);
  }

  /* Overlong 4-byte sequences (0xF0 with 0x80..0x8F). */
  for (uint32_t b1 = 0x80u; b1 <= 0x8Fu; b1++) {
    uint8_t seq[4] = { 0xF0u, (uint8_t)b1, 0x80u, 0x80u };
    CHECK(vv_utf8_char_len(seq, 4u) == 0u);
    check_utf8_invalid_seq(seq, 4u, "????", 4u);
  }

  /* > U+10FFFF 4-byte sequences (0xF4 with 0x90..0xBF, and leads 0xF5..0xFF). */
  for (uint32_t b1 = 0x90u; b1 <= 0xBFu; b1++) {
    uint8_t seq[4] = { 0xF4u, (uint8_t)b1, 0x80u, 0x80u };
    CHECK(vv_utf8_char_len(seq, 4u) == 0u);
    check_utf8_invalid_seq(seq, 4u, "????", 4u);
  }
  for (uint32_t b0 = 0xF5u; b0 <= 0xFFu; b0++) {
    uint8_t seq[4] = { (uint8_t)b0, 0x80u, 0x80u, 0x80u };
    CHECK(vv_utf8_char_len(seq, 4u) == 0u);
    check_utf8_invalid_seq(seq, 4u, "????", 4u);
  }

  /* Truncated multi-byte sequences and two-sided (< 0x80 and >= 0xC0) invalid continuation bytes at every position. */
  {
    const uint8_t trunc2[] = { 0xC2u };
    const uint8_t trunc3a[] = { 0xE2u };
    const uint8_t trunc3b[] = { 0xE2u, 0x82u };
    const uint8_t trunc4a[] = { 0xF0u };
    const uint8_t trunc4b[] = { 0xF0u, 0x9Fu };
    const uint8_t trunc4c[] = { 0xF0u, 0x9Fu, 0x98u };
    const uint8_t mixed[] = { 'o', 'k', 0xEDu, 0xA0u, 0x80u, 0xC3u, 0xA9u, 0xFFu, '!' };
    const uint8_t mixed_want[] = { 'o', 'k', '?', '?', '?', 0xC3u, 0xA9u, '?', '!' };
    check_utf8_invalid_seq(trunc2, sizeof(trunc2), "?", 1u);
    check_utf8_invalid_seq(trunc3a, sizeof(trunc3a), "?", 1u);
    check_utf8_invalid_seq(trunc3b, sizeof(trunc3b), "??", 2u);
    check_utf8_invalid_seq(trunc4a, sizeof(trunc4a), "?", 1u);
    check_utf8_invalid_seq(trunc4b, sizeof(trunc4b), "??", 2u);
    check_utf8_invalid_seq(trunc4c, sizeof(trunc4c), "???", 3u);
    check_utf8_invalid_seq(mixed, sizeof(mixed), (const char *)mixed_want, sizeof(mixed_want));

    static const uint8_t bad_conts[] = { 0x00u, 0x41u, 0x7Fu, 0xC0u, 0xC2u, 0xFFu };
    static const uint8_t leads2[] = { 0xC2u, 0xDFu };
    for (size_t li = 0u; li < sizeof(leads2); li++) {
      for (size_t bi = 0u; bi < sizeof(bad_conts); bi++) {
        uint8_t seq[2] = { leads2[li], bad_conts[bi] };
        CHECK(vv_utf8_char_len(seq, 2u) == 0u);
        check_utf8_invalid_seq(seq, 2u, NULL, 2u);
      }
    }
    static const uint8_t leads3[] = { 0xE0u, 0xE2u, 0xEDu, 0xEFu };
    for (size_t li = 0u; li < sizeof(leads3); li++) {
      uint8_t valid_b1 = (leads3[li] == 0xE0u) ? 0xA0u : 0x80u;
      for (size_t bi = 0u; bi < sizeof(bad_conts); bi++) {
        uint8_t s_pos1[3] = { leads3[li], bad_conts[bi], 0x80u };
        uint8_t s_pos2[3] = { leads3[li], valid_b1, bad_conts[bi] };
        CHECK(vv_utf8_char_len(s_pos1, 3u) == 0u);
        CHECK(vv_utf8_char_len(s_pos2, 3u) == 0u);
        check_utf8_invalid_seq(s_pos1, 3u, NULL, 3u);
        check_utf8_invalid_seq(s_pos2, 3u, NULL, 3u);
      }
    }
    static const uint8_t leads4[] = { 0xF0u, 0xF1u, 0xF3u, 0xF4u };
    for (size_t li = 0u; li < sizeof(leads4); li++) {
      uint8_t valid_b1 = (leads4[li] == 0xF0u) ? 0x90u : 0x80u;
      for (size_t bi = 0u; bi < sizeof(bad_conts); bi++) {
        uint8_t s_pos1[4] = { leads4[li], bad_conts[bi], 0x80u, 0x80u };
        uint8_t s_pos2[4] = { leads4[li], valid_b1, bad_conts[bi], 0x80u };
        uint8_t s_pos3[4] = { leads4[li], valid_b1, 0x80u, bad_conts[bi] };
        CHECK(vv_utf8_char_len(s_pos1, 4u) == 0u);
        CHECK(vv_utf8_char_len(s_pos2, 4u) == 0u);
        CHECK(vv_utf8_char_len(s_pos3, 4u) == 0u);
        check_utf8_invalid_seq(s_pos1, 4u, NULL, 4u);
        check_utf8_invalid_seq(s_pos2, 4u, NULL, 4u);
        check_utf8_invalid_seq(s_pos3, 4u, NULL, 4u);
      }
    }

    /* Exact resync sanitization checks for ASCII embedded after invalid lead. */
    {
      const uint8_t r2[] = { 0xC2u, 0x41u };
      const uint8_t r3a[] = { 0xE2u, 0x41u, 0x80u };
      const uint8_t r3b[] = { 0xE2u, 0x82u, 0x41u };
      const uint8_t r4a[] = { 0xF1u, 0x41u, 0x80u, 0x80u };
      const uint8_t r4b[] = { 0xF0u, 0x90u, 0x41u, 0x80u };
      const uint8_t r4c[] = { 0xF0u, 0x90u, 0x80u, 0x41u };
      check_utf8_invalid_seq(r2, sizeof(r2), "?A", 2u);
      check_utf8_invalid_seq(r3a, sizeof(r3a), "?A?", 3u);
      check_utf8_invalid_seq(r3b, sizeof(r3b), "??A", 3u);
      check_utf8_invalid_seq(r4a, sizeof(r4a), "?A??", 4u);
      check_utf8_invalid_seq(r4b, sizeof(r4b), "??A?", 4u);
      check_utf8_invalid_seq(r4c, sizeof(r4c), "???A", 4u);
    }
  }
}

static void check_proc_stat_ok(const char *raw, size_t len, char want_state, uint32_t want_ppid, const char *want_comm, size_t want_comm_len) {
  char *exact = alloc_exact_copy(raw, len);
  char state = '!';
  uint32_t ppid = 0xDEADBEEFu;
  const char *comm = NULL;
  size_t comm_len = 9999u;
  int e = -1;
  CHECK(vv_parse_proc_stat_buf(exact, len, &state, &ppid, &comm, &comm_len, &e) == VV_OK);
  CHECK(e == 0 && state == want_state && ppid == want_ppid);
  CHECK(comm != NULL && comm_len == want_comm_len);
  if (want_comm_len > 0u) {
    CHECK(memcmp(comm, want_comm, want_comm_len) == 0);
  }
  CHECK(vv_parse_proc_stat_buf(exact, len, NULL, NULL, NULL, NULL, &e) == VV_OK && e == 0);
  free(exact);
}

static void check_proc_stat_fail(const char *raw, size_t len, int want_rc) {
  char sentinel = 0;
  char *exact = alloc_exact_copy(raw, len);
  char state = '!';
  uint32_t ppid = 0xDEADBEEFu;
  const char *comm = &sentinel;
  size_t comm_len = 9999u;
  int e = -1;
  CHECK(vv_parse_proc_stat_buf(exact, len, &state, &ppid, &comm, &comm_len, &e) == want_rc);
  CHECK(e == EINVAL && state == '\0' && ppid == 0u && comm == NULL && comm_len == 0u);
  free(exact);
}

static void test_proc_stat_buf_parser(void) {
  /* Valid Linux /proc/<pid>/stat shapes (exact-size, non-NUL-terminated). */
  {
    const char s1[] = "1234 (bash) S 42 1234 1234 0 -1\n";
    const char s2[] = "1 (init) S 0";
    const char s3[] = "7 () Z 1\n";
    const char s4[] = "42 (a (b) c) d) R 99 1\n";
    const char s5[] = "42 (foo\nbar) D 77\n";
    const char s6[] = "42 (cmd)   x   2147483647  0";
    check_proc_stat_ok(s1, sizeof(s1) - 1u, 'S', 42u, "bash", 4u);
    check_proc_stat_ok(s2, sizeof(s2) - 1u, 'S', 0u, "init", 4u);
    check_proc_stat_ok(s3, sizeof(s3) - 1u, 'Z', 1u, "", 0u);
    check_proc_stat_ok(s4, sizeof(s4) - 1u, 'R', 99u, "a (b) c) d", 10u);
    check_proc_stat_ok(s5, sizeof(s5) - 1u, 'D', 77u, "foo\nbar", 7u);
    check_proc_stat_ok(s6, sizeof(s6) - 1u, 'x', (uint32_t)INT_MAX, "cmd", 3u);
  }

  /* NULL / zero-length / truncated / malformed / overflow / embedded-NUL cases. */
  {
    char sentinel = 0;
    char state = '!';
    uint32_t ppid = 99u;
    const char *comm = &sentinel;
    size_t comm_len = 99u;
    int e = -1;
    CHECK(vv_parse_proc_stat_buf(NULL, 5u, &state, &ppid, &comm, &comm_len, &e) == VV_ERR_INVALID);
    CHECK(e == EINVAL && state == '\0' && ppid == 0u && comm == NULL && comm_len == 0u);
    CHECK(vv_parse_proc_stat_buf(NULL, 0u, &state, &ppid, &comm, &comm_len, &e) == VV_ERR_OS && e == EINVAL);
  }
  {
    const char *const bad_strs[] = {
      "",
      "(",
      ")",
      ") (",
      ") S 42 (",
      "123 no_parens S 1\n",
      "123 (unclosed S 1\n",
      "123 (a)",
      "123 (a) ",
      "123 (a) S",
      "123 (a) S ",
      "123 (a) S42",
      "123 (a) S\n42",
      "123 (a) S\t42",
      "123 (a) SS 42",
      "123 (a) \n 42",
      "123 (a) \n 42 0\n",
      "123 (a) \n S 42",
      "123 (a) S \n42",
      "123 (a) S -1",
      "123 (a) S +1",
      "123 (a) S abc",
      "123 (a) S 42x",
      "123 (a) S 42\t",
      "123 (a) S 2147483648\n",
      "123 (a) S 4294967295\n",
      "123 (a) S 18446744073709551616\n",
      "123 (a) S 999999999999999999999999999999\n"
    };
    for (size_t i = 0u; i < sizeof(bad_strs) / sizeof(bad_strs[0]); i++) {
      check_proc_stat_fail(bad_strs[i], strlen(bad_strs[i]), VV_ERR_OS);
    }
  }
  {
    const char nul_in_comm[] = { '1', ' ', '(', 'a', '\0', 'b', ')', ' ', 'S', ' ', '4', '2', '\n' };
    const char nul_before[] = { '1', '\0', ' ', '(', 'a', ')', ' ', 'S', ' ', '4', '2', '\n' };
    const char nul_in_state[] = { '1', ' ', '(', 'a', ')', ' ', '\0', ' ', '4', '2', '\n' };
    const char nul_smuggle[] = { '1', ' ', '(', 'a', ')', ' ', 'S', ' ', '4', '2', '\0', ')', ' ', 'Z', ' ', '9', '9', '\n' };
    const char nul_trail[] = { '1', ' ', '(', 'a', ')', ' ', 'S', ' ', '4', '2', '\0' };
    check_proc_stat_fail(nul_in_comm, sizeof(nul_in_comm), VV_ERR_OS);
    check_proc_stat_fail(nul_before, sizeof(nul_before), VV_ERR_OS);
    check_proc_stat_fail(nul_in_state, sizeof(nul_in_state), VV_ERR_OS);
    check_proc_stat_fail(nul_smuggle, sizeof(nul_smuggle), VV_ERR_OS);
    check_proc_stat_fail(nul_trail, sizeof(nul_trail), VV_ERR_OS);
  }
}

static char *build_procargs2_buf(int32_t argc_hdr, const char *exec_path, int term_exec,
                                 const char *const args[], size_t n_args,
                                 const char *const env[], size_t n_env,
                                 size_t unalign_off, size_t *out_len, char **out_base) {
  size_t elen = strlen(exec_path);
  size_t exe_field = elen + (term_exec ? 1u : 0u);
  const size_t align = sizeof(void *);
  size_t rem = exe_field % align;
  size_t pad = term_exec ? (rem == 0u ? 0u : (align - rem)) : 0u;
  size_t total = sizeof(int32_t) + exe_field + pad;
  for (size_t i = 0u; i < n_args; i++) { total += strlen(args[i]) + 1u; }
  for (size_t i = 0u; i < n_env; i++) { total += strlen(env[i]) + 1u; }
  char *base = (char *)malloc(unalign_off + total);
  CHECK(base != NULL);
  if (unalign_off > 0u) memset(base, 0xA5, unalign_off);
  char *p = base + unalign_off;
  memcpy(p, &argc_hdr, sizeof(argc_hdr));
  p += sizeof(argc_hdr);
  if (elen > 0u) { memcpy(p, exec_path, elen); p += elen; }
  if (term_exec) { *p++ = '\0'; }
  if (pad > 0u) { memset(p, 0, pad); p += pad; }
  for (size_t i = 0u; i < n_args; i++) {
    size_t l = strlen(args[i]) + 1u;
    memcpy(p, args[i], l);
    p += l;
  }
  for (size_t i = 0u; i < n_env; i++) {
    size_t l = strlen(env[i]) + 1u;
    memcpy(p, env[i], l);
    p += l;
  }
  *out_len = total;
  *out_base = base;
  return base + unalign_off;
}

static void test_mac_procargs2_buf_parser(void) {
  char sentinel = 0;
  char *argv_out = NULL;
  size_t argv_len = 0u;
  char comm[64] = "";
  int e = 0;

  /* Invalid arguments. */
  CHECK(vv_parse_mac_procargs2_buf("", 0u, comm, sizeof(comm), NULL, &argv_len, 64u, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_parse_mac_procargs2_buf("", 0u, comm, sizeof(comm), &argv_out, NULL, 64u, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_parse_mac_procargs2_buf(NULL, 4u, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_parse_mac_procargs2_buf("", 0u, NULL, 8u, &argv_out, &argv_len, 64u, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_parse_mac_procargs2_buf("", 0u, comm, sizeof(comm), &argv_out, &argv_len, 0u, &e) == VV_ERR_INVALID && e == EINVAL);
  CHECK(vv_parse_mac_procargs2_buf("", 0u, comm, sizeof(comm), &argv_out, &argv_len, (size_t)VV_PROC_ARGV_MAX_CAP + 1u, &e) == VV_ERR_INVALID && e == EINVAL);

  /* 0-length and truncated headers (0..4 bytes, exact-size heap slices). */
  CHECK(vv_parse_mac_procargs2_buf(NULL, 0u, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS && e == EOVERFLOW);
  for (size_t tlen = 1u; tlen <= 4u; tlen++) {
    uint8_t hdr[4] = { 1u, 0u, 0u, 0u };
    char *exact = alloc_exact_copy(hdr, tlen);
    argv_out = &sentinel; argv_len = 99u; e = 0;
    CHECK(vv_parse_mac_procargs2_buf(exact, tlen, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS);
    CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
    free(exact);
  }

  /* Negative and INT32_MAX argc. */
  {
    const int32_t bad_argcs[] = { -1, -42, INT32_MIN, INT32_MAX };
    for (size_t i = 0u; i < sizeof(bad_argcs) / sizeof(bad_argcs[0]); i++) {
      char buf[64];
      memset(buf, 0, sizeof(buf));
      memcpy(buf, &bad_argcs[i], sizeof(int32_t));
      char *exact = alloc_exact_copy(buf, sizeof(buf));
      comm[0] = '\0';
      argv_out = &sentinel; argv_len = 99u; e = 0;
      CHECK(vv_parse_mac_procargs2_buf(exact, sizeof(buf), comm, sizeof(comm), &argv_out, &argv_len, 4096u, &e) == VV_ERR_OS);
      CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
      free(exact);
    }
  }

  /* All 8 mod-8 alignment residues AND unaligned raw pointer offsets 0..7, empty argv[0], empty argv[0..1], envp isolation. */
  {
    const char *const env[] = { "VV_CANARY=MUST_NOT_APPEAR", "PATH=/usr/bin:/bin" };
    for (size_t pad = 0u; pad < 8u; pad++) {
      char exe_p[32];
      int n = snprintf(exe_p, sizeof(exe_p), "/b/x%.*s", (int)pad, "aaaaaaaa");
      CHECK(n > 0 && (size_t)n < sizeof(exe_p));
      const char *const av_norm[] = { exe_p, "arg with spaces", "A2" };
      const char *const av_emp0[] = { "", "-o", "pipefail" };
      const char *const av_emp01[] = { "", "", "A2" };
      const char *const av_mid[] = { exe_p, "", "A2" };
      const char *const *cases[4] = { av_norm, av_emp0, av_emp01, av_mid };
      for (size_t c = 0u; c < 4u; c++) {
        size_t raw_len = 0u;
        char *base = NULL;
        char *raw = build_procargs2_buf(3, exe_p, 1, cases[c], 3u, env, 2u, pad, &raw_len, &base);
        comm[0] = '\0';
        CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 4096u, &e) == VV_OK);
        CHECK(e == 0 && strcmp(comm, exe_p) == 0 && argv_out != NULL && argv_len > 0u);
        CHECK(count_nul_tokens(argv_out, argv_len) == 3u);
        for (size_t a = 0u; a < 3u; a++) {
          CHECK(nul_token_equals(argv_out, argv_len, a, cases[c][a]) == 1);
        }
        CHECK(find_nul_token(argv_out, argv_len, "VV_CANARY=MUST_NOT_APPEAR") == 0);
        vv_free_buf(argv_out, argv_len);
        free(base);
      }
    }
  }

  /* argc == 0 succeeds with NULL argv and populates comm_buf. */
  {
    size_t raw_len = 0u;
    char *base = NULL;
    char *raw = build_procargs2_buf(0, "/usr/bin/zero-args", 1, NULL, 0u, NULL, 0u, 3u, &raw_len, &base);
    comm[0] = '\0';
    argv_out = &sentinel; argv_len = 99u;
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_OK);
    CHECK(e == 0 && argv_out == NULL && argv_len == 0u && strcmp(comm, "/usr/bin/zero-args") == 0);
    free(base);
  }

  /* comm_buf truncation, 1-byte cap, pre-filled preservation, and NULL/0 comm_buf. */
  {
    const char *const av[] = { "a0" };
    size_t raw_len = 0u;
    char *base = NULL;
    char *raw = build_procargs2_buf(1, "/usr/local/bin/tool", 1, av, 1u, NULL, 0u, 0u, &raw_len, &base);

    char c1[2] = { '\0', 'Z' };
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, c1, 1u, &argv_out, &argv_len, 64u, &e) == VV_OK);
    CHECK(c1[0] == '\0' && c1[1] == 'Z');
    vv_free_buf(argv_out, argv_len);

    char c4[5] = { '\0', 'X', 'X', 'X', 'Z' };
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, c4, 4u, &argv_out, &argv_len, 64u, &e) == VV_OK);
    CHECK(strcmp(c4, "/us") == 0 && c4[4] == 'Z');
    vv_free_buf(argv_out, argv_len);

    char cpre[32] = "keep-me";
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, cpre, sizeof(cpre), &argv_out, &argv_len, 64u, &e) == VV_OK);
    CHECK(strcmp(cpre, "keep-me") == 0);
    vv_free_buf(argv_out, argv_len);

    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, NULL, 0u, &argv_out, &argv_len, 64u, &e) == VV_OK);
    vv_free_buf(argv_out, argv_len);

    /* Exact max_argv_bytes fit succeeds ("a0\0" == 3 bytes); 1 byte short fails closed without touching comm_buf. */
    comm[0] = '\0';
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 3u, &e) == VV_OK);
    CHECK(argv_len == 3u && strcmp(comm, "/usr/local/bin/tool") == 0);
    vv_free_buf(argv_out, argv_len);

    comm[0] = '\0';
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 2u, &e) == VV_ERR_OS);
    CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
    free(base);
  }

  /* Missing NUL terminator on exec_path, missing NUL on argv, and argc > available args. */
  {
    size_t raw_len = 0u;
    char *base = NULL;
    char *raw = build_procargs2_buf(1, "/bin/no-nul", 0, NULL, 0u, NULL, 0u, 1u, &raw_len, &base);
    comm[0] = '\0';
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS);
    CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
    free(base);

    const char *const av2[] = { "one", "two" };
    raw = build_procargs2_buf(2, "/bin/ok", 1, av2, 2u, NULL, 0u, 0u, &raw_len, &base);
    /* Drop final NUL byte from argv[1] in exact-size heap slice. */
    char *trunc_arg = alloc_exact_copy(raw, raw_len - 1u);
    comm[0] = '\0';
    CHECK(vv_parse_mac_procargs2_buf(trunc_arg, raw_len - 1u, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS);
    CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
    free(trunc_arg);
    free(base);

    /* argc=3 with only 2 args present. */
    raw = build_procargs2_buf(3, "/bin/ok", 1, av2, 2u, NULL, 0u, 0u, &raw_len, &base);
    comm[0] = '\0';
    CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS);
    CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
    free(base);

    /* Multi-arg cumulative max_argv_bytes overflow ("ab\0cd\0" == 6 bytes: 6 succeeds, 5 fails). */
    {
      const char *const av_cum[] = { "ab", "cd" };
      raw = build_procargs2_buf(2, "/bin/cum", 1, av_cum, 2u, NULL, 0u, 0u, &raw_len, &base);
      comm[0] = '\0';
      CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 6u, &e) == VV_OK);
      CHECK(argv_len == 6u && strcmp(comm, "/bin/cum") == 0);
      vv_free_buf(argv_out, argv_len);
      comm[0] = '\0';
      CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 5u, &e) == VV_ERR_OS);
      CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
      free(base);
    }

    /* argc > max_argv_bytes with enough NUL bytes in buffer; empty exec_path; mid-padding truncation; partial padding. */
    {
      const char *const av5_empty[] = { "", "", "", "", "" };
      raw = build_procargs2_buf(5, "", 1, av5_empty, 5u, NULL, 0u, 0u, &raw_len, &base);
      comm[0] = '\0';
      CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 4u, &e) == VV_ERR_OS);
      CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
      CHECK(vv_parse_mac_procargs2_buf(raw, raw_len, comm, sizeof(comm), &argv_out, &argv_len, 5u, &e) == VV_OK);
      CHECK(argv_len == 5u && count_nul_tokens(argv_out, argv_len) == 5u && comm[0] == '\0');
      vv_free_buf(argv_out, argv_len);
      free(base);

      /* Buffer ending mid-padding after exec_path ("abcd\0\0\0") with argc=1 fails closed. */
      {
        uint8_t mid_pad[11] = { 1u, 0u, 0u, 0u, 'a', 'b', 'c', 'd', 0u, 0u, 0u };
        int32_t one = 1;
        memcpy(mid_pad, &one, sizeof(one));
        char *exact = alloc_exact_copy(mid_pad, sizeof(mid_pad));
        comm[0] = '\0';
        CHECK(vv_parse_mac_procargs2_buf(exact, sizeof(mid_pad), comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_ERR_OS);
        CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u && comm[0] == '\0');
        free(exact);
      }

      /* Partial NUL padding (1 NUL instead of 3) followed immediately by argv[0] parses argv[0]. */
      {
        uint8_t part_pad[13] = { 0u, 0u, 0u, 0u, 'a', 'b', 'c', 'd', 0u, 0u, 'a', '0', 0u };
        int32_t one = 1;
        memcpy(part_pad, &one, sizeof(one));
        char *exact = alloc_exact_copy(part_pad, sizeof(part_pad));
        comm[0] = '\0';
        CHECK(vv_parse_mac_procargs2_buf(exact, sizeof(part_pad), comm, sizeof(comm), &argv_out, &argv_len, 64u, &e) == VV_OK);
        CHECK(strcmp(comm, "abcd") == 0 && argv_len == 3u && nul_token_equals(argv_out, argv_len, 0u, "a0") == 1);
        vv_free_buf(argv_out, argv_len);
        free(exact);
      }
    }
  }
}

static size_t choose_corpus_len(uint64_t *rng, size_t iter) {
  if (iter < 64u) return iter;
  if (iter == 64u) return 4095u;
  if (iter == 65u) return 4096u;
  uint64_t r = splitmix64_next(rng);
  if ((r & 3u) == 0u) return (size_t)((r >> 2) % 129u);
  return (size_t)((r >> 2) % 4097u);
}

static void test_seeded_adversarial_corpus(void) {
  enum { CORPUS_ITERS = 10000 };
  char sentinel = 0;
  uint64_t rng = 0x56414E44563935ULL;
  size_t utf8_valid_hits = 0u, utf8_invalid_hits = 0u;
  size_t stat_ok_hits = 0u, stat_err_hits = 0u;
  size_t procargs_ok_hits = 0u, procargs_err_hits = 0u;
  static const uint8_t utf8_edge_bytes[] = {
    0x00u, 0x20u, 0x41u, 0x7Fu, 0x80u, 0x8Fu, 0x90u, 0x9Fu,
    0xA0u, 0xBFu, 0xC0u, 0xC1u, 0xC2u, 0xDFu, 0xE0u, 0xEDu,
    0xEEu, 0xEFu, 0xF0u, 0xF4u, 0xF5u, 0xFFu
  };
  static const char stat_alphabet[] = "0123456789() \n\0SRDZTx-+/abc";

  /* 1. UTF-8 validation & lossy sanitization corpus (10,000 inputs across lengths 0..4096). */
  for (size_t iter = 0u; iter < (size_t)CORPUS_ITERS; iter++) {
    size_t len = choose_corpus_len(&rng, iter);
    char *exact = len > 0u ? (char *)malloc(len) : NULL;
    CHECK(len == 0u || exact != NULL);
    unsigned mode = (unsigned)(iter % 3u);
    if (mode == 0u) {
      size_t i = 0u;
      while (i < len) {
        uint64_t v = splitmix64_next(&rng);
        size_t chunk = (len - i) < 8u ? (len - i) : 8u;
        memcpy(exact + i, &v, chunk);
        i += chunk;
      }
    } else if (mode == 1u) {
      for (size_t i = 0u; i < len; i++) {
        uint64_t v = splitmix64_next(&rng);
        exact[i] = (char)utf8_edge_bytes[v % (sizeof(utf8_edge_bytes) / sizeof(utf8_edge_bytes[0]))];
      }
    } else {
      size_t i = 0u;
      while (i < len) {
        uint64_t v = splitmix64_next(&rng);
        size_t rem = len - i;
        unsigned kind = (unsigned)(v & 7u);
        if (kind < 3u || rem == 1u) {
          exact[i++] = (char)((v >> 8) & 0x7Fu);
        } else if (kind < 5u && rem >= 2u) {
          exact[i++] = (char)(0xC2u + ((v >> 8) % 0x1Eu));
          exact[i++] = (char)(0x80u + ((v >> 16) & 0x3Fu));
        } else if (kind == 5u && rem >= 3u) {
          exact[i++] = (char)0xE2u;
          exact[i++] = (char)(0x80u + ((v >> 8) & 0x3Fu));
          exact[i++] = (char)(0x80u + ((v >> 16) & 0x3Fu));
        } else if (kind == 6u && rem >= 4u) {
          exact[i++] = (char)0xF0u;
          exact[i++] = (char)(0x90u + ((v >> 8) % 0x30u));
          exact[i++] = (char)(0x80u + ((v >> 16) & 0x3Fu));
          exact[i++] = (char)(0x80u + ((v >> 24) & 0x3Fu));
        } else {
          exact[i++] = (char)(v >> 8);
        }
      }
      if (len > 0u && (iter & 1u) != 0u) {
        size_t flips = 1u + (size_t)(splitmix64_next(&rng) % 4u);
        for (size_t f = 0u; f < flips; f++) {
          size_t pos = (size_t)(splitmix64_next(&rng) % len);
          exact[pos] = (char)utf8_edge_bytes[splitmix64_next(&rng) % (sizeof(utf8_edge_bytes) / sizeof(utf8_edge_bytes[0]))];
        }
      }
    }

    int ref_valid = ref_is_valid_utf8(exact, len);
    int valid = vv_is_valid_utf8(exact, len);
    CHECK(valid == ref_valid);
    if (ref_valid == 1) { utf8_valid_hits++; } else { utf8_invalid_hits++; }
    char *san = &sentinel;
    size_t san_len = 99u;
    int e = -1;
    CHECK(vv_sanitize_utf8_lossy(exact, len, &san, &san_len, &e) == VV_OK);
    CHECK(e == 0);
    if (len == 0u) {
      CHECK(san == NULL && san_len == 0u);
    } else {
      CHECK(san != NULL && san_len == len && san[san_len] == '\0');
      CHECK(ref_is_valid_utf8(san, san_len) == 1);
      CHECK(ref_matches_lossy_utf8(exact, len, san, san_len) == 1);
      if (ref_valid == 1) {
        CHECK(memcmp(san, exact, len) == 0);
      } else {
        CHECK(memcmp(san, exact, len) != 0);
      }
      vv_free_buf(san, san_len);
    }
    free(exact);
  }
  CHECK(utf8_valid_hits > 0u && utf8_invalid_hits > 0u);

  /* 2. /proc/<pid>/stat buffer parser corpus (10,000 inputs across lengths 0..4096). */
  for (size_t iter = 0u; iter < (size_t)CORPUS_ITERS; iter++) {
    size_t len = choose_corpus_len(&rng, iter);
    char *exact = len > 0u ? (char *)malloc(len) : NULL;
    CHECK(len == 0u || exact != NULL);
    unsigned mode = (unsigned)(iter % 3u);
    if (mode == 0u) {
      size_t i = 0u;
      while (i < len) {
        uint64_t v = splitmix64_next(&rng);
        size_t chunk = (len - i) < 8u ? (len - i) : 8u;
        memcpy(exact + i, &v, chunk);
        i += chunk;
      }
    } else if (mode == 1u) {
      for (size_t i = 0u; i < len; i++) {
        uint64_t v = splitmix64_next(&rng);
        exact[i] = stat_alphabet[v % (sizeof(stat_alphabet) - 1u)];
      }
    } else if (len > 0u) {
      size_t pos = 0u;
      uint64_t v = splitmix64_next(&rng);
      int n = snprintf(exact, len, "%u (", (unsigned)(v & 0xFFFFu));
      pos = (n > 0 && (size_t)n < len) ? (size_t)n : len;
      size_t clen = (size_t)((v >> 16) % 32u);
      for (size_t k = 0u; k < clen && pos < len; k++) {
        exact[pos++] = stat_alphabet[splitmix64_next(&rng) % (sizeof(stat_alphabet) - 1u)];
      }
      if (pos < len) {
        uint64_t pp_val = (v & 0x100000000ULL) ? ((uint64_t)INT_MAX + 1u + (v & 0xFFu)) : (v & 0x7FFFFFFFu);
        int tail = snprintf(exact + pos, len - pos, ") %c %llu 0\n",
                            "SRDZTx\n"[((v >> 24) % 7u)], (unsigned long long)pp_val);
        if (tail > 0) {
          size_t adv = (size_t)tail;
          pos = adv < (len - pos) ? (pos + adv) : len;
        }
      }
      while (pos < len) {
        exact[pos++] = (char)(0x20u + (splitmix64_next(&rng) % 95u));
      }
      if ((v & 0x200000000ULL) != 0u) {
        exact[splitmix64_next(&rng) % len] = '\0';
      }
    }

    char state = '!';
    uint32_t ppid = 0xDEADBEEFu;
    const char *comm = &sentinel;
    size_t comm_len = 9999u;
    int e = -1;
    int rc = vv_parse_proc_stat_buf(exact, len, &state, &ppid, &comm, &comm_len, &e);
    CHECK(rc == VV_OK || rc == VV_ERR_OS);
    if (rc == VV_OK) {
      stat_ok_hits++;
      CHECK(e == 0 && len > 0u && memchr(exact, '\0', len) == NULL);
      CHECK(state != '\0' && state != '\n' && ppid <= (uint32_t)INT_MAX);
      CHECK(comm != NULL && comm > exact && comm <= exact + len);
      CHECK(comm_len <= (size_t)((exact + len) - comm));
      CHECK(comm[-1] == '(' && comm + comm_len < exact + len && comm[comm_len] == ')');
      CHECK((const char *)memchr(exact, '(', len) == comm - 1);
      {
        const char *after_rp = comm + comm_len + 1;
        size_t rem_after = (size_t)((exact + len) - after_rp);
        CHECK(memchr(after_rp, ')', rem_after) == NULL);
        size_t sp = 0u;
        while (sp < rem_after && after_rp[sp] == ' ') sp++;
        CHECK(sp + 2u <= rem_after && after_rp[sp] == state && after_rp[sp + 1u] == ' ');
        sp += 2u;
        while (sp < rem_after && after_rp[sp] == ' ') sp++;
        CHECK(sp < rem_after && after_rp[sp] >= '0' && after_rp[sp] <= '9');
        uint64_t check_pp = 0u;
        while (sp < rem_after && after_rp[sp] >= '0' && after_rp[sp] <= '9') {
          check_pp = check_pp * 10u + (uint64_t)(unsigned char)(after_rp[sp] - '0');
          CHECK(check_pp <= (uint64_t)INT_MAX);
          sp++;
        }
        CHECK(check_pp == (uint64_t)ppid);
        CHECK(sp == rem_after || after_rp[sp] == ' ' || after_rp[sp] == '\n');
      }
    } else {
      stat_err_hits++;
      CHECK(e == EINVAL && state == '\0' && ppid == 0u && comm == NULL && comm_len == 0u);
    }
    free(exact);
  }
  CHECK(stat_ok_hits > 0u && stat_err_hits > 0u);

  /* 3. KERN_PROCARGS2 buffer parser corpus (10,000 inputs across lengths 0..4096, unaligned offsets 0..7). */
  {
    static const size_t comm_caps[] = { 0u, 1u, 2u, 7u, 16u, 64u, 256u };
    static const size_t argv_caps[] = { 1u, 8u, 64u, 512u, 4096u, (size_t)VV_PROC_ARGV_MAX_CAP };
    static const int32_t edge_argcs[] = { INT32_MIN, -1, 0, 1, 2, 3, 8, 64, INT32_MAX };
    for (size_t iter = 0u; iter < (size_t)CORPUS_ITERS; iter++) {
      size_t len = choose_corpus_len(&rng, iter);
      size_t unalign_off = (size_t)(iter & 7u);
      char *base = (len + unalign_off) > 0u ? (char *)malloc(len + unalign_off) : NULL;
      CHECK((len + unalign_off) == 0u || base != NULL);
      if (unalign_off > 0u) memset(base, 0x5A, unalign_off);
      char *raw = (len > 0u) ? (base + unalign_off) : NULL;
      unsigned mode = (unsigned)(iter % 3u);
      if (len > 0u) {
        if (mode == 0u) {
          size_t i = 0u;
          while (i < len) {
            uint64_t v = splitmix64_next(&rng);
            size_t chunk = (len - i) < 8u ? (len - i) : 8u;
            memcpy(raw + i, &v, chunk);
            i += chunk;
          }
        } else {
          for (size_t i = 0u; i < len; i++) {
            uint64_t v = splitmix64_next(&rng);
            raw[i] = (char)(((v & 7u) == 0u) ? 0u : (0x21u + ((v >> 3) % 94u)));
          }
          if (len >= sizeof(int32_t)) {
            int32_t hdr = (mode == 1u)
              ? edge_argcs[splitmix64_next(&rng) % (sizeof(edge_argcs) / sizeof(edge_argcs[0]))]
              : (int32_t)(splitmix64_next(&rng) % 12u);
            memcpy(raw, &hdr, sizeof(hdr));
          }
          if (mode == 2u && len > sizeof(int32_t) + 1u) {
            size_t el = (size_t)(splitmix64_next(&rng) % ((len - sizeof(int32_t) < 24u) ? (len - sizeof(int32_t)) : 24u));
            raw[sizeof(int32_t) + el] = '\0';
            size_t pad_lim = sizeof(int32_t) + el + 1u + (size_t)(splitmix64_next(&rng) % 9u);
            for (size_t k = sizeof(int32_t) + el + 1u; k < pad_lim && k < len; k++) { raw[k] = '\0'; }
          }
        }
      }

      size_t comm_cap = comm_caps[splitmix64_next(&rng) % (sizeof(comm_caps) / sizeof(comm_caps[0]))];
      size_t max_cap = argv_caps[splitmix64_next(&rng) % (sizeof(argv_caps) / sizeof(argv_caps[0]))];
      char comm_storage[257];
      memset(comm_storage, 'C', sizeof(comm_storage));
      if (comm_cap > 0u) comm_storage[0] = '\0';
      char *argv_out = &sentinel;
      size_t argv_len = 99u;
      int e = -1;
      int rc = vv_parse_mac_procargs2_buf(raw, len, comm_cap > 0u ? comm_storage : NULL, comm_cap,
                                          &argv_out, &argv_len, max_cap, &e);
      CHECK(rc == VV_OK || rc == VV_ERR_OS);
      if (comm_cap > 0u) {
        CHECK(comm_storage[comm_cap] == 'C');
      }
      if (rc == VV_OK) {
        procargs_ok_hits++;
        CHECK(e == 0 && len >= sizeof(int32_t));
        int32_t hdr_argc = 0;
        memcpy(&hdr_argc, raw, sizeof(hdr_argc));
        CHECK(hdr_argc >= 0);
        if (hdr_argc == 0) {
          CHECK(argv_out == NULL && argv_len == 0u);
        } else {
          CHECK(argv_out != NULL && argv_len > 0u && argv_len <= max_cap);
          CHECK(argv_out[argv_len - 1u] == '\0');
          CHECK(count_nul_tokens(argv_out, argv_len) == (size_t)(uint32_t)hdr_argc);
          vv_free_buf(argv_out, argv_len);
        }
        if (comm_cap > 0u) {
          CHECK(memchr(comm_storage, '\0', comm_cap) != NULL);
        }
      } else {
        procargs_err_hits++;
        CHECK(e == EOVERFLOW && argv_out == NULL && argv_len == 0u);
        if (comm_cap > 0u) {
          CHECK(comm_storage[0] == '\0');
        }
      }
      free(base);
    }
    CHECK(procargs_ok_hits > 0u && procargs_err_hits > 0u);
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
  test_utf8_validation_and_sanitization();
  test_proc_stat_buf_parser();
  test_mac_procargs2_buf_parser();
  test_seeded_adversarial_corpus();
  printf("test_posix (C/ASan+UBSan): all POSIX FFI checks passed\n");
  return 0;
}
