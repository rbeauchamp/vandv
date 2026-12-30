#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#elif defined(__linux__)
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#endif
#include "vandv_sqlite.h"
#include "sqlite3.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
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

typedef struct {
  int count;
  int64_t last_i64;
  char last_txt[256];
  int saw_null;
} row_acc_t;

static int collect_cb(void *ctx, size_t ncols, const vv_sql_val_t *vals) {
  row_acc_t *acc = (row_acc_t *)ctx;
  acc->count++;
  if (ncols >= 1 && vals[0].kind == VV_SQL_VAL_INT) acc->last_i64 = vals[0].int_val;
  if (ncols >= 2) {
    if (vals[1].kind == VV_SQL_VAL_NULL) acc->saw_null = 1;
    else if (vals[1].kind == VV_SQL_VAL_TEXT) {
      size_t n = vals[1].text_len < sizeof(acc->last_txt) - 1 ? vals[1].text_len : sizeof(acc->last_txt) - 1;
      memcpy(acc->last_txt, vals[1].text_val, n);
      acc->last_txt[n] = '\0';
    }
  }
  return 0;
}

static int single_text_cb(void *ctx, size_t ncols, const vv_sql_val_t *vals) {
  row_acc_t *acc = (row_acc_t *)ctx;
  if (ncols >= 1 && vals[0].kind == VV_SQL_VAL_TEXT) {
    size_t n = vals[0].text_len < sizeof(acc->last_txt) - 1 ? vals[0].text_len : sizeof(acc->last_txt) - 1;
    memcpy(acc->last_txt, vals[0].text_val, n);
    acc->last_txt[n] = '\0';
    acc->count++;
  }
  return 0;
}

static int single_int_cb(void *ctx, size_t ncols, const vv_sql_val_t *vals) {
  row_acc_t *acc = (row_acc_t *)ctx;
  if (ncols >= 1 && vals[0].kind == VV_SQL_VAL_INT) {
    acc->last_i64 = vals[0].int_val;
    acc->count++;
  }
  return 0;
}

static void test_compile_options(void) {
  sqlite3 *uri_db = NULL;
  CHECK(sqlite3_compileoption_used("DISABLE_LFS") == 1);
  CHECK(sqlite3_compileoption_used("DQS=0") == 1);
  CHECK(sqlite3_compileoption_used("DEFAULT_MEMSTATUS=0") == 1);
  CHECK(sqlite3_compileoption_used("DEFAULT_FILE_PERMISSIONS=0600") == 1);
  CHECK(sqlite3_compileoption_used("OMIT_LOAD_EXTENSION") == 1);
  CHECK(sqlite3_compileoption_used("OMIT_DEPRECATED") == 1);
  CHECK(sqlite3_compileoption_used("THREADSAFE=1") == 1);
  CHECK(sqlite3_compileoption_used("TEMP_STORE=2") == 1);
  /* Behavioral proof that SQLITE_USE_URI=0 disables URI filename interpretation. */
  CHECK(sqlite3_open_v2("file:nonexistent_uri_probe?mode=memory", &uri_db, SQLITE_OPEN_READONLY, NULL) != SQLITE_OK);
  if (uri_db) sqlite3_close(uri_db);
}

static void test_cold_ro_and_symlinks(const char *base) {
  char missing_dir[PATH_MAX], missing_db[PATH_MAX], link_db[PATH_MAX], target_db[PATH_MAX], fifo_p[PATH_MAX];
  char eb[256];
  struct stat st;
  sqlite3 *db = NULL;
  int rc = 0, sq = 0;

  join2(missing_dir, sizeof(missing_dir), base, "no-such-home");
  join2(missing_db, sizeof(missing_db), missing_dir, "state.sqlite3");
  rc = vv_sql_open_ro(missing_db, &db, &sq, eb, sizeof(eb));
  CHECK(rc == VV_SQL_ERR_NOT_FOUND && db == NULL);
  CHECK(lstat(missing_dir, &st) == -1 && errno == ENOENT);
  CHECK(lstat(missing_db, &st) == -1 && errno == ENOENT);

  join2(target_db, sizeof(target_db), base, "real_target.db");
  join2(link_db, sizeof(link_db), base, "sym.db");
  CHECK(symlink(target_db, link_db) == 0);
  CHECK(vv_sql_open_rw(link_db, &db, &sq, eb, sizeof(eb)) == VV_SQL_ERR_SYMLINK && db == NULL);
  CHECK(vv_sql_open_ro(link_db, &db, &sq, eb, sizeof(eb)) == VV_SQL_ERR_SYMLINK && db == NULL);

  join2(fifo_p, sizeof(fifo_p), base, "pipe.db");
  CHECK(mkfifo(fifo_p, 0600) == 0);
  CHECK(vv_sql_open_rw(fifo_p, &db, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && db == NULL);
  CHECK(vv_sql_open_ro(fifo_p, &db, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && db == NULL);
}

static void test_pragmas_params_rollback_and_modes(const char *base) {
  char dirp[PATH_MAX], dbp[PATH_MAX], walp[PATH_MAX], shmp[PATH_MAX], eb[256];
  sqlite3 *db = NULL, *ro = NULL;
  struct stat st;
  row_acc_t acc;
  int sq = 0, os_e = 0;
  mode_t orig = umask(0022);

  join2(dirp, sizeof(dirp), base, "store-rw");
  CHECK(mkdir(dirp, 0700) == 0);
  join2(dbp, sizeof(dbp), dirp, "state.sqlite3");
  append_suffix(walp, sizeof(walp), dbp, "-wal");
  append_suffix(shmp, sizeof(shmp), dbp, "-shm");

  /* Test hostile umask 0277 does not get mutated and files still end up exact 0600. */
  umask(0277);
  CHECK(vv_sql_open_rw(dbp, &db, &sq, eb, sizeof(eb)) == VV_SQL_OK && db != NULL);
  CHECK(get_umask() == 0277);
  CHECK(lstat(dbp, &st) == 0 && S_ISREG(st.st_mode) && (st.st_mode & 07777) == 0600);

  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(db, "PRAGMA journal_mode;", NULL, 0, single_text_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 1 && strcmp(acc.last_txt, "wal") == 0);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(db, "PRAGMA synchronous;", NULL, 0, single_int_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 1 && acc.last_i64 == 2);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(db, "PRAGMA fullfsync;", NULL, 0, single_int_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 1 && acc.last_i64 == 1);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(db, "PRAGMA foreign_keys;", NULL, 0, single_int_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 1 && acc.last_i64 == 1);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(db, "PRAGMA busy_timeout;", NULL, 0, single_int_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 1 && acc.last_i64 == 5000);

  CHECK(vv_sql_exec_params(db, "BEGIN IMMEDIATE", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "CREATE TABLE parent (id INTEGER PRIMARY KEY NOT NULL, note TEXT)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "CREATE TABLE child (id INTEGER PRIMARY KEY NOT NULL, pid INTEGER NOT NULL REFERENCES parent(id))", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "COMMIT", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_OK);
  CHECK(lstat(dbp, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(lstat(walp, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(lstat(shmp, &st) == 0 && (st.st_mode & 07777) == 0600);

  /* Parameterized insert with SQL injection payload + NULL + negative int64. */
  const char *inj = "'; DROP TABLE parent; --";
  vv_sql_val_t p1[2] = {
    { VV_SQL_VAL_INT, -42, NULL, 0 },
    { VV_SQL_VAL_TEXT, 0, inj, strlen(inj) }
  };
  vv_sql_val_t p2[2] = {
    { VV_SQL_VAL_INT, 9007199254740993LL, NULL, 0 },
    { VV_SQL_VAL_NULL, 0, NULL, 0 }
  };
  CHECK(vv_sql_exec_params(db, "BEGIN IMMEDIATE", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO parent (id, note) VALUES (?1, ?2)", p1, 2, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO parent (id, note) VALUES (?1, ?2)", p2, 2, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "COMMIT", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);

  /* Multi-statement SQL, empty SQL, and parameter count mismatch fail closed. */
  CHECK(vv_sql_exec_params(db, "   ", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_ERR_INVALID);
  CHECK(vv_sql_exec_params(db, "INSERT INTO parent VALUES (1, 'a'); DROP TABLE parent;", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_ERR_INVALID);
  CHECK(vv_sql_exec_params(db, "INSERT INTO parent (id, note) VALUES (?1, ?2)", p1, 1, &sq, eb, sizeof(eb)) == VV_SQL_ERR_INVALID);
  CHECK(vv_sql_exec_params(db, "SELECT id FROM parent", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_ERR_INVALID);

  /* Foreign key constraint + atomic rollback. */
  vv_sql_val_t p3[2] = { { VV_SQL_VAL_INT, 7, NULL, 0 }, { VV_SQL_VAL_TEXT, 0, "rolled", 6 } };
  vv_sql_val_t bad_fk[2] = { { VV_SQL_VAL_INT, 1, NULL, 0 }, { VV_SQL_VAL_INT, 99999, NULL, 0 } };
  CHECK(vv_sql_exec_params(db, "BEGIN IMMEDIATE", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO parent (id, note) VALUES (?1, ?2)", p3, 2, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO child (id, pid) VALUES (?1, ?2)", bad_fk, 2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_CONSTRAINT);
  CHECK(vv_sql_exec_params(db, "ROLLBACK", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);

  /* Read-only connection verifies exact rows, rollback isolation, and rejects writes. */
  CHECK(vv_sql_open_ro(dbp, &ro, &sq, eb, sizeof(eb)) == VV_SQL_OK && ro != NULL);
  CHECK(vv_sql_exec_params(ro, "BEGIN", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(ro, "SELECT id, note FROM parent ORDER BY id ASC", NULL, 0, collect_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(ro, "COMMIT", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 2 && acc.last_i64 == 9007199254740993LL && acc.saw_null == 1 && strcmp(acc.last_txt, inj) == 0);
  CHECK(vv_sql_exec_params(ro, "INSERT INTO parent (id, note) VALUES (?1, ?2)", p3, 2, &sq, eb, sizeof(eb)) != VV_SQL_OK);

  CHECK(vv_sql_close(ro, &sq) == VV_SQL_OK);
  CHECK(vv_sql_close(db, &sq) == VV_SQL_OK);

  /* Cold read-only open after cleanly closed RW WAL DB succeeds and preserves 0600 modes. */
  CHECK(vv_sql_open_ro(dbp, &ro, &sq, eb, sizeof(eb)) == VV_SQL_OK && ro != NULL);
  memset(&acc, 0, sizeof(acc));
  CHECK(vv_sql_query_params(ro, "SELECT id, note FROM parent ORDER BY id ASC", NULL, 0, collect_cb, &acc, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(acc.count == 2 && acc.last_i64 == 9007199254740993LL && acc.saw_null == 1);
  CHECK(vv_sql_close(ro, &sq) == VV_SQL_OK);
  CHECK(lstat(dbp, &st) == 0 && (st.st_mode & 07777) == 0600);
  if (lstat(shmp, &st) == 0) CHECK((st.st_mode & 07777) == 0600);

  umask(orig);
}

static void test_symlinked_wal_sidecar(const char *base) {
  char dirp[PATH_MAX], dbp[PATH_MAX], walp[PATH_MAX], eb[256];
  sqlite3 *db = NULL, *ro = NULL;
  int sq = 0;

  join2(dirp, sizeof(dirp), base, "store-sym-wal");
  CHECK(mkdir(dirp, 0700) == 0);
  join2(dbp, sizeof(dbp), dirp, "state.sqlite3");
  append_suffix(walp, sizeof(walp), dbp, "-wal");

  CHECK(vv_sql_open_rw(dbp, &db, &sq, eb, sizeof(eb)) == VV_SQL_OK && db != NULL);
  CHECK(vv_sql_exec_params(db, "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_close(db, &sq) == VV_SQL_OK);
  db = NULL;

  /* Symlinked -wal sidecar rejected on both RW and RO open. */
  CHECK(unlink(walp) == 0 || errno == ENOENT);
  CHECK(symlink(dbp, walp) == 0);
  CHECK(vv_sql_open_rw(dbp, &db, &sq, eb, sizeof(eb)) == VV_SQL_ERR_SYMLINK && db == NULL);
  CHECK(vv_sql_open_ro(dbp, &ro, &sq, eb, sizeof(eb)) == VV_SQL_ERR_SYMLINK && ro == NULL);
  CHECK(unlink(walp) == 0);
}

static void test_concurrent_wal_multiprocess(const char *base) {
  char dirp[PATH_MAX], dbp[PATH_MAX], walp[PATH_MAX], eb[256];
  sqlite3 *db = NULL;
  int sq = 0, os_e = 0, st = 0;
  pid_t pid;

  join2(dirp, sizeof(dirp), base, "store-mp-wal");
  CHECK(mkdir(dirp, 0700) == 0);
  join2(dbp, sizeof(dbp), dirp, "state.sqlite3");
  append_suffix(walp, sizeof(walp), dbp, "-wal");

  CHECK(vv_sql_open_rw(dbp, &db, &sq, eb, sizeof(eb)) == VV_SQL_OK && db != NULL);
  CHECK(vv_sql_exec_params(db, "CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY AUTOINCREMENT, v INTEGER NOT NULL)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO events (v) VALUES (0)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);

  /* Post-open overly permissive mode fails closed without calling open()+close(). */
  int fd_wal = open(walp, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
  CHECK(fd_wal >= 0);
  CHECK(fchmod(fd_wal, 0644) == 0);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_ERR_MODE_MISMATCH);
  CHECK(fchmod(fd_wal, 0600) == 0);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_OK);
  CHECK(vv_sql_close(db, &sq) == VV_SQL_OK);
  CHECK(close(fd_wal) == 0);

  pid = fork();
  CHECK(pid >= 0);
  if (pid == 0) {
    for (int i = 0; i < 200; i++) {
      sqlite3 *ro = NULL;
      row_acc_t acc;
      memset(&acc, 0, sizeof(acc));
      int rrc = vv_sql_open_ro(dbp, &ro, &sq, eb, sizeof(eb));
      if (rrc != VV_SQL_OK || !ro) _exit(10);
      rrc = vv_sql_query_params(ro, "SELECT COUNT(*) FROM events", NULL, 0, single_int_cb, &acc, &sq, eb, sizeof(eb));
      if (rrc != VV_SQL_OK || acc.count != 1 || acc.last_i64 < 1) {
        vv_sql_close(ro, &sq);
        _exit(11);
      }
      if (vv_sql_close(ro, &sq) != VV_SQL_OK) _exit(12);
    }
    _exit(0);
  }

  for (int i = 0; i < 200; i++) {
    sqlite3 *rw = NULL;
    vv_sql_val_t vparam[1] = { { VV_SQL_VAL_INT, (int64_t)(i + 1), NULL, 0 } };
    CHECK(vv_sql_open_rw(dbp, &rw, &sq, eb, sizeof(eb)) == VV_SQL_OK && rw != NULL);
    CHECK(vv_sql_exec_params(rw, "BEGIN IMMEDIATE", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
    CHECK(vv_sql_exec_params(rw, "INSERT INTO events (v) VALUES (?1)", vparam, 1, &sq, eb, sizeof(eb)) == VV_SQL_OK);
    CHECK(vv_sql_exec_params(rw, "COMMIT", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
    CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_OK);
    CHECK(vv_sql_exec_params(rw, "BEGIN IMMEDIATE", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
    CHECK(vv_sql_exec_params(rw, "COMMIT", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
    CHECK(vv_sql_close(rw, &sq) == VV_SQL_OK);
  }

  CHECK(waitpid(pid, &st, 0) == pid);
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0);
}

static void set_fcntl_wrlck(int fd, off_t start) {
  struct flock fl;
  memset(&fl, 0, sizeof(fl));
  fl.l_type = F_WRLCK;
  fl.l_whence = SEEK_SET;
  fl.l_start = start;
  fl.l_len = 1;
  CHECK(fcntl(fd, F_SETLK, &fl) == 0);
}

static int check_fcntl_held_by(const char *path, off_t start, pid_t expected_pid) {
  int fd = open(path, O_RDWR | O_NOFOLLOW | O_CLOEXEC);
  if (fd < 0) return 0;
  struct flock fl;
  memset(&fl, 0, sizeof(fl));
  fl.l_type = F_WRLCK;
  fl.l_whence = SEEK_SET;
  fl.l_start = start;
  fl.l_len = 1;
  int ok = (fcntl(fd, F_GETLK, &fl) == 0 && fl.l_type == F_WRLCK && fl.l_pid == expected_pid);
  close(fd);
  return ok;
}

static void test_preopen_permissive_and_fcntl_preservation(const char *base) {
  char dirp[PATH_MAX], dbp[PATH_MAX], walp[PATH_MAX], shmp[PATH_MAX], eb[256];
  sqlite3 *db = NULL, *rw2 = NULL;
  struct stat st;
  int sq = 0, os_e = 0, wst = 0;

  join2(dirp, sizeof(dirp), base, "store-preopen-fcntl");
  CHECK(mkdir(dirp, 0700) == 0);
  join2(dbp, sizeof(dbp), dirp, "state.sqlite3");
  append_suffix(walp, sizeof(walp), dbp, "-wal");
  append_suffix(shmp, sizeof(shmp), dbp, "-shm");

  CHECK(vv_sql_open_rw(dbp, &db, &sq, eb, sizeof(eb)) == VV_SQL_OK && db != NULL);
  CHECK(vv_sql_exec_params(db, "CREATE TABLE t (id INTEGER PRIMARY KEY NOT NULL)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);
  CHECK(vv_sql_exec_params(db, "INSERT INTO t (id) VALUES (1)", NULL, 0, &sq, eb, sizeof(eb)) == VV_SQL_OK);

  int fd_db = open(dbp, O_RDWR | O_NOFOLLOW | O_CLOEXEC);
  int fd_wal = open(walp, O_RDWR | O_NOFOLLOW | O_CLOEXEC);
  int fd_shm = open(shmp, O_RDWR | O_NOFOLLOW | O_CLOEXEC);
  CHECK(fd_db >= 0 && fd_wal >= 0 && fd_shm >= 0);

  CHECK(fchmod(fd_db, 0644) == 0);
  sq = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(fstat(fd_db, &st) == 0 && (st.st_mode & 07777) == 0644);
  CHECK(fchmod(fd_db, 0600) == 0);

  CHECK(fchmod(fd_wal, 0644) == 0);
  sq = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(fstat(fd_wal, &st) == 0 && (st.st_mode & 07777) == 0644);
  CHECK(fchmod(fd_wal, 0600) == 0);

  CHECK(fchmod(fd_shm, 0644) == 0);
  sq = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(fstat(fd_shm, &st) == 0 && (st.st_mode & 07777) == 0644);
  CHECK(fchmod(fd_shm, 0600) == 0);

  set_fcntl_wrlck(fd_db, (off_t)0x20000000);
  set_fcntl_wrlck(fd_wal, (off_t)4096);
  set_fcntl_wrlck(fd_shm, (off_t)4096);

  /* Overly restrictive 0400 on db, -wal, or -shm fails closed without mode mutation or fcntl lock loss. */
  CHECK(fchmod(fd_db, 0400) == 0);
  sq = 0;
  os_e = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_ERR_MODE_MISMATCH && os_e == EPERM);
  CHECK(fstat(fd_db, &st) == 0 && (st.st_mode & 07777) == 0400);
  CHECK(fchmod(fd_db, 0600) == 0);

  CHECK(fchmod(fd_wal, 0400) == 0);
  sq = 0;
  os_e = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_ERR_MODE_MISMATCH && os_e == EPERM);
  CHECK(fstat(fd_wal, &st) == 0 && (st.st_mode & 07777) == 0400);
  CHECK(fchmod(fd_wal, 0600) == 0);

  CHECK(fchmod(fd_shm, 0400) == 0);
  sq = 0;
  os_e = 0;
  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_ERR_MODE_MISMATCH && rw2 == NULL && sq == EPERM);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_ERR_MODE_MISMATCH && os_e == EPERM);
  CHECK(fstat(fd_shm, &st) == 0 && (st.st_mode & 07777) == 0400);
  CHECK(fchmod(fd_shm, 0600) == 0);

  CHECK(vv_sql_open_rw(dbp, &rw2, &sq, eb, sizeof(eb)) == VV_SQL_OK && rw2 != NULL);
  CHECK(vv_sql_harden_sidecars(dbp, &os_e) == VV_SQL_OK);
  CHECK(fstat(fd_db, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(fstat(fd_wal, &st) == 0 && (st.st_mode & 07777) == 0600);
  CHECK(fstat(fd_shm, &st) == 0 && (st.st_mode & 07777) == 0600);

  pid_t parent_pid = getpid();
  pid_t pid = fork();
  CHECK(pid >= 0);
  if (pid == 0) {
    if (!check_fcntl_held_by(dbp, (off_t)0x20000000, parent_pid)) _exit(21);
    if (!check_fcntl_held_by(walp, (off_t)4096, parent_pid)) _exit(22);
    if (!check_fcntl_held_by(shmp, (off_t)4096, parent_pid)) _exit(23);
    _exit(0);
  }
  CHECK(waitpid(pid, &wst, 0) == pid);
  CHECK(WIFEXITED(wst) && WEXITSTATUS(wst) == 0);

  CHECK(vv_sql_close(rw2, &sq) == VV_SQL_OK);
  CHECK(vv_sql_close(db, &sq) == VV_SQL_OK);
  CHECK(close(fd_shm) == 0);
  CHECK(close(fd_wal) == 0);
  CHECK(close(fd_db) == 0);
}

int main(int argc, char **argv) {
  if (argc != 2 || !argv[1] || !argv[1][0]) {
    fprintf(stderr, "usage: %s <temp-dir>\n", argv[0]);
    return 2;
  }
  test_compile_options();
  test_cold_ro_and_symlinks(argv[1]);
  test_pragmas_params_rollback_and_modes(argv[1]);
  test_symlinked_wal_sidecar(argv[1]);
  test_preopen_permissive_and_fcntl_preservation(argv[1]);
  test_concurrent_wal_multiprocess(argv[1]);
  printf("test_sqlite (C/ASan+UBSan): all SQLite FFI checks passed\n");
  return 0;
}
