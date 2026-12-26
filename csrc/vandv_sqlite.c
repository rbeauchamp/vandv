#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#elif defined(__linux__)
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#endif
#include "vandv_sqlite.h"
#include "sqlite3.h"
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#ifndef VANDV_NO_LEAN_FFI
#include <pthread.h>
#include <lean/lean.h>
#endif
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

static int vv_fail(int code, int sq, const char *msg, int *orc, char *eb, size_t ecap) {
  if (orc) *orc = sq;
  if (eb && ecap > 0) snprintf(eb, ecap, "%s", msg ? msg : "");
  return code;
}
static int vv_map_sq(int sq) {
  int b = sq & 0xFF;
  if (sq == SQLITE_OK || sq == SQLITE_DONE) return VV_SQL_OK;
  return (b == SQLITE_BUSY || b == SQLITE_LOCKED) ? VV_SQL_ERR_BUSY : b == SQLITE_CONSTRAINT ? VV_SQL_ERR_CONSTRAINT : VV_SQL_ERR_SQLITE;
}
static int vv_valid_db_path(const char *p) { size_t n; return p && p[0] && (n = strlen(p)) + 5u < (size_t)PATH_MAX && p[n - 1] != '/'; }
static int vv_make_sidecars(const char *p, char *wal, size_t wcap, char *shm, size_t scap) {
  int nw, ns;
  if (!vv_valid_db_path(p)) return 0;
  nw = snprintf(wal, wcap, "%s-wal", p);
  ns = snprintf(shm, scap, "%s-shm", p);
  return nw > 0 && (size_t)nw < wcap && ns > 0 && (size_t)ns < scap;
}
static int vv_open_r(const char *p, int fl, mode_t m) { int fd; do { fd = open(p, fl, m); } while (fd < 0 && errno == EINTR); return fd; }
static int vv_harden_live_file(const char *p, int *oe) {
  struct stat st, st2;
  if (lstat(p, &st) != 0) { int e = errno; if (oe) *oe = e; return e == ENOENT ? VV_SQL_OK : e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS; }
  if (S_ISLNK(st.st_mode)) { if (oe) *oe = ELOOP; return VV_SQL_ERR_SYMLINK; }
  if (!S_ISREG(st.st_mode) || st.st_uid != geteuid()) { if (oe) *oe = EPERM; return VV_SQL_ERR_MODE_MISMATCH; }
  if ((st.st_mode & 07777) == 0600) return VV_SQL_OK;
  if ((st.st_mode & 07177) != 0) { if (oe) *oe = EPERM; return VV_SQL_ERR_MODE_MISMATCH; }
  if (fchmodat(AT_FDCWD, p, 0600, AT_SYMLINK_NOFOLLOW) != 0) {
    int e = errno;
    int notsup = (e == ENOTSUP || e == EINVAL);
#if defined(EOPNOTSUPP) && (EOPNOTSUPP != ENOTSUP)
    notsup = notsup || (e == EOPNOTSUPP);
#endif
    if (!notsup) { if (oe) *oe = e; return e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS; }
    if (chmod(p, 0600) != 0) { e = errno; if (oe) *oe = e; return VV_SQL_ERR_OS; }
  }
  if (lstat(p, &st2) != 0) { int e = errno; if (oe) *oe = e; return e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS; }
  if (!S_ISREG(st2.st_mode) || st2.st_uid != geteuid() || st2.st_dev != st.st_dev || st2.st_ino != st.st_ino || (st2.st_mode & 07777) != 0600) {
    if (oe) *oe = EPERM;
    return VV_SQL_ERR_MODE_MISMATCH;
  }
  return VV_SQL_OK;
}
static int vv_harden_preopen_file(const char *p, int create, int *oe) {
  struct stat lst;
  if (!create) return vv_harden_live_file(p, oe);
  if (lstat(p, &lst) == 0) return vv_harden_live_file(p, oe);
  {
    int e = errno;
    if (e != ENOENT) { if (oe) *oe = e; return e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS; }
  }
  int fd = vv_open_r(p, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0600);
  if (fd < 0) {
    int e = errno;
    if (e == EEXIST) return vv_harden_live_file(p, oe);
    if (oe) *oe = e;
    return e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS;
  }
  struct stat st;
  if (fstat(fd, &st) != 0) { int e = errno; close(fd); if (oe) *oe = e; return VV_SQL_ERR_OS; }
  if (!S_ISREG(st.st_mode) || st.st_uid != geteuid()) { close(fd); if (oe) *oe = EPERM; return VV_SQL_ERR_MODE_MISMATCH; }
  if ((st.st_mode & 07777) != 0600 && (fchmod(fd, 0600) != 0 || fstat(fd, &st) != 0)) { int e = errno; close(fd); if (oe) *oe = e; return VV_SQL_ERR_OS; }
  close(fd);
  if ((st.st_mode & 07777) != 0600) { if (oe) *oe = EPERM; return VV_SQL_ERR_MODE_MISMATCH; }
  return VV_SQL_OK;
}
int vv_sql_harden_sidecars(const char *path, int *out_os_err) {
  char wal[PATH_MAX], shm[PATH_MAX];
  int rc;
  if (!vv_make_sidecars(path, wal, sizeof(wal), shm, sizeof(shm))) return VV_SQL_ERR_INVALID;
  if ((rc = vv_harden_live_file(path, out_os_err)) != VV_SQL_OK) return rc;
  if ((rc = vv_harden_live_file(wal, out_os_err)) != VV_SQL_OK) return rc;
  return vv_harden_live_file(shm, out_os_err);
}
static int vv_check_ro_file(const char *p, int req, int *oe) {
  struct stat st;
  if (lstat(p, &st) != 0) { int e = errno; if (oe) *oe = e; return (e == ENOENT || e == ENOTDIR) ? (req ? VV_SQL_ERR_NOT_FOUND : VV_SQL_OK) : e == ELOOP ? VV_SQL_ERR_SYMLINK : VV_SQL_ERR_OS; }
  if (S_ISLNK(st.st_mode)) { if (oe) *oe = ELOOP; return VV_SQL_ERR_SYMLINK; }
  if (!S_ISREG(st.st_mode)) { if (oe) *oe = EPERM; return VV_SQL_ERR_MODE_MISMATCH; }
  return VV_SQL_OK;
}
static int vv_pragma_i64(sqlite3 *db, const char *sql, int64_t want, int *orc, char *eb, size_t ecap) {
  sqlite3_stmt *st = NULL;
  int rc = sqlite3_prepare_v2(db, sql, -1, &st, NULL);
  if (rc != SQLITE_OK || !st) return vv_fail(VV_SQL_ERR_PRAGMA, rc, sqlite3_errmsg(db), orc, eb, ecap);
  rc = sqlite3_step(st);
  if (rc != SQLITE_ROW || sqlite3_column_int64(st, 0) != want) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_PRAGMA, rc, "pragma integer check failed", orc, eb, ecap); }
  sqlite3_finalize(st);
  return VV_SQL_OK;
}
static int vv_pragma_txt(sqlite3 *db, const char *sql, const char *want, int *orc, char *eb, size_t ecap) {
  sqlite3_stmt *st = NULL;
  int rc = sqlite3_prepare_v2(db, sql, -1, &st, NULL);
  const unsigned char *got;
  size_t i;
  if (rc != SQLITE_OK || !st) return vv_fail(VV_SQL_ERR_PRAGMA, rc, sqlite3_errmsg(db), orc, eb, ecap);
  rc = sqlite3_step(st);
  got = rc == SQLITE_ROW ? sqlite3_column_text(st, 0) : NULL;
  if (!got) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_PRAGMA, rc, "pragma text check failed", orc, eb, ecap); }
  for (i = 0; want[i] || got[i]; i++) {
    if (tolower((unsigned char)got[i]) != tolower((unsigned char)want[i])) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_PRAGMA, rc, "pragma mode mismatch", orc, eb, ecap); }
  }
  sqlite3_finalize(st);
  return VV_SQL_OK;
}
int vv_sql_open_rw(const char *path, sqlite3 **out_db, int *out_rc, char *eb, size_t ecap) {
  sqlite3 *db = NULL;
  char wal[PATH_MAX], shm[PATH_MAX];
  int rc, os_e = 0;
  if (!out_db || !vv_make_sidecars(path, wal, sizeof(wal), shm, sizeof(shm))) return vv_fail(VV_SQL_ERR_INVALID, 0, "invalid database path", out_rc, eb, ecap);
  *out_db = NULL;
  if ((rc = vv_harden_preopen_file(path, 1, &os_e)) != VV_SQL_OK ||
      (rc = vv_harden_preopen_file(wal, 0, &os_e)) != VV_SQL_OK ||
      (rc = vv_harden_preopen_file(shm, 0, &os_e)) != VV_SQL_OK) return vv_fail(rc, os_e, "db/sidecar pre-check failed", out_rc, eb, ecap);
  rc = sqlite3_open_v2(path, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
  if (rc != SQLITE_OK || !db) {
    int mapped = rc == SQLITE_OK ? VV_SQL_ERR_SQLITE : vv_map_sq(rc);
    vv_fail(mapped, rc, db ? sqlite3_errmsg(db) : "sqlite3_open_v2 failed", out_rc, eb, ecap);
    if (db) sqlite3_close(db);
    return mapped;
  }
  if ((rc = vv_pragma_i64(db, "PRAGMA busy_timeout=5000;", 5000, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_pragma_txt(db, "PRAGMA journal_mode=WAL;", "wal", out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_sql_exec_params(db, "PRAGMA synchronous=FULL;", NULL, 0, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_pragma_i64(db, "PRAGMA synchronous;", 2, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_sql_exec_params(db, "PRAGMA fullfsync=ON;", NULL, 0, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_pragma_i64(db, "PRAGMA fullfsync;", 1, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_sql_exec_params(db, "PRAGMA foreign_keys=ON;", NULL, 0, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_pragma_i64(db, "PRAGMA foreign_keys;", 1, out_rc, eb, ecap)) != VV_SQL_OK) { sqlite3_close(db); return rc; }
  if ((rc = vv_sql_harden_sidecars(path, &os_e)) != VV_SQL_OK) { sqlite3_close(db); return vv_fail(rc, os_e, "sidecar mode hardening failed", out_rc, eb, ecap); }
  *out_db = db;
  return vv_fail(VV_SQL_OK, 0, "", out_rc, eb, ecap);
}
int vv_sql_open_ro(const char *path, sqlite3 **out_db, int *out_rc, char *eb, size_t ecap) {
  sqlite3 *db = NULL;
  char wal[PATH_MAX], shm[PATH_MAX];
  int rc, os_e = 0;
  if (!out_db || !vv_make_sidecars(path, wal, sizeof(wal), shm, sizeof(shm))) return vv_fail(VV_SQL_ERR_INVALID, 0, "invalid database path", out_rc, eb, ecap);
  *out_db = NULL;
  if ((rc = vv_check_ro_file(path, 1, &os_e)) != VV_SQL_OK ||
      (rc = vv_check_ro_file(wal, 0, &os_e)) != VV_SQL_OK ||
      (rc = vv_check_ro_file(shm, 0, &os_e)) != VV_SQL_OK) return vv_fail(rc, os_e, "read-only pre-check failed", out_rc, eb, ecap);
  rc = sqlite3_open_v2(path, &db, SQLITE_OPEN_READONLY, NULL);
  if (rc != SQLITE_OK || !db) {
    int mapped = rc == SQLITE_OK ? VV_SQL_ERR_SQLITE : vv_map_sq(rc);
    vv_fail(mapped, rc, db ? sqlite3_errmsg(db) : "sqlite3_open_v2 ro failed", out_rc, eb, ecap);
    if (db) sqlite3_close(db);
    return mapped;
  }
  if ((rc = vv_pragma_i64(db, "PRAGMA busy_timeout=5000;", 5000, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_sql_exec_params(db, "PRAGMA query_only=ON;", NULL, 0, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_pragma_i64(db, "PRAGMA query_only;", 1, out_rc, eb, ecap)) != VV_SQL_OK ||
      (rc = vv_sql_exec_params(db, "PRAGMA foreign_keys=ON;", NULL, 0, out_rc, eb, ecap)) != VV_SQL_OK) { sqlite3_close(db); return rc; }
  *out_db = db;
  return vv_fail(VV_SQL_OK, 0, "", out_rc, eb, ecap);
}
int vv_sql_close(sqlite3 *db, int *out_rc) {
  int rc;
  if (!db) { if (out_rc) *out_rc = 0; return VV_SQL_OK; }
  rc = sqlite3_close(db);
  if (out_rc) *out_rc = rc;
  return vv_map_sq(rc);
}
static int vv_prepare_bind(sqlite3 *db, const char *sql, const vv_sql_val_t *params, size_t nparams,
                           sqlite3_stmt **out_stmt, int *orc, char *eb, size_t ecap) {
  sqlite3_stmt *st = NULL;
  const char *tail = NULL;
  int rc, expected;
  size_t i;
  if (!db) return vv_fail(VV_SQL_ERR_CLOSED, 0, "database handle closed", orc, eb, ecap);
  if (!sql || !sql[0] || (nparams > 0 && !params)) return vv_fail(VV_SQL_ERR_INVALID, 0, "invalid sql or params", orc, eb, ecap);
  rc = sqlite3_prepare_v2(db, sql, -1, &st, &tail);
  if (rc != SQLITE_OK || !st) {
    int m = rc == SQLITE_OK ? VV_SQL_ERR_INVALID : vv_map_sq(rc);
    if (st) sqlite3_finalize(st);
    return vv_fail(m, rc, rc == SQLITE_OK ? "empty SQL statement" : sqlite3_errmsg(db), orc, eb, ecap);
  }
  if (tail) {
    while (*tail && isspace((unsigned char)*tail)) tail++;
    if (*tail != '\0') { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_INVALID, 0, "multiple SQL statements rejected", orc, eb, ecap); }
  }
  expected = sqlite3_bind_parameter_count(st);
  if (expected < 0 || (size_t)expected != nparams) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_INVALID, 0, "parameter count mismatch", orc, eb, ecap); }
  for (i = 0; i < nparams; i++) {
    int idx = (int)(i + 1u);
    if (params[i].kind == VV_SQL_VAL_NULL) rc = sqlite3_bind_null(st, idx);
    else if (params[i].kind == VV_SQL_VAL_INT) rc = sqlite3_bind_int64(st, idx, params[i].int_val);
    else if (params[i].kind == VV_SQL_VAL_TEXT && params[i].text_val && params[i].text_len <= (size_t)INT_MAX)
      rc = sqlite3_bind_text(st, idx, params[i].text_val, (int)params[i].text_len, SQLITE_STATIC);
    else { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_INVALID, 0, "invalid bind parameter", orc, eb, ecap); }
    if (rc != SQLITE_OK) { sqlite3_finalize(st); return vv_fail(vv_map_sq(rc), rc, sqlite3_errmsg(db), orc, eb, ecap); }
  }
  *out_stmt = st;
  return VV_SQL_OK;
}
int vv_sql_exec_params(sqlite3 *db, const char *sql, const vv_sql_val_t *params, size_t nparams, int *out_rc, char *eb, size_t ecap) {
  sqlite3_stmt *st = NULL;
  int rc = vv_prepare_bind(db, sql, params, nparams, &st, out_rc, eb, ecap);
  if (rc != VV_SQL_OK) return rc;
  rc = sqlite3_step(st);
  if (rc == SQLITE_ROW) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_INVALID, rc, "exec statement returned rows", out_rc, eb, ecap); }
  if (rc != SQLITE_DONE) { int m = vv_map_sq(rc); vv_fail(m, rc, sqlite3_errmsg(db), out_rc, eb, ecap); sqlite3_finalize(st); return m; }
  rc = sqlite3_finalize(st);
  return vv_fail(vv_map_sq(rc), rc, rc == SQLITE_OK ? "" : sqlite3_errmsg(db), out_rc, eb, ecap);
}
int vv_sql_query_params(sqlite3 *db, const char *sql, const vv_sql_val_t *params, size_t nparams,
                        vv_sql_row_cb cb, void *ctx, int *out_rc, char *eb, size_t ecap) {
  sqlite3_stmt *st = NULL;
  vv_sql_val_t sbuf[40], *vbuf = sbuf;
  int rc, ncols;
  if (!cb) return vv_fail(VV_SQL_ERR_INVALID, 0, "null row callback", out_rc, eb, ecap);
  if ((rc = vv_prepare_bind(db, sql, params, nparams, &st, out_rc, eb, ecap)) != VV_SQL_OK) return rc;
  ncols = sqlite3_column_count(st);
  if (ncols > 40 && !(vbuf = (vv_sql_val_t *)calloc((size_t)ncols, sizeof(vv_sql_val_t)))) { sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_OS, ENOMEM, "oom", out_rc, eb, ecap); }
  while ((rc = sqlite3_step(st)) == SQLITE_ROW) {
    int c;
    for (c = 0; c < ncols; c++) {
      int ty = sqlite3_column_type(st, c);
      vbuf[c].int_val = 0; vbuf[c].text_val = ""; vbuf[c].text_len = 0;
      if (ty == SQLITE_NULL) vbuf[c].kind = VV_SQL_VAL_NULL;
      else if (ty == SQLITE_INTEGER) { vbuf[c].kind = VV_SQL_VAL_INT; vbuf[c].int_val = sqlite3_column_int64(st, c); }
      else if (ty == SQLITE_TEXT) {
        const unsigned char *t = sqlite3_column_text(st, c);
        int nb = sqlite3_column_bytes(st, c);
        vbuf[c].kind = VV_SQL_VAL_TEXT; vbuf[c].text_val = t ? (const char *)t : ""; vbuf[c].text_len = (t && nb > 0) ? (size_t)nb : 0u;
      } else { if (vbuf != sbuf) free(vbuf); sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_INVALID, 0, "unsupported sqlite column type", out_rc, eb, ecap); }
    }
    if (cb(ctx, (size_t)ncols, vbuf) != 0) { if (vbuf != sbuf) free(vbuf); sqlite3_finalize(st); return vv_fail(VV_SQL_ERR_OS, ENOMEM, "row callback aborted", out_rc, eb, ecap); }
  }
  if (vbuf != sbuf) free(vbuf);
  if (rc != SQLITE_DONE) { int m = vv_map_sq(rc); vv_fail(m, rc, sqlite3_errmsg(db), out_rc, eb, ecap); sqlite3_finalize(st); return m; }
  rc = sqlite3_finalize(st);
  return vv_fail(vv_map_sq(rc), rc, rc == SQLITE_OK ? "" : sqlite3_errmsg(db), out_rc, eb, ecap);
}
#ifndef VANDV_NO_LEAN_FFI
typedef struct { sqlite3 *db; char *path; int ro; int closed; } vv_db_box_t;
static pthread_once_t g_db_cls_once = PTHREAD_ONCE_INIT;
static lean_external_class *g_db_cls = NULL;
static void vv_db_fin(void *d) { vv_db_box_t *b = (vv_db_box_t *)d; if (!b) return; if (!b->closed && b->db) sqlite3_close_v2(b->db); free(b->path); free(b); }
static void vv_db_foreach(void *d, b_lean_obj_arg f) { (void)d; (void)f; }
static void vv_init_db_cls(void) { g_db_cls = lean_register_external_class(vv_db_fin, vv_db_foreach); }
static lean_external_class *vv_db_cls(void) { pthread_once(&g_db_cls_once, vv_init_db_cls); return g_db_cls; }
static uint64_t vv_pk(int st, int sub) { return (((uint64_t)(uint32_t)st) << 32) | (uint32_t)sub; }
static int vv_lstr(b_lean_obj_arg o, const char **s, size_t *len) { const char *c = lean_string_cstr(o); size_t z = lean_string_size(o); if (z == 0 || strlen(c) != z - 1u) return 0; *s = c; if (len) *len = z - 1u; return 1; }
static lean_obj_res vv_pair(lean_obj_arg a, lean_obj_arg b) { lean_object *p = lean_alloc_ctor(0, 2, 0); lean_ctor_set(p, 0, a); lean_ctor_set(p, 1, b); return p; }
static lean_obj_res vv_res2(int rc, int sub, const char *msg) { lean_object *a = lean_box_uint64(vv_pk(rc, sub)), *b = lean_mk_string(msg ? msg : ""); return lean_io_result_mk_ok(vv_pair(a, b)); }
static lean_obj_res vv_res3(int rc, int sub, const char *msg, lean_obj_arg v) { lean_object *a = lean_box_uint64(vv_pk(rc, sub)), *b = lean_mk_string(msg ? msg : ""), *in = vv_pair(b, v); return lean_io_result_mk_ok(vv_pair(a, in)); }
static int vv_decode_params(b_lean_obj_arg ks, b_lean_obj_arg is, b_lean_obj_arg ts, vv_sql_val_t **out_p, size_t *out_n) {
  size_t n = lean_array_size(ks), i;
  vv_sql_val_t *p = NULL;
  if (lean_array_size(is) != n || lean_array_size(ts) != n) return 0;
  if (n > 0 && !(p = (vv_sql_val_t *)calloc(n, sizeof(vv_sql_val_t)))) return 0;
  for (i = 0; i < n; i++) {
    uint64_t k = lean_unbox_uint64(lean_array_get_core(ks, i)), ub = lean_unbox_uint64(lean_array_get_core(is, i));
    int64_t iv; memcpy(&iv, &ub, sizeof(iv));
    if (k > (uint64_t)VV_SQL_VAL_TEXT) { free(p); return 0; }
    p[i].kind = (uint32_t)k; p[i].int_val = iv;
    if (k == VV_SQL_VAL_TEXT && !vv_lstr(lean_array_get_core(ts, i), &p[i].text_val, &p[i].text_len)) { free(p); return 0; }
  }
  *out_p = p; *out_n = n; return 1;
}
static lean_obj_res vv_open_ffi(b_lean_obj_arg path_o, int ro) {
  const char *ps = NULL; size_t plen = 0; sqlite3 *db = NULL; int sub = 0, rc; char eb[256] = "";
  if (!vv_lstr(path_o, &ps, &plen)) return vv_res3(VV_SQL_ERR_INVALID, 0, "invalid utf8 path", lean_box(0));
  rc = ro ? vv_sql_open_ro(ps, &db, &sub, eb, sizeof(eb)) : vv_sql_open_rw(ps, &db, &sub, eb, sizeof(eb));
  if (rc != VV_SQL_OK) return vv_res3(rc, sub, eb, lean_box(0));
  vv_db_box_t *box = (vv_db_box_t *)calloc(1, sizeof(vv_db_box_t));
  if (!box || !(box->path = (char *)malloc(plen + 1u))) { free(box); sqlite3_close(db); return vv_res3(VV_SQL_ERR_OS, ENOMEM, "oom", lean_box(0)); }
  memcpy(box->path, ps, plen + 1u); box->db = db; box->ro = ro; box->closed = 0;
  lean_object *ext = lean_alloc_external(vv_db_cls(), box), *some_h = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some_h, 0, ext);
  return vv_res3(VV_SQL_OK, 0, "", some_h);
}
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_open_rw(b_lean_obj_arg p) { return vv_open_ffi(p, 0); }
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_open_ro(b_lean_obj_arg p) { return vv_open_ffi(p, 1); }
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_close(b_lean_obj_arg h) {
  vv_db_box_t *b = (vv_db_box_t *)lean_get_external_data(h); int sub = 0, rc = VV_SQL_OK;
  if (b && !b->closed && b->db && (rc = vv_sql_close(b->db, &sub)) == VV_SQL_OK) { b->db = NULL; b->closed = 1; }
  return vv_res2(rc, sub, rc == VV_SQL_OK ? "" : "sqlite3_close failed");
}
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_harden_sidecars(b_lean_obj_arg h) {
  vv_db_box_t *b = (vv_db_box_t *)lean_get_external_data(h); int oe = 0, rc;
  if (!b || b->closed || !b->db) return vv_res2(VV_SQL_ERR_CLOSED, 0, "database handle closed");
  rc = b->ro ? VV_SQL_OK : vv_sql_harden_sidecars(b->path, &oe);
  return vv_res2(rc, oe, rc == VV_SQL_OK ? "" : "sidecar mode hardening failed");
}
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_exec(b_lean_obj_arg h, b_lean_obj_arg sql_o, b_lean_obj_arg ks, b_lean_obj_arg is, b_lean_obj_arg ts) {
  vv_db_box_t *b = (vv_db_box_t *)lean_get_external_data(h); const char *sql = NULL; vv_sql_val_t *params = NULL; size_t nparams = 0; int sub = 0, rc; char eb[256] = "";
  if (!b || b->closed || !b->db) return vv_res2(VV_SQL_ERR_CLOSED, 0, "database handle closed");
  if (!vv_lstr(sql_o, &sql, NULL) || !vv_decode_params(ks, is, ts, &params, &nparams)) return vv_res2(VV_SQL_ERR_INVALID, 0, "invalid sql or bind params");
  rc = vv_sql_exec_params(b->db, sql, params, nparams, &sub, eb, sizeof(eb)); free(params);
  return vv_res2(rc, sub, eb);
}
typedef struct { lean_object *rows; } vv_q_ctx_t;
static int vv_q_cb(void *ctx, size_t ncols, const vv_sql_val_t *vals) {
  vv_q_ctx_t *q = (vv_q_ctx_t *)ctx; lean_object *row = lean_alloc_array(ncols, ncols); size_t c;
  for (c = 0; c < ncols; c++) {
    uint64_t ub = 0; memcpy(&ub, &vals[c].int_val, sizeof(ub));
    lean_object *k_o = lean_box_uint64((uint64_t)vals[c].kind), *i_o = lean_box_uint64(ub);
    lean_object *t_o = vals[c].kind == VV_SQL_VAL_TEXT ? lean_mk_string_from_bytes(vals[c].text_val, vals[c].text_len) : lean_mk_string("");
    lean_object *it = vv_pair(i_o, t_o), *cell = vv_pair(k_o, it);
    lean_array_set_core(row, c, cell);
  }
  q->rows = lean_array_push(q->rows, row); return 0;
}
LEAN_EXPORT lean_obj_res lean_vandv_sqlite_query(b_lean_obj_arg h, b_lean_obj_arg sql_o, b_lean_obj_arg ks, b_lean_obj_arg is, b_lean_obj_arg ts) {
  vv_db_box_t *b = (vv_db_box_t *)lean_get_external_data(h); const char *sql = NULL; vv_sql_val_t *params = NULL; size_t nparams = 0; int sub = 0, rc; char eb[256] = "";
  vv_q_ctx_t q; q.rows = lean_alloc_array(0, 8);
  if (!b || b->closed || !b->db) return vv_res3(VV_SQL_ERR_CLOSED, 0, "database handle closed", q.rows);
  if (!vv_lstr(sql_o, &sql, NULL) || !vv_decode_params(ks, is, ts, &params, &nparams)) return vv_res3(VV_SQL_ERR_INVALID, 0, "invalid sql or bind params", q.rows);
  rc = vv_sql_query_params(b->db, sql, params, nparams, vv_q_cb, &q, &sub, eb, sizeof(eb)); free(params);
  if (rc != VV_SQL_OK) { lean_dec_ref(q.rows); q.rows = lean_alloc_array(0, 0); }
  return vv_res3(rc, sub, eb, q.rows);
}
#endif
