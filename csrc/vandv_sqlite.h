#ifndef VANDV_SQLITE_H
#define VANDV_SQLITE_H

#include <stddef.h>
#include <stdint.h>

typedef struct sqlite3 sqlite3;

enum {
  VV_SQL_OK = 0,
  VV_SQL_ERR_NOT_FOUND = 1,
  VV_SQL_ERR_SYMLINK = 2,
  VV_SQL_ERR_MODE_MISMATCH = 3,
  VV_SQL_ERR_BUSY = 4,
  VV_SQL_ERR_CONSTRAINT = 5,
  VV_SQL_ERR_PRAGMA = 6,
  VV_SQL_ERR_CLOSED = 7,
  VV_SQL_ERR_INVALID = 8,
  VV_SQL_ERR_SQLITE = 9,
  VV_SQL_ERR_OS = 10
};

enum {
  VV_SQL_VAL_NULL = 0u,
  VV_SQL_VAL_INT = 1u,
  VV_SQL_VAL_TEXT = 2u
};

typedef struct {
  uint32_t kind;
  int64_t int_val;
  const char *text_val;
  size_t text_len;
} vv_sql_val_t;

typedef int (*vv_sql_row_cb)(void *ctx, size_t ncols, const vv_sql_val_t *vals);

int vv_sql_open_rw(const char *path, sqlite3 **out_db, int *out_rc, char *eb, size_t ecap);
int vv_sql_open_ro(const char *path, sqlite3 **out_db, int *out_rc, char *eb, size_t ecap);
int vv_sql_close(sqlite3 *db, int *out_rc);
int vv_sql_harden_sidecars(const char *path, int *out_os_err);
int vv_sql_exec_params(sqlite3 *db, const char *sql, const vv_sql_val_t *params, size_t nparams,
                       int *out_rc, char *eb, size_t ecap);
int vv_sql_query_params(sqlite3 *db, const char *sql, const vv_sql_val_t *params, size_t nparams,
                        vv_sql_row_cb cb, void *ctx, int *out_rc, char *eb, size_t ecap);

#endif
