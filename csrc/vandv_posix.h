#ifndef VANDV_POSIX_H
#define VANDV_POSIX_H

#include <stddef.h>
#include <stdint.h>

enum {
  VV_OK = 0,
  VV_ERR_WOULDBLOCK = 1,
  VV_ERR_INODE_MISMATCH = 2,
  VV_ERR_SYMLINK = 3,
  VV_ERR_OUTSIDE_ROOT = 4,
  VV_ERR_NON_LOCAL_FS = 5,
  VV_ERR_MODE_MISMATCH = 6,
  VV_ERR_NOT_FOUND = 7,
  VV_ERR_TIMEOUT = 8,
  VV_ERR_OS = 9,
  VV_ERR_INVALID = 10
};

enum {
  VV_OPEN_RO = 0u,
  VV_OPEN_CREATE_0600 = 1u,
  VV_OPEN_EXCL = 2u,
  VV_OPEN_TRUNC = 4u
};

enum {
  VV_FLOCK_SH = 1u,
  VV_FLOCK_EX = 2u,
  VV_FLOCK_UN = 3u,
  VV_FLOCK_NB = 16u
};

enum {
  VV_KIND_FILE = 0u,
  VV_KIND_DIR = 1u,
  VV_KIND_SYMLINK = 2u,
  VV_KIND_OTHER = 3u
};

enum {
  VV_TTY_STDIN = 1u,
  VV_TTY_CTRL = 2u
};

enum {
  VV_PROC_ARGV_MAX_CAP = 4194304u
};

typedef struct {
  uint64_t dev;
  uint64_t ino;
  uint64_t size;
  uint32_t mode;
  uint32_t uid;
  uint32_t kind;
} vv_stat_t;

typedef struct {
  int32_t exit_code;
  int32_t term_sig;
  int timed_out;
} vv_proc_result_t;

int vv_open_nofollow(const char *path, uint32_t flags, int *out_fd, int *out_errno);
int vv_close_fd(int fd, int *out_errno);
int vv_flock_fd(int fd, uint32_t op_flags, int *out_errno);
int vv_verify_fd_inode(int fd, const char *path, int *out_errno);
int vv_mkdir_0700(const char *path, int exist_ok, int *out_errno);
int vv_lstat_path(const char *path, vv_stat_t *out_st, int *out_errno);
int vv_resolve_confined(const char *root, const char *cand, char *out_path, size_t cap, int *out_errno);
int vv_fsync_fd(int fd, int *out_errno);
int vv_fsync_dir(const char *dir_path, int *out_errno);
int vv_is_local_linux_magic(uint64_t magic);
int vv_check_local_fs(const char *path, int *out_errno);
int vv_raise_nofile(uint64_t requested, uint64_t *out_limit, int *out_errno);
int vv_run_pgid(const char *exe, char *const argv[], char *const envp[], const char *cwd,
                int out_fd, int err_fd, uint64_t timeout_ms, uint64_t grace_ms,
                vv_proc_result_t *res, int *out_errno);
void vv_caller_ids(uint32_t *out_pid, uint32_t *out_ppid, uint32_t *out_tty);
int vv_proc_info(uint32_t pid, uint32_t *out_ppid, char *comm_buf, size_t comm_cap,
                 char **out_argv, size_t *out_argv_len, int *out_errno);
int vv_proc_info_bounded(uint32_t pid, uint32_t *out_ppid, char *comm_buf, size_t comm_cap,
                         char **out_argv, size_t *out_argv_len, size_t max_argv_bytes, int *out_errno);
int vv_ambient_env(char **out_buf, size_t *out_len, size_t *out_count, int *out_errno);
void vv_free_buf(char *buf, size_t len);
size_t vv_utf8_char_len(const uint8_t *s, size_t rem);
int vv_is_valid_utf8(const char *s, size_t n);
int vv_sanitize_utf8_lossy(const char *s, size_t n, char **out_buf, size_t *out_len, int *out_errno);
int vv_parse_proc_stat_buf(const char *buf, size_t buf_len, char *out_state, uint32_t *out_ppid,
                           const char **out_comm, size_t *out_comm_len, int *out_errno);
int vv_parse_mac_procargs2_buf(const char *raw, size_t raw_len, char *comm_buf, size_t comm_cap,
                               char **out_argv, size_t *out_argv_len, size_t max_argv_bytes,
                               int *out_errno);

#endif
