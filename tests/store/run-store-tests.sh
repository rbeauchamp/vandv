#!/bin/sh
set -eu

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

cc_bin="${CC:-cc}"
tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
work_dir="$(mktemp -d "${tmp_base}/vandv-store-test-XXXXXX")"
cleanup() {
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

sqlite_obj="${work_dir}/sqlite3_asan.o"
c_test_bin="${work_dir}/test_sqlite_asan"
c_test_dir="${work_dir}/c-run"
lean_test_dir="${work_dir}/lean-run"
mkdir -p "$c_test_dir" "$lean_test_dir"

"$cc_bin" \
  -O1 \
  -g \
  -fno-omit-frame-pointer \
  -fPIC \
  -fsanitize=address,undefined \
  -DSQLITE_DISABLE_LFS \
  -DSQLITE_DQS=0 \
  -DSQLITE_DEFAULT_MEMSTATUS=0 \
  -DSQLITE_DEFAULT_FILE_PERMISSIONS=0600 \
  -DSQLITE_OMIT_LOAD_EXTENSION \
  -DSQLITE_OMIT_DEPRECATED \
  -DSQLITE_THREADSAFE=1 \
  -DSQLITE_USE_URI=0 \
  -DSQLITE_TEMP_STORE=2 \
  -I "${repo_root}/csrc/sqlite3" \
  -c \
  -o "$sqlite_obj" \
  "${repo_root}/csrc/sqlite3/sqlite3.c"

"$cc_bin" \
  -std=c11 \
  -O1 \
  -g \
  -fno-omit-frame-pointer \
  -Wall \
  -Wextra \
  -Werror \
  -Wpedantic \
  -Wformat=2 \
  -Wconversion \
  -Wsign-conversion \
  -Wshadow \
  -Wundef \
  -Wstrict-prototypes \
  -fstack-protector-strong \
  -fsanitize=address,undefined \
  -DVANDV_NO_LEAN_FFI \
  -isystem "${repo_root}/csrc/sqlite3" \
  -I "${repo_root}/csrc" \
  -o "$c_test_bin" \
  "$sqlite_obj" \
  "${repo_root}/csrc/vandv_sqlite.c" \
  "${repo_root}/tests/store/test_sqlite.c" \
  -lpthread

if [ "$(uname -s)" = "Linux" ]; then
  asan_opts="detect_leaks=1:halt_on_error=1"
else
  asan_opts="halt_on_error=1"
fi
if [ -n "${ASAN_OPTIONS:-}" ]; then
  asan_opts="${ASAN_OPTIONS}:${asan_opts}"
fi

ASAN_OPTIONS="$asan_opts" \
UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
  "$c_test_bin" "$c_test_dir"

lake build --wfail vandv-store-test
./.lake/build/bin/vandv-store-test "$lean_test_dir"
