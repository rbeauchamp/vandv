#!/bin/sh
set -eu

skip_build=0
case "$#" in
  0) ;;
  1)
    if [ "$1" = "--no-build" ]; then
      skip_build=1
    else
      echo "usage: $0 [--no-build]" >&2
      exit 2
    fi
    ;;
  *)
    echo "usage: $0 [--no-build]" >&2
    exit 2
    ;;
esac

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

sqlite_obj="$(./scripts/build-sqlite-asan.sh)"
c_test_bin="${work_dir}/test_sqlite_asan"
c_test_dir="${work_dir}/c-run"
lean_test_dir="${work_dir}/lean-run"
mkdir -p "$c_test_dir" "$lean_test_dir"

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

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-store-test
fi
test_bin="${repo_root}/.lake/build/bin/vandv-store-test"
if [ -L "$test_bin" ] || [ ! -f "$test_bin" ] || [ ! -x "$test_bin" ]; then
  echo "run-store-tests: compiled vandv-store-test binary missing, symlinked, or non-executable: ${test_bin}" >&2
  exit 1
fi
"$test_bin" "$lean_test_dir"
