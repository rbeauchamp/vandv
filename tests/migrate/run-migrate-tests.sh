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
work_dir="$(mktemp -d "${tmp_base}/vandv-migrate-test-XXXXXX")"
cleanup() {
  chmod -R u+w -- "$work_dir" 2>/dev/null || true
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

sqlite_obj="$(./scripts/build-sqlite-asan.sh)"
fixture_bin="${work_dir}/mk_v1_fixtures"
pty_runner="${work_dir}/pty_runner"
fixtures_dir="${work_dir}/fixtures"
run_dir="${work_dir}/run"
mkdir -p "$fixtures_dir" "$run_dir"

"$cc_bin" \
  -std=c11 \
  -O1 \
  -Wall \
  -Wextra \
  -Werror \
  -Wpedantic \
  -o "$pty_runner" \
  "${repo_root}/tests/cli/pty_runner.c"
chmod 0755 "$pty_runner"

"$cc_bin" \
  -std=c11 \
  -O1 \
  -g \
  -fno-omit-frame-pointer \
  -Wall \
  -Wextra \
  -Werror \
  -Wpedantic \
  -fstack-protector-strong \
  -fsanitize=address,undefined \
  -isystem "${repo_root}/csrc/sqlite3" \
  -o "$fixture_bin" \
  "$sqlite_obj" \
  "${repo_root}/tests/migrate/mk_v1_fixtures.c" \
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
  "$fixture_bin" "$fixtures_dir"

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv vandv-migrate-test
fi
vandv_bin="${repo_root}/.lake/build/bin/vandv"
test_bin="${repo_root}/.lake/build/bin/vandv-migrate-test"
if [ -L "$vandv_bin" ] || [ ! -f "$vandv_bin" ] || [ ! -x "$vandv_bin" ]; then
  echo "run-migrate-tests: compiled vandv binary missing, symlinked, or non-executable: ${vandv_bin}" >&2
  exit 1
fi
if [ -L "$test_bin" ] || [ ! -f "$test_bin" ] || [ ! -x "$test_bin" ]; then
  echo "run-migrate-tests: compiled vandv-migrate-test binary missing, symlinked, or non-executable: ${test_bin}" >&2
  exit 1
fi

env \
  -u VANDV_HOME \
  -u VANDV_AGENT_TURN \
  -u VANDV_REPO_COMMAND \
  -u NO_MISTAKES_GATE \
  -u LD_PRELOAD \
  -u DYLD_INSERT_LIBRARIES \
  -u GIT_DIR \
  -u GIT_WORK_TREE \
  -u GIT_COMMON_DIR \
  -u GIT_INDEX_FILE \
  -u GIT_OBJECT_DIRECTORY \
  -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
  "$pty_runner" \
    --detach \
    "$test_bin" \
      "$vandv_bin" \
      "$fixtures_dir" \
      "$run_dir" \
      "$repo_root" \
      "$fixture_bin"
