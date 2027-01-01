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

tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
work_dir="$(mktemp -d "${tmp_base}/vandv-locks-test-XXXXXX")"
cleanup() {
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-locks-test
fi
test_bin="${repo_root}/.lake/build/bin/vandv-locks-test"
if [ -L "$test_bin" ] || [ ! -f "$test_bin" ] || [ ! -x "$test_bin" ]; then
  echo "run-locks-tests: compiled vandv-locks-test binary missing, symlinked, or non-executable: ${test_bin}" >&2
  exit 1
fi
"$test_bin" "$work_dir"
