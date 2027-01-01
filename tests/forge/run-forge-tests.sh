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
work_dir="$(mktemp -d "${tmp_base}/vandv-forge-test-XXXXXX")"
cleanup() {
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

fake_gh="${repo_root}/tests/forge/fake-gh.sh"
if [ ! -x "$fake_gh" ]; then
  echo "run-forge-tests: fake-gh script is missing or not executable: ${fake_gh}" >&2
  exit 1
fi

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-forge-test
fi
test_bin="${repo_root}/.lake/build/bin/vandv-forge-test"
if [ -L "$test_bin" ] || [ ! -f "$test_bin" ] || [ ! -x "$test_bin" ]; then
  echo "run-forge-tests: compiled vandv-forge-test binary missing, symlinked, or non-executable: ${test_bin}" >&2
  exit 1
fi

GH_TOKEN="fake-gh-auth-ok" \
GH_HOST="ambient-ghes.example.invalid" \
GH_DEBUG="api" \
DEBUG="1" \
GIT_DIR="/nonexistent/evil-git-dir" \
GIT_WORK_TREE="/nonexistent/evil-work-tree" \
UNRELATED_SECRET="must-not-leak" \
  "$test_bin" "$work_dir" "$fake_gh"
