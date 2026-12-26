#!/bin/sh
set -eu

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

lake build --wfail vandv-forge-test

GH_TOKEN="fake-gh-auth-ok" \
GH_HOST="ambient-ghes.example.invalid" \
GH_DEBUG="api" \
DEBUG="1" \
GIT_DIR="/nonexistent/evil-git-dir" \
GIT_WORK_TREE="/nonexistent/evil-work-tree" \
UNRELATED_SECRET="must-not-leak" \
  ./.lake/build/bin/vandv-forge-test "$work_dir" "$fake_gh"
