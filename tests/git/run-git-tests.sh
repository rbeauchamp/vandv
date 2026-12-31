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
work_dir="$(mktemp -d "${tmp_base}/vandv-git-test-XXXXXX")"
cleanup() {
  chmod -R u+w -- "$work_dir" 2>/dev/null || true
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-git-test
fi
test_bin="${repo_root}/.lake/build/bin/vandv-git-test"
test ! -L "$test_bin" && test -f "$test_bin" && test -x "$test_bin"

GIT_SSH_COMMAND="/usr/bin/false-poisoned" \
GIT_ASKPASS="/usr/bin/false-poisoned" \
GIT_EXEC_PATH="/nonexistent-git-exec" \
GIT_CONFIG_PARAMETERS="'core.fsmonitor=/usr/bin/false-poisoned'" \
GIT_CONFIG_COUNT="1" \
GIT_CONFIG_KEY_0="core.fsmonitor" \
GIT_CONFIG_VALUE_0="/usr/bin/false-poisoned" \
GIT_EXTERNAL_DIFF="/usr/bin/false-poisoned" \
GIT_DIR="/nonexistent-git-dir" \
GIT_WORK_TREE="/nonexistent-work-tree" \
SSH_ASKPASS="/usr/bin/false-poisoned" \
SSH_AUTH_SOCK="${work_dir}/fake-ssh-agent.sock" \
XDG_CONFIG_HOME="${work_dir}/parent-xdg-config" \
GH_CONFIG_DIR="${work_dir}/parent-gh-config" \
GH_TOKEN="should-not-leak-to-git" \
GITHUB_TOKEN="should-not-leak-to-git" \
  "$test_bin" "$work_dir"
