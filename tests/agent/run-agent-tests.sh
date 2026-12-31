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

clean_dir="$(mktemp -d /tmp/vv-harness-clean-XXXXXX)"
tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
hostile_work="$(mktemp -d "${tmp_base}/vandv-agent-hostile-XXXXXX")"

cleanup() {
  rm -rf -- "$clean_dir" "$hostile_work"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

wrapper_dir="${clean_dir}/bin"
mkdir -p "$wrapper_dir"

"$cc_bin" \
  -std=c11 \
  -O1 \
  -Wall \
  -Wextra \
  -Werror \
  -Wpedantic \
  -o "${wrapper_dir}/agy" \
  "${repo_root}/tests/agent/ancestry_wrapper.c"

cp "${wrapper_dir}/agy" "${wrapper_dir}/vandv"
chmod 0755 "${wrapper_dir}/agy" "${wrapper_dir}/vandv"

expect_ambient_hostile="0"
if git -C "$tmp_base" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  expect_ambient_hostile="1"
  hostile_dir="$hostile_work"
else
  hostile_repo="${hostile_work}/hostile-git-root"
  mkdir -p "$hostile_repo"
  git init -q "$hostile_repo"
  hostile_dir="${hostile_repo}/inherited-tmpdir"
  while [ "${#hostile_dir}" -lt 92 ]; do
    hostile_dir="${hostile_dir}/pad-segment"
  done
  mkdir -p "$hostile_dir"
fi

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-agent-test
fi

self_bin="${repo_root}/.lake/build/bin/vandv-agent-test"
if [ -L "$self_bin" ] || [ ! -f "$self_bin" ] || [ ! -x "$self_bin" ]; then
  echo "run-agent-tests: compiled vandv-agent-test binary missing, symlinked, or non-executable: ${self_bin}" >&2
  exit 1
fi
fake_agy="${repo_root}/tests/agent/fake-agy.sh"
chmod 0755 "$fake_agy"

env \
  -u VANDV_AGENT_TURN \
  -u VANDV_REPO_COMMAND \
  -u NO_MISTAKES_GATE \
  GH_TOKEN="test-gh-token-must-not-leak" \
  GITHUB_TOKEN="test-github-token-must-not-leak" \
  SSH_AUTH_SOCK="/tmp/test-ssh-auth.sock" \
  GIT_SSH_COMMAND="echo evil-ssh" \
  GIT_ASKPASS="/bin/false" \
  SSH_ASKPASS="/bin/false" \
  "$self_bin" \
    "$clean_dir" \
    "$hostile_dir" \
    "$fake_agy" \
    "${wrapper_dir}/agy" \
    "${wrapper_dir}/vandv" \
    "$self_bin" \
    "$expect_ambient_hostile"
