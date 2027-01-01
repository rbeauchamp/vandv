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

clean_dir="$(mktemp -d /tmp/vv-cli-clean-XXXXXX)"
tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
work_dir="$(mktemp -d "${tmp_base}/vv-cli-work-XXXXXX")"
hostile_fallback=""

cleanup() {
  rm -rf -- "$clean_dir" "$work_dir" ${hostile_fallback:+"$hostile_fallback"}
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

pty_runner="${clean_dir}/pty_runner"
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

if git -C "$tmp_base" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  hostile_tmp="$work_dir"
else
  hostile_fallback="$(mktemp -d /tmp/vv-cli-hostile-XXXXXX)"
  git init -q "$hostile_fallback"
  hostile_tmp="${hostile_fallback}/inherited-tmpdir"
  while [ "${#hostile_tmp}" -lt 92 ]; do
    hostile_tmp="${hostile_tmp}/pad-segment"
  done
  mkdir -p "$hostile_tmp"
fi

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv vandv-cli-test
fi

vandv_bin="${repo_root}/.lake/build/bin/vandv"
test_bin="${repo_root}/.lake/build/bin/vandv-cli-test"
if [ -L "$vandv_bin" ] || [ ! -f "$vandv_bin" ] || [ ! -x "$vandv_bin" ]; then
  echo "run-cli-tests: compiled vandv binary missing, symlinked, or non-executable: ${vandv_bin}" >&2
  exit 1
fi
if [ -L "$test_bin" ] || [ ! -f "$test_bin" ] || [ ! -x "$test_bin" ]; then
  echo "run-cli-tests: compiled vandv-cli-test binary missing, symlinked, or non-executable: ${test_bin}" >&2
  exit 1
fi
fake_cli_agy="${repo_root}/tests/cli/fake-cli-agy.sh"
fake_driver_agy="${repo_root}/tests/driver/fake-driver-agy.sh"
fake_driver_gh="${repo_root}/tests/driver/fake-driver-gh.sh"
fake_base_gh="${repo_root}/tests/forge/fake-gh.sh"
chmod 0755 "$fake_cli_agy" "$fake_driver_agy" "$fake_driver_gh" "$fake_base_gh"

if command -v nm >/dev/null 2>&1; then
  nm_out="${clean_dir}/nm_symbols.txt"
  nm -g "$vandv_bin" > "$nm_out" 2>/dev/null || true
  if grep -Eq '([[:space:]_]|^)(initialize_(Lean|Lake)|l_(Lean_(Environment|Elab|Compiler|Parser|Core|Widget|Meta_MetaM)|Lake_))' "$nm_out"; then
    echo "run-cli-tests: forbidden Lean compiler/Lake symbol linked into vandv binary" >&2
    grep -En '([[:space:]_]|^)(initialize_(Lean|Lake)|l_(Lean_(Environment|Elab|Compiler|Parser|Core|Widget|Meta_MetaM)|Lake_))' "$nm_out" | head -n 10 >&2
    exit 1
  fi
fi

iso_home="${clean_dir}/iso-home"
iso_xdg="${clean_dir}/iso-xdg"
mkdir -p "$iso_home" "$iso_xdg"

env \
  -u VANDV_AGENT_TURN \
  -u VANDV_REPO_COMMAND \
  -u NO_MISTAKES_GATE \
  -u LD_PRELOAD \
  -u DYLD_INSERT_LIBRARIES \
  -u GH_DEBUG \
  -u DEBUG \
  -u GIT_DIR \
  -u GIT_WORK_TREE \
  -u GIT_OBJECT_DIRECTORY \
  -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
  HOME="$iso_home" \
  XDG_CONFIG_HOME="$iso_xdg" \
  GH_TOKEN="fake-gh-auth-ok" \
  VANDV_FAKE_AGY_MODEL="gemini-4-neon-xhigh" \
  VANDV_CLI_BASE_AGY="$fake_driver_agy" \
  "$pty_runner" \
    --detach \
    "$test_bin" \
    "$vandv_bin" \
    "$pty_runner" \
    "$work_dir" \
    "$clean_dir" \
    "$hostile_tmp" \
    "$fake_cli_agy" \
    "$fake_driver_gh" \
    "$fake_base_gh"
