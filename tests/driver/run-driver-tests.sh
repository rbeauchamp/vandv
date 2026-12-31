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

clean_dir="$(mktemp -d /tmp/vandv-driver-clean-XXXXXX)"
tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
work_dir="$(mktemp -d "${tmp_base}/vandv-driver-work-XXXXXX")"
fake_agy_dir="${work_dir}/fake-agy-state"
mkdir -p "$fake_agy_dir"

cleanup() {
  rm -rf -- "$clean_dir" "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-driver-test
fi

driver_bin="${repo_root}/.lake/build/bin/vandv-driver-test"
if [ -L "$driver_bin" ] || [ ! -f "$driver_bin" ] || [ ! -x "$driver_bin" ]; then
  echo "run-driver-tests: compiled vandv-driver-test binary missing, symlinked, or non-executable: ${driver_bin}" >&2
  exit 1
fi
fake_agy="${repo_root}/tests/driver/fake-driver-agy.sh"
fake_driver_gh="${repo_root}/tests/driver/fake-driver-gh.sh"
fake_base_gh="${repo_root}/tests/forge/fake-gh.sh"
chmod 0755 "$fake_agy" "$fake_driver_gh" "$fake_base_gh"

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
  -u UNRELATED_SECRET \
  HOME="$iso_home" \
  XDG_CONFIG_HOME="$iso_xdg" \
  GH_TOKEN="fake-gh-auth-ok" \
  VANDV_DRIVER_FAKE_DIR="$fake_agy_dir" \
  VANDV_FAKE_AGY_MODEL="gemini-4-neon-xhigh" \
  "$driver_bin" \
    "$work_dir" \
    "$clean_dir" \
    "$fake_agy" \
    "$fake_agy_dir" \
    "$fake_driver_gh" \
    "$fake_base_gh"
