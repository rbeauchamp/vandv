#!/bin/sh
set -eu

fake_dir="${VANDV_DRIVER_FAKE_DIR:-}"
base_agy="${VANDV_CLI_BASE_AGY:-}"

if [ -z "$base_agy" ] || [ ! -x "$base_agy" ]; then
  echo "fake-cli-agy: VANDV_CLI_BASE_AGY is missing or not executable" >&2
  exit 94
fi

if [ -n "$fake_dir" ] && { [ -f "${fake_dir}/pause_on_review" ] || [ -f "${fake_dir}/pause_on_document" ]; }; then
  last_arg=""
  for a in "$@"; do
    last_arg="$a"
  done
  case "$last_arg" in
    *"Verification and Validation review"*)
      if [ -f "${fake_dir}/pause_on_review" ]; then
        : > "${fake_dir}/review_entered"
        wait_s=0
        while [ -f "${fake_dir}/pause_on_review" ] && [ "$wait_s" -lt 30 ]; do
          sleep 1
          wait_s=$((wait_s + 1))
        done
      fi
      ;;
    *"factual documentation check"*)
      if [ -f "${fake_dir}/pause_on_document" ]; then
        : > "${fake_dir}/document_entered"
        wait_s=0
        while [ -f "${fake_dir}/pause_on_document" ] && [ "$wait_s" -lt 30 ]; do
          sleep 1
          wait_s=$((wait_s + 1))
        done
      fi
      ;;
  esac
fi

if [ -n "$fake_dir" ] && [ -d "$fake_dir" ]; then
  out_file="${fake_dir}/cli_agy_out.$$"
else
  out_file="$(mktemp "${TMPDIR:-/tmp}/fake-cli-agy.XXXXXX")"
fi
trap 'rm -f -- "$out_file"' EXIT

rc=0
"$base_agy" "$@" > "$out_file" || rc=$?
sed 's/"fixer_actor":"fixer-indep"/"fixer_actor":"vandv-fixer"/g' "$out_file"
exit "$rc"
