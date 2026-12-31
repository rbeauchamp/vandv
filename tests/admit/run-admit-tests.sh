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

if [ "$skip_build" -eq 0 ]; then
  lake build --wfail vandv-admit-test
fi
bin="${repo_root}/.lake/build/bin/vandv-admit-test"
if [ -L "$bin" ] || [ ! -f "$bin" ] || [ ! -x "$bin" ]; then
  echo "run-admit-tests: compiled vandv-admit-test binary missing, symlinked, or non-executable: ${bin}" >&2
  exit 1
fi

tmp_base="${TMPDIR:-/tmp}"
tmp_base="${tmp_base%/}"
work_dir="$(mktemp -d "${tmp_base}/vandv-admit-test-XXXXXX")"
bg_pids=""

cleanup() {
  for p in $bg_pids; do
    kill -9 "$p" >/dev/null 2>&1 || true
  done
  rm -rf -- "$work_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

track_pid() {
  bg_pids="${bg_pids} $1"
}

wait_for_file() {
  wf_path="$1"
  wf_tries="${2:-200}"
  wf_i=0
  while [ "$wf_i" -lt "$wf_tries" ]; do
    if [ -e "$wf_path" ]; then
      return 0
    fi
    sleep 0.05
    wf_i=$((wf_i + 1))
  done
  echo "run-admit-tests: timed out waiting for file: ${wf_path}" >&2
  return 1
}

wait_for_status() {
  ws_home="$1"
  ws_want_admitted="$2"
  ws_want_waiting="$3"
  ws_tries="${4:-200}"
  ws_i=0
  while [ "$ws_i" -lt "$ws_tries" ]; do
    ws_json="$("$bin" status "$ws_home" --physical 4GiB --reserve 2GiB --json)"
    ws_adm="$(printf '%s\n' "$ws_json" | jq -r '.admitted_count')"
    ws_wait="$(printf '%s\n' "$ws_json" | jq -r '.waiting_count')"
    if [ "$ws_adm" = "$ws_want_admitted" ] && [ "$ws_wait" = "$ws_want_waiting" ]; then
      return 0
    fi
    sleep 0.05
    ws_i=$((ws_i + 1))
  done
  echo "run-admit-tests: timed out waiting for status admitted=${ws_want_admitted} waiting=${ws_want_waiting} (last: ${ws_json:-none})" >&2
  return 1
}

count_entry_files() {
  cef_dir="$1"
  cef_prefix="$2"
  cef_count=0
  for cef_f in "${cef_dir}/${cef_prefix}"*.json; do
    if [ -e "$cef_f" ] || [ -L "$cef_f" ]; then
      cef_count=$((cef_count + 1))
    fi
  done
  printf '%s\n' "$cef_count"
}

file_mode() {
  if [ "$(uname -s)" = "Darwin" ]; then
    stat -f '%Lp' "$1"
  else
    stat -c '%a' "$1"
  fi
}

echo "=== 1. Pure budget/policy/parser tests + live host physical RAM detection ==="
"$bin" pure

echo "=== 2. Cold read-only admitStatus on non-existent VANDV_HOME ==="
cold_home="${work_dir}/cold-nonexistent-home"
cold_json="$("$bin" status "$cold_home" --json)"
printf '%s\n' "$cold_json" | jq -e '
  .physical_ram_bytes > 0 and
  .reserve_bytes > 0 and
  .budget_bytes == (.physical_ram_bytes - .reserve_bytes) and
  .default_timeout_ms == 1800000 and
  .admitted_count == 0 and
  .admitted_bytes == 0 and
  .unreadable_claims == 0 and
  .waiting_count == 0
' >/dev/null
"$bin" status "$cold_home" >/dev/null
if [ -e "$cold_home" ]; then
  echo "run-admit-tests FAILED: cold admitStatus created ${cold_home}" >&2
  exit 1
fi
cold_empty="${work_dir}/cold-empty-home"
mkdir -p "$cold_empty"
"$bin" status "$cold_empty" --json | jq -e '.admitted_count == 0 and .waiting_count == 0' >/dev/null
if [ -e "${cold_empty}/admission" ]; then
  echo "run-admit-tests FAILED: cold admitStatus created ${cold_empty}/admission" >&2
  exit 1
fi

echo "=== 3. Two concurrent claims fitting within budget proceed in parallel ==="
s3_dir="${work_dir}/s3-parallel"
s3_home="${s3_dir}/home"
mkdir -p "$s3_dir"
# shellcheck disable=SC2016
"$bin" run "$s3_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "parallel-a" --timeout 10s --poll 25ms --owner "worker-a" -- \
  /bin/sh -c 'touch "$1"; i=0; while [ ! -e "$2" ] && [ "$i" -lt 160 ]; do sleep 0.05; i=$((i + 1)); done; [ -e "$2" ] || exit 41; while [ ! -e "$3" ] && [ "$i" -lt 320 ]; do sleep 0.05; i=$((i + 1)); done; [ -e "$3" ]' \
  sh "${s3_dir}/a.entered" "${s3_dir}/b.entered" "${s3_dir}/release" &
p_a=$!
track_pid "$p_a"
# shellcheck disable=SC2016
"$bin" run "$s3_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "parallel-b" --timeout 10s --poll 25ms --owner "worker-b" -- \
  /bin/sh -c 'touch "$1"; i=0; while [ ! -e "$2" ] && [ "$i" -lt 160 ]; do sleep 0.05; i=$((i + 1)); done; [ -e "$2" ] || exit 42; while [ ! -e "$3" ] && [ "$i" -lt 320 ]; do sleep 0.05; i=$((i + 1)); done; [ -e "$3" ]' \
  sh "${s3_dir}/b.entered" "${s3_dir}/a.entered" "${s3_dir}/release" &
p_b=$!
track_pid "$p_b"

wait_for_file "${s3_dir}/a.entered"
wait_for_file "${s3_dir}/b.entered"
wait_for_status "$s3_home" 2 0
s3_live_json="$("$bin" status "$s3_home" --physical 4GiB --reserve 2GiB --json)"
printf '%s\n' "$s3_live_json" | jq -e '.admitted_count == 2 and .admitted_bytes == 2147483648 and .waiting_count == 0' >/dev/null
[ "$(file_mode "$s3_home")" = "700" ]
[ "$(file_mode "${s3_home}/admission")" = "700" ]
[ "$(file_mode "${s3_home}/admission/admit.lock")" = "600" ]
for cf in "${s3_home}/admission"/c-*.json; do
  [ -f "$cf" ]
  [ "$(file_mode "$cf")" = "600" ]
done
touch "${s3_dir}/release"
wait "$p_a"
wait "$p_b"
wait_for_status "$s3_home" 0 0
[ "$(count_entry_files "${s3_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s3_home}/admission" 'w-')" -eq 0 ]

echo "=== 4. Exceeding available budget waits until holder exits cleanly ==="
s4_dir="${work_dir}/s4-clean-exit"
s4_home="${s4_dir}/home"
mkdir -p "$s4_dir"
# shellcheck disable=SC2016
"$bin" run "$s4_home" --physical 4GiB --reserve 2GiB --memory 1536MiB --limit "holder" --timeout 10s --poll 25ms --owner "holder" -- \
  /bin/sh -c 'touch "$1"; while [ ! -e "$2" ]; do sleep 0.05; done; touch "$3"' \
  sh "${s4_dir}/holder.started" "${s4_dir}/holder.release" "${s4_dir}/holder.exiting" &
p_h4=$!
track_pid "$p_h4"
wait_for_file "${s4_dir}/holder.started"

# shellcheck disable=SC2016
"$bin" run "$s4_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "waiter" --timeout 10s --poll 25ms --owner "waiter" -- \
  /bin/sh -c 'touch "$1"' sh "${s4_dir}/waiter.started" &
p_w4=$!
track_pid "$p_w4"
wait_for_status "$s4_home" 1 1
if [ -e "${s4_dir}/waiter.started" ]; then
  echo "run-admit-tests FAILED: waiter ran while budget was full" >&2
  exit 1
fi
touch "${s4_dir}/holder.release"
wait "$p_h4"
wait "$p_w4"
test -e "${s4_dir}/holder.exiting"
test -e "${s4_dir}/waiter.started"
wait_for_status "$s4_home" 0 0
[ "$(count_entry_files "${s4_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s4_home}/admission" 'w-')" -eq 0 ]

echo "=== 5. Exceeding available budget wakes immediately when holder is SIGKILLed ==="
s5_dir="${work_dir}/s5-sigkill"
s5_home="${s5_dir}/home"
mkdir -p "$s5_dir"
# shellcheck disable=SC2016
"$bin" run "$s5_home" --physical 4GiB --reserve 2GiB --memory 1536MiB --limit "sigkill-holder" --timeout 30s --poll 25ms --owner "sigkill-holder" -- \
  /bin/sh -c 'echo "$$" > "$1"; touch "$2"; sleep 20' \
  sh "${s5_dir}/child.pid" "${s5_dir}/holder.started" &
p_h5=$!
track_pid "$p_h5"
wait_for_file "${s5_dir}/holder.started"

# shellcheck disable=SC2016
"$bin" run "$s5_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "sigkill-waiter" --timeout 10s --poll 25ms --owner "sigkill-waiter" -- \
  /bin/sh -c 'touch "$1"' sh "${s5_dir}/waiter.started" &
p_w5=$!
track_pid "$p_w5"
wait_for_status "$s5_home" 1 1
if [ -e "${s5_dir}/waiter.started" ]; then
  echo "run-admit-tests FAILED: waiter ran before holder SIGKILL" >&2
  exit 1
fi
kill -9 "$p_h5"
h5_rc=0
wait "$p_h5" || h5_rc=$?
[ "$h5_rc" -ne 0 ]
wait "$p_w5"
test -e "${s5_dir}/waiter.started"
if [ -f "${s5_dir}/child.pid" ]; then
  c5_pid="$(cat "${s5_dir}/child.pid")"
  kill -9 "$c5_pid" >/dev/null 2>&1 || true
fi
wait_for_status "$s5_home" 0 0
[ "$(count_entry_files "${s5_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s5_home}/admission" 'w-')" -eq 0 ]

echo "=== 6. Wait-queue timeout exits fail-closed (124) without leaking waiter files ==="
s6_dir="${work_dir}/s6-wait-timeout"
s6_home="${s6_dir}/home"
mkdir -p "$s6_dir"
# shellcheck disable=SC2016
"$bin" run "$s6_home" --physical 4GiB --reserve 2GiB --memory 1536MiB --limit "holder6" --timeout 10s --poll 25ms -- \
  /bin/sh -c 'touch "$1"; while [ ! -e "$2" ]; do sleep 0.05; done' \
  sh "${s6_dir}/holder.started" "${s6_dir}/holder.release" &
p_h6=$!
track_pid "$p_h6"
wait_for_file "${s6_dir}/holder.started"

w6_rc=0
# shellcheck disable=SC2016
"$bin" run "$s6_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "waiter6" --timeout 350ms --poll 25ms -- \
  /bin/sh -c 'touch "$1"' sh "${s6_dir}/should-not-run" >/dev/null 2>&1 || w6_rc=$?
if [ "$w6_rc" -ne 124 ]; then
  echo "run-admit-tests FAILED: wait timeout exited ${w6_rc}, expected 124" >&2
  exit 1
fi
if [ -e "${s6_dir}/should-not-run" ]; then
  echo "run-admit-tests FAILED: timed-out waiter executed command" >&2
  exit 1
fi
[ "$(count_entry_files "${s6_home}/admission" 'w-')" -eq 0 ]
wait_for_status "$s6_home" 1 0
touch "${s6_dir}/holder.release"
wait "$p_h6"
wait_for_status "$s6_home" 0 0
[ "$(count_entry_files "${s6_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s6_home}/admission" 'w-')" -eq 0 ]

echo "=== 7. Execution timeout reaps PGID, exits 124, and leaks zero claim files ==="
s7_dir="${work_dir}/s7-exec-timeout"
s7_home="${s7_dir}/home"
mkdir -p "$s7_dir"
s7_rc=0
# shellcheck disable=SC2016
"$bin" run "$s7_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "exec-timeout" --timeout 350ms --poll 25ms -- \
  /bin/sh -c 'trap "" TERM; (trap "" TERM; exec sleep 60) </dev/null >/dev/null 2>&1 & echo "$!" > "$1"; wait' \
  sh "${s7_dir}/gc.pid" >/dev/null 2>&1 || s7_rc=$?
if [ "$s7_rc" -ne 124 ]; then
  echo "run-admit-tests FAILED: exec timeout exited ${s7_rc}, expected 124" >&2
  exit 1
fi
test -f "${s7_dir}/gc.pid"
gc_pid="$(cat "${s7_dir}/gc.pid")"
if kill -0 "$gc_pid" >/dev/null 2>&1; then
  kill -9 "$gc_pid" >/dev/null 2>&1 || true
  echo "run-admit-tests FAILED: PGID grandchild ${gc_pid} survived exec timeout" >&2
  exit 1
fi
wait_for_status "$s7_home" 0 0
[ "$(count_entry_files "${s7_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s7_home}/admission" 'w-')" -eq 0 ]

echo "=== 8. Exceeds total budget & bare-PATH resolution fail fast cleanly ==="
s8_home="${work_dir}/s8-never-created"
s8_rc=0
"$bin" run "$s8_home" --physical 4GiB --reserve 2GiB --memory 3GiB --limit "too-big" --timeout 10s -- \
  /bin/sh -c 'exit 0' >/dev/null 2>&1 || s8_rc=$?
if [ "$s8_rc" -ne 125 ]; then
  echo "run-admit-tests FAILED: exceeds-budget exited ${s8_rc}, expected 125" >&2
  exit 1
fi
if [ -e "$s8_home" ]; then
  echo "run-admit-tests FAILED: exceeds-budget created ${s8_home}" >&2
  exit 1
fi

s8_missing_home="${work_dir}/s8-missing-cmd"
s8_rc=0
"$bin" run "$s8_missing_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "missing-cmd" --timeout 5s -- \
  vandv-nonexistent-cmd-probe-xyz >/dev/null 2>&1 || s8_rc=$?
if [ "$s8_rc" -ne 127 ]; then
  echo "run-admit-tests FAILED: missing bare command exited ${s8_rc}, expected 127" >&2
  exit 1
fi
if [ -e "$s8_missing_home" ]; then
  echo "run-admit-tests FAILED: missing bare command created ${s8_missing_home}" >&2
  exit 1
fi

s8_noexec_dir="${work_dir}/s8-noexec-bin"
s8_noexec_home="${work_dir}/s8-noexec-home"
mkdir -p "$s8_noexec_dir"
printf '#!/bin/sh\nexit 0\n' > "${s8_noexec_dir}/vandv-noexec-probe"
chmod 0644 "${s8_noexec_dir}/vandv-noexec-probe"
s8_rc=0
PATH="${s8_noexec_dir}" "$bin" run "$s8_noexec_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "noexec" --timeout 5s -- \
  vandv-noexec-probe >/dev/null 2>&1 || s8_rc=$?
if [ "$s8_rc" -ne 126 ]; then
  echo "run-admit-tests FAILED: non-executable bare command exited ${s8_rc}, expected 126" >&2
  exit 1
fi
if [ -e "$s8_noexec_home" ]; then
  echo "run-admit-tests FAILED: non-executable bare command created ${s8_noexec_home}" >&2
  exit 1
fi

s8_bare_home="${work_dir}/s8-bare-sh"
# shellcheck disable=SC2016
"$bin" run "$s8_bare_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "bare-sh" --timeout 5s -- \
  sh -c 'touch "$1"' sh "${work_dir}/s8-bare-sh.ok"
test -e "${work_dir}/s8-bare-sh.ok"
wait_for_status "$s8_bare_home" 0 0

echo "=== 9. Symlinks and unreadable live claims fail closed ==="
s9_dir="${work_dir}/s9-security"
s9_outside="${s9_dir}/outside"
s9_home_link_root="${s9_dir}/home-link-root"
s9_home_link_adm="${s9_dir}/home-link-adm"
mkdir -p "$s9_outside" "$s9_home_link_adm"
chmod 0700 "$s9_home_link_adm"
printf 'secret\n' > "${s9_outside}/target"
chmod 0600 "${s9_outside}/target"

ln -s "$s9_outside" "$s9_home_link_root"
s9_rc=0
"$bin" status "$s9_home_link_root" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_link_root" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "sym" -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

ln -s "$s9_outside" "${s9_home_link_adm}/admission"
s9_rc=0
"$bin" status "$s9_home_link_adm" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_link_adm" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "sym" -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_link_lock="${s9_dir}/home-link-lock"
mkdir -p "${s9_home_link_lock}/admission"
chmod 0700 "$s9_home_link_lock" "${s9_home_link_lock}/admission"
ln -s "${s9_outside}/target" "${s9_home_link_lock}/admission/admit.lock"
s9_rc=0
"$bin" status "$s9_home_link_lock" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_link_lock" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "sym" -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_link_claim="${s9_dir}/home-link-claim"
mkdir -p "${s9_home_link_claim}/admission"
chmod 0700 "$s9_home_link_claim" "${s9_home_link_claim}/admission"
ln -s "${s9_outside}/target" "${s9_home_link_claim}/admission/c-00000000000000000001-123-0.json"
s9_rc=0
"$bin" status "$s9_home_link_claim" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_link_claim" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "sym" -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_fifo_lock="${s9_dir}/home-fifo-lock"
mkdir -p "${s9_home_fifo_lock}/admission"
chmod 0700 "$s9_home_fifo_lock" "${s9_home_fifo_lock}/admission"
mkfifo "${s9_home_fifo_lock}/admission/admit.lock"
s9_rc=0
"$bin" status "$s9_home_fifo_lock" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_fifo_lock" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "fifo" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_fifo_claim="${s9_dir}/home-fifo-claim"
mkdir -p "${s9_home_fifo_claim}/admission"
chmod 0700 "$s9_home_fifo_claim" "${s9_home_fifo_claim}/admission"
mkfifo "${s9_home_fifo_claim}/admission/c-00000000000000000001-123-0.json"
s9_rc=0
"$bin" status "$s9_home_fifo_claim" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_fifo_claim" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "fifo" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_fifo_waiter="${s9_dir}/home-fifo-waiter"
mkdir -p "${s9_home_fifo_waiter}/admission"
chmod 0700 "$s9_home_fifo_waiter" "${s9_home_fifo_waiter}/admission"
mkfifo "${s9_home_fifo_waiter}/admission/w-00000000000000000001-123-0.json"
s9_rc=0
"$bin" status "$s9_home_fifo_waiter" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_fifo_waiter" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "fifo" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_dir_lock="${s9_dir}/home-dir-lock"
mkdir -p "${s9_home_dir_lock}/admission/admit.lock"
chmod 0700 "$s9_home_dir_lock" "${s9_home_dir_lock}/admission"
s9_rc=0
"$bin" status "$s9_home_dir_lock" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_dir_lock" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "dir" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_dir_claim="${s9_dir}/home-dir-claim"
mkdir -p "${s9_home_dir_claim}/admission/c-00000000000000000001-123-0.json"
chmod 0700 "$s9_home_dir_claim" "${s9_home_dir_claim}/admission"
s9_rc=0
"$bin" status "$s9_home_dir_claim" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_dir_claim" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "dir" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_dir_waiter="${s9_dir}/home-dir-waiter"
mkdir -p "${s9_home_dir_waiter}/admission/w-00000000000000000001-123-0.json"
chmod 0700 "$s9_home_dir_waiter" "${s9_home_dir_waiter}/admission"
s9_rc=0
"$bin" status "$s9_home_dir_waiter" --json >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]
s9_rc=0
"$bin" run "$s9_home_dir_waiter" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "dir" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_real_parent="${s9_dir}/real-parent"
s9_link_parent="${s9_dir}/link-parent"
mkdir -p "$s9_real_parent"
ln -s "$s9_real_parent" "$s9_link_parent"
s9_under_link_home="${s9_link_parent}/new-vandv-home"
"$bin" status "$s9_under_link_home" --json | jq -e '.admitted_count == 0 and .waiting_count == 0' >/dev/null
[ ! -e "$s9_under_link_home" ]
# shellcheck disable=SC2016
"$bin" run "$s9_under_link_home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "symlink-parent" --timeout 5s -- \
  /bin/sh -c 'touch "$1"' sh "${s9_dir}/symlink-parent.ok"
test -e "${s9_dir}/symlink-parent.ok"
[ "$(file_mode "$s9_under_link_home")" = "700" ]
[ "$(file_mode "${s9_under_link_home}/admission")" = "700" ]
"$bin" status "$s9_under_link_home" --json | jq -e '.admitted_count == 0 and .waiting_count == 0' >/dev/null

s9_broken_parent="${s9_dir}/broken-parent"
ln -s "${s9_dir}/nonexistent-target" "$s9_broken_parent"
s9_rc=0
"$bin" run "${s9_broken_parent}/new-home" --physical 4GiB --reserve 2GiB --memory 1GiB --limit "broken-parent" --timeout 3s -- /bin/sh -c 'exit 0' >/dev/null 2>&1 || s9_rc=$?
[ "$s9_rc" -eq 125 ]

s9_home_unreadable="${s9_dir}/home-unreadable"
"$bin" hold-unreadable "$s9_home_unreadable" "${s9_dir}/unreadable.ready" "${s9_dir}/unreadable.release" &
p_u9=$!
track_pid "$p_u9"
wait_for_file "${s9_dir}/unreadable.ready"
"$bin" status "$s9_home_unreadable" --physical 4GiB --reserve 2GiB --json | jq -e '.admitted_count == 1 and .unreadable_claims == 1' >/dev/null
u9_rc=0
"$bin" run "$s9_home_unreadable" --physical 4GiB --reserve 2GiB --memory 1MiB --limit "blocked-by-unreadable" --timeout 300ms --poll 25ms -- \
  /bin/sh -c 'exit 0' >/dev/null 2>&1 || u9_rc=$?
[ "$u9_rc" -eq 124 ]
touch "${s9_dir}/unreadable.release"
wait "$p_u9"

echo "=== 10. Heavy-step integration helper (runHeavyStepWithAdmission / matchHeavyStep) ==="
s10_dir="${work_dir}/s10-heavy-step"
s10_home="${s10_dir}/home"
mkdir -p "$s10_dir"
# shellcheck disable=SC2016
"$bin" run "$s10_home" --physical 4GiB --reserve 2GiB --memory 1536MiB --limit "holder10" --timeout 10s --poll 25ms -- \
  /bin/sh -c 'touch "$1"; while [ ! -e "$2" ]; do sleep 0.05; done' \
  sh "${s10_dir}/holder.started" "${s10_dir}/holder.release" &
p_h10=$!
track_pid "$p_h10"
wait_for_file "${s10_dir}/holder.started"

s10_lint_err="${s10_dir}/lint.err"
# shellcheck disable=SC2016
"$bin" heavy "$s10_home" --physical 4GiB --reserve 2GiB --step lint --heavy verify:1024 --timeout 5s -- \
  /bin/sh -c 'touch "$1"' sh "${s10_dir}/lint.ran" 2>"$s10_lint_err"
test -e "${s10_dir}/lint.ran"
grep -Fq "heavy_step_admitted=false" "$s10_lint_err"

s10_verify_err="${s10_dir}/verify.err"
# shellcheck disable=SC2016
"$bin" heavy "$s10_home" --physical 4GiB --reserve 2GiB --step " VERIFY " --heavy verify:1024 --timeout 10s --poll 25ms -- \
  /bin/sh -c 'touch "$1"' sh "${s10_dir}/verify.ran" 2>"$s10_verify_err" &
p_v10=$!
track_pid "$p_v10"
wait_for_status "$s10_home" 1 1
if [ -e "${s10_dir}/verify.ran" ]; then
  echo "run-admit-tests FAILED: heavy verify step bypassed admission while holder held budget" >&2
  exit 1
fi
touch "${s10_dir}/holder.release"
wait "$p_h10"
wait "$p_v10"
test -e "${s10_dir}/verify.ran"
grep -Fq "heavy_step_admitted=true" "$s10_verify_err"
wait_for_status "$s10_home" 0 0
[ "$(count_entry_files "${s10_home}/admission" 'c-')" -eq 0 ]
[ "$(count_entry_files "${s10_home}/admission" 'w-')" -eq 0 ]

echo "run-admit-tests: ALL 10 multi-process OS admission scenarios passed"
