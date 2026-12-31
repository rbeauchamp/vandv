#!/bin/sh
# Black-box external supervisor contract test suite for compiled vandv.
# Exercises capabilities --json, status --json (cold-idle + live working/parked/dead/terminal),
# stats --fv --json, admit --help, and admit status --json under both normal and hostile
# (>= 92-byte git-parented) TMPDIR, asserting exact JSON schemas, exit codes, warm median
# status --json latency < 50 ms across >= 11 invocations, and strictly 0 <VANDV_HOME>
# creation side effects when cold.
set -eu

fail() {
  printf 'supervisor-test FAILED: %s\n' "$1" >&2
  exit 1
}

require_tools() {
  for rt_tool in cc git jq ps ruby mktemp chmod rm; do
    if ! command -v "$rt_tool" >/dev/null 2>&1; then
      fail "required tool missing on PATH: ${rt_tool}"
    fi
  done
}

run_git() {
  rg_dir="$1"
  shift
  env \
    -u GIT_DIR \
    -u GIT_WORK_TREE \
    -u GIT_COMMON_DIR \
    -u GIT_INDEX_FILE \
    -u GIT_OBJECT_DIRECTORY \
    -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
    GIT_CONFIG_NOSYSTEM=1 \
    GIT_CONFIG_GLOBAL=/dev/null \
    GIT_TERMINAL_PROMPT=0 \
    git -C "$rg_dir" "$@"
}

assert_cold_home_absent() {
  acha_home="$1"
  acha_label="$2"
  if [ -e "$acha_home" ] || [ -L "$acha_home" ]; then
    fail "${acha_label}: cold read-only probe created VANDV_HOME at ${acha_home}"
  fi
}

assert_capabilities_json() {
  acj_file="$1"
  acj_label="$2"
  jq -e '
    type == "object" and
    (keys | sort) == [
      "commands",
      "concurrency_mode",
      "exit_codes",
      "formats",
      "no_daemon",
      "schema_version",
      "stage_and_prompt_hook",
      "tool",
      "version"
    ] and
    .tool == "vandv" and
    (.version | type == "string" and length > 0) and
    (.schema_version | type == "number" and floor == . and . >= 1) and
    .no_daemon == true and
    .concurrency_mode == "fail-fast" and
    .stage_and_prompt_hook == true and
    (.formats | type == "array" and . == ["toon", "json"]) and
    (.exit_codes | type == "object" and (keys | sort) == ["contention", "failed", "ok", "parked", "usage"]) and
    .exit_codes.ok == 0 and
    .exit_codes.failed == 1 and
    .exit_codes.usage == 2 and
    .exit_codes.parked == 10 and
    .exit_codes.contention == 11 and
    (.commands | type == "array" and length >= 16 and all(.[]; type == "string" and length > 0)) and
    (.commands as $root_cmds |
      ["init","admit-push","run","respond","status","logs","sync","abort",
       "eject-change","gate-escape","stats","doctor","admit","gc","migrate","capabilities"]
      | all(.[]; IN($root_cmds[]))
    )
  ' "$acj_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${acj_label} capabilities payload ---" >&2
    cat "$acj_file" >&2
    fail "${acj_label}: capabilities --json schema mismatch"
  }
}

assert_status_json() {
  asj_file="$1"
  asj_label="$2"
  asj_lock="$3"
  asj_state="$4"
  asj_parked="$5"
  asj_await="$6"
  asj_has_gate="$7"
  asj_steps="$8"
  jq -e \
    --arg lock "$asj_lock" \
    --arg state "$asj_state" \
    --argjson parked "$asj_parked" \
    --argjson await "$asj_await" \
    --argjson has_gate "$asj_has_gate" \
    --argjson steps_len "$asj_steps" \
    '
    type == "object" and
    (keys | sort) == ["lock_state", "ownership", "repo", "reprobed", "run"] and
    (.repo | type == "string") and
    (.ownership == null or (
      (.ownership | type == "object") and
      (.ownership | keys | sort) == ["human_only_governance", "owners"] and
      (.ownership.owners | type == "array" and length >= 1 and all(.[]; type == "string" and length > 0)) and
      (.ownership.human_only_governance | type == "boolean")
    )) and
    .lock_state == $lock and
    (.reprobed | type == "boolean") and
    (.run | type == "object" and (keys | sort) == [
      "active_steps",
      "awaiting_agent",
      "awaiting_effect_key",
      "branch",
      "changeset_id",
      "has_gate",
      "id",
      "liveness",
      "open_defect_count",
      "parked",
      "parking_reasons",
      "passed_with_override",
      "pending_recheck",
      "status"
    ]) and
    (.run.id == null or (.run.id | type == "string" and length > 0)) and
    (.run.branch == null or (.run.branch | type == "string")) and
    (.run.changeset_id == null or (.run.changeset_id | type == "string" and length > 0)) and
    .run.status == $state and
    .run.liveness == $state and
    .run.parked == $parked and
    .run.awaiting_agent == $await and
    .run.has_gate == $has_gate and
    (.run.active_steps | type == "array" and length == $steps_len and all(.[];
      type == "object" and
      (keys | sort) == [
        "active_seconds",
        "fix_budget",
        "fix_round",
        "last_activity",
        "round",
        "round_active_seconds",
        "status",
        "step"
      ] and
      (.step | IN("rebase", "review", "document", "verify", "lint")) and
      .status == $state and
      (.active_seconds | type == "number" and floor == . and . >= 0) and
      (.round_active_seconds | type == "number" and floor == . and . >= 0) and
      (.round | type == "number" and floor == . and . >= 0) and
      (.fix_round | type == "number" and floor == . and . >= 0) and
      (.fix_budget | type == "number" and floor == . and . >= 0) and
      (.last_activity == null or (.last_activity | type == "number" and floor == . and . >= 0))
    )) and
    (.run.pending_recheck | type == "array" and all(.[]; type == "string")) and
    (.run.open_defect_count | type == "number" and floor == . and . >= 0) and
    (.run.passed_with_override | type == "boolean") and
    (.run.awaiting_effect_key == null or (.run.awaiting_effect_key | type == "string")) and
    (.run.parking_reasons | type == "array" and all(.[]; type == "string"))
    ' "$asj_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${asj_label} status payload ---" >&2
    cat "$asj_file" >&2
    fail "${asj_label}: status --json schema or state mismatch"
  }
}

assert_status_all_json() {
  asaj_file="$1"
  asaj_label="$2"
  asaj_cold="$3"
  asaj_count="$4"
  jq -e \
    --argjson cold "$asaj_cold" \
    --argjson count "$asaj_count" \
    '
    type == "object" and
    (keys | sort) == ["cold_missing_home", "repo", "runs"] and
    (.repo == null or (.repo | type == "string" and length > 0)) and
    .cold_missing_home == $cold and
    (.runs | type == "array" and length == $count and all(.[];
      type == "object" and
      (keys | sort) == [
        "active_steps",
        "awaiting_agent",
        "awaiting_effect_key",
        "branch",
        "changeset_id",
        "has_gate",
        "liveness",
        "lock_state",
        "open_defect_count",
        "ownership",
        "parked",
        "parking_reasons",
        "passed_with_override",
        "pending_recheck",
        "repo",
        "reprobed",
        "run_id",
        "status"
      ] and
      (.repo | type == "string" and length > 0) and
      (.run_id | type == "string" and length > 0) and
      (.branch == null or (.branch | type == "string")) and
      (.changeset_id == null or (.changeset_id | type == "string" and length > 0)) and
      (.status | IN("working", "parked", "dead")) and
      .liveness == .status and
      (.parked | type == "boolean") and
      (.awaiting_agent | type == "boolean") and
      (.has_gate | type == "boolean") and
      (.lock_state | IN("missing", "held", "unlocked")) and
      (.reprobed | type == "boolean") and
      (.active_steps | type == "array") and
      (.pending_recheck | type == "array" and all(.[]; type == "string")) and
      (.open_defect_count | type == "number" and floor == . and . >= 0) and
      (.passed_with_override | type == "boolean") and
      (.awaiting_effect_key == null or (.awaiting_effect_key | type == "string")) and
      (.parking_reasons | type == "array" and all(.[]; type == "string")) and
      (.ownership == null or (
        (.ownership | type == "object") and
        (.ownership | keys | sort) == ["human_only_governance", "owners"] and
        (.ownership.owners | type == "array" and length >= 1 and all(.[]; type == "string" and length > 0)) and
        (.ownership.human_only_governance | type == "boolean")
      ))
    ))
    ' "$asaj_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${asaj_label} status --all payload ---" >&2
    cat "$asaj_file" >&2
    fail "${asaj_label}: status --all --json schema or count mismatch"
  }
}

assert_stats_fv_json() {
  afj_file="$1"
  afj_label="$2"
  afj_expect_zero="$3"
  jq -e --argjson expect_zero "$afj_expect_zero" '
    def is_nat: type == "number" and floor == . and . >= 0;
    def win_ok($days):
      type == "object" and
      (keys | sort) == [
        "changes_entered",
        "confirmed_defects_observed",
        "confirmed_defects_per_1000_changes",
        "fix_rework_per_1000_changes",
        "fix_rework_rounds",
        "gate_escapes",
        "gate_escapes_per_1000_changes",
        "window_days"
      ] and
      .window_days == $days and
      (.changes_entered | is_nat) and
      (.confirmed_defects_observed | is_nat) and
      (.fix_rework_rounds | is_nat) and
      (.gate_escapes | is_nat) and
      (.confirmed_defects_per_1000_changes | is_nat) and
      (.fix_rework_per_1000_changes | is_nat) and
      (.gate_escapes_per_1000_changes | is_nat) and
      (if $expect_zero then
        .changes_entered == 0 and .confirmed_defects_observed == 0 and
        .fix_rework_rounds == 0 and .gate_escapes == 0
      else true end);
    type == "object" and
    (keys | sort) == ["lifetime", "window_30d", "window_7d"] and
    (.lifetime | type == "object" and (keys | sort) == [
      "confirmed_defects_per_1000_changes",
      "false_positive_rule_targets",
      "fix_rework_per_1000_changes",
      "gate_escape_count",
      "gate_escapes_per_1000_changes",
      "pass1_clean_changesets",
      "repo",
      "standing_accepted_risk_count",
      "standing_deferred_active_count",
      "standing_deferred_expired_count",
      "standing_eliminated_count",
      "standing_falsified_count",
      "total_changes_observed",
      "total_confirmed_defects_observed",
      "total_fix_rework_rounds",
      "total_non_blocking_observations",
      "total_passed_changesets",
      "total_refuted_false_positives"
    ]) and
    (.lifetime.repo | type == "string" and length > 0) and
    (.lifetime.false_positive_rule_targets | type == "array") and
    (.lifetime.total_passed_changesets | is_nat) and
    (.lifetime.pass1_clean_changesets | is_nat) and
    (.lifetime.total_changes_observed | is_nat) and
    (.lifetime.total_confirmed_defects_observed | is_nat) and
    (.lifetime.total_fix_rework_rounds | is_nat) and
    (.lifetime.total_refuted_false_positives | is_nat) and
    (.lifetime.total_non_blocking_observations | is_nat) and
    (.lifetime.standing_eliminated_count | is_nat) and
    (.lifetime.standing_deferred_active_count | is_nat) and
    (.lifetime.standing_deferred_expired_count | is_nat) and
    (.lifetime.standing_falsified_count | is_nat) and
    (.lifetime.standing_accepted_risk_count | is_nat) and
    (.lifetime.gate_escape_count | is_nat) and
    (.lifetime.confirmed_defects_per_1000_changes | is_nat) and
    (.lifetime.fix_rework_per_1000_changes | is_nat) and
    (.lifetime.gate_escapes_per_1000_changes | is_nat) and
    (if $expect_zero then
      .lifetime.total_passed_changesets == 0 and
      .lifetime.total_changes_observed == 0 and
      .lifetime.total_confirmed_defects_observed == 0
    else true end) and
    (.window_7d | win_ok(7)) and
    (.window_30d | win_ok(30))
  ' "$afj_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${afj_label} stats --fv payload ---" >&2
    cat "$afj_file" >&2
    fail "${afj_label}: stats --fv --json schema mismatch"
  }
}

assert_admit_status_json() {
  aaj_file="$1"
  aaj_label="$2"
  jq -e '
    def is_nat: type == "number" and floor == . and . >= 0;
    def claim_ok:
      type == "object" and
      (keys | sort) == [
        "created_at_ms",
        "limit",
        "memory_bytes",
        "name",
        "owner",
        "pid",
        "readable",
        "timeout_ms",
        "worktree"
      ] and
      (.name | type == "string" and length > 0) and
      (.memory_bytes | is_nat) and
      (.limit | type == "string") and
      (.timeout_ms | is_nat) and
      (.owner | type == "string") and
      (.worktree | type == "string") and
      (.pid | is_nat) and
      (.created_at_ms | is_nat) and
      (.readable | type == "boolean");
    def waiter_ok:
      type == "object" and
      (keys | sort) == [
        "created_at_ms",
        "limit",
        "memory_bytes",
        "name",
        "owner",
        "pid",
        "queue_pos",
        "readable",
        "timeout_ms",
        "worktree"
      ] and
      (.queue_pos | is_nat);
    type == "object" and
    (keys | sort) == [
      "admitted",
      "admitted_bytes",
      "admitted_count",
      "budget_bytes",
      "default_timeout",
      "default_timeout_ms",
      "physical_ram_bytes",
      "reserve_bytes",
      "unreadable_claims",
      "waiting",
      "waiting_count"
    ] and
    (.physical_ram_bytes | is_nat and . > 0) and
    (.reserve_bytes | is_nat) and
    (.budget_bytes | is_nat and . > 0) and
    (.budget_bytes <= .physical_ram_bytes) and
    (.default_timeout_ms | is_nat and . > 0) and
    (.default_timeout | type == "string" and length > 0) and
    (.admitted_count | is_nat) and
    (.admitted_bytes | is_nat) and
    (.unreadable_claims | is_nat) and
    (.waiting_count | is_nat) and
    (.admitted | type == "array" and all(.[]; claim_ok)) and
    ((.admitted | length) == .admitted_count) and
    (.waiting | type == "array" and all(.[]; waiter_ok)) and
    ((.waiting | length) == .waiting_count)
  ' "$aaj_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${aaj_label} admit status payload ---" >&2
    cat "$aaj_file" >&2
    fail "${aaj_label}: admit status --json schema mismatch"
  }
}

assert_usage_exit2() {
  aue_tmp="$1"
  aue_home="$2"
  aue_label="$3"
  aue_expect="$4"
  shift 4
  [ -n "$aue_expect" ] || fail "${aue_label}: assert_usage_exit2 requires non-empty expected substring"
  aue_rc=0
  aue_out="$(TMPDIR="$aue_tmp" VANDV_HOME="$aue_home" "$@" 2>&1)" || aue_rc=$?
  [ "$aue_rc" -eq 2 ] || {
    printf '%s\n' "--- ${aue_label} output (rc=${aue_rc}) ---" >&2
    printf '%s\n' "$aue_out" >&2
    fail "${aue_label}: expected exit 2, got ${aue_rc}"
  }
  case "$aue_out" in
    *"$aue_expect"*)
      ;;
    *)
      printf '%s\n' "--- ${aue_label} output ---" >&2
      printf '%s\n' "$aue_out" >&2
      fail "${aue_label}: expected output containing '${aue_expect}'"
      ;;
  esac
}

assert_json_error() {
  aje_file="$1"
  aje_code="$2"
  aje_expect="$3"
  aje_label="$4"
  [ -n "$aje_expect" ] || fail "${aje_label}: assert_json_error requires non-empty expected substring"
  jq -e --argjson code "$aje_code" --arg expect "$aje_expect" '
    type == "object" and
    (keys | sort) == ["error", "exit_code", "ok"] and
    .ok == false and
    .exit_code == $code and
    (.error | type == "string" and contains($expect))
  ' "$aje_file" >/dev/null 2>&1 || {
    printf '%s\n' "--- ${aje_label} error payload ---" >&2
    cat "$aje_file" >&2
    fail "${aje_label}: expected JSON error envelope with exit_code=${aje_code} and error containing '${aje_expect}'"
  }
}

init_fixture_repo() {
  ifr_root="$1"
  ifr_remote="${ifr_root}/origin.git"
  ifr_src="${ifr_root}/src"
  mkdir -p "$ifr_remote" "$ifr_src"
  env \
    -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE \
    GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
    git init -q --bare -b main "$ifr_remote"
  env \
    -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE \
    GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
    git init -q -b main "$ifr_src"
  run_git "$ifr_src" config user.name "Supervisor Fixture"
  run_git "$ifr_src" config user.email "supervisor@example.invalid"
  run_git "$ifr_src" config commit.gpgsign false
  run_git "$ifr_src" remote add origin "$ifr_remote"
  cat <<'EOF' > "${ifr_src}/.vandv.yaml"
allow_repo_commands: true
disable_project_settings: true
no_ci: false
commands:
  verify: "sh -c 'test -f src/app.txt && echo SUP_VERIFY_OK'"
  lint: "true"
EOF
  mkdir -p "${ifr_src}/src" "${ifr_src}/docs"
  printf 'initial=true\n' > "${ifr_src}/src/app.txt"
  printf '# Guide\n' > "${ifr_src}/docs/guide.md"
  run_git "$ifr_src" add -A
  run_git "$ifr_src" commit -q -m "chore: initial supervisor fixture"
  run_git "$ifr_src" push -q -u origin main
}

checkout_branch() {
  cb_src="$1"
  cb_branch="$2"
  cb_content="$3"
  cb_msg="$4"
  run_git "$cb_src" checkout -q main
  run_git "$cb_src" checkout -q -b "$cb_branch"
  printf '%s\n' "$cb_content" > "${cb_src}/src/app.txt"
  run_git "$cb_src" add -A
  run_git "$cb_src" commit -q -m "$cb_msg"
}

wait_for_file() {
  wff_path="$1"
  wff_iters="$2"
  wff_i=0
  while [ "$wff_i" -lt "$wff_iters" ]; do
    if [ -f "$wff_path" ]; then
      return 0
    fi
    ruby -e 'sleep 0.05'
    wff_i=$((wff_i + 1))
  done
  return 1
}

measure_status_latency() {
  msl_bin="$1"
  msl_home="$2"
  msl_tmp="$3"
  msl_repo="$4"
  msl_branch="$5"
  msl_expect_state="$6"
  msl_label="$7"
  ruby -ropen3 -rjson -e '
    bin, home, tmp, repo, branch, expect_state, label = ARGV
    env = { "VANDV_HOME" => home, "TMPDIR" => tmp }
    cmd = [bin, "status", "--repo", repo, "--json"]
    cmd += ["--branch", branch] unless branch.empty?
    2.times do
      out, err, st = Open3.capture3(env, *cmd)
      abort("#{label}: warmup failed rc=#{st.exitstatus} err=#{err}") unless st.success?
      data = JSON.parse(out)
      abort("#{label}: warmup status mismatch: #{data.dig("run", "status")}") unless data.dig("run", "status") == expect_state
    end
    samples = []
    15.times do
      t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond)
      out, err, st = Open3.capture3(env, *cmd)
      t1 = Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond)
      abort("#{label}: probe failed rc=#{st.exitstatus} err=#{err}") unless st.success?
      data = JSON.parse(out)
      abort("#{label}: status mismatch: #{data.dig("run", "status")}") unless data.dig("run", "status") == expect_state
      samples << ((t1 - t0) / 1_000_000.0)
    end
    samples.sort!
    min_ms = samples.first
    med_ms = samples[samples.length / 2]
    max_ms = samples.last
    puts format("supervisor-test latency (%s): n=%d min=%.2fms median=%.2fms max=%.2fms (limit < 50.00ms)",
                label, samples.length, min_ms, med_ms, max_ms)
    if med_ms >= 50.0
      abort(format("%s: warm median status --json latency %.2fms >= 50.00ms", label, med_ms))
    end
  ' "$msl_bin" "$msl_home" "$msl_tmp" "$msl_repo" "$msl_branch" "$msl_expect_state" "$msl_label"
}

measure_status_all_latency() {
  msal_bin="$1"
  msal_home="$2"
  msal_tmp="$3"
  msal_cwd="$4"
  msal_expect_count="$5"
  msal_label="$6"
  ruby -ropen3 -rjson -e '
    bin, home, tmp, cwd, expect_count_s, label = ARGV
    expect_count = Integer(expect_count_s)
    env = { "VANDV_HOME" => home, "TMPDIR" => tmp }
    cmd = [bin, "status", "--all", "--json"]
    2.times do
      out, err, st = Open3.capture3(env, *cmd, chdir: cwd)
      abort("#{label}: warmup failed rc=#{st.exitstatus} err=#{err}") unless st.success?
      data = JSON.parse(out)
      abort("#{label}: warmup count mismatch: #{data["runs"]&.length}") unless data["runs"]&.length == expect_count
    end
    samples = []
    15.times do
      t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond)
      out, err, st = Open3.capture3(env, *cmd, chdir: cwd)
      t1 = Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond)
      abort("#{label}: probe failed rc=#{st.exitstatus} err=#{err}") unless st.success?
      data = JSON.parse(out)
      abort("#{label}: count mismatch: #{data["runs"]&.length}") unless data["runs"]&.length == expect_count
      samples << ((t1 - t0) / 1_000_000.0)
    end
    samples.sort!
    min_ms = samples.first
    med_ms = samples[samples.length / 2]
    max_ms = samples.last
    puts format("supervisor-test latency (%s): n=%d min=%.2fms median=%.2fms max=%.2fms (limit < 50.00ms)",
                label, samples.length, min_ms, med_ms, max_ms)
    if med_ms >= 50.0
      abort(format("%s: warm median status --all --json latency %.2fms >= 50.00ms", label, med_ms))
    end
  ' "$msal_bin" "$msal_home" "$msal_tmp" "$msal_cwd" "$msal_expect_count" "$msal_label"
}

run_inner_suite() {
  repo_root="$1"
  vandv_bin="$2"

  clean_root="$(mktemp -d /tmp/vandv-sup-clean-XXXXXX)"
  hostile_root=""
  active_bg_pid=""
  active_admit_pid=""
  active_fake_dir=""
  fake_cli_agy=""

  kill_recorded_agy() {
    if [ -n "$active_fake_dir" ] && [ -f "${active_fake_dir}/agy.pid" ]; then
      kra_pid="$(cat "${active_fake_dir}/agy.pid" 2>/dev/null || true)"
      case "$kra_pid" in
        ''|0*|*[!0-9]*)
          kra_pid=""
          ;;
      esac
      if [ -n "$kra_pid" ] && [ "${#kra_pid}" -le 10 ] && [ "$kra_pid" -gt 1 ]; then
        kra_cmd="$(ps -ww -p "$kra_pid" -o args= 2>/dev/null || ps -p "$kra_pid" -o args= 2>/dev/null || true)"
        case "$kra_cmd" in
          *"${fake_cli_agy:-fake-cli-agy.sh}"*)
            kill -KILL "$kra_pid" 2>/dev/null || true
            ;;
        esac
      fi
      rm -f -- "${active_fake_dir}/agy.pid" 2>/dev/null || true
    fi
  }

  cleanup_inner() {
    if [ -n "$active_fake_dir" ]; then
      rm -f -- "${active_fake_dir}/pause_on_review" 2>/dev/null || true
    fi
    if [ -n "$active_bg_pid" ]; then
      kill -KILL "$active_bg_pid" 2>/dev/null || true
      wait "$active_bg_pid" 2>/dev/null || true
      active_bg_pid=""
    fi
    if [ -n "$active_admit_pid" ]; then
      kill -KILL "$active_admit_pid" 2>/dev/null || true
      wait "$active_admit_pid" 2>/dev/null || true
      active_admit_pid=""
    fi
    kill_recorded_agy
    chmod -R u+w -- "$clean_root" 2>/dev/null || true
    rm -rf -- "$clean_root"
    if [ -n "$hostile_root" ]; then
      chmod -R u+w -- "$hostile_root" 2>/dev/null || true
      rm -rf -- "$hostile_root"
    fi
  }
  trap cleanup_inner EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  normal_tmp="${clean_root}/normal-tmp"
  non_repo_dir="${clean_root}/non-repo"
  out_dir="${clean_root}/out"
  mkdir -p "$normal_tmp" "$non_repo_dir" "$out_dir"

  if [ -n "${TMPDIR:-}" ] && [ "${#TMPDIR}" -ge 92 ] && \
     git -C "$TMPDIR" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    hostile_tmp="$TMPDIR"
  else
    hostile_root="$(mktemp -d /tmp/vandv-sup-hostile-XXXXXX)"
    env \
      -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE \
      GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
      git init -q "$hostile_root"
    hostile_tmp="${hostile_root}/inherited-tmpdir"
    while [ "${#hostile_tmp}" -lt 92 ]; do
      hostile_tmp="${hostile_tmp}/pad-segment"
    done
    mkdir -p "$hostile_tmp"
  fi

  if [ "${#hostile_tmp}" -lt 92 ]; then
    fail "hostile_tmp shorter than 92 bytes: ${hostile_tmp}"
  fi
  if ! git -C "$hostile_tmp" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    fail "hostile_tmp is not git-parented: ${hostile_tmp}"
  fi
  if git -C "$normal_tmp" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    fail "normal_tmp unexpectedly inside a git worktree: ${normal_tmp}"
  fi

  cold_fixture="${clean_root}/cold-repo"
  init_fixture_repo "$cold_fixture"
  cold_src="${cold_fixture}/src"

  for mode in normal hostile; do
    if [ "$mode" = "normal" ]; then
      cur_tmp="$normal_tmp"
    else
      cur_tmp="$hostile_tmp"
    fi
    cold_home="${clean_root}/absent-vandv-home-${mode}"
    assert_cold_home_absent "$cold_home" "${mode}-initial"

    for ctx in nonrepo repo; do
      if [ "$ctx" = "nonrepo" ]; then
        cur_cwd="$non_repo_dir"
      else
        cur_cwd="$cold_src"
      fi
      tag="${mode}-${ctx}"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" capabilities --json ) > "${out_dir}/caps_${tag}.json"
      assert_capabilities_json "${out_dir}/caps_${tag}.json" "$tag"
      assert_cold_home_absent "$cold_home" "${tag}-capabilities"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" status --json ) > "${out_dir}/status_${tag}.json"
      assert_status_json "${out_dir}/status_${tag}.json" "$tag" "missing" "idle" false false false 0
      jq -e '.ownership == null' "${out_dir}/status_${tag}.json" >/dev/null || fail "${tag}-status: expected ownership == null when cold"
      assert_cold_home_absent "$cold_home" "${tag}-status"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" status --all --json ) > "${out_dir}/status_all_${tag}.json"
      assert_status_all_json "${out_dir}/status_all_${tag}.json" "${tag}-all" true 0
      if [ "$ctx" = "nonrepo" ]; then
        jq -e '.repo == null' "${out_dir}/status_all_${tag}.json" >/dev/null || fail "${tag}-status-all: expected repo == null outside git repo"
      else
        jq -e '.repo != null' "${out_dir}/status_all_${tag}.json" >/dev/null || fail "${tag}-status-all: expected non-null repo inside git repo"
      fi
      assert_cold_home_absent "$cold_home" "${tag}-status-all"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" stats --fv --json ) > "${out_dir}/stats_${tag}.json"
      assert_stats_fv_json "${out_dir}/stats_${tag}.json" "$tag" true
      assert_cold_home_absent "$cold_home" "${tag}-stats"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" admit --help ) > "${out_dir}/admit_help_${tag}.txt"
      grep -Fq -- "vandv admit status [--json]" "${out_dir}/admit_help_${tag}.txt" || fail "${tag}: admit --help missing status subcommand"
      grep -Fq -- "vandv admit --memory <size> --limit <policy>" "${out_dir}/admit_help_${tag}.txt" || fail "${tag}: admit --help missing memory/limit flags"
      assert_cold_home_absent "$cold_home" "${tag}-admit-help"

      ( cd "$cur_cwd" && TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" admit status --json ) > "${out_dir}/admit_status_${tag}.json"
      assert_admit_status_json "${out_dir}/admit_status_${tag}.json" "$tag"
      jq -e '.admitted_count == 0 and .admitted_bytes == 0 and .unreadable_claims == 0 and .waiting_count == 0' \
        "${out_dir}/admit_status_${tag}.json" >/dev/null || fail "${tag}: cold admit status not empty"
      assert_cold_home_absent "$cold_home" "${tag}-admit-status"
    done

    rc=0
    TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" capabilities --bogus --json > "${out_dir}/err_caps_${mode}.json" 2>/dev/null || rc=$?
    [ "$rc" -eq 2 ] || fail "${mode}: capabilities --bogus expected exit 2, got ${rc}"
    assert_json_error "${out_dir}/err_caps_${mode}.json" 2 "unexpected argument '--bogus' for capabilities" "${mode}-caps-bogus"

    rc=0
    TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" stats --json > "${out_dir}/err_stats_${mode}.json" 2>/dev/null || rc=$?
    [ "$rc" -eq 2 ] || fail "${mode}: stats without --fv expected exit 2, got ${rc}"
    assert_json_error "${out_dir}/err_stats_${mode}.json" 2 "stats requires --fv" "${mode}-stats-no-fv"

    rc=0
    TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" status --all --branch feat/x --json > "${out_dir}/err_status_all_br_${mode}.json" 2>/dev/null || rc=$?
    [ "$rc" -eq 2 ] || fail "${mode}: status --all --branch expected exit 2, got ${rc}"
    assert_json_error "${out_dir}/err_status_all_br_${mode}.json" 2 "--all cannot be combined with --branch or --run" "${mode}-status-all-branch"

    rc=0
    TMPDIR="$cur_tmp" VANDV_HOME="$cold_home" "$vandv_bin" status --all --run run-1 --json > "${out_dir}/err_status_all_run_${mode}.json" 2>/dev/null || rc=$?
    [ "$rc" -eq 2 ] || fail "${mode}: status --all --run expected exit 2, got ${rc}"
    assert_json_error "${out_dir}/err_status_all_run_${mode}.json" 2 "--all cannot be combined with --branch or --run" "${mode}-status-all-run"

    assert_usage_exit2 "$cur_tmp" "$cold_home" "${mode}-retired-wait" \
      "'--wait' polling flag does not exist in vandv" \
      "$vandv_bin" run --wait --intent valid
    assert_usage_exit2 "$cur_tmp" "$cold_home" "${mode}-retired-axi" \
      "subcommand 'axi' does not exist" \
      "$vandv_bin" axi status
    assert_usage_exit2 "$cur_tmp" "$cold_home" "${mode}-retired-daemon" \
      "daemon/update/TUI/wizard commands are intentionally absent" \
      "$vandv_bin" daemon status
    assert_cold_home_absent "$cold_home" "${mode}-negative-probes"

    measure_status_latency "$vandv_bin" "$cold_home" "$cur_tmp" "$cold_src" "" "idle" "cold-${mode}"
    measure_status_all_latency "$vandv_bin" "$cold_home" "$cur_tmp" "$non_repo_dir" 0 "cold-all-${mode}"
    assert_cold_home_absent "$cold_home" "${mode}-after-latency"
  done

  live_fixture="${clean_root}/live-repo"
  init_fixture_repo "$live_fixture"
  live_remote="${live_fixture}/origin.git"
  live_src="${live_fixture}/src"
  live_home="${clean_root}/live-vandv-home"
  fake_agy_dir="${clean_root}/fake-agy"
  gh_state_dir="${clean_root}/gh-state"
  shim_bin_dir="${clean_root}/shims"
  mkdir -p "$fake_agy_dir" "$gh_state_dir" "$shim_bin_dir"

  fake_cli_agy="${repo_root}/tests/cli/fake-cli-agy.sh"
  fake_driver_agy="${repo_root}/tests/driver/fake-driver-agy.sh"
  fake_driver_gh="${repo_root}/tests/driver/fake-driver-gh.sh"
  fake_base_gh="${repo_root}/tests/forge/fake-gh.sh"

  cat <<'EOF' > "${gh_state_dir}/graphql.json"
{"data":{"repository":{"object":{"statusCheckRollup":{"contexts":{"nodes":[{"__typename":"CheckRun","name":"verify","status":"COMPLETED","conclusion":"SUCCESS","checkSuite":{"app":{"slug":"github-actions"}}}],"pageInfo":{"hasNextPage":false,"endCursor":""}}}}}}}
EOF

  cat <<EOF > "${shim_bin_dir}/fake-agy-wrapped"
#!/bin/sh
set -eu
export VANDV_DRIVER_FAKE_DIR='${fake_agy_dir}'
export VANDV_CLI_BASE_AGY='${fake_driver_agy}'
export VANDV_FAKE_AGY_MODEL='gemini-4-neon-xhigh'
if [ -f '${fake_agy_dir}/pause_on_review' ]; then
  printf '%s\n' "\$\$" > '${fake_agy_dir}/agy.pid'
fi
exec '${fake_cli_agy}' "\$@"
EOF
  chmod 0755 "${shim_bin_dir}/fake-agy-wrapped"

  cat <<EOF > "${shim_bin_dir}/gh"
#!/bin/sh
set -eu
export FAKE_GH_STATE_DIR='${gh_state_dir}'
export FAKE_DRIVER_REMOTE_REPO='${live_remote}'
export FAKE_DRIVER_BASE_GH='${fake_base_gh}'
exec '${fake_driver_gh}' "\$@"
EOF
  chmod 0755 "${shim_bin_dir}/gh"

  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" "$vandv_bin" init --repo "$live_src" --json > "${out_dir}/live_init.json"
  jq -e '.ok == true' "${out_dir}/live_init.json" >/dev/null || fail "live init failed"

  (
    umask 077
    cat <<EOF > "${live_home}/config.yaml"
agent_config:
  antigravity:
    model: gemini-4-neon-xhigh
    effort: xhigh
agent_path_override:
  antigravity: "${shim_bin_dir}/fake-agy-wrapped"
EOF
  )
  chmod 0600 "${live_home}/config.yaml"

  live_path="${shim_bin_dir}:${PATH}"

  printf 'clean-pass' > "${fake_agy_dir}/scenario"
  checkout_branch "$live_src" "feat/sup-working" "working=1" "feat: supervisor working probe"
  printf '1' > "${fake_agy_dir}/pause_on_review"
  rm -f -- "${fake_agy_dir}/review_entered" "${fake_agy_dir}/agy.pid"
  active_fake_dir="$fake_agy_dir"

  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" PATH="$live_path" \
    "$vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/sup-working" \
      --intent "Verify live locked working watchdog status contract" \
      --author "author-carol" \
      --owner "owner-alice" \
      --json > "${out_dir}/run_working.json" 2> "${out_dir}/run_working.err" &
  active_bg_pid=$!

  if ! wait_for_file "${fake_agy_dir}/review_entered" 200; then
    rm -f -- "${fake_agy_dir}/pause_on_review"
    wait "$active_bg_pid" || true
    active_bg_pid=""
    rm -f -- "${fake_agy_dir}/agy.pid"
    cat "${out_dir}/run_working.json" "${out_dir}/run_working.err" >&2
    fail "background vandv run never entered paused review turn"
  fi

  for mode in normal hostile; do
    if [ "$mode" = "normal" ]; then cur_tmp="$normal_tmp"; else cur_tmp="$hostile_tmp"; fi
    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" status --repo "$live_src" --branch "feat/sup-working" --json > "${out_dir}/status_working_${mode}.json"
    assert_status_json "${out_dir}/status_working_${mode}.json" "live-working-${mode}" "held" "working" false true true 1
    jq -e '.ownership == {"owners":["owner-alice"],"human_only_governance":false} and .run.branch == "feat/sup-working" and .run.id != null and .run.changeset_id != null and .run.active_steps[0].step == "review"' \
      "${out_dir}/status_working_${mode}.json" >/dev/null || fail "live-working-${mode}: active step, ownership, or metadata mismatch"
  done

  rc=0
  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" PATH="$live_path" \
    "$vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/sup-working" \
      --intent "Overlapping same-branch run must hit FailFast contention" \
      --author "author-carol" \
      --owner "owner-alice" \
      --json > "${out_dir}/contend_working.json" 2>/dev/null || rc=$?
  [ "$rc" -eq 11 ] || fail "contending run on working branch expected exit 11, got ${rc}"
  assert_json_error "${out_dir}/contend_working.json" 11 "contentionRejected" "contend-working"

  rm -f -- "${fake_agy_dir}/pause_on_review"
  rc=0
  wait "$active_bg_pid" || rc=$?
  active_bg_pid=""
  rm -f -- "${fake_agy_dir}/agy.pid"
  [ "$rc" -eq 0 ] || {
    cat "${out_dir}/run_working.json" "${out_dir}/run_working.err" >&2
    fail "clean-pass run expected exit 0, got ${rc}"
  }
  jq -e '.outcome == "checks-passed" and .receipt.passed == true' "${out_dir}/run_working.json" >/dev/null || \
    fail "clean-pass run did not report checks-passed"

  for mode in normal hostile; do
    if [ "$mode" = "normal" ]; then cur_tmp="$normal_tmp"; else cur_tmp="$hostile_tmp"; fi
    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" status --repo "$live_src" --branch "feat/sup-working" --json > "${out_dir}/status_terminal_${mode}.json"
    assert_status_json "${out_dir}/status_terminal_${mode}.json" "live-terminal-${mode}" "unlocked" "terminal" false false true 0
    jq -e '.ownership == {"owners":["owner-alice"],"human_only_governance":false}' \
      "${out_dir}/status_terminal_${mode}.json" >/dev/null || fail "live-terminal-${mode}: ownership mismatch"

    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" stats --fv --repo "$live_src" --json > "${out_dir}/stats_live_${mode}.json"
    assert_stats_fv_json "${out_dir}/stats_live_${mode}.json" "live-stats-${mode}" false
    jq -e '.lifetime.total_passed_changesets >= 1 and .lifetime.pass1_clean_changesets >= 1' \
      "${out_dir}/stats_live_${mode}.json" >/dev/null || fail "live-stats-${mode}: expected >= 1 passed clean changeset"
  done

  printf 'review-defect-then-clean' > "${fake_agy_dir}/scenario"
  rm -f -- "${fake_agy_dir}"/count_* "${fake_agy_dir}/review_entered" "${fake_agy_dir}/pause_on_review" "${fake_agy_dir}/agy.pid"
  checkout_branch "$live_src" "feat/sup-parked" "needs_validation=1" "feat: supervisor parked probe"
  rc=0
  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" PATH="$live_path" \
    "$vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/sup-parked" \
      --intent "Verify live parked watchdog status contract" \
      --author "author-carol" \
      --owner "owner-alice" \
      --json > "${out_dir}/run_parked.json" 2> "${out_dir}/run_parked.err" || rc=$?
  rm -f -- "${fake_agy_dir}/agy.pid"
  [ "$rc" -eq 10 ] || {
    cat "${out_dir}/run_parked.json" "${out_dir}/run_parked.err" >&2
    fail "parked run expected exit 10, got ${rc}"
  }
  jq -e '.outcome == "parked"' "${out_dir}/run_parked.json" >/dev/null || fail "parked run missing outcome=parked"

  for mode in normal hostile; do
    if [ "$mode" = "normal" ]; then cur_tmp="$normal_tmp"; else cur_tmp="$hostile_tmp"; fi
    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" status --repo "$live_src" --branch "feat/sup-parked" --json > "${out_dir}/status_parked_${mode}.json"
    assert_status_json "${out_dir}/status_parked_${mode}.json" "live-parked-${mode}" "unlocked" "parked" true false true 0
    jq -e '.ownership == {"owners":["owner-alice"],"human_only_governance":false} and .run.open_defect_count >= 1 and (.run.parking_reasons | length) >= 1' \
      "${out_dir}/status_parked_${mode}.json" >/dev/null || fail "live-parked-${mode}: missing ownership, open defect, or parking reason"
  done

  measure_status_latency "$vandv_bin" "$live_home" "$normal_tmp" "$live_src" "feat/sup-parked" "parked" "live-parked-normal"
  measure_status_latency "$vandv_bin" "$live_home" "$hostile_tmp" "$live_src" "feat/sup-parked" "parked" "live-parked-hostile"

  printf 'clean-pass' > "${fake_agy_dir}/scenario"
  rm -f -- "${fake_agy_dir}"/count_* "${fake_agy_dir}/review_entered" "${fake_agy_dir}/agy.pid"
  printf '1' > "${fake_agy_dir}/pause_on_review"
  checkout_branch "$live_src" "feat/sup-dead" "dead_probe=1" "feat: supervisor dead probe"

  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" PATH="$live_path" \
    "$vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/sup-dead" \
      --intent "Verify live dead watchdog status contract after SIGKILL" \
      --author "author-carol" \
      --owner "owner-alice" \
      --json > "${out_dir}/run_dead.json" 2> "${out_dir}/run_dead.err" &
  active_bg_pid=$!

  if ! wait_for_file "${fake_agy_dir}/review_entered" 200; then
    rm -f -- "${fake_agy_dir}/pause_on_review"
    wait "$active_bg_pid" || true
    active_bg_pid=""
    rm -f -- "${fake_agy_dir}/agy.pid"
    cat "${out_dir}/run_dead.json" "${out_dir}/run_dead.err" >&2
    fail "SIGKILL target vandv run never entered paused review turn"
  fi

  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" \
    "$vandv_bin" status --repo "$live_src" --branch "feat/sup-dead" --json > "${out_dir}/status_pre_kill.json"
  assert_status_json "${out_dir}/status_pre_kill.json" "pre-kill-working" "held" "working" false true true 1

  kill -KILL "$active_bg_pid"
  wait "$active_bg_pid" 2>/dev/null || true
  active_bg_pid=""
  kill_recorded_agy
  rm -f -- "${fake_agy_dir}/pause_on_review"

  for mode in normal hostile; do
    if [ "$mode" = "normal" ]; then cur_tmp="$normal_tmp"; else cur_tmp="$hostile_tmp"; fi
    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" status --repo "$live_src" --branch "feat/sup-dead" --json > "${out_dir}/status_dead_${mode}.json"
    assert_status_json "${out_dir}/status_dead_${mode}.json" "live-dead-${mode}" "unlocked" "dead" false false true 1
    jq -e '.ownership == {"owners":["owner-alice"],"human_only_governance":false}' \
      "${out_dir}/status_dead_${mode}.json" >/dev/null || fail "live-dead-${mode}: ownership mismatch"

    TMPDIR="$cur_tmp" VANDV_HOME="$live_home" \
      "$vandv_bin" status --all --repo "$live_src" --json > "${out_dir}/status_all_repo_${mode}.json"
    assert_status_all_json "${out_dir}/status_all_repo_${mode}.json" "live-all-repo-${mode}" false 2
    jq -e '
      (.repo | type == "string" and length > 0) and
      ([.runs[].branch] == ["feat/sup-dead", "feat/sup-parked"]) and
      ([.runs[].status] == ["dead", "parked"]) and
      ([.runs[].lock_state] == ["unlocked", "unlocked"]) and
      (.runs[0].parked == false and .runs[0].awaiting_agent == false) and
      (.runs[1].parked == true and (.runs[1].parking_reasons | length) >= 1) and
      (all(.runs[]; .ownership == {"owners":["owner-alice"],"human_only_governance":false}))
    ' "${out_dir}/status_all_repo_${mode}.json" >/dev/null || fail "live-all-repo-${mode}: entries or ownership mismatch"

    ( cd "$non_repo_dir" && TMPDIR="$cur_tmp" VANDV_HOME="$live_home" "$vandv_bin" status --all --json ) > "${out_dir}/status_all_global_${mode}.json"
    assert_status_all_json "${out_dir}/status_all_global_${mode}.json" "live-all-global-${mode}" false 2
    jq -e '
      .repo == null and
      ([.runs[].branch] == ["feat/sup-dead", "feat/sup-parked"]) and
      ([.runs[].status] == ["dead", "parked"]) and
      (all(.runs[]; .ownership == {"owners":["owner-alice"],"human_only_governance":false}))
    ' "${out_dir}/status_all_global_${mode}.json" >/dev/null || fail "live-all-global-${mode}: entries or ownership mismatch"
  done

  measure_status_all_latency "$vandv_bin" "$live_home" "$normal_tmp" "$non_repo_dir" 2 "live-all-normal"
  measure_status_all_latency "$vandv_bin" "$live_home" "$hostile_tmp" "$non_repo_dir" 2 "live-all-hostile"

  rc=0
  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" PATH="$live_path" \
    "$vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/sup-dead" \
      --intent "Contending run on dead branch must hit FailFast contention" \
      --author "author-carol" \
      --owner "owner-alice" \
      --json > "${out_dir}/contend_dead.json" 2>/dev/null || rc=$?
  [ "$rc" -eq 11 ] || fail "contending run on dead branch expected exit 11, got ${rc}"
  assert_json_error "${out_dir}/contend_dead.json" 11 "branchHasNonTerminalRun" "contend-dead"

  admit_entered="${clean_root}/admit_entered"
  admit_hold="${clean_root}/admit_hold"
  printf '1' > "$admit_hold"
  rm -f -- "$admit_entered"
  # shellcheck disable=SC2016
  TMPDIR="$normal_tmp" VANDV_HOME="$live_home" \
    "$vandv_bin" admit --memory 64MiB --limit "supervisor active claim probe" --timeout 30s -- \
      /bin/sh -c ': > "$1"; while [ -f "$2" ]; do sleep 0.05; done' _ "$admit_entered" "$admit_hold" &
  active_admit_pid=$!
  if ! wait_for_file "$admit_entered" 200; then
    rm -f -- "$admit_hold"
    wait "$active_admit_pid" 2>/dev/null || true
    active_admit_pid=""
    fail "live admit holder never started"
  fi
  TMPDIR="$hostile_tmp" VANDV_HOME="$live_home" \
    "$vandv_bin" admit status --json > "${out_dir}/admit_active_status.json"
  assert_admit_status_json "${out_dir}/admit_active_status.json" "live-admit-active"
  jq -e '.admitted_count == 1 and .admitted_bytes == 67108864 and .admitted[0].readable == true and .admitted[0].limit == "supervisor active claim probe"' \
    "${out_dir}/admit_active_status.json" >/dev/null || fail "live-admit-active: expected 1 active 64MiB claim"
  rm -f -- "$admit_hold"
  rc=0
  wait "$active_admit_pid" || rc=$?
  active_admit_pid=""
  [ "$rc" -eq 0 ] || fail "live admit holder expected exit 0, got ${rc}"

  TMPDIR="$hostile_tmp" VANDV_HOME="$live_home" \
    "$vandv_bin" admit status --json > "${out_dir}/admit_live_status.json"
  assert_admit_status_json "${out_dir}/admit_live_status.json" "live-admit-status"
  jq -e '.admitted_count == 0 and .waiting_count == 0' "${out_dir}/admit_live_status.json" >/dev/null || \
    fail "live-admit-status: expected 0 active claims after release"

  assert_usage_exit2 "$normal_tmp" "$live_home" "admit-zero-memory" \
    "claim memory bound must be greater than zero" \
    "$vandv_bin" admit --memory 0B --limit "invalid zero" -- /bin/sh -c 'exit 0'

  printf 'SupervisorTest: all capabilities, cold/live status (idle/working/terminal/parked/dead), <50ms warm latency, stats --fv, admit, and 0-file cold-RO contracts passed (normal + hostile TMPDIR)\n'
  trap - EXIT INT TERM
  cleanup_inner
}

if [ "${1:-}" = "--inner" ]; then
  [ "$#" -eq 3 ] || fail "internal usage: $0 --inner <repo-root> <vandv-bin>"
  run_inner_suite "$2" "$3"
  exit 0
fi

if [ "$#" -ne 0 ]; then
  printf 'usage: %s\n' "$0" >&2
  exit 2
fi

require_tools

orig_pwd="$(pwd)"
repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

if [ -n "${VANDV_BIN:-}" ]; then
  case "$VANDV_BIN" in
    /*) vandv_bin="$VANDV_BIN" ;;
    *) vandv_bin="${orig_pwd}/${VANDV_BIN}" ;;
  esac
else
  lake build --wfail vandv
  vandv_bin="${repo_root}/.lake/build/bin/vandv"
fi

if [ -L "$vandv_bin" ] || [ ! -f "$vandv_bin" ] || [ ! -x "$vandv_bin" ]; then
  fail "compiled vandv binary missing, symlinked, or non-executable: ${vandv_bin}"
fi

cc_bin="${CC:-cc}"
outer_dir="$(mktemp -d /tmp/vandv-sup-outer-XXXXXX)"
cleanup_outer() {
  rm -rf -- "$outer_dir"
}
trap cleanup_outer EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

pty_runner="${outer_dir}/pty_runner"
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

iso_home="${outer_dir}/iso-home"
iso_xdg="${outer_dir}/iso-xdg"
mkdir -p "$iso_home" "$iso_xdg"

run_rc=0
env \
  -u VANDV_HOME \
  -u VANDV_AGENT_TURN \
  -u VANDV_REPO_COMMAND \
  -u NO_MISTAKES_GATE \
  -u LD_PRELOAD \
  -u DYLD_INSERT_LIBRARIES \
  -u GH_DEBUG \
  -u DEBUG \
  -u GIT_DIR \
  -u GIT_WORK_TREE \
  -u GIT_COMMON_DIR \
  -u GIT_INDEX_FILE \
  -u GIT_OBJECT_DIRECTORY \
  -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
  HOME="$iso_home" \
  XDG_CONFIG_HOME="$iso_xdg" \
  GH_TOKEN="fake-gh-auth-ok" \
  "$pty_runner" \
    --detach \
    /bin/sh "${repo_root}/tests/supervisor/run-supervisor-tests.sh" \
      --inner "$repo_root" "$vandv_bin" || run_rc=$?
trap - EXIT INT TERM
cleanup_outer
exit "$run_rc"
