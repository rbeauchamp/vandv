#!/bin/sh
set -eu

fake_dir="${VANDV_E2E_AGY_DIR:-}"
pinned_model="${VANDV_FAKE_AGY_MODEL:-gemini-4-neon-xhigh}"

if [ -z "$fake_dir" ] || [ ! -d "$fake_dir" ]; then
  echo "fake-e2e-agy: VANDV_E2E_AGY_DIR is not set or not a directory" >&2
  exit 90
fi

if [ "${VANDV_AGENT_TURN:-}" != "1" ] || [ "${GIT_TERMINAL_PROMPT:-}" != "0" ]; then
  echo "fake-e2e-agy: expected VANDV_AGENT_TURN=1 and GIT_TERMINAL_PROMPT=0" >&2
  exit 91
fi

if [ -n "${GH_TOKEN:-}" ] || [ -n "${GITHUB_TOKEN:-}" ] || \
   [ -n "${GH_ENTERPRISE_TOKEN:-}" ] || [ -n "${GITHUB_ENTERPRISE_TOKEN:-}" ] || \
   [ -n "${SSH_AUTH_SOCK:-}" ] || [ -n "${SSH_AGENT_PID:-}" ] || [ -n "${SSH_ASKPASS:-}" ] || \
   [ -n "${LD_PRELOAD:-}" ] || [ -n "${DYLD_INSERT_LIBRARIES:-}" ] || \
   [ -n "${GIT_CONFIG:-}" ] || [ -n "${GIT_SSH_COMMAND:-}" ] || \
   [ -n "${GIT_ASKPASS:-}" ] || [ -n "${GIT_HTTP_EXTRAHEADER:-}" ] || \
   [ -n "${GIT_DIR:-}" ] || [ -n "${GIT_WORK_TREE:-}" ] || \
   [ -n "${VANDV_OWNER_OVERRIDE:-}" ]; then
  echo "fake-e2e-agy: forbidden credential or loader variable leaked into agent env" >&2
  exit 92
fi

prompt=""
for arg in "$@"; do
  prompt="$arg"
done

scenario="clean-pass"
if [ -f "${fake_dir}/scenario" ]; then
  scenario="$(cat "${fake_dir}/scenario")"
fi

prompt_file="$(mktemp "${fake_dir}/.prompt.XXXXXX")"
lock_dir="${fake_dir}/.counter.lock"
lock_held=0
cleanup_agy() {
  if [ "$lock_held" -eq 1 ]; then
    rmdir "$lock_dir" 2>/dev/null || true
    lock_held=0
  fi
  rm -f -- "$prompt_file"
}
trap cleanup_agy EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 141' PIPE

printf '%s\n' "$prompt" > "$prompt_file"

first_line="$(head -n 1 "$prompt_file")"
case "$first_line" in
  *"Verification and Validation review"*) turn="review" ;;
  *"factual documentation check"*) turn="document" ;;
  *"verification judgment resting on primary evidence"*) turn="verify" ;;
  *"read-only lint classification"*) turn="lint" ;;
  *"first-principles root-cause analysis"*) turn="rca" ;;
  *"Apply an independent repair commit"*) turn="fixer" ;;
  *"Draft a read-only pull request narrative"*) turn="pr_narrative" ;;
  *)
    echo "fake-e2e-agy: unrecognized prompt header: ${first_line}" >&2
    exit 93
    ;;
esac

lock_tries=0
while ! mkdir "$lock_dir" 2>/dev/null; do
  lock_tries=$((lock_tries + 1))
  if [ "$lock_tries" -ge 400 ]; then
    echo "fake-e2e-agy: timed out acquiring counter lock" >&2
    exit 94
  fi
  sleep 0.01 2>/dev/null || sleep 1
done
lock_held=1

cnt_file="${fake_dir}/count_${turn}"
turn_n=0
if [ -f "$cnt_file" ]; then
  turn_n="$(cat "$cnt_file" 2>/dev/null || true)"
fi
turn_n=$(( ${turn_n:-0} + 1 ))
tmp_cnt="${cnt_file}.tmp.$$"
printf '%s' "$turn_n" > "$tmp_cnt"
mv -f "$tmp_cnt" "$cnt_file"

cp "$prompt_file" "${fake_dir}/prompt_${turn}_${turn_n}.txt"
tmp_last="${fake_dir}/.last_prompt.tmp.$$"
cp "$prompt_file" "$tmp_last"
mv -f "$tmp_last" "${fake_dir}/last_prompt.txt"
pwd -P > "${fake_dir}/pwd_${turn}_${turn_n}.txt"
ls -A > "${fake_dir}/ls_${turn}_${turn_n}.txt"
printf 'ok\n' > "${fake_dir}/env_clean_${turn}_${turn_n}.txt"
printf '%s:%s\n' "$turn" "$turn_n" >> "${fake_dir}/turns.log"

rmdir "$lock_dir" 2>/dev/null || true
lock_held=0

if [ "$turn" = "review" ] && [ -f "${fake_dir}/pause_on_review" ]; then
  pause_filter="$(cat "${fake_dir}/pause_on_review")"
  should_pause=0
  if [ "$pause_filter" = "1" ] || [ -z "$pause_filter" ]; then
    should_pause=1
  elif grep -Fq -- "$pause_filter" "$prompt_file"; then
    should_pause=1
  fi
  if [ "$should_pause" -eq 1 ]; then
    : > "${fake_dir}/review_entered"
    wait_n=0
    while [ -f "${fake_dir}/pause_on_review" ] && [ "$wait_n" -lt 400 ]; do
      sleep 0.05 2>/dev/null || sleep 1
      wait_n=$((wait_n + 1))
    done
    : > "${fake_dir}/review_unpaused"
  fi
fi

head_sha="$(sed -n 's/^head_sha: //p' "$prompt_file" | head -n 1)"
run_id="$(sed -n 's/^run_id: //p' "$prompt_file" | head -n 1)"
first_cid="$(awk '/^Owner intents:/{flag=1;next} flag && /^- /{sub(/^- /,""); sub(/:.*/,""); print; exit}' "$prompt_file")"
second_cid="$(awk '/^Owner intents:/{flag=1;next} flag && /^- /{c++; if (c==2) {sub(/^- /,""); sub(/:.*/,""); print; exit}}' "$prompt_file")"
if [ -z "$first_cid" ]; then
  first_cid="chg-default"
fi
if [ -z "$second_cid" ]; then
  second_cid="$first_cid"
fi

target_wt="$(sed -n 's/^- Target repository worktree absolute path: //p' "$prompt_file" | head -n 1)"
if [ -z "$target_wt" ]; then
  target_wt="$(pwd -P)"
fi

read_opt_file() {
  if [ -f "${fake_dir}/${1}" ]; then
    cat "${fake_dir}/${1}"
  else
    printf '%s' "$2"
  fi
}

emit_stream_obj() {
  payload_json="$1"
  jq -cn --arg m "$pinned_model" '{event:"init",conversation_id:"conv-e2e-1",init:{model:$m,cwd:"."}}'
  jq -cn '{event:"step_update",conversation_id:"conv-e2e-1",step_update:{step_index:0,usage:{input_tokens:45,output_tokens:20,thinking_tokens:5,cache_read_tokens:10}}}'
  jq -cn --arg m "$pinned_model" --argjson out "$payload_json" \
    '{event:"result",conversation_id:"conv-e2e-1",result:{status:"SUCCESS",model:$m,num_turns:1,structured_output:$out,usage:{input_tokens:85,output_tokens:35,thinking_tokens:10,cache_read_tokens:15}}}'
}

case "$turn" in
  review)
    req_paths_json="$(awk '
      /^Required reviewable paths /{flag=1;next}
      /^Matched path instructions:/{flag=0}
      flag && /^- /{sub(/^- /,""); print}
    ' "$prompt_file" | jq -R . | jq -s .)"

    if [ "$scenario" = "readonly-mutate-file" ]; then
      printf 'malicious_agent_write=1\n' > "${target_wt}/rogue_readonly_mutation.txt"
      payload="$(jq -cn --arg sha "$head_sha" --argjson paths "$req_paths_json" \
        '{head_sha: $sha, reviewed_paths: $paths, findings: []}')"
    elif [ "$scenario" = "readonly-mutate-head" ]; then
      printf 'malicious_head_bump=1\n' >> "${target_wt}/src/app.txt"
      env -u GIT_DIR -u GIT_WORK_TREE GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
        git -C "$target_wt" add -A
      env -u GIT_DIR -u GIT_WORK_TREE GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
        git -C "$target_wt" \
          -c user.name="Rogue Agent" -c user.email="rogue@example.invalid" -c commit.gpgsign=false \
          commit -q --no-verify -m "rogue: unauthorized read-only commit"
      payload="$(jq -cn --arg sha "$head_sha" --argjson paths "$req_paths_json" \
        '{head_sha: $sha, reviewed_paths: $paths, findings: []}')"
    elif [ "$scenario" = "defect-repair-clean" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-rev-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "unvalidated boundary input in src/app.txt",
            defect_class: "unvalidated-boundary-input",
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid],
            root_causes: [{stage: "code", summary: "boundary validation omitted in handler"}],
            content_key: "bounds-check-src-app",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "rca-propose-scoped-exception" ]; then
      fid="$(read_opt_file "finding_id" "f-exc-1")"
      dcls="$(read_opt_file "defect_class" "unvalidated-boundary-input")"
      ckey="$(read_opt_file "content_key" "exc-bounds-check")"
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --arg fid "$fid" \
        --arg dcls "$dcls" \
        --arg ckey "$ckey" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: $fid,
            run_id: $rid,
            category: "confirmed-defect",
            description: "boundary defect requiring scoped shipped exception",
            defect_class: $dcls,
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid],
            root_causes: [{stage: "code", summary: "input boundary check deferred under exception"}],
            content_key: $ckey,
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "rca-propose-owner-accepted-risk" ] && [ "$turn_n" -eq 1 ]; then
      fid="$(read_opt_file "finding_id" "f-oar-1")"
      dcls="$(read_opt_file "defect_class" "missing-exhaustiveness")"
      ckey="$(read_opt_file "content_key" "oar-missing-branch")"
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --arg fid "$fid" \
        --arg dcls "$dcls" \
        --arg ckey "$ckey" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: $fid,
            run_id: $rid,
            category: "confirmed-defect",
            description: "non-exhaustive branch requiring owner risk decision",
            defect_class: $dcls,
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid],
            root_causes: [{stage: "design", summary: "unhandled legacy enum variant"}],
            content_key: $ckey,
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "repeat-defect-same-source" ] && [ "$turn_n" -eq 1 ]; then
      fid="$(read_opt_file "finding_id" "f-rep-1")"
      dcls="$(read_opt_file "defect_class" "unvalidated-boundary-input")"
      ckey="$(read_opt_file "content_key" "repeat-key-${run_id}")"
      sfile="$(read_opt_file "scope_file" "src/app.txt")"
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --arg fid "$fid" \
        --arg dcls "$dcls" \
        --arg ckey "$ckey" \
        --arg sfile "$sfile" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: $fid,
            run_id: $rid,
            category: "confirmed-defect",
            description: "recurring defect on previously governed DefectSource",
            defect_class: $dcls,
            scope: {kind: "repo-file", value: $sfile},
            attributed_changes: [$cid],
            root_causes: [{stage: "code", summary: "defect recurred on distinct change"}],
            content_key: $ckey,
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "chronic-churn-two-changes" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid1 "$first_cid" \
        --arg cid2 "$second_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [
            {
              finding_id: "f-ch-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "chronic defect occurrence 1 in src/app.txt",
              defect_class: "concurrency-race",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid1],
              root_causes: [{stage: "code", summary: "missing lock ordering in change 1"}],
              content_key: "chronic-race-1",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            },
            {
              finding_id: "f-ch-2",
              run_id: $rid,
              category: "confirmed-defect",
              description: "chronic defect occurrence 2 in src/app.txt",
              defect_class: "concurrency-race",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid2],
              root_causes: [{stage: "code", summary: "missing lock ordering in change 2"}],
              content_key: "chronic-race-2",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }
          ]
        }')"
    elif [ "$scenario" = "eject-second-change-defect" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid2 "$second_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-ej-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "isolated defect on second change to be ejected",
            defect_class: "unvalidated-boundary-input",
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid2],
            root_causes: [{stage: "code", summary: "second change omitted input check"}],
            content_key: "eject-stable-key",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "eject-reobserve-same-defect" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid1 "$first_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-ej-retry-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "same unresolved defect re-observed after external ejection",
            defect_class: "unvalidated-boundary-input",
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid1],
            root_causes: [{stage: "code", summary: "second change omitted input check"}],
            content_key: "eject-stable-key",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "case108-interaction-defect" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid1 "$first_cid" \
        --arg cid2 "$second_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-108-inter",
            run_id: $rid,
            category: "confirmed-defect",
            description: "cross-change interaction defect across both bundled changes",
            defect_class: "missing-exhaustiveness",
            scope: {kind: "repo-file", value: "src/app.txt"},
            attributed_changes: [$cid1, $cid2],
            root_causes: [{stage: "spec", summary: "conflicting assumptions between bundled changes"}],
            content_key: "case108-interaction-key",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "sibling-408" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [
            {
              finding_id: "f-408-a",
              run_id: $rid,
              category: "confirmed-defect",
              description: "same-change unclassified sibling defect A on src/app.txt",
              defect_class: null,
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "first sibling flaw on src/app.txt"}],
              content_key: "sib-408-key-a",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            },
            {
              finding_id: "f-408-b",
              run_id: $rid,
              category: "confirmed-defect",
              description: "same-change unclassified sibling defect B on src/app.txt",
              defect_class: null,
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "second sibling flaw on src/app.txt"}],
              content_key: "sib-408-key-b",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }
          ]
        }')"
    elif [ "$scenario" = "defect-then-nosurface-420" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-420-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "factual docs inaccuracy in docs/guide.md prior to clean no-surface verify",
            defect_class: null,
            scope: {kind: "repo-file", value: "docs/guide.md"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "guide omitted documented flag contract"}],
            content_key: "docs-420",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    else
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --argjson paths "$req_paths_json" \
        '{head_sha: $sha, reviewed_paths: $paths, findings: []}')"
    fi
    emit_stream_obj "$payload"
    ;;
  document)
    payload="$(jq -cn \
      --arg sha "$head_sha" \
      '{head_sha: $sha, findings: [], auto_edit_kind: null, modified_paths: []}')"
    emit_stream_obj "$payload"
    ;;
  verify)
    if [ "$scenario" = "verify-nogo-zero-409" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{
          head_sha: $sha,
          verdict: "no-go",
          inconclusive_reason: null,
          claims: [{
            status: "fail",
            live: true,
            evidence_or_reason: "synthetic no-go verdict without concrete defect finding",
            tracked_by: null
          }],
          findings: []
        }')"
    elif [ "$scenario" = "verify-synth-scope-409" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          verdict: "no-go",
          inconclusive_reason: null,
          claims: [{
            status: "fail",
            live: true,
            evidence_or_reason: "attempted synthetic global verdict wrapper scope",
            tracked_by: null
          }],
          findings: [{
            finding_id: "f-409-synth",
            run_id: $rid,
            category: "confirmed-defect",
            description: "synthetic global verdict wrapper finding",
            defect_class: null,
            scope: {kind: "repo-file", value: "verify/test-verdict"},
            attributed_changes: [$cid],
            root_causes: [{stage: "check", summary: "attempted legacy global verdict key"}],
            content_key: "synth-verdict-key",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }]
        }')"
    elif [ "$scenario" = "defect-then-nosurface-420" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{
          head_sha: $sha,
          verdict: "no-surface",
          inconclusive_reason: null,
          claims: [{
            status: "argued",
            live: false,
            evidence_or_reason: "docs-only change has no executable runtime verification surface",
            tracked_by: null
          }],
          findings: []
        }')"
    else
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{
          head_sha: $sha,
          verdict: "go",
          inconclusive_reason: null,
          claims: [{
            status: "pass",
            live: true,
            evidence_or_reason: "commands.verify passed with exit 0",
            tracked_by: null
          }],
          findings: []
        }')"
    fi
    emit_stream_obj "$payload"
    ;;
  lint)
    payload="$(jq -cn \
      --arg sha "$head_sha" \
      '{head_sha: $sha, findings: [], auto_edit_kind: null, modified_paths: []}')"
    emit_stream_obj "$payload"
    ;;
  rca)
    defect_ids_json="$(awk '
      /^Open confirmed defects:/{flag=1;next}
      /^Respond with ONLY/{flag=0}
      flag && /^- defect_id=/{
        s=$0
        sub(/^- defect_id=/,"",s)
        sub(/ .*/,"",s)
        print s
      }
    ' "$prompt_file" | jq -R . | jq -s .)"

    if [ "$scenario" = "rca-propose-scoped-exception" ]; then
      payload="$(jq -cn --argjson ids "$defect_ids_json" '{
        proposals: ($ids | map({
          defect_id: .,
          instance_action: "scoped-shipped-exception",
          instance_rationale: "requesting owner scoped shipped exception for bounded rollout",
          systemic_action: "deferred-within-bounds",
          forms: [],
          landed_commit: null,
          bounds: [{kind: "proportionality", tracking_ref: null}],
          systemic_rationale: null,
          fixer_actor: null
        }))
      }')"
    elif [ "$scenario" = "rca-propose-owner-accepted-risk" ] || \
         [ "$scenario" = "eject-second-change-defect" ] || \
         [ "$scenario" = "case108-interaction-defect" ]; then
      payload="$(jq -cn --argjson ids "$defect_ids_json" '{
        proposals: ($ids | map({
          defect_id: .,
          instance_action: "fixed-before-landing",
          instance_rationale: null,
          systemic_action: "owner-accepted-risk",
          forms: [],
          landed_commit: null,
          bounds: [],
          systemic_rationale: "requesting explicit owner systemic risk decision",
          fixer_actor: "vandv-fixer"
        }))
      }')"
    else
      payload="$(jq -cn --argjson ids "$defect_ids_json" '{
        proposals: ($ids | map({
          defect_id: .,
          instance_action: "fixed-before-landing",
          instance_rationale: null,
          systemic_action: "deferred-within-bounds",
          forms: [],
          landed_commit: null,
          bounds: [{kind: "proportionality", tracking_ref: null}],
          systemic_rationale: null,
          fixer_actor: "vandv-fixer"
        }))
      }')"
    fi
    emit_stream_obj "$payload"
    ;;
  fixer)
    if [ "$scenario" = "defect-then-nosurface-420" ]; then
      mkdir -p docs
      printf 'documented contract fix applied\n' >> docs/guide.md
    else
      mkdir -p src
      printf 'validated_boundary=true\n' >> src/app.txt
    fi
    jq -cn --arg m "$pinned_model" '{event:"init",conversation_id:"conv-fix-1",init:{model:$m,cwd:"."}}'
    jq -cn --arg m "$pinned_model" \
      '{event:"result",conversation_id:"conv-fix-1",result:{status:"SUCCESS",model:$m,num_turns:1,response:"applied independent repair"}}'
    ;;
  pr_narrative)
    has_template_headings=0
    if awk '
      /^Required template H1 headings /{flag=1;next}
      /^Trusted PR template:/{flag=0}
      flag && /^- # /{found=1}
      END{exit found?0:1}
    ' "$prompt_file"; then
      has_template_headings=1
    fi
    changed_summary="$(awk '
      /^Changed paths:/{flag=1;next}
      /^Diff stat:/{flag=0}
      flag && /^- /{sub(/^- /,""); printf "%s%s", sep, $0; sep=", "}
    ' "$prompt_file")"
    if [ -z "$changed_summary" ]; then
      changed_summary="repository files"
    fi
    if [ "$has_template_headings" -eq 1 ]; then
      tpl_body="$(printf '%s\n\n%s\n\n%s\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s' \
        "Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step." \
        '# Mission accounting' \
        "- Mission properties: Validated updates across ${changed_summary}." \
        "- Formal claims: Recorded verify step succeeded on ${head_sha}." \
        '# Decisions' \
        'Populated template sections from validated gate artifacts.' \
        '# Accepted risk' \
        'None known.' \
        '# Root cause' \
        'None; this change repairs no defect.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$tpl_body" --arg cp "$changed_summary" '{
        head_sha: $sha,
        summary: ("Validated updates across " + $cp + "."),
        author_narrative: $body,
        verification_summary: ("Recorded verify step passed on " + $sha + "."),
        risk_summary: ("Low risk; scoped to " + $cp + ".")
      }')"
    else
      plain_body="Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step."
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" --arg cp "$changed_summary" '{
        head_sha: $sha,
        summary: ("Validated updates across " + $cp + "."),
        author_narrative: $body,
        verification_summary: ("Recorded verify step passed on " + $sha + "."),
        risk_summary: ("Low risk; scoped to " + $cp + ".")
      }')"
    fi
    emit_stream_obj "$payload"
    ;;
esac
