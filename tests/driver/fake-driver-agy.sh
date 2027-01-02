#!/bin/sh
set -eu

fake_dir="${VANDV_DRIVER_FAKE_DIR:-}"
pinned_model="${VANDV_FAKE_AGY_MODEL:-gemini-4-neon-xhigh}"

if [ -z "$fake_dir" ] || [ ! -d "$fake_dir" ]; then
  echo "fake-driver-agy: VANDV_DRIVER_FAKE_DIR is not set or not a directory" >&2
  exit 90
fi

if [ "${VANDV_AGENT_TURN:-}" != "1" ] || [ "${GIT_TERMINAL_PROMPT:-}" != "0" ]; then
  echo "fake-driver-agy: expected VANDV_AGENT_TURN=1 and GIT_TERMINAL_PROMPT=0" >&2
  exit 91
fi

if [ -n "${GH_TOKEN:-}" ] || [ -n "${GITHUB_TOKEN:-}" ] || [ -n "${SSH_AUTH_SOCK:-}" ] || \
   [ -n "${LD_PRELOAD:-}" ] || [ -n "${DYLD_INSERT_LIBRARIES:-}" ] || \
   [ -n "${GIT_CONFIG:-}" ] || [ -n "${GIT_HTTP_EXTRAHEADER:-}" ]; then
  echo "fake-driver-agy: forbidden credential or loader variable leaked into agent env" >&2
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

prompt_file="${fake_dir}/last_prompt.txt"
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
    echo "fake-driver-agy: unrecognized prompt header: ${first_line}" >&2
    exit 93
    ;;
esac

cnt_file="${fake_dir}/count_${turn}"
turn_n=0
if [ -f "$cnt_file" ]; then
  turn_n="$(cat "$cnt_file")"
fi
turn_n=$((turn_n + 1))
printf '%s' "$turn_n" > "$cnt_file"

cp "$prompt_file" "${fake_dir}/prompt_${turn}_${turn_n}.txt"
pwd -P > "${fake_dir}/pwd_${turn}_${turn_n}.txt"
ls -A > "${fake_dir}/ls_${turn}_${turn_n}.txt"
printf '%s:%s\n' "$turn" "$turn_n" >> "${fake_dir}/turns.log"

head_sha="$(sed -n 's/^head_sha: //p' "$prompt_file" | head -n 1)"
run_id="$(sed -n 's/^run_id: //p' "$prompt_file" | head -n 1)"
first_cid="$(awk '/^Owner intents:/{flag=1;next} flag && /^- /{sub(/^- /,""); sub(/:.*/,""); print; exit}' "$prompt_file")"
if [ -z "$first_cid" ]; then
  first_cid="chg-default"
fi

emit_stream_obj() {
  payload_json="$1"
  jq -cn --arg m "$pinned_model" '{event:"init",conversation_id:"conv-drv-1",init:{model:$m,cwd:"."}}'
  jq -cn '{event:"step_update",conversation_id:"conv-drv-1",step_update:{step_index:0,usage:{input_tokens:50,output_tokens:20,thinking_tokens:5,cache_read_tokens:10}}}'
  jq -cn --arg m "$pinned_model" --argjson out "$payload_json" \
    '{event:"result",conversation_id:"conv-drv-1",result:{status:"SUCCESS",model:$m,num_turns:1,structured_output:$out,usage:{input_tokens:90,output_tokens:40,thinking_tokens:10,cache_read_tokens:20}}}'
}

case "$turn" in
  review)
    req_paths_json="$(awk '
      /^Required reviewable paths /{flag=1;next}
      /^Matched path instructions:/{flag=0}
      flag && /^- /{sub(/^- /,""); print}
    ' "$prompt_file" | jq -R . | jq -s .)"
    if [ "$scenario" = "review-defect-then-clean" ] || [ "$scenario" = "rca-spoof-fixer" ] || [ "$scenario" = "rca-unexpected-fixer-exc" ] || [ "$scenario" = "rca-grounded-review-auto-repair" ] || [ "$scenario" = "rca-blind-keep-standing-on-detected" ]; then
      if [ "$turn_n" -eq 1 ]; then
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
      else
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --argjson paths "$req_paths_json" \
          '{head_sha: $sha, reviewed_paths: $paths, findings: []}')"
      fi
    elif [ "$scenario" = "review-bounded-exhaust-then-clean" ]; then
      if [ "$turn_n" -eq 1 ]; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          --argjson paths "$req_paths_json" \
          '{
            head_sha: $sha,
            reviewed_paths: $paths,
            findings: [{
              finding_id: "f-rev-bnd-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "first review defect for bounded effort test",
              defect_class: "unvalidated-boundary-input",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "initial boundary guard omitted"}],
              content_key: "bounds-check-bnd-1",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }]
          }')"
      elif [ "$turn_n" -eq 2 ]; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          --argjson paths "$req_paths_json" \
          '{
            head_sha: $sha,
            reviewed_paths: $paths,
            findings: [{
              finding_id: "f-rev-bnd-2",
              run_id: $rid,
              category: "confirmed-defect",
              description: "second distinct review defect exhausting bounded review rounds",
              defect_class: "missing-exhaustiveness",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "second exhaustiveness defect surfaced after round 1"}],
              content_key: "exhaust-check-bnd-2",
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
    elif [ "$scenario" = "rca-grounded-elim-then-clean" ] || [ "$scenario" = "rca-falsified-elim-attempt" ]; then
      if [ "$turn_n" -eq 1 ]; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          --argjson paths "$req_paths_json" \
          '{
            head_sha: $sha,
            reviewed_paths: $paths,
            findings: [{
              finding_id: "f-rev-elim-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "missing exhaustiveness check in src/app.txt",
              defect_class: "missing-exhaustiveness",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "match branch omitted for state variant"}],
              content_key: "exhaustiveness-src-app",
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
    elif [ "$scenario" = "repeat-defect-expire" ] || [ "$scenario" = "rca-expired-deferral-attempt" ]; then
      if [ "$turn_n" -eq 1 ]; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          --argjson paths "$req_paths_json" \
          '{
            head_sha: $sha,
            reviewed_paths: $paths,
            findings: [{
              finding_id: "f-rev-repeat-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "recurring unvalidated boundary input in src/app.txt",
              defect_class: "unvalidated-boundary-input",
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "boundary validation recurred on second change"}],
              content_key: "bounds-check-src-app-repeat",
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
    elif [ "$scenario" = "review-unclassified-catchall-always" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        --argjson paths "$req_paths_json" \
        '{
          head_sha: $sha,
          reviewed_paths: $paths,
          findings: [{
            finding_id: "f-rev-doc-catchall",
            run_id: $rid,
            category: "confirmed-defect",
            description: "unclassified doc drift attributed to catch-all rule:doc-factual-accuracy",
            defect_class: null,
            scope: {kind: "known-rule", value: "rule:doc-factual-accuracy"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "review turn emitted catch-all doc rule scope"}],
            content_key: "rev-doc-catchall",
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
    if [ "$scenario" = "doc-unclassified-catchall-always" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [{
            finding_id: "f-doc-catchall-always",
            run_id: $rid,
            category: "confirmed-defect",
            description: "unclassified doc drift attributed to catch-all rule:doc-factual-accuracy",
            defect_class: null,
            scope: {kind: "known-rule", value: "rule:doc-factual-accuracy"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "doc turn emitted catch-all rule scope"}],
            content_key: "doc-catchall-always",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: null,
          modified_paths: []
        }')"
    elif [ "$scenario" = "doc-unclassified-catchall-then-repo-file" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [{
            finding_id: "f-doc-catchall-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "unclassified doc drift initially using catch-all scope",
            defect_class: null,
            scope: {kind: "known-rule", value: "rule:doc-factual-accuracy"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "doc turn initially tried catch-all rule scope"}],
            content_key: "doc-catchall-1",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: null,
          modified_paths: []
        }')"
    elif [ "$scenario" = "doc-unclassified-catchall-then-repo-file" ] && [ "$turn_n" -eq 2 ]; then
      if grep -Fq 'invalidScope' "$prompt_file" && grep -Fq 'rule:doc-factual-accuracy' "$prompt_file"; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          '{
            head_sha: $sha,
            findings: [{
              finding_id: "f-doc-catchall-corrected",
              run_id: $rid,
              category: "confirmed-defect",
              description: "factual documentation mismatch in docs/guide.md",
              defect_class: null,
              scope: {kind: "repo-file", value: "docs/guide.md"},
              attributed_changes: [$cid],
              root_causes: [{stage: "spec", summary: "guide omitted updated scope rule"}],
              content_key: "doc-guide-corrected",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }],
            auto_edit_kind: null,
            modified_paths: []
          }')"
      else
        payload="$(jq -cn --arg sha "$head_sha" '{head_sha: $sha, findings: [], auto_edit_kind: "invalid-missing-correction", modified_paths: []}')"
      fi
    elif [ "$scenario" = "doc-repo-file-second-doc-autorepair" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [{
            finding_id: "f-doc-other-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "factual documentation mismatch in docs/other.md",
            defect_class: null,
            scope: {kind: "repo-file", value: "docs/other.md"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "other doc omitted updated behavior"}],
            content_key: "doc-other-drift",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: null,
          modified_paths: []
        }')"
    elif [ "$scenario" = "doc-flake" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        '{
          head_sha: $sha,
          findings: [{
            finding_id: "f-doc-flake-1",
            run_id: $rid,
            category: "infrastructure-flake",
            description: "transient external doc link check outage",
            defect_class: null,
            scope: null,
            attributed_changes: [],
            root_causes: [],
            content_key: null,
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: "upstream-doc-service",
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: null,
          modified_paths: []
        }')"
    elif [ "$scenario" = "rca-grounded-readonly-doc-multi-defect" ] && [ "$turn_n" -eq 1 ]; then
      if grep -Fq '"auto_edit_kind": null, "modified_paths": []' "$prompt_file" && \
         grep -Fq 'Report ALL confirmed factual documentation defects found in this pass' "$prompt_file" && \
         ! grep -Fq 'at most 1 "confirmed-defect"' "$prompt_file"; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          '{
            head_sha: $sha,
            findings: [
              {
                finding_id: "f-doc-ro-multi-1",
                run_id: $rid,
                category: "confirmed-defect",
                description: "first factual documentation mismatch in docs/guide.md",
                defect_class: null,
                scope: {kind: "repo-file", value: "docs/guide.md"},
                attributed_changes: [$cid],
                root_causes: [{stage: "spec", summary: "guide omitted first contract detail"}],
                content_key: "doc-ro-multi-1",
                repair_introduced: false,
                rule_fix_target_repo: null,
                flake_source: null,
                carries_risk_accept: false,
                carries_closure: false
              },
              {
                finding_id: "f-doc-ro-multi-2",
                run_id: $rid,
                category: "confirmed-defect",
                description: "second factual documentation mismatch in docs/guide.md",
                defect_class: null,
                scope: {kind: "repo-file", value: "docs/guide.md"},
                attributed_changes: [$cid],
                root_causes: [{stage: "spec", summary: "guide omitted second contract detail"}],
                content_key: "doc-ro-multi-2",
                repair_introduced: false,
                rule_fix_target_repo: null,
                flake_source: null,
                carries_risk_accept: false,
                carries_closure: false
              },
              {
                finding_id: "f-doc-ro-obs-1",
                run_id: $rid,
                category: "non-blocking-observation",
                description: "optional prose clarity note",
                defect_class: null,
                scope: null,
                attributed_changes: [],
                root_causes: [],
                content_key: null,
                repair_introduced: false,
                rule_fix_target_repo: null,
                flake_source: null,
                carries_risk_accept: false,
                carries_closure: false
              }
            ],
            auto_edit_kind: null,
            modified_paths: []
          }')"
      else
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          '{head_sha: $sha, findings: [], auto_edit_kind: "invalid-prompt-regression", modified_paths: []}')"
      fi
    elif [ "$scenario" = "rca-grounded-readonly-doc-auto-repair" ] && [ "$turn_n" -eq 1 ]; then
      if grep -Fq '"auto_edit_kind": null, "modified_paths": []' "$prompt_file" && \
         ! grep -Fq 'when "auto_edit_kind" is "document-factual-defect", "modified_paths" MUST be non-empty' "$prompt_file"; then
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          '{
            head_sha: $sha,
            findings: [{
              finding_id: "f-doc-ro-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "factual documentation mismatch in docs/guide.md",
              defect_class: null,
              scope: {kind: "repo-file", value: "docs/guide.md"},
              attributed_changes: [$cid],
              root_causes: [{stage: "spec", summary: "guide omitted required read-only contract"}],
              content_key: "doc-ro-drift-guide",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }],
            auto_edit_kind: null,
            modified_paths: []
          }')"
      else
        payload="$(jq -cn \
          --arg sha "$head_sha" \
          --arg rid "$run_id" \
          --arg cid "$first_cid" \
          '{
            head_sha: $sha,
            findings: [{
              finding_id: "f-doc-ro-bad",
              run_id: $rid,
              category: "confirmed-defect",
              description: "contradictory read-only doc schema regression",
              defect_class: null,
              scope: {kind: "repo-file", value: "docs/guide.md"},
              attributed_changes: [$cid],
              root_causes: [{stage: "instruction", summary: "prompt still asked read-only doc turn for non-empty modified_paths"}],
              content_key: "doc-ro-bad",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }],
            auto_edit_kind: "document-factual-defect",
            modified_paths: []
          }')"
      fi
    elif [ "$scenario" = "doc-factual-defect" ] && [ "$turn_n" -eq 1 ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [{
            finding_id: "f-doc-1",
            run_id: $rid,
            category: "confirmed-defect",
            description: "factual documentation drift in docs/guide.md",
            defect_class: null,
            scope: {kind: "repo-file", value: "docs/guide.md"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "guide omitted required config contract"}],
            content_key: "doc-drift-guide",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: "document-factual-defect",
          modified_paths: ["docs/guide.md"]
        }')"
    elif [ "$scenario" = "doc-wrong-head" ]; then
      payload="$(jq -cn \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
          findings: [{
            finding_id: "f-doc-wrong-sha",
            run_id: $rid,
            category: "confirmed-defect",
            description: "wrong-head documentation finding",
            defect_class: null,
            scope: {kind: "repo-file", value: "docs/guide.md"},
            attributed_changes: [$cid],
            root_causes: [{stage: "spec", summary: "mismatched commit report"}],
            content_key: "doc-wrong-sha",
            repair_introduced: false,
            rule_fix_target_repo: null,
            flake_source: null,
            carries_risk_accept: false,
            carries_closure: false
          }],
          auto_edit_kind: "document-factual-defect",
          modified_paths: ["docs/guide.md"]
        }')"
    elif [ "$scenario" = "doc-two-defects" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [
            {
              finding_id: "f-doc-multi-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "first factual documentation defect in docs/guide.md",
              defect_class: null,
              scope: {kind: "repo-file", value: "docs/guide.md"},
              attributed_changes: [$cid],
              root_causes: [{stage: "spec", summary: "first omitted requirement"}],
              content_key: "doc-multi-1",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            },
            {
              finding_id: "f-doc-multi-2",
              run_id: $rid,
              category: "confirmed-defect",
              description: "second factual documentation defect in docs/guide.md",
              defect_class: null,
              scope: {kind: "repo-file", value: "docs/guide.md"},
              attributed_changes: [$cid],
              root_causes: [{stage: "spec", summary: "second omitted requirement"}],
              content_key: "doc-multi-2",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }
          ],
          auto_edit_kind: "document-factual-defect",
          modified_paths: ["docs/guide.md"]
        }')"
    else
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{head_sha: $sha, findings: [], auto_edit_kind: null, modified_paths: []}')"
    fi
    emit_stream_obj "$payload"
    ;;
  verify)
    tae_mode="$(sed -n 's/^tests_as_evidence: //p' "$prompt_file" | head -n 1)"
    if [ "$scenario" = "verify-forbid-try-go" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{
          head_sha: $sha,
          verdict: "go",
          inconclusive_reason: null,
          claims: [{
            status: "machine-checked",
            live: false,
            evidence_or_reason: "attempted go despite unexpected tests",
            tracked_by: null
          }],
          findings: []
        }')"
    elif [ "$tae_mode" = "forbid" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{
          head_sha: $sha,
          verdict: "go",
          inconclusive_reason: null,
          claims: [{
            status: "machine-checked",
            live: false,
            evidence_or_reason: "commands.verify machine check succeeded cleanly",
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
    if [ "$scenario" = "lint-wrong-head" ]; then
      payload="$(jq -cn \
        '{head_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", findings: [], auto_edit_kind: null, modified_paths: []}')"
    elif [ "$scenario" = "lint-two-defects" ]; then
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        --arg rid "$run_id" \
        --arg cid "$first_cid" \
        '{
          head_sha: $sha,
          findings: [
            {
              finding_id: "f-lint-multi-1",
              run_id: $rid,
              category: "confirmed-defect",
              description: "first confirmed lint defect in src/app.txt",
              defect_class: null,
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "first lint rule violation"}],
              content_key: "lint-multi-1",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            },
            {
              finding_id: "f-lint-multi-2",
              run_id: $rid,
              category: "confirmed-defect",
              description: "second confirmed lint defect in src/app.txt",
              defect_class: null,
              scope: {kind: "repo-file", value: "src/app.txt"},
              attributed_changes: [$cid],
              root_causes: [{stage: "code", summary: "second lint rule violation"}],
              content_key: "lint-multi-2",
              repair_introduced: false,
              rule_fix_target_repo: null,
              flake_source: null,
              carries_risk_accept: false,
              carries_closure: false
            }
          ],
          auto_edit_kind: "lint-factual-defect",
          modified_paths: ["src/app.txt"]
        }')"
    else
      payload="$(jq -cn \
        --arg sha "$head_sha" \
        '{head_sha: $sha, findings: [], auto_edit_kind: null, modified_paths: []}')"
    fi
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
    if [ "$scenario" = "rca-spoof-fixer" ]; then
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "fixed-before-landing",
            instance_rationale: null,
            systemic_action: "deferred-within-bounds",
            forms: [],
            landed_commit: null,
            bounds: [{kind: "proportionality", tracking_ref: null}],
            systemic_rationale: null,
            fixer_actor: "owner-coord"
          }))
        }')"
    elif [ "$scenario" = "rca-unexpected-fixer-exc" ]; then
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "scoped-shipped-exception",
            instance_rationale: "Requesting scoped exception with unexpected fixer_actor field",
            systemic_action: "deferred-within-bounds",
            forms: [],
            landed_commit: null,
            bounds: [{kind: "proportionality", tracking_ref: null}],
            systemic_rationale: null,
            fixer_actor: "fixer-indep"
          }))
        }')"
    elif [ "$scenario" = "rca-grounded-review-auto-repair" ] || [ "$scenario" = "rca-grounded-readonly-doc-auto-repair" ] || [ "$scenario" = "rca-grounded-readonly-doc-multi-defect" ]; then
      if grep -Fq 'sm1_state=defect-detected' "$prompt_file" && \
         grep -Fq 'requires_owner_resolution=false' "$prompt_file" && \
         grep -Fq '"pending-cross-repo-landing"' "$prompt_file" && \
         grep -Fq 'MUST NEVER emit "keep-standing"' "$prompt_file" && \
         grep -Fq 'configured_fixer_actor: fixer-indep' "$prompt_file"; then
        payload="$(jq -cn \
          --argjson ids "$defect_ids_json" \
          '{
            proposals: ($ids | map({
              defect_id: .,
              instance_action: "fixed-before-landing",
              instance_rationale: null,
              systemic_action: "deferred-within-bounds",
              forms: [],
              landed_commit: null,
              bounds: [{kind: "proportionality", tracking_ref: null}],
              systemic_rationale: null,
              fixer_actor: null
            }))
          }')"
      else
        payload="$(jq -cn \
          --argjson ids "$defect_ids_json" \
          '{
            proposals: ($ids | map({
              defect_id: .,
              instance_action: "fixed-before-landing",
              instance_rationale: null,
              systemic_action: "keep-standing",
              forms: [],
              landed_commit: null,
              bounds: [],
              systemic_rationale: null,
              fixer_actor: null
            }))
          }')"
      fi
    elif [ "$scenario" = "rca-blind-keep-standing-on-detected" ]; then
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "fixed-before-landing",
            instance_rationale: null,
            systemic_action: "keep-standing",
            forms: [],
            landed_commit: null,
            bounds: [],
            systemic_rationale: null,
            fixer_actor: null
          }))
        }')"
    elif [ "$scenario" = "rca-grounded-elim-then-clean" ]; then
      landed_sha=""
      if [ -f "${fake_dir}/landed_commit" ]; then
        landed_sha="$(cat "${fake_dir}/landed_commit")"
      fi
      if [ -n "$landed_sha" ] && \
         grep -Fq 'sm1_state=defect-detected' "$prompt_file" && \
         grep -Fq 'requires_owner_resolution=false' "$prompt_file" && \
         grep -Fq '"deterministic-check"' "$prompt_file"; then
        payload="$(jq -cn \
          --argjson ids "$defect_ids_json" \
          --arg sha "$landed_sha" \
          '{
            proposals: ($ids | map({
              defect_id: .,
              instance_action: "fixed-before-landing",
              instance_rationale: null,
              systemic_action: "eliminated-upstream",
              forms: ["deterministic-check"],
              landed_commit: $sha,
              bounds: [],
              systemic_rationale: null,
              fixer_actor: null
            }))
          }')"
      else
        payload="$(jq -cn \
          --argjson ids "$defect_ids_json" \
          '{
            proposals: ($ids | map({
              defect_id: .,
              instance_action: "fixed-before-landing",
              instance_rationale: null,
              systemic_action: "keep-standing",
              forms: [],
              landed_commit: null,
              bounds: [],
              systemic_rationale: null,
              fixer_actor: null
            }))
          }')"
      fi
    elif [ "$scenario" = "rca-falsified-elim-attempt" ]; then
      landed_sha=""
      if [ -f "${fake_dir}/landed_commit" ]; then
        landed_sha="$(cat "${fake_dir}/landed_commit")"
      fi
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        --arg sha "$landed_sha" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "fixed-before-landing",
            instance_rationale: null,
            systemic_action: "eliminated-upstream",
            forms: ["deterministic-check"],
            landed_commit: $sha,
            bounds: [],
            systemic_rationale: null,
            fixer_actor: null
          }))
        }')"
    elif [ "$scenario" = "rca-expired-deferral-attempt" ]; then
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "fixed-before-landing",
            instance_rationale: null,
            systemic_action: "deferred-within-bounds",
            forms: [],
            landed_commit: null,
            bounds: [{kind: "proportionality", tracking_ref: null}],
            systemic_rationale: null,
            fixer_actor: null
          }))
        }')"
    else
      payload="$(jq -cn \
        --argjson ids "$defect_ids_json" \
        '{
          proposals: ($ids | map({
            defect_id: .,
            instance_action: "fixed-before-landing",
            instance_rationale: null,
            systemic_action: "deferred-within-bounds",
            forms: [],
            landed_commit: null,
            bounds: [{kind: "proportionality", tracking_ref: null}],
            systemic_rationale: null,
            fixer_actor: "fixer-indep"
          }))
        }')"
    fi
    emit_stream_obj "$payload"
    ;;
  fixer)
    if [ "$scenario" = "doc-factual-defect" ] || [ "$scenario" = "rca-grounded-readonly-doc-auto-repair" ] || [ "$scenario" = "doc-unclassified-catchall-then-repo-file" ]; then
      mkdir -p docs
      printf 'documented contract update\n' >> docs/guide.md
    elif [ "$scenario" = "doc-repo-file-second-doc-autorepair" ]; then
      mkdir -p docs
      printf 'documented other update\n' >> docs/other.md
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
    if [ "$scenario" = "pr-narrative-always-stub" ] || { [ "$scenario" = "pr-narrative-stub-then-fix" ] && [ "$turn_n" -eq 1 ]; }; then
      stub_body="$(printf '%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s' \
        '# Intent accounting' 'None.' '# Decisions' 'None.' '# Accepted risk' 'None known.' '# Root cause' 'None; this change repairs no defect.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$stub_body" '{
        head_sha: $sha,
        summary: "Stub template draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk scoped to validated head diff."
      }')"
    elif [ "$scenario" = "pr-narrative-always-leak" ]; then
      p_u="Users"
      leak_path="/${p_u}/alice/private/repo"
      leak_body="$(printf '%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s' \
        '# Intent accounting' "Verified locally under ${leak_path}." '# Decisions' 'None.' '# Accepted risk' 'None known.' '# Root cause' 'None; this change repairs no defect.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$leak_body" '{
        head_sha: $sha,
        summary: "Leaky draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk."
      }')"
    elif [ "$scenario" = "pr-narrative-always-reordered" ]; then
      bad_order="$(printf '%s\n\n%s\n\n%s\n\n%s' \
        '# Decisions' 'Swapped ordering.' '# Intent accounting' 'Intent content out of order.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$bad_order" '{
        head_sha: $sha,
        summary: "Reordered headings draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk."
      }')"
    elif [ "$scenario" = "pr-narrative-always-checkbox" ]; then
      chk_body="$(printf '%s\n\n%s\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s' \
        '# Intent accounting' '- Intent properties: Updated validated paths.' '- [x] Manually self-reviewed and approved' '# Decisions' 'None.' '# Accepted risk' 'None known.' '# Root cause' 'None; this change repairs no defect.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$chk_body" '{
        head_sha: $sha,
        summary: "Checked self-review box draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk."
      }')"
    elif [ "$scenario" = "pr-narrative-with-title" ]; then
      plain_body="Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step."
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" --arg cp "$changed_summary" '{
        head_sha: $sha,
        title: "feat(driver): synthesized title from PRNarrativeDraft",
        summary: ("Validated updates across " + $cp + "."),
        author_narrative: $body,
        verification_summary: ("Recorded verify step passed on " + $sha + "."),
        risk_summary: ("Low risk; scoped to " + $cp + ".")
      }')"
    elif [ "$scenario" = "pr-narrative-bad-title-then-fix" ]; then
      plain_body="Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step."
      if [ "$turn_n" -eq 1 ]; then
        payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" --arg cp "$changed_summary" '{
          head_sha: $sha,
          title: "# Heading Title Rejected",
          summary: ("Validated updates across " + $cp + "."),
          author_narrative: $body,
          verification_summary: ("Recorded verify step passed on " + $sha + "."),
          risk_summary: ("Low risk; scoped to " + $cp + ".")
        }')"
      elif grep -Fq "Markdown heading marker" "$prompt_file"; then
        payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" --arg cp "$changed_summary" '{
          head_sha: $sha,
          title: "fix(driver): corrected synthesized PR title",
          summary: ("Validated updates across " + $cp + "."),
          author_narrative: $body,
          verification_summary: ("Recorded verify step passed on " + $sha + "."),
          risk_summary: ("Low risk; scoped to " + $cp + ".")
        }')"
      else
        payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" '{
          head_sha: $sha,
          title: "# Missing correction feedback",
          summary: "Missing correction feedback.",
          author_narrative: $body,
          verification_summary: "Recorded verify command exited 0.",
          risk_summary: "Low risk."
        }')"
      fi
    elif [ "$scenario" = "pr-narrative-always-leaky-title" ]; then
      p_u="Users"
      leak_title="fix(driver): leaked /${p_u}/alice/private/repo path"
      plain_body="Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step."
      payload="$(jq -cn --arg sha "$head_sha" --arg title "$leak_title" --arg body "$plain_body" '{
        head_sha: $sha,
        title: $title,
        summary: "Leaky title draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk."
      }')"
    elif [ "$scenario" = "pr-narrative-always-multiline-title" ]; then
      multi_title="$(printf 'fix(driver): first line\nsecond line')"
      plain_body="Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting verified by the recorded verify step."
      payload="$(jq -cn --arg sha "$head_sha" --arg title "$multi_title" --arg body "$plain_body" '{
        head_sha: $sha,
        title: $title,
        summary: "Multiline title draft.",
        author_narrative: $body,
        verification_summary: "Recorded verify command exited 0.",
        risk_summary: "Low risk."
      }')"
    elif [ "$has_template_headings" -eq 1 ]; then
      tpl_body="$(printf '%s\n\n%s\n\n%s\n%s\n%s\n%s\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s\n\n%s' \
        "Updates ${changed_summary} at validated commit ${head_sha}. AI-assisted drafting grounded strictly in validated gate artifacts and verified by the recorded verify step." \
        '# Intent accounting' \
        "- Intent properties: Validated updates across ${changed_summary} preserve fail-closed gate boundaries." \
        "- Formal claims: Recorded verify step returned go with primary evidence on ${head_sha}." \
        '- Trusted base: Host git/gh binaries and configured local verify command.' \
        '- Where proof would shrink it: Shell integration behavior rests on live tests outside VandVCore.' \
        '- Specifications: None.' \
        '# Decisions' \
        'Populated template sections strictly from validated diff, intents, and verify evidence.' \
        '# Accepted risk' \
        'None known; changes stay confined to validated paths.' \
        '# Root cause' \
        'None; this change repairs no defect.')"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$tpl_body" --arg cp "$changed_summary" '{
        head_sha: $sha,
        summary: ("Validated updates across " + $cp + "."),
        author_narrative: $body,
        verification_summary: ("Recorded verify step passed on " + $sha + " covering " + $cp + "."),
        risk_summary: ("Low risk; scoped to " + $cp + " with fail-closed validation.")
      }')"
    else
      plain_body="$(printf '%s\n\n%s' \
        "Updates ${changed_summary} at validated commit ${head_sha} in alignment with the stated owner intent." \
        "AI-assisted narrative synthesis grounded strictly in validated gate artifacts and verified by the recorded verify step.")"
      payload="$(jq -cn --arg sha "$head_sha" --arg body "$plain_body" --arg cp "$changed_summary" '{
        head_sha: $sha,
        summary: ("Validated updates across " + $cp + "."),
        author_narrative: $body,
        verification_summary: ("Recorded verify step passed on " + $sha + " covering " + $cp + "."),
        risk_summary: ("Low risk; scoped to " + $cp + " with fail-closed validation.")
      }')"
    fi
    emit_stream_obj "$payload"
    ;;
esac
