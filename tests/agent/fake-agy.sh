#!/bin/sh
set -eu

mode="${VANDV_FAKE_AGY_MODE:-review-ok}"
rec_dir="${VANDV_FAKE_AGY_RECORD_DIR:-}"
head_sha="${VANDV_FAKE_AGY_HEAD:-1111111111111111111111111111111111111111}"
rev_path="${VANDV_FAKE_AGY_PATH:-src/main.lean}"
target_repo="${VANDV_FAKE_AGY_TARGET_REPO:-}"
pinned_model="${VANDV_FAKE_AGY_MODEL:-gemini-4-neon-xhigh}"

count=1
if [ -n "$rec_dir" ]; then
  mkdir -p "$rec_dir"
  count_file="${rec_dir}/invocations.count"
  if [ -f "$count_file" ]; then
    prev="$(cat "$count_file")"
    count=$((prev + 1))
  fi
  printf '%s' "$count" > "$count_file"
  pwd -P > "${rec_dir}/last.pwd"
  ls -A > "${rec_dir}/last.ls"
  : > "${rec_dir}/last.args"
  for a in "$@"; do
    printf '%s\n' "$a" >> "${rec_dir}/last.args"
  done
  {
    printf 'GH_TOKEN=%s\n' "${GH_TOKEN-<unset>}"
    printf 'GITHUB_TOKEN=%s\n' "${GITHUB_TOKEN-<unset>}"
    printf 'SSH_AUTH_SOCK=%s\n' "${SSH_AUTH_SOCK-<unset>}"
    printf 'GIT_SSH_COMMAND=%s\n' "${GIT_SSH_COMMAND-<unset>}"
    printf 'GIT_ASKPASS=%s\n' "${GIT_ASKPASS-<unset>}"
    printf 'SSH_ASKPASS=%s\n' "${SSH_ASKPASS-<unset>}"
    printf 'LD_PRELOAD=%s\n' "${LD_PRELOAD-<unset>}"
    printf 'DYLD_INSERT_LIBRARIES=%s\n' "${DYLD_INSERT_LIBRARIES-<unset>}"
    printf 'DYLD_LIBRARY_PATH=%s\n' "${DYLD_LIBRARY_PATH-<unset>}"
    printf 'DYLD_FALLBACK_LIBRARY_PATH=%s\n' "${DYLD_FALLBACK_LIBRARY_PATH-<unset>}"
    printf 'VANDV_AGENT_TURN=%s\n' "${VANDV_AGENT_TURN-<unset>}"
    printf 'GIT_TERMINAL_PROMPT=%s\n' "${GIT_TERMINAL_PROMPT-<unset>}"
  } > "${rec_dir}/last.env"
fi

emit_review_stream() {
  model_out="$1"
  printf '{"event":"init","conversation_id":"conv-fake-1","init":{"model":"%s","cwd":"."}}\n' "$model_out"
  printf '{"event":"step_update","conversation_id":"conv-fake-1","step_update":{"step_index":0,"usage":{"input_tokens":80,"output_tokens":20,"thinking_tokens":10,"cache_read_tokens":30}}}\n'
  printf '{"event":"result","conversation_id":"conv-fake-1","result":{"status":"SUCCESS","model":"%s","num_turns":1,"response":"{\\"head_sha\\":\\"%s\\",\\"reviewed_paths\\":[\\"%s\\"],\\"findings\\":[]}","usage":{"input_tokens":120,"output_tokens":60,"thinking_tokens":15,"cache_read_tokens":50,"cache_creation_tokens":5}}}\n' \
    "$model_out" "$head_sha" "$rev_path"
}

case "$mode" in
  review-ok)
    emit_review_stream "$pinned_model"
    ;;
  document-ok)
    printf '{"event":"init","conversation_id":"conv-doc-1","init":{"model":"%s","cwd":"."}}\n' "$pinned_model"
    printf '{"event":"result","conversation_id":"conv-doc-1","result":{"status":"SUCCESS","model":"%s","num_turns":1,"structured_output":{"head_sha":"%s","findings":[],"auto_edit_kind":null,"modified_paths":[]},"usage":{"input_tokens":40,"output_tokens":25}}}\n' \
      "$pinned_model" "$head_sha"
    ;;
  verify-ok)
    printf '{"head_sha":"%s","verdict":"go","inconclusive_reason":null,"claims":[{"status":"machine-checked","live":false,"evidence_or_reason":"lake build and vandv-audit passed cleanly","tracked_by":null}],"findings":[]}\n' \
      "$head_sha"
    ;;
  malformed-then-review-ok)
    if [ "$count" -eq 1 ]; then
      printf 'Here is my prose review without valid JSON.\n'
    else
      emit_review_stream "$pinned_model"
    fi
    ;;
  always-malformed)
    printf '{"head_sha":"%s","reviewed_paths":["%s"],"findings":[],"unknown_extra_field":true}\n' \
      "$head_sha" "$rev_path"
    ;;
  model-swap)
    emit_review_stream "unauthorized-swapped-model"
    ;;
  model-swap-trailing-noise)
    printf '{"event":"init","conversation_id":"conv-noise-1","init":{"model":"unauthorized-swapped-model","cwd":"."}}\n'
    printf 'WARNING: non-json trailing noise line\n'
    ;;
  provider-error-trailing-noise)
    printf '{"event":"result","conversation_id":"conv-err-1","result":{"status":"ERROR","model":"%s","error":"upstream rate limit"}}\n' "$pinned_model"
    printf 'truncated trailing noise\n'
    ;;
  stream-malformed-line)
    printf '{"event":"init","conversation_id":"conv-mal-1","init":{"model":"%s","cwd":"."}}\n' "$pinned_model"
    printf 'not-valid-json-in-stream\n'
    ;;
  mutate-file)
    if [ -n "$target_repo" ]; then
      printf 'unexpected mutation\n' > "${target_repo}/mutated.txt"
    fi
    emit_review_stream "$pinned_model"
    ;;
  mutate-untracked)
    if [ -n "$target_repo" ]; then
      printf 'overwritten untracked payload\n' > "${target_repo}/preexisting-untracked.txt"
    fi
    emit_review_stream "$pinned_model"
    ;;
  mutate-binary)
    if [ -n "$target_repo" ]; then
      printf '\000\001\002\377mutated-bin' > "${target_repo}/blob.bin"
    fi
    emit_review_stream "$pinned_model"
    ;;
  mutate-head)
    if [ -n "$target_repo" ]; then
      printf 'head advance\n' > "${target_repo}/head_advance.txt"
      git -C "$target_repo" add head_advance.txt
      git -C "$target_repo" commit -q -m "unexpected agent commit"
    fi
    emit_review_stream "$pinned_model"
    ;;
  hang-grandchild)
    trap '' TERM
    (
      trap '' TERM
      exec sleep 60
    ) </dev/null >/dev/null 2>&1 &
    gc_pid=$!
    if [ -n "${VANDV_FAKE_AGY_GC_PID_FILE:-}" ]; then
      printf '%s\n' "$gc_pid" > "${VANDV_FAKE_AGY_GC_PID_FILE}.tmp" && mv -- "${VANDV_FAKE_AGY_GC_PID_FILE}.tmp" "$VANDV_FAKE_AGY_GC_PID_FILE"
    fi
    wait
    ;;
  fixer-ok)
    if [ -n "$rec_dir" ]; then
      printf 'ran\n' > "${rec_dir}/fixer.ran"
    fi
    printf '{"event":"result","conversation_id":"conv-fix-1","result":{"status":"SUCCESS","model":"%s","num_turns":1,"response":"fixed"}}\n' "$pinned_model"
    ;;
  *)
    printf 'unknown fake-agy mode: %s\n' "$mode" >&2
    exit 2
    ;;
esac
