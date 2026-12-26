#!/bin/sh
set -eu

state_dir="${FAKE_E2E_GH_STATE_DIR:-}"
remote_repo="${FAKE_E2E_GH_REMOTE_REPO:-}"

if [ -z "$state_dir" ] || [ ! -d "$state_dir" ]; then
  echo "fake-e2e-gh: FAKE_E2E_GH_STATE_DIR is not set or not a directory" >&2
  exit 1
fi

if [ -n "${LD_PRELOAD:-}" ] || [ -n "${DYLD_INSERT_LIBRARIES:-}" ] || \
   [ -n "${GH_DEBUG:-}" ] || [ -n "${DEBUG:-}" ] || \
   [ -n "${GIT_DIR:-}" ] || [ -n "${GIT_WORK_TREE:-}" ]; then
  echo "fake-e2e-gh: forbidden environment variable leaked into gh subprocess" >&2
  exit 99
fi

if [ "${GH_PROMPT_DISABLED:-}" != "1" ] || [ "${GH_NO_UPDATE_NOTIFIER:-}" != "1" ]; then
  echo "fake-e2e-gh: expected GH_PROMPT_DISABLED=1 and GH_NO_UPDATE_NOTIFIER=1" >&2
  exit 98
fi

printf '%s\n' "$*" >> "${state_dir}/invocations.log"
printf 'GH_TOKEN=%s\n' "${GH_TOKEN:-}" >> "${state_dir}/env.log"

gh_lock_dir="${state_dir}/.gh.lock"
gh_lock_held=0

release_gh_lock() {
  if [ "$gh_lock_held" -eq 1 ]; then
    rmdir "$gh_lock_dir" 2>/dev/null || true
    gh_lock_held=0
  fi
}

trap release_gh_lock EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 141' PIPE

acquire_gh_lock() {
  gl_tries=0
  while ! mkdir "$gh_lock_dir" 2>/dev/null; do
    gl_tries=$((gl_tries + 1))
    if [ "$gl_tries" -ge 400 ]; then
      echo "fake-e2e-gh: timed out acquiring state lock" >&2
      exit 97
    fi
    sleep 0.01 2>/dev/null || sleep 1
  done
  gh_lock_held=1
}

bump_counter() {
  cnt_file="${state_dir}/count_${1}"
  acquire_gh_lock
  cur=0
  if [ -f "$cnt_file" ]; then
    cur="$(cat "$cnt_file" 2>/dev/null || true)"
  fi
  cur=$(( ${cur:-0} + 1 ))
  tmp_cnt="${cnt_file}.tmp.$$"
  printf '%s' "$cur" > "$tmp_cnt"
  mv -f "$tmp_cnt" "$cnt_file"
  release_gh_lock
  printf '%s' "$cur"
}

sync_pr_heads_from_remote() {
  if [ -z "$remote_repo" ] || [ ! -d "$remote_repo" ]; then
    return 0
  fi
  acquire_gh_lock
  for pr_file in "${state_dir}"/pr_[0-9]*.json; do
    [ -f "$pr_file" ] || continue
    branch_name="$(jq -r '.headRefName // ""' "$pr_file")"
    if [ -n "$branch_name" ]; then
      live_oid="$(env -u GIT_DIR -u GIT_WORK_TREE GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
        git -C "$remote_repo" rev-parse --verify --quiet "refs/heads/${branch_name}" 2>/dev/null || true)"
      if [ -n "$live_oid" ]; then
        tmp_f="${pr_file}.sync.$$"
        jq --arg oid "$live_oid" '.headRefOid = $oid' "$pr_file" > "$tmp_f"
        mv -f "$tmp_f" "$pr_file"
      fi
    fi
  done
  release_gh_lock
}

sync_pr_heads_from_remote

cmd1="${1:-}"
shift || true

case "$cmd1" in
  auth)
    bump_counter "auth" >/dev/null
    echo "Logged in to github.com as fake-e2e-user"
    exit 0
    ;;
  pr)
    cmd2="${1:-}"
    shift || true
    case "$cmd2" in
      list)
        bump_counter "pr_list" >/dev/null
        if [ -f "${state_dir}/pr_list.json" ]; then
          cat "${state_dir}/pr_list.json"
        else
          printf '[]\n'
        fi
        exit 0
        ;;
      view)
        pr_num="${1:-}"
        shift || true
        bump_counter "pr_view" >/dev/null
        if [ -f "${state_dir}/pr_${pr_num}.json" ]; then
          cat "${state_dir}/pr_${pr_num}.json"
          exit 0
        fi
        echo "HTTP 404 Not Found: pull request #${pr_num} not found" >&2
        exit 1
        ;;
      create)
        bump_counter "pr_create" >/dev/null
        head_arg=""
        base_arg=""
        title_arg=""
        body_file=""
        repo_arg=""
        while [ "$#" -gt 0 ]; do
          case "$1" in
            --head) head_arg="$2"; shift 2 ;;
            --base) base_arg="$2"; shift 2 ;;
            --title) title_arg="$2"; shift 2 ;;
            --body-file) body_file="$2"; shift 2 ;;
            --repo) repo_arg="$2"; shift 2 ;;
            --draft) shift 1 ;;
            *) shift 1 ;;
          esac
        done
        if [ -z "$body_file" ] || [ ! -f "$body_file" ]; then
          echo "fake-e2e-gh: missing --body-file" >&2
          exit 2
        fi
        body_text="$(cat "$body_file")"
        acquire_gh_lock
        next_num=77
        if [ -f "${state_dir}/next_pr_num" ]; then
          next_num="$(cat "${state_dir}/next_pr_num" 2>/dev/null || true)"
          next_num="${next_num:-77}"
        fi
        tmp_num="${state_dir}/next_pr_num.tmp.$$"
        printf '%s' "$((next_num + 1))" > "$tmp_num"
        mv -f "$tmp_num" "${state_dir}/next_pr_num"
        pr_slug="${repo_arg#github.com/}"
        if [ -z "$pr_slug" ]; then
          pr_slug="example-org/example-repo"
        fi
        pr_url="https://github.com/${pr_slug}/pull/${next_num}"
        head_branch="${head_arg#*:}"
        head_oid="1111111111111111111111111111111111111111"
        if [ -n "$remote_repo" ] && [ -d "$remote_repo" ] && [ -n "$head_branch" ]; then
          live_oid="$(env -u GIT_DIR -u GIT_WORK_TREE GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
            git -C "$remote_repo" rev-parse --verify --quiet "refs/heads/${head_branch}" 2>/dev/null || true)"
          if [ -n "$live_oid" ]; then
            head_oid="$live_oid"
          fi
        fi
        tmp_pr_new="${state_dir}/pr_${next_num}.json.tmp.$$"
        jq -n \
          --argjson num "$next_num" \
          --arg url "$pr_url" \
          --arg state "OPEN" \
          --arg headRef "$head_branch" \
          --arg baseRef "$base_arg" \
          --arg headOid "$head_oid" \
          --arg title "$title_arg" \
          --arg body "$body_text" \
          '{number:$num, url:$url, state:$state, headRefName:$headRef, baseRefName:$baseRef, headRefOid:$headOid, title:$title, body:$body}' \
          > "$tmp_pr_new"
        mv -f "$tmp_pr_new" "${state_dir}/pr_${next_num}.json"
        existing_list='[]'
        if [ -f "${state_dir}/pr_list.json" ]; then
          existing_list="$(cat "${state_dir}/pr_list.json")"
        fi
        tmp_list="${state_dir}/pr_list.json.tmp.$$"
        printf '%s' "$existing_list" | jq \
          --argjson num "$next_num" \
          --arg url "$pr_url" \
          --arg headRef "$head_branch" \
          --arg baseRef "$base_arg" \
          '. + [{number:$num, url:$url, baseRefName:$baseRef, headRefName:$headRef, headRepositoryOwner:{login:"example-org"}}]' \
          > "$tmp_list"
        mv -f "$tmp_list" "${state_dir}/pr_list.json"
        release_gh_lock
        if [ -f "${state_dir}/pause_after_pr_create" ]; then
          : > "${state_dir}/after_pr_create_reached"
          wait_n=0
          while [ -f "${state_dir}/pause_after_pr_create" ] && [ "$wait_n" -lt 400 ]; do
            sleep 0.05 2>/dev/null || sleep 1
            wait_n=$((wait_n + 1))
          done
          : > "${state_dir}/after_pr_create_gh_done"
        fi
        printf '%s\n' "$pr_url"
        exit 0
        ;;
      *)
        echo "fake-e2e-gh: unexpected pr subcommand: $cmd2" >&2
        exit 2
        ;;
    esac
    ;;
  api)
    method=""
    endpoint=""
    input_file=""
    is_graphql=0
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --hostname) shift 2 ;;
        --method) method="$2"; shift 2 ;;
        --input) input_file="$2"; shift 2 ;;
        -f|--raw-field|-F|--field) shift 2 ;;
        graphql) is_graphql=1; shift 1 ;;
        *) endpoint="$1"; shift 1 ;;
      esac
    done
    if [ "$is_graphql" -eq 1 ]; then
      n="$(bump_counter "graphql")"
      if [ -f "${state_dir}/graphql_call_${n}.json" ]; then
        cat "${state_dir}/graphql_call_${n}.json"
        exit 0
      fi
      if [ -f "${state_dir}/graphql.json" ]; then
        cat "${state_dir}/graphql.json"
        exit 0
      fi
      echo "fake-e2e-gh: missing graphql fixture" >&2
      exit 1
    fi
    if [ "$method" = "PATCH" ]; then
      n="$(bump_counter "api_patch")"
      pr_num="${endpoint##*/}"
      acquire_gh_lock
      if [ ! -f "${state_dir}/pr_${pr_num}.json" ]; then
        release_gh_lock
        echo "HTTP 404 Not Found: pull request #${pr_num}" >&2
        exit 1
      fi
      new_body="$(jq -r '.body // ""' "$input_file")"
      new_title="$(jq -r '.title // ""' "$input_file")"
      tmp_pr="${state_dir}/pr_${pr_num}.json.tmp.$$"
      if [ -n "$new_title" ]; then
        jq --arg body "$new_body" --arg title "$new_title" '.body = $body | .title = $title' \
          "${state_dir}/pr_${pr_num}.json" > "$tmp_pr"
      else
        jq --arg body "$new_body" '.body = $body' \
          "${state_dir}/pr_${pr_num}.json" > "$tmp_pr"
      fi
      mv -f "$tmp_pr" "${state_dir}/pr_${pr_num}.json"
      release_gh_lock
      if [ -f "${state_dir}/pause_after_pr_patch_call" ]; then
        target_call="$(cat "${state_dir}/pause_after_pr_patch_call")"
        if [ "$n" = "$target_call" ]; then
          : > "${state_dir}/after_pr_patch_reached"
          wait_n=0
          while [ -f "${state_dir}/pause_after_pr_patch_call" ] && [ "$wait_n" -lt 400 ]; do
            sleep 0.05 2>/dev/null || sleep 1
            wait_n=$((wait_n + 1))
          done
          : > "${state_dir}/after_pr_patch_gh_done"
        fi
      fi
      printf '{"ok":true}\n'
      exit 0
    fi
    echo "fake-e2e-gh: unexpected api call: method=${method} endpoint=${endpoint}" >&2
    exit 2
    ;;
  *)
    echo "fake-e2e-gh: unexpected command: $cmd1" >&2
    exit 2
    ;;
esac
