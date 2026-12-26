#!/bin/sh
set -eu

state_dir="${FAKE_GH_STATE_DIR:-}"
if [ -z "$state_dir" ] || [ ! -d "$state_dir" ]; then
  echo "fake-gh: FAKE_GH_STATE_DIR is not set or not a directory" >&2
  exit 1
fi

if [ -n "${LD_PRELOAD:-}" ] || [ -n "${DYLD_INSERT_LIBRARIES:-}" ] || \
   [ -n "${GH_DEBUG:-}" ] || [ -n "${DEBUG:-}" ] || \
   [ -n "${GIT_DIR:-}" ] || [ -n "${GIT_WORK_TREE:-}" ] || \
   [ -n "${UNRELATED_SECRET:-}" ]; then
  echo "fake-gh: forbidden environment variable leaked into gh subprocess" >&2
  exit 99
fi

if [ "${GH_PROMPT_DISABLED:-}" != "1" ] || [ "${GH_NO_UPDATE_NOTIFIER:-}" != "1" ]; then
  echo "fake-gh: expected GH_PROMPT_DISABLED=1 and GH_NO_UPDATE_NOTIFIER=1" >&2
  exit 98
fi

printf '%s\n' "$*" >> "${state_dir}/invocations.log"
printf 'GH_TOKEN=%s\n' "${GH_TOKEN:-}" >> "${state_dir}/env.log"

bump_counter() {
  cnt_file="${state_dir}/count_${1}"
  cur=0
  if [ -f "$cnt_file" ]; then
    cur="$(cat "$cnt_file")"
  fi
  cur=$((cur + 1))
  printf '%s' "$cur" > "$cnt_file"
  printf '%s' "$cur"
}

cmd1="${1:-}"
shift || true

case "$cmd1" in
  auth)
    cmd2="${1:-}"
    if [ "$cmd2" != "status" ]; then
      echo "fake-gh: unexpected auth subcommand: $cmd2" >&2
      exit 2
    fi
    bump_counter "auth" >/dev/null
    if [ -f "${state_dir}/auth_fail" ]; then
      cat "${state_dir}/auth_fail" >&2
      exit 1
    fi
    echo "Logged in to github.com as fake-user"
    exit 0
    ;;
  pr)
    cmd2="${1:-}"
    shift || true
    case "$cmd2" in
      list)
        n="$(bump_counter "pr_list")"
        expect_head=0
        for arg in "$@"; do
          if [ "$expect_head" -eq 1 ]; then
            expect_head=0
            case "$arg" in
              *:*)
                echo "fake-gh: gh pr list --head does not accept owner:branch syntax: $arg" >&2
                exit 96
                ;;
            esac
          fi
          if [ "$arg" = "--base" ]; then
            echo "fake-gh: forbidden --base flag passed to gh pr list" >&2
            exit 97
          fi
          if [ "$arg" = "--head" ]; then
            expect_head=1
          fi
        done
        if [ -f "${state_dir}/pr_list_fail_${n}" ]; then
          cat "${state_dir}/pr_list_fail_${n}" >&2
          exit 1
        fi
        if [ -f "${state_dir}/pr_list_fail" ]; then
          cat "${state_dir}/pr_list_fail" >&2
          exit 1
        fi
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
        n="$(bump_counter "pr_view")"
        if [ -f "${state_dir}/pr_view_fail_${n}" ]; then
          cat "${state_dir}/pr_view_fail_${n}" >&2
          exit 1
        fi
        if [ -f "${state_dir}/pr_view_fail" ]; then
          cat "${state_dir}/pr_view_fail" >&2
          exit 1
        fi
        if [ -f "${state_dir}/pr_view_${pr_num}_call_${n}.json" ]; then
          cat "${state_dir}/pr_view_${pr_num}_call_${n}.json"
          exit 0
        fi
        if [ -f "${state_dir}/pr_${pr_num}.json" ]; then
          cat "${state_dir}/pr_${pr_num}.json"
          exit 0
        fi
        echo "HTTP 404 Not Found: pull request #${pr_num} not found" >&2
        exit 1
        ;;
      create)
        n="$(bump_counter "pr_create")"
        head_arg=""
        base_arg=""
        title_arg=""
        body_file=""
        while [ "$#" -gt 0 ]; do
          case "$1" in
            --head) head_arg="$2"; shift 2 ;;
            --base) base_arg="$2"; shift 2 ;;
            --title) title_arg="$2"; shift 2 ;;
            --body-file) body_file="$2"; shift 2 ;;
            --repo) shift 2 ;;
            --draft) shift 1 ;;
            *) shift 1 ;;
          esac
        done
        if [ -z "$body_file" ] || [ ! -f "$body_file" ]; then
          echo "fake-gh: missing --body-file" >&2
          exit 2
        fi
        body_text="$(cat "$body_file")"
        if [ -f "${state_dir}/pr_create_crlf_body" ]; then
          body_text="$(jq -Rs 'gsub("\r\n"; "\n") | gsub("\n"; "\r\n")' "$body_file" | jq -r '.')"
        fi
        if [ -f "${state_dir}/pr_create_fail_${n}" ]; then
          cat "${state_dir}/pr_create_fail_${n}" >&2
          exit 1
        fi
        next_num=77
        if [ -f "${state_dir}/next_pr_num" ]; then
          next_num="$(cat "${state_dir}/next_pr_num")"
        fi
        printf '%s' "$((next_num + 1))" > "${state_dir}/next_pr_num"
        pr_url="https://github.com/example-org/example-repo/pull/${next_num}"
        head_oid="1111111111111111111111111111111111111111"
        if [ -f "${state_dir}/default_head_oid" ]; then
          head_oid="$(cat "${state_dir}/default_head_oid")"
        fi
        head_branch="${head_arg#*:}"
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
          > "${state_dir}/pr_${next_num}.json"
        existing_list='[]'
        if [ -f "${state_dir}/pr_list.json" ]; then
          existing_list="$(cat "${state_dir}/pr_list.json")"
        fi
        printf '%s' "$existing_list" | jq \
          --argjson num "$next_num" \
          --arg url "$pr_url" \
          --arg headRef "$head_branch" \
          --arg baseRef "$base_arg" \
          '. + [{number:$num, url:$url, baseRefName:$baseRef, headRefName:$headRef, headRepositoryOwner:{login:"example-org"}}]' \
          > "${state_dir}/pr_list.json"
        if [ -f "${state_dir}/pr_create_post_write_fail_${n}" ]; then
          cat "${state_dir}/pr_create_post_write_fail_${n}" >&2
          exit 1
        fi
        if [ -f "${state_dir}/pr_create_post_write_sleep_${n}" ]; then
          sleep_sec="$(cat "${state_dir}/pr_create_post_write_sleep_${n}")"
          sleep "$sleep_sec"
          exit 1
        fi
        printf '%s\n' "$pr_url"
        exit 0
        ;;
      *)
        echo "fake-gh: unexpected pr subcommand: $cmd2" >&2
        exit 2
        ;;
    esac
    ;;
  api)
    method=""
    endpoint=""
    input_file=""
    cursor=""
    is_graphql=0
    saw_typed_field=0
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --hostname) shift 2 ;;
        --method) method="$2"; shift 2 ;;
        --input) input_file="$2"; shift 2 ;;
        -f|--raw-field)
          kv="$2"
          case "$kv" in
            cursor=*) cursor="${kv#cursor=}" ;;
          esac
          shift 2
          ;;
        -F|--field)
          saw_typed_field=1
          shift 2
          ;;
        graphql)
          is_graphql=1
          shift 1
          ;;
        *)
          endpoint="$1"
          shift 1
          ;;
      esac
    done
    if [ "$is_graphql" -eq 1 ]; then
      if [ "$saw_typed_field" -eq 1 ]; then
        echo "fake-gh: forbidden -F/--field flag for GraphQL string variables (use -f/--raw-field)" >&2
        exit 95
      fi
      printf 'cursor=%s\n' "$cursor" >> "${state_dir}/graphql_cursors.log"
      n="$(bump_counter "graphql")"
      if [ -f "${state_dir}/graphql_fail_${n}" ]; then
        cat "${state_dir}/graphql_fail_${n}" >&2
        exit 1
      fi
      if [ -n "$cursor" ] && [ -f "${state_dir}/graphql_cursor_${cursor}.json" ]; then
        cat "${state_dir}/graphql_cursor_${cursor}.json"
        exit 0
      fi
      if [ -f "${state_dir}/graphql_call_${n}.json" ]; then
        cat "${state_dir}/graphql_call_${n}.json"
        exit 0
      fi
      if [ -f "${state_dir}/graphql.json" ]; then
        cat "${state_dir}/graphql.json"
        exit 0
      fi
      echo "fake-gh: missing graphql fixture" >&2
      exit 1
    fi
    if [ "$method" = "PATCH" ]; then
      n="$(bump_counter "api_patch")"
      if [ -f "${state_dir}/patch_fail_${n}" ]; then
        cat "${state_dir}/patch_fail_${n}" >&2
        exit 1
      fi
      if [ -f "${state_dir}/patch_fail" ]; then
        cat "${state_dir}/patch_fail" >&2
        exit 1
      fi
      pr_num="${endpoint##*/}"
      if [ ! -f "${state_dir}/pr_${pr_num}.json" ]; then
        echo "HTTP 404 Not Found: pull request #${pr_num}" >&2
        exit 1
      fi
      if [ ! -f "${state_dir}/patch_ignore_write" ]; then
        new_body="$(jq -r '.body // ""' "$input_file")"
        new_title="$(jq -r '.title // ""' "$input_file")"
        tmp_pr="${state_dir}/pr_${pr_num}.json.tmp"
        if [ -n "$new_title" ]; then
          jq --arg body "$new_body" --arg title "$new_title" '.body = $body | .title = $title' \
            "${state_dir}/pr_${pr_num}.json" > "$tmp_pr"
        else
          jq --arg body "$new_body" '.body = $body' \
            "${state_dir}/pr_${pr_num}.json" > "$tmp_pr"
        fi
        mv -f "$tmp_pr" "${state_dir}/pr_${pr_num}.json"
      fi
      printf '{"ok":true}\n'
      exit 0
    fi
    echo "fake-gh: unexpected api call: method=${method} endpoint=${endpoint}" >&2
    exit 2
    ;;
  *)
    echo "fake-gh: unexpected command: $cmd1" >&2
    exit 2
    ;;
esac
