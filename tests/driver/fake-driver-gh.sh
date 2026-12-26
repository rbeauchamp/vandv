#!/bin/sh
set -eu

state_dir="${FAKE_GH_STATE_DIR:-}"
remote_repo="${FAKE_DRIVER_REMOTE_REPO:-}"
base_gh="${FAKE_DRIVER_BASE_GH:-}"

if [ -z "$state_dir" ] || [ ! -d "$state_dir" ]; then
  echo "fake-driver-gh: FAKE_GH_STATE_DIR is not set or not a directory" >&2
  exit 1
fi
if [ -z "$base_gh" ] || [ ! -x "$base_gh" ]; then
  echo "fake-driver-gh: FAKE_DRIVER_BASE_GH is missing or not executable" >&2
  exit 1
fi

sync_pr_heads_from_remote() {
  if [ -z "$remote_repo" ] || [ ! -d "$remote_repo" ]; then
    return 0
  fi
  for pr_file in "${state_dir}"/pr_*.json; do
    [ -f "$pr_file" ] || continue
    base_name="$(basename "$pr_file")"
    case "$base_name" in
      pr_[0-9]*.json)
        case "$base_name" in
          *_call_*.json) continue ;;
        esac
        ;;
      *) continue ;;
    esac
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
}

sync_pr_heads_from_remote

if [ "${1:-}" = "pr" ] && [ "${2:-}" = "create" ] && [ -n "$remote_repo" ] && [ -d "$remote_repo" ]; then
  expect_head=0
  head_arg=""
  for a in "$@"; do
    if [ "$expect_head" -eq 1 ]; then
      head_arg="$a"
      expect_head=0
    elif [ "$a" = "--head" ]; then
      expect_head=1
    fi
  done
  head_branch="${head_arg#*:}"
  if [ -n "$head_branch" ]; then
    live_oid="$(env -u GIT_DIR -u GIT_WORK_TREE GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
      git -C "$remote_repo" rev-parse --verify --quiet "refs/heads/${head_branch}" 2>/dev/null || true)"
    if [ -n "$live_oid" ]; then
      printf '%s' "$live_oid" > "${state_dir}/default_head_oid"
    fi
  fi
fi

exec "$base_gh" "$@"
