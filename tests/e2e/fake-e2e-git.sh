#!/bin/sh
set -eu

real_git="${VANDV_E2E_REAL_GIT:-}"
fault_dir="${VANDV_E2E_GIT_FAULT_DIR:-}"

if [ -z "$real_git" ] || [ ! -x "$real_git" ]; then
  echo "fake-e2e-git: VANDV_E2E_REAL_GIT is missing or not executable" >&2
  exit 95
fi

if [ -z "$fault_dir" ] || [ ! -d "$fault_dir" ]; then
  exec "$real_git" "$@"
fi

find_subcmd() {
  skip_next=0
  for tok in "$@"; do
    if [ "$skip_next" -eq 1 ]; then
      skip_next=0
      continue
    fi
    case "$tok" in
      -c|-C|--git-dir|--work-tree|--namespace|--super-prefix|--config-env)
        skip_next=1
        ;;
      --git-dir=*|--work-tree=*|--no-pager|--paginate|--bare|--no-replace-objects|--literal-pathspecs|--glob-pathspecs|--noglob-pathspecs|--icase-pathspecs|--no-optional-locks)
        ;;
      -*)
        ;;
      *)
        printf '%s' "$tok"
        return 0
        ;;
    esac
  done
  return 0
}

subcmd="$(find_subcmd "$@")"

git_lock_dir="${fault_dir}/.git_cnt.lock"
git_lock_held=0
cleanup_git() {
  if [ "$git_lock_held" -eq 1 ]; then
    rmdir "$git_lock_dir" 2>/dev/null || true
    git_lock_held=0
  fi
}
trap cleanup_git EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 141' PIPE

bump_git_counter() {
  cf="${fault_dir}/count_git_${1}"
  gtries=0
  while ! mkdir "$git_lock_dir" 2>/dev/null; do
    gtries=$((gtries + 1))
    if [ "$gtries" -ge 400 ]; then
      echo "fake-e2e-git: timed out acquiring counter lock" >&2
      exit 96
    fi
    sleep 0.01 2>/dev/null || sleep 1
  done
  git_lock_held=1
  cur=0
  if [ -f "$cf" ]; then
    cur="$(cat "$cf" 2>/dev/null || true)"
  fi
  cur=$(( ${cur:-0} + 1 ))
  tmp_cf="${cf}.tmp.$$"
  printf '%s' "$cur" > "$tmp_cf"
  mv -f "$tmp_cf" "$cf"
  rmdir "$git_lock_dir" 2>/dev/null || true
  git_lock_held=0
}

if [ "$subcmd" = "rebase" ] && [ -f "${fault_dir}/pause_mid_rebase" ]; then
  barrier="${fault_dir}/rebase_barrier.sh"
  seq_ed="${fault_dir}/seq_edit.sh"
  cat > "$barrier" <<EOF
#!/bin/sh
set -eu
: > '${fault_dir}/mid_rebase_reached'
wait_n=0
while [ -f '${fault_dir}/pause_mid_rebase' ] && [ "\$wait_n" -lt 400 ]; do
  sleep 0.05 2>/dev/null || sleep 1
  wait_n=\$((wait_n + 1))
done
exit 1
EOF
  cat > "$seq_ed" <<EOF
#!/bin/sh
set -eu
awk -v cmd="exec '${barrier}'" '{ print } !d && /^pick / { print cmd; d = 1 }' "\$1" > "\${1}.tmp"
mv -f "\${1}.tmp" "\$1"
EOF
  chmod 0755 "$barrier" "$seq_ed"

  argc="$#"
  idx=0
  inserted=0
  while [ "$idx" -lt "$argc" ]; do
    a="$1"
    shift
    idx=$((idx + 1))
    set -- "$@" "$a"
    if [ "$inserted" -eq 0 ] && [ "$a" = "rebase" ]; then
      set -- "$@" "-i"
      inserted=1
    fi
  done

  rc=0
  GIT_SEQUENCE_EDITOR="$seq_ed" "$real_git" "$@" || rc=$?
  : > "${fault_dir}/mid_rebase_git_done"
  exit "$rc"
fi

if [ "$subcmd" = "push" ]; then
  bump_git_counter "push"
  if [ -f "${fault_dir}/pause_before_push" ]; then
    : > "${fault_dir}/before_push_reached"
    wait_n=0
    while [ -f "${fault_dir}/pause_before_push" ] && [ "$wait_n" -lt 400 ]; do
      sleep 0.05 2>/dev/null || sleep 1
      wait_n=$((wait_n + 1))
    done
    : > "${fault_dir}/before_push_git_done"
    exit 99
  fi
  if [ -f "${fault_dir}/pause_after_push" ]; then
    rc=0
    "$real_git" "$@" || rc=$?
    : > "${fault_dir}/after_push_reached"
    wait_n=0
    while [ -f "${fault_dir}/pause_after_push" ] && [ "$wait_n" -lt 400 ]; do
      sleep 0.05 2>/dev/null || sleep 1
      wait_n=$((wait_n + 1))
    done
    : > "${fault_dir}/after_push_git_done"
    exit "$rc"
  fi
fi

exec "$real_git" "$@"
