#!/bin/sh
# Deterministic repository hygiene and secret-pattern check for vandv.
# Runnable locally (make check-hygiene) and in CI (.github/workflows/ci.yml).
set -eu

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

tmp_dir="$(mktemp -d)"
cleanup() {
  rm -rf -- "$tmp_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# 1. Shell script syntax and shellcheck across scripts/*.
if command -v shellcheck >/dev/null 2>&1; then
  has_shellcheck=1
elif [ "${CI:-}" = "true" ] || [ "${REQUIRE_SHELLCHECK:-0}" = "1" ]; then
  echo "check-hygiene: shellcheck is required in CI but not found on PATH" >&2
  exit 1
else
  has_shellcheck=0
  echo "check-hygiene: warning: shellcheck not found; skipping shellcheck locally" >&2
fi

for required_script in scripts/ci-hostile-tmpdir scripts/check-hygiene.sh; do
  if [ -L "$required_script" ] || [ ! -f "$required_script" ] || [ ! -x "$required_script" ]; then
    echo "check-hygiene: required executable script missing or invalid: ${required_script}" >&2
    exit 1
  fi
done

checked_scripts=0
for script in scripts/*; do
  if [ ! -e "$script" ]; then
    echo "check-hygiene: no files found under scripts/" >&2
    exit 1
  fi
  if [ -L "$script" ]; then
    echo "check-hygiene: refusing symlink under scripts/: ${script}" >&2
    exit 1
  fi
  if [ ! -f "$script" ]; then
    continue
  fi
  IFS= read -r first_line < "$script" || first_line=""
  case "$first_line" in
    '#!/usr/bin/env bash'|'#!/bin/bash'|'#!/bin/bash '*)
      bash -n "$script"
      if [ "$has_shellcheck" -eq 1 ]; then
        shellcheck "$script"
      fi
      checked_scripts=$((checked_scripts + 1))
      ;;
    '#!/bin/sh'|'#!/bin/sh '*|'#!/usr/bin/env sh')
      sh -n "$script"
      if [ "$has_shellcheck" -eq 1 ]; then
        shellcheck "$script"
      fi
      checked_scripts=$((checked_scripts + 1))
      ;;
    *)
      case "$script" in
        *.sh)
          sh -n "$script"
          if [ "$has_shellcheck" -eq 1 ]; then
            shellcheck "$script"
          fi
          checked_scripts=$((checked_scripts + 1))
          ;;
      esac
      ;;
  esac
done

if [ "$checked_scripts" -lt 2 ]; then
  echo "check-hygiene: expected at least 2 shell scripts under scripts/, checked ${checked_scripts}" >&2
  exit 1
fi

# 2. Ruby stdlib YAML parsing across .github/**/*.yml and .no-mistakes.yaml (if present).
if ! command -v ruby >/dev/null 2>&1; then
  echo "check-hygiene: ruby is required to validate YAML files" >&2
  exit 1
fi

ruby -ryaml -e '
  files = Dir.glob(".github/**/*.{yml,yaml}").sort
  abort("check-hygiene: no YAML files found under .github/") if files.empty?
  [".no-mistakes.yaml", ".vandv.yaml"].each do |cfg|
    files << cfg if File.exist?(cfg) || File.symlink?(cfg)
  end
  files.each do |path|
    abort("check-hygiene: refusing symlink YAML file: #{path}") if File.symlink?(path)
    if YAML.respond_to?(:safe_load_file)
      YAML.safe_load_file(path)
    else
      YAML.safe_load(File.read(path))
    end
  end
'

# 3. Validate all tracked *.json files with jq empty.
json_list="${tmp_dir}/json_files.txt"
git -c core.quotePath=false ls-files '*.json' > "$json_list"
if [ -s "$json_list" ]; then
  if ! command -v jq >/dev/null 2>&1; then
    echo "check-hygiene: jq is required to validate tracked JSON files" >&2
    exit 1
  fi
  while IFS= read -r json_file; do
    if [ -L "$json_file" ] || [ ! -f "$json_file" ]; then
      echo "check-hygiene: tracked JSON path missing or symlink: ${json_file}" >&2
      exit 1
    fi
    jq empty -- "$json_file"
  done < "$json_list"
elif [ "${CI:-}" = "true" ] && ! command -v jq >/dev/null 2>&1; then
  echo "check-hygiene: jq is required in CI" >&2
  exit 1
fi

# 4. Enforce zero tracked *.py files in shipped repository.
py_list="${tmp_dir}/py_files.txt"
git -c core.quotePath=false ls-files '*.py' '*.PY' > "$py_list"
if [ -s "$py_list" ]; then
  echo "check-hygiene: forbidden tracked Python files detected:" >&2
  cat "$py_list" >&2
  exit 1
fi

fail_if_tracked_matches() {
  label="$1"
  case_mode="$2"
  pattern="$3"
  rc=0
  out=""
  case "$case_mode" in
    insensitive)
      out="$(git grep -I -n -i -E -- "$pattern")" || rc=$?
      ;;
    sensitive)
      out="$(git grep -I -n -E -- "$pattern")" || rc=$?
      ;;
    *)
      echo "check-hygiene: internal error: invalid case mode: ${case_mode}" >&2
      return 1
      ;;
  esac
  if [ "$rc" -eq 0 ]; then
    echo "check-hygiene: forbidden ${label} detected in tracked files:" >&2
    printf '%s\n' "$out" | cut -d: -f1,2 >&2
    return 1
  fi
  if [ "$rc" -ne 1 ]; then
    echo "check-hygiene: git grep error while checking ${label} (exit ${rc})" >&2
    return 1
  fi
  return 0
}

# 5. Enforce zero hardcoded local home directory paths across tracked files.
p_users="Users"
p_home="home"
p_root="root"
home_path_re="/(${p_users}|${p_home}|${p_root})/"
fail_if_tracked_matches "hardcoded local home path" sensitive "$home_path_re"

# 6. Enforce zero AI co-author trailers in commit history and tracked files.
p_co="Co-Authored"
p_by="By:"
ai_trailer_re="^[[:space:]]*${p_co}-${p_by}[[:space:]]+(.*[^[:alnum:]])?(anthropic|claude|openai|chatgpt|codex|copilot|gemini|antigravity|deepmind|cursor|windsurf|cody|aider|devin|tabnine|codeium|supermaven|amazon[[:space:]]+q|q[[:space:]]+developer|kiro|roo[[:space:]]+code|cline|junie|sweep|mentat|ai|llm|bot|gpt[0-9]*|agent)([^[:alnum:]]|\$)"

fail_if_tracked_matches "AI co-author trailer" insensitive "$ai_trailer_re"

if git rev-parse --verify --quiet HEAD >/dev/null; then
  commit_log="${tmp_dir}/commit_messages.txt"
  git log --format=%B > "$commit_log"
  log_rc=0
  grep -i -E -q -- "$ai_trailer_re" "$commit_log" || log_rc=$?
  if [ "$log_rc" -eq 0 ]; then
    echo "check-hygiene: forbidden AI co-author trailer detected in commit history:" >&2
    git log --extended-regexp --regexp-ignore-case --grep="$ai_trailer_re" --format='  %H %s' >&2 || true
    exit 1
  fi
  if [ "$log_rc" -ne 1 ]; then
    echo "check-hygiene: grep error while checking commit history (exit ${log_rc})" >&2
    exit 1
  fi
fi

# 7. Enforce zero high-confidence leaked token or private-key headers in tracked files.
p_begin="BEGIN"
p_priv="PRIVATE"
p_key="KEY"
priv_key_re="${p_begin}[[:space:]](.*[[:space:]])?${p_priv}[[:space:]]${p_key}"
fail_if_tracked_matches "private key header" sensitive "$priv_key_re"

p_ghp="gh"
p_ghpat="github_"
p_xox="xo"
p_akia="AK"
token_re="(${p_ghp}p_|${p_ghpat}pat_|${p_xox}x[bpoas]-|${p_akia}IA[0-9A-Z]{16})"
fail_if_tracked_matches "credential token pattern" sensitive "$token_re"

echo "check-hygiene: OK (${checked_scripts} shell script(s) checked)"
