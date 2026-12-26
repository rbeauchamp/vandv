#!/bin/sh
# Deterministic repository hygiene and secret-pattern check for vandv.
# Runnable locally (make check-hygiene) and in CI (.github/workflows/ci.yml).
set -eu

verify_sha256_file() {
  vs_sha="$1"
  vs_path="$2"
  [ -f "$vs_path" ] && [ ! -L "$vs_path" ] || return 1
  if [ "$(uname -s)" = "Linux" ]; then
    printf '%s  %s\n' "$vs_sha" "$vs_path" | sha256sum --check --strict >/dev/null 2>&1
  else
    printf '%s  %s\n' "$vs_sha" "$vs_path" | shasum -a 256 -c - >/dev/null 2>&1
  fi
}

check_sqlite_pin() {
  repo_root="$(git rev-parse --show-toplevel)"
  cd "$repo_root"
  pin_file="csrc/sqlite3/sqlite3.pin"
  c_file="csrc/sqlite3/sqlite3.c"
  h_file="csrc/sqlite3/sqlite3.h"
  for req_sq in "$pin_file" "$c_file" "$h_file"; do
    if [ -L "$req_sq" ]; then
      echo "check-hygiene: refusing symlink vendored sqlite3 file: ${req_sq}" >&2
      exit 1
    fi
    if [ ! -e "$req_sq" ] || [ ! -f "$req_sq" ]; then
      echo "check-hygiene: missing or non-regular vendored sqlite3 file: ${req_sq}" >&2
      exit 1
    fi
  done
  sq_seen_ver=0
  sq_seen_url=0
  sq_seen_arch_sha3=0
  sq_seen_arch_sha256=0
  sq_seen_c_sha256=0
  sq_seen_h_sha256=0
  sq_ver=""
  sq_url=""
  sq_arch_sha3=""
  sq_arch_sha256=""
  sq_c_sha256=""
  sq_h_sha256=""
  while IFS= read -r sq_line || [ -n "$sq_line" ]; do
    case "$sq_line" in
      VERSION=*)
        [ "$sq_seen_ver" -eq 0 ] || { echo "check-hygiene: duplicate VERSION in ${pin_file}" >&2; exit 1; }
        sq_seen_ver=1
        sq_ver="${sq_line#VERSION=}" ;;
      URL=*)
        [ "$sq_seen_url" -eq 0 ] || { echo "check-hygiene: duplicate URL in ${pin_file}" >&2; exit 1; }
        sq_seen_url=1
        sq_url="${sq_line#URL=}" ;;
      ARCHIVE_SHA3_256=*)
        [ "$sq_seen_arch_sha3" -eq 0 ] || { echo "check-hygiene: duplicate ARCHIVE_SHA3_256 in ${pin_file}" >&2; exit 1; }
        sq_seen_arch_sha3=1
        sq_arch_sha3="${sq_line#ARCHIVE_SHA3_256=}" ;;
      ARCHIVE_SHA256=*)
        [ "$sq_seen_arch_sha256" -eq 0 ] || { echo "check-hygiene: duplicate ARCHIVE_SHA256 in ${pin_file}" >&2; exit 1; }
        sq_seen_arch_sha256=1
        sq_arch_sha256="${sq_line#ARCHIVE_SHA256=}" ;;
      SQLITE3_C_SHA256=*)
        [ "$sq_seen_c_sha256" -eq 0 ] || { echo "check-hygiene: duplicate SQLITE3_C_SHA256 in ${pin_file}" >&2; exit 1; }
        sq_seen_c_sha256=1
        sq_c_sha256="${sq_line#SQLITE3_C_SHA256=}" ;;
      SQLITE3_H_SHA256=*)
        [ "$sq_seen_h_sha256" -eq 0 ] || { echo "check-hygiene: duplicate SQLITE3_H_SHA256 in ${pin_file}" >&2; exit 1; }
        sq_seen_h_sha256=1
        sq_h_sha256="${sq_line#SQLITE3_H_SHA256=}" ;;
      *)
        echo "check-hygiene: unexpected line in ${pin_file}: ${sq_line}" >&2
        exit 1 ;;
    esac
  done < "$pin_file"
  printf '%s\n' "$sq_ver" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+$' || { echo "check-hygiene: invalid VERSION in ${pin_file}" >&2; exit 1; }
  printf '%s\n' "$sq_url" | grep -Eq '^https://www\.sqlite\.org/[0-9]{4}/sqlite-amalgamation-[0-9]+\.zip$' || { echo "check-hygiene: invalid URL in ${pin_file}" >&2; exit 1; }
  for sq_hash in "$sq_arch_sha3" "$sq_arch_sha256" "$sq_c_sha256" "$sq_h_sha256"; do
    printf '%s\n' "$sq_hash" | grep -Eq '^[0-9a-f]{64}$' || { echo "check-hygiene: invalid 64-hex hash in ${pin_file}" >&2; exit 1; }
  done
  if ! verify_sha256_file "$sq_c_sha256" "$c_file"; then
    echo "check-hygiene: SHA-256 verification failed for ${c_file} (expected ${sq_c_sha256})" >&2
    exit 1
  fi
  if ! verify_sha256_file "$sq_h_sha256" "$h_file"; then
    echo "check-hygiene: SHA-256 verification failed for ${h_file} (expected ${sq_h_sha256})" >&2
    exit 1
  fi
}

run_hygiene_checks() {
  repo_root="$(git rev-parse --show-toplevel)"
  cd "$repo_root"

  tmp_dir="$(mktemp -d)"
  cleanup() {
    rm -rf -- "$tmp_dir"
  }
  trap cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  # 1. Require shellcheck, ruby, and jq unconditionally (fail closed everywhere).
  for req_tool in shellcheck ruby jq; do
    if ! command -v "$req_tool" >/dev/null 2>&1; then
      echo "check-hygiene: ${req_tool} is required on PATH" >&2
      exit 1
    fi
  done

  for required_script in scripts/ci-hostile-tmpdir scripts/check-hygiene.sh; do
    if [ -L "$required_script" ]; then
      echo "check-hygiene: refusing symlink required script: ${required_script}" >&2
      exit 1
    fi
    if [ ! -e "$required_script" ] || [ ! -f "$required_script" ] || [ ! -x "$required_script" ]; then
      echo "check-hygiene: required executable script missing or invalid: ${required_script}" >&2
      exit 1
    fi
  done

  script_list="${tmp_dir}/script_files.txt"
  git -c core.quotePath=false ls-files -- 'scripts/' ':(icase)*.sh' > "$script_list"
  checked_scripts=0
  while IFS= read -r script; do
    [ -n "$script" ] || continue
    if [ -L "$script" ]; then
      echo "check-hygiene: refusing symlink shell script: ${script}" >&2
      exit 1
    fi
    if [ ! -e "$script" ]; then
      echo "check-hygiene: tracked shell script missing: ${script}" >&2
      exit 1
    fi
    if [ ! -f "$script" ]; then
      echo "check-hygiene: refusing non-regular shell script: ${script}" >&2
      exit 1
    fi
    IFS= read -r first_line < "$script" || first_line=""
    case "$first_line" in
      '#!/usr/bin/env bash'|'#!/usr/bin/env bash '*|'#!/bin/bash'|'#!/bin/bash '*)
        bash -n "$script"
        shellcheck "$script"
        checked_scripts=$((checked_scripts + 1))
        ;;
      '#!/bin/sh'|'#!/bin/sh '*|'#!/usr/bin/env sh'|'#!/usr/bin/env sh '*)
        sh -n "$script"
        shellcheck "$script"
        checked_scripts=$((checked_scripts + 1))
        ;;
      *)
        case "$script" in
          *.[sS][hH])
            sh -n "$script"
            shellcheck "$script"
            checked_scripts=$((checked_scripts + 1))
            ;;
        esac
        ;;
    esac
  done < "$script_list"

  if [ "$checked_scripts" -lt 2 ]; then
    echo "check-hygiene: expected at least 2 tracked shell scripts, checked ${checked_scripts}" >&2
    exit 1
  fi

  # 2. Ruby stdlib YAML parsing across all tracked *.yml/*.yaml files.
  yaml_list="${tmp_dir}/yaml_files.txt"
  git -c core.quotePath=false ls-files -- ':(icase)*.yml' ':(icase)*.yaml' > "$yaml_list"
  if [ ! -s "$yaml_list" ]; then
    echo "check-hygiene: no tracked YAML files found" >&2
    exit 1
  fi
  while IFS= read -r yaml_file; do
    [ -n "$yaml_file" ] || continue
    if [ -L "$yaml_file" ]; then
      echo "check-hygiene: refusing symlink YAML file: ${yaml_file}" >&2
      exit 1
    fi
    if [ ! -e "$yaml_file" ] || [ ! -f "$yaml_file" ]; then
      echo "check-hygiene: tracked YAML file missing or non-regular: ${yaml_file}" >&2
      exit 1
    fi
  done < "$yaml_list"

  ruby -ryaml -e '
    list_path = ARGV.fetch(0)
    File.readlines(list_path, chomp: true).each do |path|
      next if path.empty?
      abort("check-hygiene: refusing symlink YAML file: #{path}") if File.symlink?(path)
      if YAML.respond_to?(:safe_load_file)
        YAML.safe_load_file(path)
      else
        YAML.safe_load(File.read(path))
      end
    end
  ' "$yaml_list"

  # 3. Validate all tracked *.json files with jq empty.
  json_list="${tmp_dir}/json_files.txt"
  git -c core.quotePath=false ls-files -- ':(icase)*.json' > "$json_list"
  while IFS= read -r json_file; do
    [ -n "$json_file" ] || continue
    if [ -L "$json_file" ]; then
      echo "check-hygiene: refusing symlink JSON file: ${json_file}" >&2
      exit 1
    fi
    if [ ! -e "$json_file" ] || [ ! -f "$json_file" ]; then
      echo "check-hygiene: tracked JSON path missing or non-regular: ${json_file}" >&2
      exit 1
    fi
    jq empty -- "$json_file"
  done < "$json_list"

  # 4. Enforce zero tracked *.py files (case-insensitive) in shipped repository.
  py_list="${tmp_dir}/py_files.txt"
  git -c core.quotePath=false ls-files -- ':(icase)*.py' > "$py_list"
  if [ -s "$py_list" ]; then
    echo "check-hygiene: forbidden tracked Python files detected:" >&2
    cat "$py_list" >&2
    exit 1
  fi

  fail_if_tracked_matches() {
    label="$1"
    case_mode="$2"
    pattern="$3"
    shift 3
    rc=0
    out=""
    case "$case_mode" in
      insensitive)
        out="$(git grep -I -n -i -E -- "$pattern" "$@")" || rc=$?
        ;;
      sensitive)
        out="$(git grep -I -n -E -- "$pattern" "$@")" || rc=$?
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

  # 4b. Verify vendored SQLite amalgamation SHA-256 pin before scanning paths.
  check_sqlite_pin

  # 5. Enforce zero hardcoded local home directory paths across tracked files.
  # Upstream SHA-256-verified sqlite3.{c,h} contain example doc comments with
  # sample Unix file paths; exclude only those two verified files here.
  p_users="Users"
  p_home="home"
  p_root="root"
  home_path_re="/(${p_users}|${p_home}|${p_root})/"
  fail_if_tracked_matches "hardcoded local home path" sensitive "$home_path_re" \
    -- . ':(exclude)csrc/sqlite3/sqlite3.c' ':(exclude)csrc/sqlite3/sqlite3.h'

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
}

run_self_tests() {
  self_script="$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")"
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_COMMON_DIR

  st_root="$(mktemp -d)"
  st_cleanup() {
    rm -rf -- "$st_root"
  }
  trap st_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  make_fixture_repo() {
    mfr_dir="$1"
    mkdir -p "${mfr_dir}/scripts" "${mfr_dir}/.github/workflows" "${mfr_dir}/csrc/sqlite3"
    git init -q "$mfr_dir"
    git -C "$mfr_dir" config user.name "Test Fixture"
    git -C "$mfr_dir" config user.email "fixture@example.invalid"
    git -C "$mfr_dir" config commit.gpgsign false
    cat <<'EOF' > "${mfr_dir}/scripts/ci-hostile-tmpdir"
#!/bin/sh
set -eu
exit 0
EOF
    cat <<'EOF' > "${mfr_dir}/scripts/check-hygiene.sh"
#!/bin/sh
set -eu
exit 0
EOF
    chmod 0755 "${mfr_dir}/scripts/ci-hostile-tmpdir" "${mfr_dir}/scripts/check-hygiene.sh"
    cat <<'EOF' > "${mfr_dir}/.github/workflows/ci.yml"
name: Fixture
on:
  workflow_dispatch:
EOF
    printf '{"ok":true}\n' > "${mfr_dir}/sample.json"
    printf 'int sqlite3_stub(void) { return 0; }\n' > "${mfr_dir}/csrc/sqlite3/sqlite3.c"
    printf 'int sqlite3_stub(void);\n' > "${mfr_dir}/csrc/sqlite3/sqlite3.h"
    if [ "$(uname -s)" = "Linux" ]; then
      mfr_c_sha="$(sha256sum "${mfr_dir}/csrc/sqlite3/sqlite3.c" | cut -d' ' -f1)"
      mfr_h_sha="$(sha256sum "${mfr_dir}/csrc/sqlite3/sqlite3.h" | cut -d' ' -f1)"
    else
      mfr_c_sha="$(shasum -a 256 "${mfr_dir}/csrc/sqlite3/sqlite3.c" | cut -d' ' -f1)"
      mfr_h_sha="$(shasum -a 256 "${mfr_dir}/csrc/sqlite3/sqlite3.h" | cut -d' ' -f1)"
    fi
    cat <<EOF > "${mfr_dir}/csrc/sqlite3/sqlite3.pin"
VERSION=3.55.0
URL=https://www.sqlite.org/2026/sqlite-amalgamation-3550000.zip
ARCHIVE_SHA3_256=0000000000000000000000000000000000000000000000000000000000000000
ARCHIVE_SHA256=0000000000000000000000000000000000000000000000000000000000000000
SQLITE3_C_SHA256=${mfr_c_sha}
SQLITE3_H_SHA256=${mfr_h_sha}
EOF
    git -C "$mfr_dir" add -A
    git -C "$mfr_dir" commit -q -m "chore: baseline fixture"
  }

  expect_fail_in_repo() {
    ef_label="$1"
    ef_repo="$2"
    ef_expect="$3"
    shift 3
    ef_log="${st_root}/probe.log"
    ef_rc=0
    ( cd "$ef_repo" && "$@" ) >"$ef_log" 2>&1 || ef_rc=$?
    if [ "$ef_rc" -eq 0 ]; then
      echo "check-hygiene --self-test FAILED (${ef_label}): expected non-zero exit" >&2
      exit 1
    fi
    if [ -n "$ef_expect" ] && ! grep -Fq -- "$ef_expect" "$ef_log"; then
      echo "check-hygiene --self-test FAILED (${ef_label}): expected '${ef_expect}', got:" >&2
      cat "$ef_log" >&2
      exit 1
    fi
  }

  st_base="${st_root}/case-clean"
  make_fixture_repo "$st_base"
  if ! ( cd "$st_base" && "$self_script" ) >/dev/null 2>&1; then
    echo "check-hygiene --self-test FAILED: clean baseline fixture did not pass" >&2
    exit 1
  fi

  st_fake_bin="${st_root}/no-shellcheck-bin"
  mkdir -p "$st_fake_bin"
  for st_bin in git sh bash ruby jq grep cut mktemp rm cat dirname basename pwd env; do
    if st_bin_path="$(command -v "$st_bin" 2>/dev/null)"; then
      ln -s "$st_bin_path" "${st_fake_bin}/${st_bin}"
    fi
  done
  expect_fail_in_repo "missing-shellcheck" "$st_base" "shellcheck is required on PATH" \
    env -u CI PATH="$st_fake_bin" "$self_script"

  expect_fail_in_repo "unknown-arg" "$st_base" "usage:" \
    "$self_script" --unknown-flag

  st_case="${st_root}/case-nonexec"
  make_fixture_repo "$st_case"
  chmod 0644 "${st_case}/scripts/ci-hostile-tmpdir"
  expect_fail_in_repo "non-exec-required-script" "$st_case" "required executable script missing or invalid" \
    "$self_script"

  st_case="${st_root}/case-broken-symlink-script"
  make_fixture_repo "$st_case"
  ln -s /nonexistent-script "${st_case}/scripts/broken.sh"
  git -C "$st_case" add scripts/broken.sh
  expect_fail_in_repo "broken-symlink-script" "$st_case" "refusing symlink shell script" \
    "$self_script"

  st_case="${st_root}/case-nested-script-syntax"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/scripts/sub"
  printf '#!/bin/sh\nif [\n' > "${st_case}/scripts/sub/bad.sh"
  git -C "$st_case" add scripts/sub/bad.sh
  expect_fail_in_repo "nested-script-syntax" "$st_case" "" \
    "$self_script"

  st_case="${st_root}/case-env-bash-args-script"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/scripts/env-bash-args"
#!/usr/bin/env bash -e
foo=$1
printf '%s\n' $foo
EOF
  git -C "$st_case" add scripts/env-bash-args
  expect_fail_in_repo "env-bash-args-shellcheck" "$st_case" "SC2086" \
    "$self_script"

  st_case="${st_root}/case-outside-script-shellcheck"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/spec"
  cat <<'EOF' > "${st_case}/spec/check.sh"
#!/bin/sh
set -eu
foo=$1
printf '%s\n' $foo
EOF
  git -C "$st_case" add spec/check.sh
  expect_fail_in_repo "outside-script-shellcheck" "$st_case" "SC2086" \
    "$self_script"

  st_case="${st_root}/case-outside-invalid-yaml"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/docs"
  printf 'bad: [unclosed\n' > "${st_case}/docs/invalid.yaml"
  git -C "$st_case" add docs/invalid.yaml
  expect_fail_in_repo "outside-invalid-yaml" "$st_case" "" \
    "$self_script"

  st_case="${st_root}/case-broken-symlink-yaml"
  make_fixture_repo "$st_case"
  ln -s /nonexistent-yaml "${st_case}/bad.yml"
  git -C "$st_case" add bad.yml
  expect_fail_in_repo "broken-symlink-yaml" "$st_case" "refusing symlink YAML file" \
    "$self_script"

  st_case="${st_root}/case-mixed-case-json"
  make_fixture_repo "$st_case"
  printf '{bad\n' > "${st_case}/Data.JSON"
  git -C "$st_case" add Data.JSON
  expect_fail_in_repo "mixed-case-invalid-json" "$st_case" "" \
    "$self_script"

  st_case="${st_root}/case-mixed-case-py"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/sub"
  printf 'x = 1\n' > "${st_case}/sub/helper.Py"
  git -C "$st_case" add sub/helper.Py
  expect_fail_in_repo "mixed-case-python" "$st_case" "forbidden tracked Python files" \
    "$self_script"

  st_p_users="Users"
  st_case="${st_root}/case-home-path"
  make_fixture_repo "$st_case"
  printf 'path=/%s/alice/work\n' "$st_p_users" > "${st_case}/note.txt"
  git -C "$st_case" add note.txt
  expect_fail_in_repo "hardcoded-home-path" "$st_case" "forbidden hardcoded local home path" \
    "$self_script"

  st_p_co="Co-Authored"
  st_p_by="By:"
  st_case="${st_root}/case-ai-file"
  make_fixture_repo "$st_case"
  printf '%s-%s Claude <noreply@example.invalid>\n' "$st_p_co" "$st_p_by" > "${st_case}/note.txt"
  git -C "$st_case" add note.txt
  expect_fail_in_repo "ai-trailer-in-file" "$st_case" "forbidden AI co-author trailer detected in tracked files" \
    "$self_script"

  st_case="${st_root}/case-ai-commit"
  make_fixture_repo "$st_case"
  printf 'clean\n' > "${st_case}/note.txt"
  git -C "$st_case" add note.txt
  git -C "$st_case" commit -q -m "chore: probe" -m "${st_p_co}-${st_p_by} Copilot <noreply@example.invalid>"
  expect_fail_in_repo "ai-trailer-in-commit" "$st_case" "forbidden AI co-author trailer detected in commit history" \
    "$self_script"

  st_p_begin="BEGIN"
  st_p_priv="PRIVATE"
  st_p_key="KEY"
  st_case="${st_root}/case-priv-key"
  make_fixture_repo "$st_case"
  printf '%s %s %s\n' "-----${st_p_begin} RSA" "$st_p_priv" "${st_p_key}-----" > "${st_case}/key.txt"
  git -C "$st_case" add key.txt
  expect_fail_in_repo "private-key-header" "$st_case" "forbidden private key header" \
    "$self_script"

  st_p_akia="AK"
  st_case="${st_root}/case-token"
  make_fixture_repo "$st_case"
  printf 'tok=%sIA0000000000000000\n' "$st_p_akia" > "${st_case}/tok.txt"
  git -C "$st_case" add tok.txt
  expect_fail_in_repo "credential-token" "$st_case" "forbidden credential token pattern" \
    "$self_script"

  st_case="${st_root}/case-sqlite-tamper-c"
  make_fixture_repo "$st_case"
  printf '/* tampered */\n' >> "${st_case}/csrc/sqlite3/sqlite3.c"
  expect_fail_in_repo "sqlite-tamper-c" "$st_case" "SHA-256 verification failed for csrc/sqlite3/sqlite3.c" \
    "$self_script" --check-sqlite-pin

  st_case="${st_root}/case-sqlite-tamper-h"
  make_fixture_repo "$st_case"
  printf '/* tampered */\n' >> "${st_case}/csrc/sqlite3/sqlite3.h"
  expect_fail_in_repo "sqlite-tamper-h" "$st_case" "SHA-256 verification failed for csrc/sqlite3/sqlite3.h" \
    "$self_script"

  st_case="${st_root}/case-sqlite-symlink"
  make_fixture_repo "$st_case"
  rm -f "${st_case}/csrc/sqlite3/sqlite3.c"
  ln -s /nonexistent-sqlite "${st_case}/csrc/sqlite3/sqlite3.c"
  expect_fail_in_repo "sqlite-symlink" "$st_case" "refusing symlink vendored sqlite3 file" \
    "$self_script" --check-sqlite-pin

  st_case="${st_root}/case-sqlite-missing-pin"
  make_fixture_repo "$st_case"
  rm -f "${st_case}/csrc/sqlite3/sqlite3.pin"
  expect_fail_in_repo "sqlite-missing-pin" "$st_case" "missing or non-regular vendored sqlite3 file" \
    "$self_script" --check-sqlite-pin

  st_case="${st_root}/case-sqlite-extra-home-path"
  make_fixture_repo "$st_case"
  printf 'path=/%s/alice/leak\n' "$st_p_users" > "${st_case}/csrc/sqlite3/extra.txt"
  git -C "$st_case" add csrc/sqlite3/extra.txt
  expect_fail_in_repo "sqlite-extra-home-path" "$st_case" "forbidden hardcoded local home path" \
    "$self_script"

  for dup_key in VERSION URL ARCHIVE_SHA3_256 ARCHIVE_SHA256 SQLITE3_C_SHA256 SQLITE3_H_SHA256; do
    st_case="${st_root}/case-sqlite-dup-${dup_key}"
    make_fixture_repo "$st_case"
    printf '%s=duplicate\n' "$dup_key" >> "${st_case}/csrc/sqlite3/sqlite3.pin"
    expect_fail_in_repo "sqlite-dup-${dup_key}" "$st_case" "duplicate ${dup_key} in csrc/sqlite3/sqlite3.pin" \
      "$self_script" --check-sqlite-pin
  done

  st_case="${st_root}/case-sqlite-unexpected-line"
  make_fixture_repo "$st_case"
  printf 'UNEXPECTED_KEY=1\n' >> "${st_case}/csrc/sqlite3/sqlite3.pin"
  expect_fail_in_repo "sqlite-unexpected-line" "$st_case" "unexpected line in csrc/sqlite3/sqlite3.pin: UNEXPECTED_KEY=1" \
    "$self_script" --check-sqlite-pin

  st_case="${st_root}/case-sqlite-invalid-version"
  make_fixture_repo "$st_case"
  grep -v '^VERSION=' "${st_case}/csrc/sqlite3/sqlite3.pin" > "${st_case}/pin.tmp"
  printf 'VERSION=v3.55\n' >> "${st_case}/pin.tmp"
  mv "${st_case}/pin.tmp" "${st_case}/csrc/sqlite3/sqlite3.pin"
  expect_fail_in_repo "sqlite-invalid-version" "$st_case" "invalid VERSION in csrc/sqlite3/sqlite3.pin" \
    "$self_script" --check-sqlite-pin

  st_case="${st_root}/case-sqlite-invalid-url"
  make_fixture_repo "$st_case"
  grep -v '^URL=' "${st_case}/csrc/sqlite3/sqlite3.pin" > "${st_case}/pin.tmp"
  printf 'URL=https://example.invalid/sqlite.zip\n' >> "${st_case}/pin.tmp"
  mv "${st_case}/pin.tmp" "${st_case}/csrc/sqlite3/sqlite3.pin"
  expect_fail_in_repo "sqlite-invalid-url" "$st_case" "invalid URL in csrc/sqlite3/sqlite3.pin" \
    "$self_script" --check-sqlite-pin

  for hash_key in ARCHIVE_SHA3_256 ARCHIVE_SHA256 SQLITE3_C_SHA256 SQLITE3_H_SHA256; do
    st_case="${st_root}/case-sqlite-bad-hash-${hash_key}"
    make_fixture_repo "$st_case"
    grep -v "^${hash_key}=" "${st_case}/csrc/sqlite3/sqlite3.pin" > "${st_case}/pin.tmp"
    printf '%s=NOT_A_VALID_64_HEX_HASH\n' "$hash_key" >> "${st_case}/pin.tmp"
    mv "${st_case}/pin.tmp" "${st_case}/csrc/sqlite3/sqlite3.pin"
    expect_fail_in_repo "sqlite-bad-hash-${hash_key}" "$st_case" "invalid 64-hex hash in csrc/sqlite3/sqlite3.pin" \
      "$self_script" --check-sqlite-pin

    st_case="${st_root}/case-sqlite-missing-hash-${hash_key}"
    make_fixture_repo "$st_case"
    grep -v "^${hash_key}=" "${st_case}/csrc/sqlite3/sqlite3.pin" > "${st_case}/pin.tmp"
    mv "${st_case}/pin.tmp" "${st_case}/csrc/sqlite3/sqlite3.pin"
    expect_fail_in_repo "sqlite-missing-hash-${hash_key}" "$st_case" "invalid 64-hex hash in csrc/sqlite3/sqlite3.pin" \
      "$self_script" --check-sqlite-pin
  done

  echo "check-hygiene --self-test: OK"
}

case "$#" in
  0)
    run_hygiene_checks
    ;;
  1)
    case "$1" in
      --self-test)
        run_self_tests "$0"
        ;;
      --check-sqlite-pin)
        check_sqlite_pin
        echo "check-sqlite-pin: OK"
        ;;
      *)
        echo "usage: $0 [--self-test|--check-sqlite-pin]" >&2
        exit 2
        ;;
    esac
    ;;
  *)
    echo "usage: $0 [--self-test|--check-sqlite-pin]" >&2
    exit 2
    ;;
esac
