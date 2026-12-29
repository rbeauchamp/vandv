#!/bin/sh
# Reproducible cross-platform NFR benchmark harness for vandv (macOS arm64 & Linux x86_64).
# Measures every INTENT.md NFR target fail-closed inside disposable temp dirs and emits
# structured JSON (--json / --out-json) and Markdown (--markdown / --out-markdown).
set -eu
LC_ALL=C
LANG=C
TZ=UTC
export LC_ALL LANG TZ
unset LC_NUMERIC LC_CTYPE LC_COLLATE LC_MESSAGES LC_TIME LC_MONETARY LANGUAGE \
  CDPATH ENV BASH_ENV GREP_OPTIONS POSIXLY_CORRECT AWKPATH AWKLIBPATH
IFS="$(printf ' \t\nx')"
IFS="${IFS%x}"

DEFAULT_MAX_BINARY_BYTES=10485760
DEFAULT_MAX_STARTUP_MS=20
DEFAULT_MAX_STATUS_MS=50
DEFAULT_MAX_STATS_MS=50
DEFAULT_MAX_WAL_COMMIT_MS=500
DEFAULT_MAX_MIGRATE_MS=10000
DEFAULT_ITERATIONS=25
DEFAULT_WARMUP=3
DEFAULT_WAL_COMMITS=15
DEFAULT_SYNTHETIC_RUNS=280
MIN_SYNTHETIC_RUNS=250
MAX_SYNTHETIC_RUNS=100000
MAX_INT_DIGITS=12
SCRIPT_NL='
'
SCRIPT_CR="$(printf '\r')"

usage() {
  cat <<'EOF' >&2
usage: scripts/bench-nfr.sh [options]

Options:
  --json                       Emit structured JSON report to stdout
  --markdown                   Emit Markdown summary table to stdout (default)
  --out-json <path>            Write structured JSON report to <path>
  --out-markdown <path>        Write Markdown summary table to <path>
  --bin <path>                 Path to vandv executable (default: .lake/build/bin/vandv)
  --audit-bin <path>           Path to vandv-audit executable (default: .lake/build/bin/vandv-audit if present; explicit path fails closed if missing)
  --require-audit              Fail closed if vandv-audit binary is absent
  --iterations <N>             Measured warm iterations per latency benchmark (default: 25)
  --warmup <N>                 Warmup iterations per latency benchmark (default: 3)
  --wal-commits <N>            Measured durable WAL commit iterations (default: 15)
  --runs <N>                   Synthetic v1 SQLite run count, >= 250 (default: 280)
  --max-binary-bytes <N>       Maximum binary size in bytes (default: 10485760)
  --max-startup-ms <ms>        Maximum warm CLI startup median in ms (default: 20)
  --max-status-ms <ms>         Maximum cold/warm status --json median in ms (default: 50)
  --max-stats-ms <ms>          Maximum warm stats --fv --json median in ms (default: 50)
  --max-wal-commit-ms <ms>     Maximum durable WAL commit median in ms (default: 500)
  --max-migrate-ms <ms>        Maximum migrate db duration in ms (default: 10000)
  --self-test                  Run deterministic positive and deliberate-break self-tests
  -h, --help                   Show this usage message
EOF
}

fail() {
  printf 'bench-nfr FAILED: %s\n' "$1" >&2
  exit 1
}

has_line_break() {
  case "$1" in
    *"$SCRIPT_NL"*|*"$SCRIPT_CR"*) return 0 ;;
    *) return 1 ;;
  esac
}

resolve_tool() {
  rt_name="$1"
  if [ -z "$rt_name" ] || has_line_break "$rt_name"; then
    fail "invalid required tool name"
  fi
  case "$rt_name" in
    -*) fail "refusing leading-dash tool name: ${rt_name}" ;;
  esac
  rt_path="$(command -v "$rt_name" 2>/dev/null || true)"
  case "$rt_path" in
    /*) ;;
    *) fail "required tool missing or non-absolute on PATH: ${rt_name}" ;;
  esac
  if [ ! -x "$rt_path" ] || [ -d "$rt_path" ]; then
    fail "required tool is not an executable file: ${rt_name}"
  fi
  printf '%s\n' "$rt_path"
}

require_tools() {
  unset -f awk jq 2>/dev/null || true
  TOOL_CC="$(resolve_tool "${CC:-cc}")"
  TOOL_GIT="$(resolve_tool git)"
  TOOL_JQ="$(resolve_tool jq)"
  TOOL_NM="$(resolve_tool nm)"
  TOOL_PS="$(resolve_tool ps)"
  TOOL_AWK="$(resolve_tool awk)"
  TOOL_GREP="$(resolve_tool grep)"
  TOOL_SED="$(resolve_tool sed)"
  TOOL_MKTEMP="$(resolve_tool mktemp)"
  TOOL_CHMOD="$(resolve_tool chmod)"
  TOOL_RM="$(resolve_tool rm)"
  TOOL_UNAME="$(resolve_tool uname)"
  TOOL_WC="$(resolve_tool wc)"
  TOOL_CP="$(resolve_tool cp)"
  TOOL_MV="$(resolve_tool mv)"
  TOOL_LN="$(resolve_tool ln)"
  TOOL_CAT="$(resolve_tool cat)"
  TOOL_MKDIR="$(resolve_tool mkdir)"
  TOOL_FIND="$(resolve_tool find)"
  TOOL_HEAD="$(resolve_tool head)"
  TOOL_TR="$(resolve_tool tr)"
  TOOL_ENV="$(resolve_tool env)"
  TOOL_SH="$(resolve_tool sh)"
  TOOL_DIRNAME="$(resolve_tool dirname)"
  TOOL_BASENAME="$(resolve_tool basename)"
  TOOL_ID="$(resolve_tool id)"
  TOOL_LS="$(resolve_tool ls)"
  if [ "$("$TOOL_UNAME" -s)" = "Linux" ]; then
    TOOL_SHA256="$(resolve_tool sha256sum)"
  else
    TOOL_SHA256="$(resolve_tool shasum)"
  fi
  awk() { "$TOOL_AWK" "$@"; }
  jq() { "$TOOL_JQ" "$@"; }
}

is_nonneg_int() {
  if [ -z "$1" ] || has_line_break "$1" || [ "${#1}" -gt "$MAX_INT_DIGITS" ]; then
    return 1
  fi
  case "$1" in
    0) return 0 ;;
    [123456789]*[!0123456789]*) return 1 ;;
    [123456789]*) return 0 ;;
    *) return 1 ;;
  esac
}

is_pos_int() {
  is_nonneg_int "$1" && [ "$1" -gt 0 ]
}

is_pos_num() {
  ipn_val="$1"
  if [ -z "$ipn_val" ] || has_line_break "$ipn_val" || [ "${#ipn_val}" -gt 24 ]; then
    return 1
  fi
  VAL="$ipn_val" awk 'BEGIN {
    v = ENVIRON["VAL"]
    if (v !~ /^(0\.[0-9]+|[1-9][0-9]*(\.[0-9]+)?)$/) exit 1
    if ((v + 0) <= 0) exit 1
    exit 0
  }'
}

resolve_abs_path() {
  rap_base="$1"
  rap_path="$2"
  if [ -z "$rap_path" ] || has_line_break "$rap_path"; then
    fail "invalid path argument (empty or multiline)"
  fi
  case "$rap_path" in
    /*) printf '%s\n' "$rap_path" ;;
    *) printf '%s/%s\n' "${rap_base%/}" "$rap_path" ;;
  esac
}

strip_trailing_slashes() {
  sts_val="$1"
  while [ "${#sts_val}" -gt 1 ]; do
    case "$sts_val" in
      */) sts_val="${sts_val%/}" ;;
      *) break ;;
    esac
  done
  printf '%s\n' "$sts_val"
}

is_macos_system_dir_symlink() {
  [ "$("$TOOL_UNAME" -s)" = "Darwin" ] && { [ "$1" = "/tmp" ] || [ "$1" = "/var" ]; }
}

resolve_tmp_base() {
  rtb_raw="${TMPDIR:-}"
  if [ -z "$rtb_raw" ]; then
    rtb_raw="/tmp"
  else
    if has_line_break "$rtb_raw"; then
      fail "invalid TMPDIR (contains line break)"
    fi
    case "$rtb_raw" in
      /*) ;;
      *) fail "TMPDIR must be an absolute path" ;;
    esac
  fi
  rtb_norm="$(strip_trailing_slashes "$rtb_raw")"
  if [ -z "$rtb_norm" ] || [ "$rtb_norm" = "/" ]; then
    fail "invalid TMPDIR"
  fi
  if [ -L "$rtb_norm" ] && ! is_macos_system_dir_symlink "$rtb_norm"; then
    fail "refusing symlink TMPDIR"
  fi
  if [ ! -d "$rtb_norm" ]; then
    fail "TMPDIR is not an existing directory"
  fi
  rtb_abs="$(CDPATH='' cd -- "$rtb_norm" && pwd -P)" || fail "failed to resolve TMPDIR"
  if [ -z "$rtb_abs" ] || [ "$rtb_abs" = "/" ] || has_line_break "$rtb_abs" || [ -L "$rtb_abs" ] || [ ! -d "$rtb_abs" ]; then
    fail "invalid resolved TMPDIR"
  fi
  printf '%s\n' "${rtb_abs%/}"
}

sh_sq() {
  printf '%s\n' "$1" | "$TOOL_SED" "s/'/'\\\\''/g"
}

is_sha256_hex() {
  case "$1" in
    *[!0123456789abcdef]*|'') return 1 ;;
  esac
  [ "${#1}" -eq 64 ]
}

sha256_file() {
  sf_path="$1"
  if [ -L "$sf_path" ] || [ ! -f "$sf_path" ]; then
    fail "cannot hash missing, symlinked, or non-regular file"
  fi
  if [ "$("$TOOL_UNAME" -s)" = "Linux" ]; then
    "$TOOL_SHA256" -- "$sf_path" | awk '{print $1}'
  else
    "$TOOL_SHA256" -a 256 -- "$sf_path" | awk '{print $1}'
  fi
}

sha256_stream() {
  if [ "$("$TOOL_UNAME" -s)" = "Linux" ]; then
    "$TOOL_SHA256" | awk '{print $1}'
  else
    "$TOOL_SHA256" -a 256 | awk '{print $1}'
  fi
}

assert_private_owned_path() {
  apop_path="$1"
  apop_kind="$2"
  apop_label="$3"
  if [ -L "$apop_path" ]; then
    fail "refusing symlink ${apop_label}"
  fi
  case "$apop_kind" in
    dir)
      if [ ! -d "$apop_path" ]; then
        fail "${apop_label} is not an existing directory"
      fi
      apop_mode_re='^drwx------[+@.]?$'
      ;;
    exec)
      if [ ! -f "$apop_path" ] || [ ! -x "$apop_path" ]; then
        fail "${apop_label} is not an executable regular file"
      fi
      apop_mode_re='^-rwx------[+@.]?$'
      ;;
    file)
      if [ ! -f "$apop_path" ]; then
        fail "${apop_label} is not a regular file"
      fi
      apop_mode_re='^-rw-------[+@.]?$'
      ;;
    *)
      fail "internal error: invalid ownership check kind"
      ;;
  esac
  apop_uid="$("$TOOL_ID" -u)"
  if ! is_nonneg_int "$apop_uid"; then
    fail "failed to determine effective user id"
  fi
  apop_meta="$("$TOOL_LS" -ldn -- "$apop_path" 2>/dev/null)" || fail "failed to inspect ${apop_label}"
  if ! printf '%s\n' "$apop_meta" | MODE_RE="$apop_mode_re" WANT_UID="$apop_uid" awk '
    BEGIN { re = ENVIRON["MODE_RE"]; uid = ENVIRON["WANT_UID"] }
    NR == 1 && NF >= 3 && $1 ~ re && $3 == uid { ok = 1 }
    END { exit (ok == 1 ? 0 : 1) }
  '; then
    fail "${apop_label} must have owner-only permissions and match current user"
  fi
}

resolve_build_cache_dir() {
  BUILD_CACHE_DIR=""
  rbcd_raw="${VANDV_BENCH_BUILD_CACHE:-}"
  if [ -z "$rbcd_raw" ]; then
    return 0
  fi
  if has_line_break "$rbcd_raw"; then
    fail "invalid VANDV_BENCH_BUILD_CACHE (contains line break)"
  fi
  case "$rbcd_raw" in
    /*) ;;
    *) fail "VANDV_BENCH_BUILD_CACHE must be an absolute path" ;;
  esac
  rbcd_norm="$(strip_trailing_slashes "$rbcd_raw")"
  if [ -z "$rbcd_norm" ] || [ "$rbcd_norm" = "/" ]; then
    fail "invalid VANDV_BENCH_BUILD_CACHE"
  fi
  case "${rbcd_norm}/" in
    */../*|*/./*) fail "VANDV_BENCH_BUILD_CACHE must not contain '.' or '..' segments" ;;
  esac
  assert_private_owned_path "$rbcd_norm" "dir" "VANDV_BENCH_BUILD_CACHE"
  rbcd_phys="$(CDPATH='' cd -- "$rbcd_norm" && pwd -P)" || fail "failed to resolve VANDV_BENCH_BUILD_CACHE"
  if [ -z "$rbcd_phys" ] || [ "$rbcd_phys" = "/" ] || has_line_break "$rbcd_phys"; then
    fail "invalid resolved VANDV_BENCH_BUILD_CACHE"
  fi
  if [ "$rbcd_phys" != "$rbcd_norm" ]; then
    rbcd_mac_ok=0
    if [ "$("$TOOL_UNAME" -s)" = "Darwin" ]; then
      case "$rbcd_norm" in
        /tmp/*|/var/*)
          if [ "$rbcd_phys" = "/private${rbcd_norm}" ]; then
            rbcd_mac_ok=1
          fi
          ;;
      esac
    fi
    if [ "$rbcd_mac_ok" -ne 1 ]; then
      fail "refusing VANDV_BENCH_BUILD_CACHE traversing symlinked parent directory"
    fi
  fi
  assert_private_owned_path "$rbcd_phys" "dir" "VANDV_BENCH_BUILD_CACHE"
  BUILD_CACHE_DIR="${rbcd_phys%/}"
}

cache_src_hash() {
  csh_name="$1"
  csh_script="$2"
  csh_repo="$3"
  csh_os="$("$TOOL_UNAME" -s)"
  csh_arch="$("$TOOL_UNAME" -m)"
  case "$csh_name" in
    pty_runner)
      {
        printf 'v1|%s|%s|%s|%s\n' "$csh_name" "$csh_os" "$csh_arch" "$TOOL_CC"
        "$TOOL_CAT" -- "${csh_repo}/tests/cli/pty_runner.c"
      } | sha256_stream
      ;;
    bench_helper)
      {
        printf 'v1|%s|%s|%s|%s\n' "$csh_name" "$csh_os" "$csh_arch" "$TOOL_CC"
        "$TOOL_CAT" -- "$csh_script"
      } | sha256_stream
      ;;
    mk_v1_bench_db)
      {
        printf 'v1|%s|%s|%s|%s\n' "$csh_name" "$csh_os" "$csh_arch" "$TOOL_CC"
        "$TOOL_CAT" -- "$csh_script" "${csh_repo}/csrc/sqlite3/sqlite3.c" "${csh_repo}/csrc/sqlite3/sqlite3.h"
      } | sha256_stream
      ;;
    *)
      fail "internal error: unknown cached executable ${csh_name}"
      ;;
  esac
}

cache_lookup_exec() {
  CACHE_LOOKUP_RESULT=""
  cle_dir="$1"
  cle_name="$2"
  cle_want_src="$3"
  if [ -z "$cle_dir" ]; then
    return 0
  fi
  if [ -e "${cle_dir}/${cle_name}" ] || [ -L "${cle_dir}/${cle_name}" ]; then
    fail "refusing untrusted unstamped binary in VANDV_BENCH_BUILD_CACHE: ${cle_name}"
  fi
  cle_stamp="${cle_dir}/${cle_name}.stamp"
  if [ ! -e "$cle_stamp" ] && [ ! -L "$cle_stamp" ]; then
    return 0
  fi
  assert_private_owned_path "$cle_stamp" "file" "VANDV_BENCH_BUILD_CACHE ${cle_name}.stamp"
  cle_line=""
  {
    IFS= read -r cle_line || true
    if IFS= read -r _; then
      fail "corrupt VANDV_BENCH_BUILD_CACHE stamp for ${cle_name}"
    fi
  } < "$cle_stamp"
  cle_s="${cle_line%% *}"
  cle_b="${cle_line#* }"
  if [ "$cle_line" != "${cle_s} ${cle_b}" ] || ! is_sha256_hex "$cle_s" || ! is_sha256_hex "$cle_b"; then
    fail "corrupt VANDV_BENCH_BUILD_CACHE stamp for ${cle_name}"
  fi
  if [ "$cle_s" != "$cle_want_src" ]; then
    return 0
  fi
  cle_bin="${cle_dir}/${cle_name}.${cle_s}.${cle_b}"
  assert_private_owned_path "$cle_bin" "exec" "VANDV_BENCH_BUILD_CACHE ${cle_name}"
  cle_actual="$(sha256_file "$cle_bin")"
  if [ "$cle_actual" != "$cle_b" ]; then
    fail "SHA-256 mismatch for cached binary in VANDV_BENCH_BUILD_CACHE: ${cle_name}"
  fi
  CACHE_LOOKUP_RESULT="$cle_bin"
}

resolve_output_dir() {
  rod_path="$1"
  rod_label="$2"
  rod_dir="$(strip_trailing_slashes "$("$TOOL_DIRNAME" -- "$rod_path")")"
  if [ -L "$rod_dir" ]; then
    if is_macos_system_dir_symlink "$rod_dir"; then
      rod_dir="$(CDPATH='' cd -- "$rod_dir" && pwd -P)" || fail "failed to resolve parent directory for ${rod_label} output path"
    else
      fail "parent directory for ${rod_label} output path is symlinked"
    fi
  fi
  if [ -L "$rod_dir" ] || [ ! -d "$rod_dir" ]; then
    fail "parent directory for ${rod_label} output path is missing, symlinked, or non-directory"
  fi
  printf '%s\n' "$rod_dir"
}

validate_output_target() {
  vot_path="$1"
  vot_label="$2"
  if [ -z "$vot_path" ] || has_line_break "$vot_path"; then
    fail "invalid ${vot_label} output path"
  fi
  case "$vot_path" in
    */) fail "refusing directory-style ${vot_label} output path" ;;
  esac
  if [ -L "$vot_path" ]; then
    fail "refusing symlink ${vot_label} output path"
  fi
  if [ -e "$vot_path" ] && [ ! -f "$vot_path" ]; then
    fail "refusing non-regular ${vot_label} output path"
  fi
  resolve_output_dir "$vot_path" "$vot_label" >/dev/null
}

validate_audit_bin_if_present() {
  vab_path="$1"
  if [ -z "$vab_path" ] || has_line_break "$vab_path"; then
    fail "invalid vandv-audit binary path"
  fi
  if [ -L "$vab_path" ]; then
    fail "refusing symlink vandv-audit binary path"
  fi
  if [ -e "$vab_path" ]; then
    if [ ! -f "$vab_path" ] || [ ! -x "$vab_path" ]; then
      fail "refusing non-regular or non-executable vandv-audit binary path"
    fi
  fi
}

write_output_file_safe() {
  wofs_src="$1"
  wofs_dst="$2"
  wofs_label="$3"
  validate_output_target "$wofs_dst" "$wofs_label"
  wofs_dir="$(resolve_output_dir "$wofs_dst" "$wofs_label")"
  wofs_tmp="$("$TOOL_MKTEMP" -- "${wofs_dir%/}/.vandv-nfr-out.XXXXXX")"
  if ! "$TOOL_CP" -- "$wofs_src" "$wofs_tmp" || ! "$TOOL_CHMOD" -- 0644 "$wofs_tmp"; then
    "$TOOL_RM" -f -- "$wofs_tmp" 2>/dev/null || true
    fail "failed to stage ${wofs_label} output file"
  fi
  if [ -L "$wofs_dst" ] || { [ -e "$wofs_dst" ] && [ ! -f "$wofs_dst" ]; }; then
    "$TOOL_RM" -f -- "$wofs_tmp" 2>/dev/null || true
    fail "refusing symlink or non-regular ${wofs_label} output path"
  fi
  if ! "$TOOL_MV" -f -- "$wofs_tmp" "$wofs_dst"; then
    "$TOOL_RM" -f -- "$wofs_tmp" 2>/dev/null || true
    fail "failed to install ${wofs_label} output file"
  fi
}

cache_install_exec() {
  cie_src="$1"
  cie_dst_dir="$2"
  cie_name="$3"
  cie_src_sha="$4"
  if [ -z "$cie_dst_dir" ]; then
    return 0
  fi
  if ! is_sha256_hex "$cie_src_sha"; then
    fail "invalid source digest for VANDV_BENCH_BUILD_CACHE ${cie_name}"
  fi
  if [ -e "${cie_dst_dir}/${cie_name}" ] || [ -L "${cie_dst_dir}/${cie_name}" ]; then
    fail "refusing untrusted unstamped binary in VANDV_BENCH_BUILD_CACHE: ${cie_name}"
  fi
  cie_bin_sha="$(sha256_file "$cie_src")"
  if ! is_sha256_hex "$cie_bin_sha"; then
    fail "failed to compute SHA-256 for ${cie_name}"
  fi
  cie_dst="${cie_dst_dir}/${cie_name}.${cie_src_sha}.${cie_bin_sha}"
  cie_stamp="${cie_dst_dir}/${cie_name}.stamp"
  if [ -L "$cie_dst" ] || [ -L "$cie_stamp" ]; then
    fail "refusing symlink entry in VANDV_BENCH_BUILD_CACHE: ${cie_name}"
  fi
  cie_tmp="$("$TOOL_MKTEMP" -- "${cie_dst_dir}/.${cie_name}.bin.XXXXXX")"
  if ! "$TOOL_CP" -- "$cie_src" "$cie_tmp" || ! "$TOOL_CHMOD" -- 0700 "$cie_tmp" || ! "$TOOL_MV" -f -- "$cie_tmp" "$cie_dst"; then
    "$TOOL_RM" -f -- "$cie_tmp" 2>/dev/null || true
    fail "failed to install cached binary in VANDV_BENCH_BUILD_CACHE: ${cie_name}"
  fi
  cie_stmp="$("$TOOL_MKTEMP" -- "${cie_dst_dir}/.${cie_name}.stamp.XXXXXX")"
  if ! printf '%s %s\n' "$cie_src_sha" "$cie_bin_sha" > "$cie_stmp" || ! "$TOOL_CHMOD" -- 0600 "$cie_stmp" || ! "$TOOL_MV" -f -- "$cie_stmp" "$cie_stamp"; then
    "$TOOL_RM" -f -- "$cie_stmp" 2>/dev/null || true
    fail "failed to install cache stamp in VANDV_BENCH_BUILD_CACHE: ${cie_name}"
  fi
}

find_tagged_pids() {
  ftp_tag="$1"
  if [ -z "$ftp_tag" ]; then
    return 0
  fi
  { "$TOOL_PS" -ww -eo pid=,args= 2>/dev/null || "$TOOL_PS" -eo pid=,args= 2>/dev/null || true; } | \
    TAG="$ftp_tag" SELF="$$" awk '
      BEGIN { tag = ENVIRON["TAG"]; self = ENVIRON["SELF"] + 0; if (tag == "") exit 0 }
      {
        if ($1 !~ /^[0-9]+$/) next
        pid = $1 + 0
        if (pid <= 1 || pid == self) next
        exe = $2
        sub(/^.*\//, "", exe)
        if (exe == "awk" || exe == "mawk" || exe == "gawk" || exe == "nawk" || exe == "ps") next
        if (index($0, tag) > 0) print pid
      }
    ' || true
}

kill_verified_pid_and_pgid() {
  kvp_pid="$1"
  kvp_pgid="$("$TOOL_PS" -p "$kvp_pid" -o pgid= 2>/dev/null | "$TOOL_TR" -d '[:space:]' || true)"
  if is_pos_int "$kvp_pgid" && [ "$kvp_pgid" -eq "$kvp_pid" ]; then
    kill -s KILL -- "-${kvp_pid}" 2>/dev/null || true
  fi
  kill -s KILL -- "$kvp_pid" 2>/dev/null || true
}

has_steering_ancestor() {
  hsa_dir="$1"
  while :; do
    for hsa_m in .git AGENTS.md GEMINI.md .agents .agent _agents _agent; do
      if [ -e "${hsa_dir}/${hsa_m}" ] || [ -L "${hsa_dir}/${hsa_m}" ]; then
        return 0
      fi
    done
    if [ "$hsa_dir" = "/" ] || [ -z "$hsa_dir" ]; then
      return 1
    fi
    hsa_parent="$("$TOOL_DIRNAME" -- "$hsa_dir")"
    if [ "$hsa_parent" = "$hsa_dir" ]; then
      return 1
    fi
    hsa_dir="$hsa_parent"
  done
}

run_git() {
  rg_dir="$1"
  shift
  "$TOOL_ENV" \
    -u GIT_DIR \
    -u GIT_WORK_TREE \
    -u GIT_COMMON_DIR \
    -u GIT_INDEX_FILE \
    -u GIT_OBJECT_DIRECTORY \
    -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
    -u GIT_CONFIG \
    -u GIT_CONFIG_COUNT \
    -u GIT_CONFIG_PARAMETERS \
    -u GIT_CONFIG_GLOBAL \
    -u GIT_CONFIG_SYSTEM \
    -u GIT_TEMPLATE_DIR \
    -u GIT_HTTP_EXTRAHEADER \
    -u GIT_SSH_COMMAND \
    -u GIT_EXTERNAL_DIFF \
    -u GIT_PAGER \
    -u GIT_EDITOR \
    GIT_CONFIG_NOSYSTEM=1 \
    GIT_CONFIG_GLOBAL=/dev/null \
    GIT_TERMINAL_PROMPT=0 \
    "$TOOL_GIT" -C "$rg_dir" "$@"
}

resolve_repo_root() {
  rrr_script="$1"
  rrr_dir="$(CDPATH='' cd -- "$("$TOOL_DIRNAME" -- "$rrr_script")/.." && pwd -P)" || fail "failed to resolve repository root"
  run_git "$rrr_dir" rev-parse --show-toplevel || fail "failed to resolve git top-level repository root"
}

assert_no_machine_paths() {
  anmp_file="$1"
  anmp_label="$2"
  shift 2
  anmp_u="Users"
  anmp_h="home"
  anmp_r="root"
  anmp_t="tmp"
  anmp_vf="var/folders"
  anmp_re="/(${anmp_u}|${anmp_h}|${anmp_r})/|/(private/)?(${anmp_t}|${anmp_vf})/"
  if "$TOOL_GREP" -Eq -- "$anmp_re" "$anmp_file"; then
    fail "${anmp_label} leaked a local home or temp directory path"
  fi
  for anmp_lit in "${HOME:-}" "${TMPDIR:-}" "$@"; do
    anmp_clean="$(strip_trailing_slashes "$anmp_lit")"
    if [ "${#anmp_clean}" -ge 2 ]; then
      if "$TOOL_GREP" -Fq -- "$anmp_clean" "$anmp_file"; then
        fail "${anmp_label} leaked a machine-local directory path"
      fi
    fi
  done
}

write_bench_helper_c() {
  wbhc_out="$1"
  cat <<'EOF' > "$wbhc_out"
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE 1
#endif

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int parse_long_strict(const char *s, long *out) {
  if (!s || s[0] == '\0') return 0;
  char *end = NULL;
  errno = 0;
  long v = strtol(s, &end, 10);
  if (errno == ERANGE || !end || *end != '\0') return 0;
  *out = v;
  return 1;
}

static int cmp_i64(const void *a, const void *b) {
  long long x = *(const long long *)a;
  long long y = *(const long long *)b;
  if (x < y) return -1;
  if (x > y) return 1;
  return 0;
}

static long long mono_ns(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
    perror("clock_gettime");
    exit(1);
  }
  return (long long)ts.tv_sec * 1000000000LL + (long long)ts.tv_nsec;
}

static int decode_status(int st) {
  if (WIFEXITED(st)) return WEXITSTATUS(st);
  if (WIFSIGNALED(st)) return 128 + WTERMSIG(st);
  return 1;
}

static char *replace_seq(const char *src, const char *tok) {
  const char *needle = "@SEQ@";
  size_t nlen = strlen(needle);
  size_t tlen = strlen(tok);
  const char *p = src;
  size_t count = 0;
  while ((p = strstr(p, needle)) != NULL) {
    count++;
    p += nlen;
  }
  size_t slen = strlen(src);
  size_t growth = (tlen > nlen) ? (tlen - nlen) : 0;
  if (growth > 0 && count > (SIZE_MAX - slen - 1) / growth) {
    fprintf(stderr, "bench_helper: replacement size overflow\n");
    exit(1);
  }
  size_t out_len = slen + count * growth + 1;
  char *buf = (char *)malloc(out_len);
  if (!buf) {
    fprintf(stderr, "bench_helper: out of memory\n");
    exit(1);
  }
  char *dst = buf;
  p = src;
  const char *hit = NULL;
  while ((hit = strstr(p, needle)) != NULL) {
    size_t seg = (size_t)(hit - p);
    if (seg > 0) {
      memcpy(dst, p, seg);
      dst += seg;
    }
    memcpy(dst, tok, tlen);
    dst += tlen;
    p = hit + nlen;
  }
  size_t tail = strlen(p);
  memcpy(dst, p, tail + 1);
  return buf;
}

static void dump_file_to_stderr(const char *path) {
  FILE *fp = fopen(path, "rb");
  if (!fp) return;
  char buf[1024];
  size_t n = 0;
  while ((n = fread(buf, 1, sizeof(buf), fp)) > 0) {
    if (fwrite(buf, 1, n, stderr) != n) {
      break;
    }
  }
  fclose(fp);
}

static int run_one(char **argv, int devnull_fd, int out_fd, int err_fd, long long *out_ns) {
  long long t0 = mono_ns();
  pid_t pid = fork();
  if (pid < 0) {
    perror("fork");
    return 126;
  }
  if (pid == 0) {
    if (dup2(devnull_fd, STDIN_FILENO) < 0) _exit(126);
    if (dup2(out_fd, STDOUT_FILENO) < 0) _exit(126);
    if (dup2(err_fd, STDERR_FILENO) < 0) _exit(126);
    if (devnull_fd > 2) close(devnull_fd);
    if (out_fd > 2 && out_fd != devnull_fd) close(out_fd);
    if (err_fd > 2 && err_fd != devnull_fd && err_fd != out_fd) close(err_fd);
    execvp(argv[0], argv);
    _exit(errno == ENOENT ? 127 : 126);
  }
  int st = 0;
  while (waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) {
      perror("waitpid");
      return 126;
    }
  }
  long long t1 = mono_ns();
  if (out_ns) *out_ns = (t1 >= t0) ? (t1 - t0) : 0;
  return decode_status(st);
}

static int cmd_timer(int argc, char **argv) {
  long warmup = 0;
  long iters = 1;
  int expect_exit = 0;
  const char *cap_out = NULL;
  const char *cap_err = NULL;
  int idx = 0;
  while (idx < argc) {
    if (strcmp(argv[idx], "--") == 0) {
      idx++;
      break;
    } else if (strcmp(argv[idx], "--warmup") == 0 && idx + 1 < argc) {
      if (!parse_long_strict(argv[idx + 1], &warmup)) {
        fprintf(stderr, "bench_helper timer: invalid --warmup\n");
        return 2;
      }
      idx += 2;
    } else if (strcmp(argv[idx], "--iterations") == 0 && idx + 1 < argc) {
      if (!parse_long_strict(argv[idx + 1], &iters)) {
        fprintf(stderr, "bench_helper timer: invalid --iterations\n");
        return 2;
      }
      idx += 2;
    } else if (strcmp(argv[idx], "--expect-exit") == 0 && idx + 1 < argc) {
      long ev = 0;
      if (!parse_long_strict(argv[idx + 1], &ev) || ev < 0 || ev > 255) {
        fprintf(stderr, "bench_helper timer: invalid --expect-exit\n");
        return 2;
      }
      expect_exit = (int)ev;
      idx += 2;
    } else if (strcmp(argv[idx], "--capture-stdout") == 0 && idx + 1 < argc) {
      cap_out = argv[idx + 1];
      idx += 2;
    } else if (strcmp(argv[idx], "--capture-stderr") == 0 && idx + 1 < argc) {
      cap_err = argv[idx + 1];
      idx += 2;
    } else {
      fprintf(stderr, "bench_helper timer: unknown arg %s\n", argv[idx]);
      return 2;
    }
  }
  if (idx >= argc || warmup < 0 || warmup > 100000 || iters < 1 || iters > 100000) {
    fprintf(stderr, "bench_helper timer: invalid arguments\n");
    return 2;
  }
  int cmd_argc = argc - idx;
  char **cmd_tpl = &argv[idx];
  char **cmd_run = (char **)calloc((size_t)cmd_argc + 1, sizeof(char *));
  long long *samples = (long long *)calloc((size_t)iters, sizeof(long long));
  if (!cmd_run || !samples) {
    fprintf(stderr, "bench_helper timer: allocation failed\n");
    free(cmd_run);
    free(samples);
    return 1;
  }
  int devnull_fd = open("/dev/null", O_RDWR);
  if (devnull_fd < 0) {
    perror("open /dev/null");
    free(cmd_run);
    free(samples);
    return 1;
  }

  long total = warmup + iters;
  for (long step = 0; step < total; step++) {
    int is_warmup = (step < warmup);
    long m_idx = step - warmup;
    int capture_this = (!is_warmup && m_idx == iters - 1 && cap_out != NULL);
    char seq_tok[32];
    if (is_warmup) {
      snprintf(seq_tok, sizeof(seq_tok), "w%ld", step);
    } else {
      snprintf(seq_tok, sizeof(seq_tok), "m%ld", m_idx);
    }
    for (int a = 0; a < cmd_argc; a++) {
      cmd_run[a] = replace_seq(cmd_tpl[a], seq_tok);
    }
    cmd_run[cmd_argc] = NULL;

    int out_fd = devnull_fd;
    if (capture_this) {
      out_fd = open(cap_out, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
      if (out_fd < 0) {
        perror("open capture-stdout");
        for (int a = 0; a < cmd_argc; a++) free(cmd_run[a]);
        close(devnull_fd);
        free(cmd_run);
        free(samples);
        return 1;
      }
    }
    int err_fd = devnull_fd;
    if (cap_err != NULL) {
      err_fd = open(cap_err, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
      if (err_fd < 0) {
        perror("open capture-stderr");
        if (out_fd != devnull_fd) close(out_fd);
        for (int a = 0; a < cmd_argc; a++) free(cmd_run[a]);
        close(devnull_fd);
        free(cmd_run);
        free(samples);
        return 1;
      }
    }

    long long dt_ns = 0;
    int rc = run_one(cmd_run, devnull_fd, out_fd, err_fd, &dt_ns);
    if (out_fd != devnull_fd) close(out_fd);
    if (err_fd != devnull_fd) close(err_fd);
    for (int a = 0; a < cmd_argc; a++) free(cmd_run[a]);

    if (rc != expect_exit) {
      fprintf(stderr, "bench_helper timer: command '%s' exited %d (expected %d) on %s %ld\n",
              cmd_tpl[0], rc, expect_exit, is_warmup ? "warmup" : "iteration",
              is_warmup ? step : m_idx);
      if (capture_this && cap_out != NULL) {
        dump_file_to_stderr(cap_out);
      }
      if (cap_err != NULL) {
        dump_file_to_stderr(cap_err);
      }
      close(devnull_fd);
      free(cmd_run);
      free(samples);
      return 1;
    }
    if (!is_warmup) {
      samples[m_idx] = dt_ns;
    }
  }
  close(devnull_fd);
  free(cmd_run);

  qsort(samples, (size_t)iters, sizeof(long long), cmp_i64);
  long long min_ns = samples[0];
  long long max_ns = samples[iters - 1];
  long long med_ns = (iters % 2 == 1)
                         ? samples[iters / 2]
                         : (samples[iters / 2 - 1] + samples[iters / 2]) / 2;
  long p95_idx = (95 * iters + 99) / 100 - 1;
  if (p95_idx < 0) p95_idx = 0;
  if (p95_idx >= iters) p95_idx = iters - 1;
  long long p95_ns = samples[p95_idx];
  double sum_ms = 0.0;
  for (long i = 0; i < iters; i++) {
    sum_ms += (double)samples[i] / 1000000.0;
  }
  double mean_ms = sum_ms / (double)iters;
  free(samples);

  printf("{\"iterations\":%ld,\"warmup\":%ld,\"min_ms\":%.3f,\"median_ms\":%.3f,\"p95_ms\":%.3f,\"max_ms\":%.3f,\"mean_ms\":%.3f}\n",
         iters, warmup,
         (double)min_ns / 1000000.0,
         (double)med_ns / 1000000.0,
         (double)p95_ns / 1000000.0,
         (double)max_ns / 1000000.0,
         mean_ms);
  return 0;
}

static int cmd_mode(const char *path) {
  struct stat st;
  if (lstat(path, &st) != 0) {
    perror("lstat");
    return 1;
  }
  if (S_ISLNK(st.st_mode)) {
    fprintf(stderr, "bench_helper mode: refusing symlink %s\n", path);
    return 1;
  }
  printf("%04o\n", (unsigned int)(st.st_mode & 07777));
  return 0;
}

static int cmd_size(const char *path) {
  struct stat st;
  if (lstat(path, &st) != 0) {
    perror("lstat");
    return 1;
  }
  if (S_ISLNK(st.st_mode) || !S_ISREG(st.st_mode)) {
    fprintf(stderr, "bench_helper size: refusing non-regular file %s\n", path);
    return 1;
  }
  printf("%lld\n", (long long)st.st_size);
  return 0;
}

static int cmd_wait_file(const char *path, long timeout_ms) {
  if (timeout_ms < 0 || timeout_ms > 3600000) {
    fprintf(stderr, "bench_helper wait-file: timeout out of bounds\n");
    return 2;
  }
  long long deadline = mono_ns() + (long long)timeout_ms * 1000000LL;
  for (;;) {
    struct stat st;
    if (lstat(path, &st) == 0 && S_ISREG(st.st_mode)) {
      return 0;
    }
    if (mono_ns() >= deadline) {
      return 1;
    }
    struct timespec sl;
    sl.tv_sec = 0;
    sl.tv_nsec = 20000000L;
    (void)nanosleep(&sl, NULL);
  }
}

static int cmd_sleep_ms(long ms) {
  if (ms < 0 || ms > 3600000) {
    fprintf(stderr, "bench_helper sleep-ms: duration out of bounds\n");
    return 2;
  }
  if (ms == 0) return 0;
  struct timespec sl;
  struct timespec rem;
  sl.tv_sec = ms / 1000;
  sl.tv_nsec = (ms % 1000) * 1000000L;
  while (nanosleep(&sl, &rem) < 0 && errno == EINTR) {
    sl = rem;
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: bench_helper <timer|mode|size|wait-file|sleep-ms|epoch-sec> ...\n");
    return 2;
  }
  if (strcmp(argv[1], "timer") == 0) {
    return cmd_timer(argc - 2, &argv[2]);
  }
  if (strcmp(argv[1], "mode") == 0 && argc == 3) {
    return cmd_mode(argv[2]);
  }
  if (strcmp(argv[1], "size") == 0 && argc == 3) {
    return cmd_size(argv[2]);
  }
  if (strcmp(argv[1], "wait-file") == 0 && argc == 4) {
    long tms = 0;
    if (!parse_long_strict(argv[3], &tms)) return 2;
    return cmd_wait_file(argv[2], tms);
  }
  if (strcmp(argv[1], "sleep-ms") == 0 && argc == 3) {
    long sms = 0;
    if (!parse_long_strict(argv[2], &sms)) return 2;
    return cmd_sleep_ms(sms);
  }
  if (strcmp(argv[1], "epoch-sec") == 0 && argc == 2) {
    printf("%lld\n", (long long)time(NULL));
    return 0;
  }
  fprintf(stderr, "bench_helper: invalid invocation\n");
  return 2;
}
EOF
}

write_mk_v1_bench_db_c() {
  wmv_out="$1"
  cat <<'EOF' > "$wmv_out"
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE 1
#endif

#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#include "sqlite3.h"

static int parse_i64_strict(const char *s, long long *out) {
  if (!s || s[0] == '\0') return 0;
  char *end = NULL;
  errno = 0;
  long long v = strtoll(s, &end, 10);
  if (errno == ERANGE || !end || *end != '\0') return 0;
  *out = v;
  return 1;
}

static void die_sql(sqlite3 *db, const char *ctx, int rc) {
  fprintf(stderr, "mk_v1_bench_db: %s failed (rc=%d): %s\n",
          ctx, rc, db ? sqlite3_errmsg(db) : "no db");
  if (db) sqlite3_close(db);
  exit(1);
}

static void exec_sql(sqlite3 *db, const char *sql) {
  char *errmsg = NULL;
  int rc = sqlite3_exec(db, sql, NULL, NULL, &errmsg);
  if (rc != SQLITE_OK) {
    fprintf(stderr, "mk_v1_bench_db: exec failed (rc=%d): %s\n",
            rc, errmsg ? errmsg : "unknown");
    sqlite3_free(errmsg);
    sqlite3_close(db);
    exit(1);
  }
}

static const char *V1_SCHEMA_PART1 =
    "CREATE TABLE repos ("
    "  id TEXT PRIMARY KEY,"
    "  working_path TEXT NOT NULL UNIQUE,"
    "  upstream_url TEXT NOT NULL,"
    "  fork_url TEXT,"
    "  default_branch TEXT NOT NULL DEFAULT 'main',"
    "  created_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE runs ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL REFERENCES repos(id) ON DELETE CASCADE,"
    "  branch TEXT NOT NULL,"
    "  head_sha TEXT NOT NULL,"
    "  base_sha TEXT NOT NULL,"
    "  submitted_head_sha TEXT,"
    "  status TEXT NOT NULL DEFAULT 'pending',"
    "  pr_url TEXT,"
    "  pr_state TEXT,"
    "  ci_ready_at INTEGER,"
    "  parked_ms INTEGER,"
    "  local_only INTEGER NOT NULL DEFAULT 0,"
    "  changeset_id TEXT,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE step_results ("
    "  id TEXT PRIMARY KEY,"
    "  run_id TEXT NOT NULL REFERENCES runs(id) ON DELETE CASCADE,"
    "  step_name TEXT NOT NULL,"
    "  step_order INTEGER NOT NULL,"
    "  status TEXT NOT NULL DEFAULT 'pending',"
    "  exit_code INTEGER,"
    "  duration_ms INTEGER,"
    "  findings_json TEXT,"
    "  carried_from TEXT"
    ");"
    "CREATE TABLE step_rounds ("
    "  id TEXT PRIMARY KEY,"
    "  step_result_id TEXT NOT NULL REFERENCES step_results(id) ON DELETE CASCADE,"
    "  round INTEGER NOT NULL,"
    "  trigger_type TEXT NOT NULL,"
    "  findings_json TEXT,"
    "  global_config_yaml BLOB,"
    "  repo_config_yaml BLOB,"
    "  fix_summary TEXT,"
    "  duration_ms INTEGER NOT NULL,"
    "  created_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_changesets ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL,"
    "  branch TEXT NOT NULL,"
    "  default_branch TEXT NOT NULL,"
    "  mode TEXT NOT NULL,"
    "  pull_request TEXT,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_changes ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL,"
    "  intent TEXT NOT NULL,"
    "  authors_and_fixers_json TEXT NOT NULL,"
    "  active_changeset_id TEXT,"
    "  bundle_order INTEGER NOT NULL DEFAULT 0,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_run_swept_changes ("
    "  run_id TEXT NOT NULL,"
    "  changeset_id TEXT NOT NULL,"
    "  repo_id TEXT NOT NULL,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (run_id, change_id)"
    ");";

static const char *V1_SCHEMA_PART2 =
    "CREATE TABLE domain_change_defects ("
    "  seq INTEGER PRIMARY KEY AUTOINCREMENT,"
    "  id TEXT NOT NULL UNIQUE,"
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  attributed_changes_json TEXT NOT NULL,"
    "  origin_run_ids_json TEXT NOT NULL,"
    "  root_causes_json TEXT NOT NULL,"
    "  content_key TEXT NOT NULL,"
    "  repair_introduced INTEGER NOT NULL DEFAULT 0,"
    "  instance_closure_json TEXT,"
    "  systemic_closure_json TEXT,"
    "  settled INTEGER NOT NULL DEFAULT 0,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_change_defect_attributions ("
    "  defect_id TEXT NOT NULL REFERENCES domain_change_defects(id) ON DELETE CASCADE,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (defect_id, change_id)"
    ");"
    "CREATE TABLE domain_two_part_closures ("
    "  defect_id TEXT PRIMARY KEY REFERENCES domain_change_defects(id) ON DELETE CASCADE,"
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  instance_closure_json TEXT NOT NULL,"
    "  systemic_closure_json TEXT NOT NULL,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_standing_closures ("
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  state TEXT NOT NULL,"
    "  closure_json TEXT,"
    "  seen_occurrences_json TEXT NOT NULL,"
    "  watermark_json TEXT,"
    "  churn_threshold INTEGER NOT NULL,"
    "  clean_verifications INTEGER NOT NULL DEFAULT 0,"
    "  last_reopen_rationale TEXT,"
    "  updated_at INTEGER NOT NULL,"
    "  PRIMARY KEY (repo_id, defect_class, defect_scope)"
    ");"
    "CREATE TABLE domain_churn_watermarks ("
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  acknowledged_count INTEGER NOT NULL,"
    "  acknowledged_by TEXT NOT NULL,"
    "  rationale TEXT NOT NULL,"
    "  updated_at INTEGER NOT NULL,"
    "  PRIMARY KEY (repo_id, defect_class, defect_scope)"
    ");"
    "CREATE TABLE domain_gate_escapes ("
    "  seq INTEGER PRIMARY KEY AUTOINCREMENT,"
    "  id TEXT NOT NULL UNIQUE,"
    "  repo_id TEXT NOT NULL,"
    "  changeset_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  description TEXT NOT NULL,"
    "  recorded_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_gate_escape_changes ("
    "  escape_id TEXT NOT NULL REFERENCES domain_gate_escapes(id) ON DELETE CASCADE,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (escape_id, change_id)"
    ");";

static void seed_repo(
    sqlite3 *db,
    int repo_idx,
    const char *repo_id,
    const char *tag,
    int count,
    long long now_sec) {
  char sql[4096];
  long long span_sec = 45LL * 86400LL;
  long long base_ts = now_sec - span_sec;

  snprintf(sql, sizeof(sql),
           "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) "
           "VALUES ('%s', '/tmp/bench-repo-%s', 'https://github.com/%s.git', 'main', %lld);",
           repo_id, tag, repo_id, base_ts - 3600);
  exec_sql(db, sql);

  sqlite3_stmt *st_cs = NULL, *st_ch = NULL, *st_run = NULL, *st_sw = NULL;
  sqlite3_stmt *st_sr = NULL, *st_rnd = NULL;
  sqlite3_stmt *st_def = NULL, *st_att = NULL, *st_tpc = NULL, *st_sc = NULL;

  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) "
        "VALUES (?1, ?2, ?3, 'main', 'single-implicit', ?4, ?5, ?6);",
        -1, &st_cs, NULL) != SQLITE_OK) die_sql(db, "prep cs", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, 0, ?6, ?7);",
        -1, &st_ch, NULL) != SQLITE_OK) die_sql(db, "prep ch", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, ?4, 'completed', ?6, 'merged', ?7, 0, 0, ?8, ?9, ?10);",
        -1, &st_run, NULL) != SQLITE_OK) die_sql(db, "prep run", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES (?1, ?2, ?3, ?4);",
        -1, &st_sw, NULL) != SQLITE_OK) die_sql(db, "prep sw", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO step_results (id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, carried_from) "
        "VALUES (?1, ?2, ?3, ?4, 'passed', 0, ?5, NULL, NULL);",
        -1, &st_sr, NULL) != SQLITE_OK) die_sql(db, "prep sr", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO step_rounds (id, step_result_id, round, trigger_type, findings_json, global_config_yaml, repo_config_yaml, fix_summary, duration_ms, created_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10);",
        -1, &st_rnd, NULL) != SQLITE_OK) die_sql(db, "prep rnd", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_change_defects (id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, 0, ?9, ?10, 1, ?11, ?12);",
        -1, &st_def, NULL) != SQLITE_OK) die_sql(db, "prep def", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES (?1, ?2);",
        -1, &st_att, NULL) != SQLITE_OK) die_sql(db, "prep att", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_two_part_closures (defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8);",
        -1, &st_tpc, NULL) != SQLITE_OK) die_sql(db, "prep tpc", 1);
  if (sqlite3_prepare_v2(db,
        "INSERT INTO domain_standing_closures (repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) "
        "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, NULL, ?10);",
        -1, &st_sc, NULL) != SQLITE_OK) die_sql(db, "prep sc", 1);

  const char *glob_blob = "harness: antigravity\nlog_level: info\n";
  const char *repo_blob = "commands:\n  verify: make check\n";
  long long lock_last_ts = base_ts;

  for (int i = 0; i < count; i++) {
    long long ts = base_ts + ((long long)i * (span_sec - 3600LL)) / (count > 1 ? (long long)(count - 1) : 1LL);
    long long ts_end = ts + 400;
    int has_defect = (i % 4 == 1);

    char cs_id[64], chg_id[64], run_id[64], branch[64], pr_url[128];
    char head_sha[48], base_sha[48], intent[160];
    snprintf(cs_id, sizeof(cs_id), "cs-%s-%04d", tag, i);
    snprintf(chg_id, sizeof(chg_id), "chg-%s-%04d", tag, i);
    snprintf(run_id, sizeof(run_id), "run-%s-%04d", tag, i);
    snprintf(branch, sizeof(branch), "feat/bench-%04d", i);
    snprintf(pr_url, sizeof(pr_url), "https://github.com/%s/pull/%d", repo_id, i + 1);
    snprintf(head_sha, sizeof(head_sha), "%08x%08x%08x%08x%08x",
             (unsigned)(repo_idx + 1), (unsigned)(i + 1), 0x11223344u, 0x55667788u, (unsigned)(i + 100));
    snprintf(base_sha, sizeof(base_sha), "%08x%08x%08x%08x%08x",
             (unsigned)(repo_idx + 1), (unsigned)(i + 1), 0xaabbccddu, 0xeeff0011u, 1u);
    snprintf(intent, sizeof(intent), "Synthetic NFR benchmark change %d for %s validation", i, tag);

    sqlite3_reset(st_cs);
    sqlite3_bind_text(st_cs, 1, cs_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_cs, 2, repo_id, -1, SQLITE_STATIC);
    sqlite3_bind_text(st_cs, 3, branch, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_cs, 4, pr_url, -1, SQLITE_TRANSIENT);
    sqlite3_bind_int64(st_cs, 5, ts);
    sqlite3_bind_int64(st_cs, 6, ts_end);
    if (sqlite3_step(st_cs) != SQLITE_DONE) die_sql(db, "step cs", 1);

    sqlite3_reset(st_ch);
    sqlite3_bind_text(st_ch, 1, chg_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_ch, 2, repo_id, -1, SQLITE_STATIC);
    sqlite3_bind_text(st_ch, 3, intent, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_ch, 4, has_defect ? "[\"bench-author\",\"bench-fixer\"]" : "[\"bench-author\"]", -1, SQLITE_STATIC);
    sqlite3_bind_text(st_ch, 5, cs_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_int64(st_ch, 6, ts);
    sqlite3_bind_int64(st_ch, 7, ts_end);
    if (sqlite3_step(st_ch) != SQLITE_DONE) die_sql(db, "step ch", 1);

    sqlite3_reset(st_run);
    sqlite3_bind_text(st_run, 1, run_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_run, 2, repo_id, -1, SQLITE_STATIC);
    sqlite3_bind_text(st_run, 3, branch, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_run, 4, head_sha, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_run, 5, base_sha, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_run, 6, pr_url, -1, SQLITE_TRANSIENT);
    sqlite3_bind_int64(st_run, 7, ts + 350);
    sqlite3_bind_text(st_run, 8, cs_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_int64(st_run, 9, ts);
    sqlite3_bind_int64(st_run, 10, ts_end);
    if (sqlite3_step(st_run) != SQLITE_DONE) die_sql(db, "step run", 1);

    sqlite3_reset(st_sw);
    sqlite3_bind_text(st_sw, 1, run_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sw, 2, cs_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sw, 3, repo_id, -1, SQLITE_STATIC);
    sqlite3_bind_text(st_sw, 4, chg_id, -1, SQLITE_TRANSIENT);
    if (sqlite3_step(st_sw) != SQLITE_DONE) die_sql(db, "step sw", 1);

    char sr_rev[80], sr_ver[80];
    snprintf(sr_rev, sizeof(sr_rev), "sr-%s-%04d-rev", tag, i);
    snprintf(sr_ver, sizeof(sr_ver), "sr-%s-%04d-ver", tag, i);

    sqlite3_reset(st_sr);
    sqlite3_bind_text(st_sr, 1, sr_rev, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sr, 2, run_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sr, 3, "review", -1, SQLITE_STATIC);
    sqlite3_bind_int(st_sr, 4, 1);
    sqlite3_bind_int(st_sr, 5, has_defect ? 24000 : 9000);
    if (sqlite3_step(st_sr) != SQLITE_DONE) die_sql(db, "step sr rev", 1);

    sqlite3_reset(st_sr);
    sqlite3_bind_text(st_sr, 1, sr_ver, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sr, 2, run_id, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sr, 3, "verify", -1, SQLITE_STATIC);
    sqlite3_bind_int(st_sr, 4, 2);
    sqlite3_bind_int(st_sr, 5, 7000);
    if (sqlite3_step(st_sr) != SQLITE_DONE) die_sql(db, "step sr ver", 1);

    if (has_defect) {
      char rnd1[96], rnd2[96];
      snprintf(rnd1, sizeof(rnd1), "rnd-%s-%04d-1", tag, i);
      snprintf(rnd2, sizeof(rnd2), "rnd-%s-%04d-2", tag, i);

      sqlite3_reset(st_rnd);
      sqlite3_bind_text(st_rnd, 1, rnd1, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_rnd, 2, sr_rev, -1, SQLITE_TRANSIENT);
      sqlite3_bind_int(st_rnd, 3, 1);
      sqlite3_bind_text(st_rnd, 4, "initial", -1, SQLITE_STATIC);
      sqlite3_bind_text(st_rnd, 5, "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}", -1, SQLITE_STATIC);
      sqlite3_bind_blob(st_rnd, 6, glob_blob, (int)strlen(glob_blob), SQLITE_STATIC);
      sqlite3_bind_blob(st_rnd, 7, repo_blob, (int)strlen(repo_blob), SQLITE_STATIC);
      sqlite3_bind_null(st_rnd, 8);
      sqlite3_bind_int(st_rnd, 9, 12000);
      sqlite3_bind_int64(st_rnd, 10, ts + 100);
      if (sqlite3_step(st_rnd) != SQLITE_DONE) die_sql(db, "step rnd1", 1);

      sqlite3_reset(st_rnd);
      sqlite3_bind_text(st_rnd, 1, rnd2, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_rnd, 2, sr_rev, -1, SQLITE_TRANSIENT);
      sqlite3_bind_int(st_rnd, 3, 2);
      sqlite3_bind_text(st_rnd, 4, "auto_fix", -1, SQLITE_STATIC);
      sqlite3_bind_null(st_rnd, 5);
      sqlite3_bind_null(st_rnd, 6);
      sqlite3_bind_null(st_rnd, 7);
      sqlite3_bind_text(st_rnd, 8, "repaired synthetic boundary check", -1, SQLITE_STATIC);
      sqlite3_bind_int(st_rnd, 9, 12000);
      sqlite3_bind_int64(st_rnd, 10, ts + 250);
      if (sqlite3_step(st_rnd) != SQLITE_DONE) die_sql(db, "step rnd2", 1);

      char def_id[64], ckey[64], attr_j[96], run_j[96], scope[96];
      char inst_j[768], sys_j[1024], occ_j[128];
      const char *dcls = "unvalidated-boundary-input";
      const char *rc_j = "[{\"stage\":\"design\",\"summary\":\"Boundary decoder accepted unvalidated synthetic field\"}]";
      const char *sm_state = "eliminated-upstream";
      int insert_standing = 1;

      snprintf(def_id, sizeof(def_id), "def-%s-%04d", tag, i);
      snprintf(ckey, sizeof(ckey), "ck-%s-%04d", tag, i);
      snprintf(attr_j, sizeof(attr_j), "[\"%s\"]", chg_id);
      snprintf(run_j, sizeof(run_j), "[\"%s\"]", run_id);
      snprintf(occ_j, sizeof(occ_j), "[[\"%s\"]]", chg_id);

      if (i == 1 || i == 5) {
        dcls = "concurrency-race";
        snprintf(scope, sizeof(scope), "dir:src/locks");
        rc_j = "[{\"stage\":\"check\",\"summary\":\"Lock acquisition raced with stale cleanup probe\"}]";
        snprintf(inst_j, sizeof(inst_j), "{\"kind\":\"fixed-before-landing\"}");
        snprintf(sys_j, sizeof(sys_j),
                 "{\"kind\":\"deferred-within-bounds\",\"repo\":\"%s\",\"defect_class\":\"%s\",\"defect_scope\":\"%s\","
                 "\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\","
                 "\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"expired\"}",
                 repo_id, dcls, scope);
        insert_standing = 0;
        lock_last_ts = ts_end;
      } else if (((i / 4) % 3) == 0) {
        dcls = "unvalidated-boundary-input";
        snprintf(scope, sizeof(scope), "file:src/mod_%d.txt", i);
        snprintf(inst_j, sizeof(inst_j), "{\"kind\":\"fixed-before-landing\"}");
        snprintf(sys_j, sizeof(sys_j),
                 "{\"kind\":\"eliminated-upstream\",\"repo\":\"%s\",\"defect_class\":\"%s\",\"defect_scope\":\"%s\","
                 "\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"auto_yes\","
                 "\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\",\"landed_commit\":\"%s\"}",
                 repo_id, dcls, scope, head_sha);
        sm_state = "eliminated-upstream";
      } else if (((i / 4) % 3) == 1) {
        dcls = "missing-exhaustiveness";
        snprintf(scope, sizeof(scope), "file:src/mod_%d.txt", i);
        rc_j = "[{\"stage\":\"code\",\"summary\":\"Match expression omitted synthetic expired branch\"}]";
        snprintf(inst_j, sizeof(inst_j), "{\"kind\":\"fixed-before-landing\"}");
        snprintf(sys_j, sizeof(sys_j),
                 "{\"kind\":\"deferred-within-bounds\",\"repo\":\"%s\",\"defect_class\":\"%s\",\"defect_scope\":\"%s\","
                 "\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive-cli\","
                 "\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}",
                 repo_id, dcls, scope);
        sm_state = "deferred-active";
      } else {
        dcls = "vacuous-assertion";
        if (i == 9) {
          snprintf(scope, sizeof(scope), "rule:verify-claim-contract");
        } else {
          snprintf(scope, sizeof(scope), "file:src/assert_%d.txt", i);
        }
        rc_j = "[{\"stage\":\"check\",\"summary\":\"Assertion verified exit code without verifying structured payload\"}]";
        snprintf(inst_j, sizeof(inst_j),
                 "{\"kind\":\"scoped-shipped-exception\",\"repo\":\"%s\",\"owner_actor\":\"bench-owner\","
                 "\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\","
                 "\"rationale\":\"Bounded synthetic benchmark exception tracked for scheduled hardening\","
                 "\"attributed_changes\":[\"%s\"]}",
                 repo_id, chg_id);
        snprintf(sys_j, sizeof(sys_j),
                 "{\"kind\":\"owner-accepted-risk\",\"repo\":\"%s\",\"defect_class\":\"%s\",\"defect_scope\":\"%s\","
                 "\"owner_actor\":\"bench-owner\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\","
                 "\"rationale\":\"Owner accepts bounded synthetic residual risk on legacy benchmark rule\","
                 "\"acceptance_state\":\"active\"}",
                 repo_id, dcls, scope);
        sm_state = "owner-accepted-risk";
      }

      sqlite3_reset(st_def);
      sqlite3_bind_text(st_def, 1, def_id, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 2, repo_id, -1, SQLITE_STATIC);
      sqlite3_bind_text(st_def, 3, dcls, -1, SQLITE_STATIC);
      sqlite3_bind_text(st_def, 4, scope, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 5, attr_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 6, run_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 7, rc_j, -1, SQLITE_STATIC);
      sqlite3_bind_text(st_def, 8, ckey, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 9, inst_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_def, 10, sys_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_int64(st_def, 11, ts + 150);
      sqlite3_bind_int64(st_def, 12, ts_end);
      if (sqlite3_step(st_def) != SQLITE_DONE) die_sql(db, "step def", 1);

      sqlite3_reset(st_att);
      sqlite3_bind_text(st_att, 1, def_id, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_att, 2, chg_id, -1, SQLITE_TRANSIENT);
      if (sqlite3_step(st_att) != SQLITE_DONE) die_sql(db, "step att", 1);

      sqlite3_reset(st_tpc);
      sqlite3_bind_text(st_tpc, 1, def_id, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_tpc, 2, repo_id, -1, SQLITE_STATIC);
      sqlite3_bind_text(st_tpc, 3, dcls, -1, SQLITE_STATIC);
      sqlite3_bind_text(st_tpc, 4, scope, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_tpc, 5, inst_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_tpc, 6, sys_j, -1, SQLITE_TRANSIENT);
      sqlite3_bind_int64(st_tpc, 7, ts_end);
      sqlite3_bind_int64(st_tpc, 8, ts_end);
      if (sqlite3_step(st_tpc) != SQLITE_DONE) die_sql(db, "step tpc", 1);

      if (insert_standing) {
        sqlite3_reset(st_sc);
        sqlite3_bind_text(st_sc, 1, repo_id, -1, SQLITE_STATIC);
        sqlite3_bind_text(st_sc, 2, dcls, -1, SQLITE_STATIC);
        sqlite3_bind_text(st_sc, 3, scope, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(st_sc, 4, sm_state, -1, SQLITE_STATIC);
        sqlite3_bind_text(st_sc, 5, sys_j, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(st_sc, 6, occ_j, -1, SQLITE_TRANSIENT);
        sqlite3_bind_null(st_sc, 7);
        sqlite3_bind_int(st_sc, 8, 3);
        sqlite3_bind_int(st_sc, 9, strcmp(sm_state, "eliminated-upstream") == 0 ? 2 : 0);
        sqlite3_bind_int64(st_sc, 10, ts_end);
        if (sqlite3_step(st_sc) != SQLITE_DONE) die_sql(db, "step sc", 1);
      }
    } else if ((i % 5) == 0) {
      char rnd1[96];
      snprintf(rnd1, sizeof(rnd1), "rnd-%s-%04d-1", tag, i);
      sqlite3_reset(st_rnd);
      sqlite3_bind_text(st_rnd, 1, rnd1, -1, SQLITE_TRANSIENT);
      sqlite3_bind_text(st_rnd, 2, sr_rev, -1, SQLITE_TRANSIENT);
      sqlite3_bind_int(st_rnd, 3, 1);
      sqlite3_bind_text(st_rnd, 4, "initial", -1, SQLITE_STATIC);
      sqlite3_bind_null(st_rnd, 5);
      sqlite3_bind_blob(st_rnd, 6, glob_blob, (int)strlen(glob_blob), SQLITE_STATIC);
      sqlite3_bind_null(st_rnd, 7);
      sqlite3_bind_text(st_rnd, 8, "no changes applied", -1, SQLITE_STATIC);
      sqlite3_bind_int(st_rnd, 9, 9000);
      sqlite3_bind_int64(st_rnd, 10, ts + 100);
      if (sqlite3_step(st_rnd) != SQLITE_DONE) die_sql(db, "step clean rnd", 1);
    }
  }

  if (count > 5) {
    char occ_lock[128], sys_lock[1024];
    snprintf(occ_lock, sizeof(occ_lock), "[[\"chg-%s-0001\"],[\"chg-%s-0005\"]]", tag, tag);
    snprintf(sys_lock, sizeof(sys_lock),
             "{\"kind\":\"deferred-within-bounds\",\"repo\":\"%s\",\"defect_class\":\"concurrency-race\",\"defect_scope\":\"dir:src/locks\","
             "\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\","
             "\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"expired\"}",
             repo_id);
    sqlite3_reset(st_sc);
    sqlite3_bind_text(st_sc, 1, repo_id, -1, SQLITE_STATIC);
    sqlite3_bind_text(st_sc, 2, "concurrency-race", -1, SQLITE_STATIC);
    sqlite3_bind_text(st_sc, 3, "dir:src/locks", -1, SQLITE_STATIC);
    sqlite3_bind_text(st_sc, 4, "deferred-expired", -1, SQLITE_STATIC);
    sqlite3_bind_text(st_sc, 5, sys_lock, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sc, 6, occ_lock, -1, SQLITE_TRANSIENT);
    sqlite3_bind_text(st_sc, 7,
                      "{\"acknowledged_count\":2,\"acknowledged_by\":\"bench-owner\",\"rationale\":\"Owner reviewed synthetic chronic lock churn\"}",
                      -1, SQLITE_STATIC);
    sqlite3_bind_int(st_sc, 8, 2);
    sqlite3_bind_int(st_sc, 9, 0);
    sqlite3_bind_int64(st_sc, 10, lock_last_ts);
    if (sqlite3_step(st_sc) != SQLITE_DONE) die_sql(db, "step lock sc", 1);

    snprintf(sql, sizeof(sql),
             "INSERT INTO domain_churn_watermarks (repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at) "
             "VALUES ('%s', 'concurrency-race', 'dir:src/locks', 2, 'bench-owner', 'Owner reviewed synthetic chronic lock churn', %lld);",
             repo_id, lock_last_ts);
    exec_sql(db, sql);
  }

  if (count >= 10) {
    int esc_idx[2];
    esc_idx[0] = count / 2;
    esc_idx[1] = count - 2;
    long long esc_ts[2];
    esc_ts[0] = now_sec - 14LL * 86400LL;
    esc_ts[1] = now_sec - 2LL * 86400LL;
    for (int e = 0; e < 2; e++) {
      snprintf(sql, sizeof(sql),
               "INSERT INTO domain_gate_escapes (id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) "
               "VALUES ('esc-%s-%d', '%s', 'cs-%s-%04d', 'unvalidated-boundary-input', 'file:src/mod_0.txt', "
               "'Synthetic post-merge edge case for benchmark telemetry', %lld);"
               "INSERT INTO domain_gate_escape_changes (escape_id, change_id) "
               "VALUES ('esc-%s-%d', 'chg-%s-%04d');",
               tag, e + 1, repo_id, tag, esc_idx[e], esc_ts[e],
               tag, e + 1, tag, esc_idx[e]);
      exec_sql(db, sql);
    }
  }

  sqlite3_finalize(st_cs);
  sqlite3_finalize(st_ch);
  sqlite3_finalize(st_run);
  sqlite3_finalize(st_sw);
  sqlite3_finalize(st_sr);
  sqlite3_finalize(st_rnd);
  sqlite3_finalize(st_def);
  sqlite3_finalize(st_att);
  sqlite3_finalize(st_tpc);
  sqlite3_finalize(st_sc);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: mk_v1_bench_db <out.sqlite3> <total_runs> <now_epoch_sec>\n");
    return 2;
  }
  const char *out_path = argv[1];
  long long total_runs_ll = 0;
  long long now_sec = 0;
  if (!parse_i64_strict(argv[2], &total_runs_ll) || !parse_i64_strict(argv[3], &now_sec) ||
      total_runs_ll < 250 || total_runs_ll > 100000 || now_sec < 1700000000LL) {
    fprintf(stderr, "mk_v1_bench_db: invalid runs (%s) or epoch (%s)\n", argv[2], argv[3]);
    return 2;
  }
  int total_runs = (int)total_runs_ll;
  int n_gamma = total_runs / 7;
  if (n_gamma < 20) n_gamma = 20;
  int n_beta = total_runs / 4;
  if (n_beta < 30) n_beta = 30;
  int n_alpha = total_runs - n_beta - n_gamma;

  struct stat out_st;
  if (lstat(out_path, &out_st) == 0 && (S_ISLNK(out_st.st_mode) || !S_ISREG(out_st.st_mode))) {
    fprintf(stderr, "mk_v1_bench_db: refusing symlink or non-regular output path\n");
    return 1;
  }
  (void)remove(out_path);
  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(out_path, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
  if (rc != SQLITE_OK) die_sql(db, "open", rc);

  exec_sql(db, "PRAGMA foreign_keys = ON;");
  exec_sql(db, "PRAGMA journal_mode = WAL;");
  exec_sql(db, "PRAGMA synchronous = NORMAL;");
  exec_sql(db, V1_SCHEMA_PART1);
  exec_sql(db, V1_SCHEMA_PART2);
  exec_sql(db, "BEGIN TRANSACTION;");
  seed_repo(db, 0, "bench/alpha", "alpha", n_alpha, now_sec);
  seed_repo(db, 1, "bench/beta", "beta", n_beta, now_sec);
  seed_repo(db, 2, "bench/gamma", "gamma", n_gamma, now_sec);
  exec_sql(db, "COMMIT;");
  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);

  printf("{\"total_runs\":%d,\"alpha_runs\":%d,\"beta_runs\":%d,\"gamma_runs\":%d}\n",
         total_runs, n_alpha, n_beta, n_gamma);
  return 0;
}
EOF
}

init_fixture_repo() {
  ifr_root="$1"
  ifr_origin_url="${2:-}"
  ifr_remote="${ifr_root}/origin.git"
  ifr_src="${ifr_root}/src"
  "$TOOL_MKDIR" -p -- "$ifr_src"
  if [ -z "$ifr_origin_url" ]; then
    "$TOOL_MKDIR" -p -- "$ifr_remote"
    run_git "$ifr_remote" init -q --bare -b main
  fi
  run_git "$ifr_src" init -q -b main
  run_git "$ifr_src" config user.name "Bench Fixture"
  run_git "$ifr_src" config user.email "bench@example.invalid"
  run_git "$ifr_src" config commit.gpgsign false
  if [ -n "$ifr_origin_url" ]; then
    run_git "$ifr_src" remote add origin "$ifr_origin_url"
  else
    run_git "$ifr_src" remote add origin "$ifr_remote"
  fi
  "$TOOL_CAT" <<'EOF' > "${ifr_src}/.vandv.yaml"
allow_repo_commands: true
disable_project_settings: true
no_ci: false
commands:
  verify: "sh -c 'test -f src/app.txt && echo BENCH_VERIFY_OK'"
  lint: "true"
EOF
  "$TOOL_MKDIR" -p -- "${ifr_src}/src" "${ifr_src}/docs"
  printf 'initial=true\n' > "${ifr_src}/src/app.txt"
  printf 'module=0\n' > "${ifr_src}/src/mod_0.txt"
  printf '# Guide\n' > "${ifr_src}/docs/guide.md"
  run_git "$ifr_src" add -A
  run_git "$ifr_src" commit -q -m "chore: initial benchmark fixture"
  if [ -z "$ifr_origin_url" ]; then
    run_git "$ifr_src" push -q -u origin main
  fi
}

fmt_f2() {
  VAL="$1" awk 'BEGIN { printf "%.2f\n", ENVIRON["VAL"] + 0 }'
}

fmt_commas() {
  VAL="$1" awk 'BEGIN {
    s = ENVIRON["VAL"]
    out = ""
    n = length(s)
    for (i = 1; i <= n; i++) {
      if (i > 1 && ((n - i + 1) % 3) == 0) out = out ","
      out = out substr(s, i, 1)
    }
    print out
  }'
}

render_markdown_from_json() {
  rmfj_json="$1"
  rmfj_out="$2"

  rmfj_platform="$(jq -r '.environment.platform' -- "$rmfj_json")"
  rmfj_tool_ver="$(jq -r '.environment.tool_version' -- "$rmfj_json")"
  rmfj_commit="$(jq -r '.environment.git_commit' -- "$rmfj_json")"
  rmfj_iters="$(jq -r '.environment.iterations' -- "$rmfj_json")"
  rmfj_warmup="$(jq -r '.environment.warmup' -- "$rmfj_json")"
  rmfj_runs="$(jq -r '.environment.synthetic_runs' -- "$rmfj_json")"
  rmfj_wal_n="$(jq -r '.environment.wal_commits' -- "$rmfj_json")"
  rmfj_overall="$(jq -r 'if .passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_bin_bytes="$(jq -r '.footprint.binary_bytes' -- "$rmfj_json")"
  rmfj_bin_bytes_fmt="$(fmt_commas "$rmfj_bin_bytes")"
  rmfj_bin_mib="$(fmt_f2 "$(jq -r '.footprint.binary_mib' -- "$rmfj_json")")"
  rmfj_max_bytes="$(jq -r '.footprint.max_bytes' -- "$rmfj_json")"
  rmfj_max_bytes_fmt="$(fmt_commas "$rmfj_max_bytes")"
  rmfj_max_mib="$(VAL="$rmfj_max_bytes" awk 'BEGIN { printf "%.2f\n", (ENVIRON["VAL"] + 0) / 1048576.0 }')"
  rmfj_headroom_pct="$(fmt_f2 "$(jq -r '.footprint.headroom_pct' -- "$rmfj_json")")"
  rmfj_size_st="$(jq -r 'if .footprint.size_ok then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_nm_cnt="$(jq -r '.footprint.nm_symbols_checked' -- "$rmfj_json")"
  rmfj_nm_inits="$(jq -r '.footprint.nm_initializers_checked' -- "$rmfj_json")"
  rmfj_nm_bad="$(jq -r '(.footprint.nm_disallowed_initializers + .footprint.nm_forbidden_symbols)' -- "$rmfj_json")"
  rmfj_nm_anchors="$(jq -r 'if .footprint.nm_anchors_ok then "ok" else "missing" end' -- "$rmfj_json")"
  rmfj_audit_detail="$(jq -r 'if .footprint.audit_ran then (if .footprint.audit_passed then "vandv-audit: pass" else "vandv-audit: fail" end) elif .footprint.audit_required then "vandv-audit: missing (required)" else "vandv-audit: skipped (not built)" end' -- "$rmfj_json")"
  rmfj_purity_st="$(jq -r 'if (.footprint.zero_lean_lake_symbols and .footprint.nm_anchors_ok and ((.footprint.audit_ran and .footprint.audit_passed) or ((.footprint.audit_required | not) and (.footprint.audit_ran | not)))) then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_ver_med="$(fmt_f2 "$(jq -r '.startup.version.median_ms' -- "$rmfj_json")")"
  rmfj_ver_p95="$(fmt_f2 "$(jq -r '.startup.version.p95_ms' -- "$rmfj_json")")"
  rmfj_ver_lim="$(fmt_f2 "$(jq -r '.startup.version.threshold_ms' -- "$rmfj_json")")"
  rmfj_ver_st="$(jq -r 'if .startup.version.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_cap_med="$(fmt_f2 "$(jq -r '.startup.capabilities_json.median_ms' -- "$rmfj_json")")"
  rmfj_cap_p95="$(fmt_f2 "$(jq -r '.startup.capabilities_json.p95_ms' -- "$rmfj_json")")"
  rmfj_cap_lim="$(fmt_f2 "$(jq -r '.startup.capabilities_json.threshold_ms' -- "$rmfj_json")")"
  rmfj_cap_st="$(jq -r 'if .startup.capabilities_json.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_cold_med="$(fmt_f2 "$(jq -r '.status.cold_absent_home.median_ms' -- "$rmfj_json")")"
  rmfj_cold_p95="$(fmt_f2 "$(jq -r '.status.cold_absent_home.p95_ms' -- "$rmfj_json")")"
  rmfj_cold_lim="$(fmt_f2 "$(jq -r '.status.cold_absent_home.threshold_ms' -- "$rmfj_json")")"
  rmfj_cold_files="$(jq -r '.status.cold_absent_home.cold_home_files_created' -- "$rmfj_json")"
  rmfj_cold_st="$(jq -r 'if .status.cold_absent_home.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_warm_med="$(fmt_f2 "$(jq -r '.status.warm_populated_home.median_ms' -- "$rmfj_json")")"
  rmfj_warm_p95="$(fmt_f2 "$(jq -r '.status.warm_populated_home.p95_ms' -- "$rmfj_json")")"
  rmfj_warm_lim="$(fmt_f2 "$(jq -r '.status.warm_populated_home.threshold_ms' -- "$rmfj_json")")"
  rmfj_warm_st="$(jq -r 'if .status.warm_populated_home.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_mig_ms="$(fmt_f2 "$(jq -r '.wal_and_stats.migrate_db.duration_ms' -- "$rmfj_json")")"
  rmfj_mig_lim="$(fmt_f2 "$(jq -r '.wal_and_stats.migrate_db.threshold_ms' -- "$rmfj_json")")"
  rmfj_mig_par="$(jq -r '.wal_and_stats.migrate_db.parity_ok' -- "$rmfj_json")"
  rmfj_mig_repos="$(jq -r '.wal_and_stats.synthetic_repos' -- "$rmfj_json")"
  rmfj_mig_st="$(jq -r 'if .wal_and_stats.migrate_db.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_wal_med="$(fmt_f2 "$(jq -r '.wal_and_stats.wal_commit_gate_escape.median_ms' -- "$rmfj_json")")"
  rmfj_wal_p95="$(fmt_f2 "$(jq -r '.wal_and_stats.wal_commit_gate_escape.p95_ms' -- "$rmfj_json")")"
  rmfj_wal_lim="$(fmt_f2 "$(jq -r '.wal_and_stats.wal_commit_gate_escape.threshold_ms' -- "$rmfj_json")")"
  rmfj_wal_st="$(jq -r 'if .wal_and_stats.wal_commit_gate_escape.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_stats_med="$(fmt_f2 "$(jq -r '.wal_and_stats.stats_fv_json.median_ms' -- "$rmfj_json")")"
  rmfj_stats_p95="$(fmt_f2 "$(jq -r '.wal_and_stats.stats_fv_json.p95_ms' -- "$rmfj_json")")"
  rmfj_stats_lim="$(fmt_f2 "$(jq -r '.wal_and_stats.stats_fv_json.threshold_ms' -- "$rmfj_json")")"
  rmfj_alpha_runs="$(jq -r '.wal_and_stats.alpha_repo_runs' -- "$rmfj_json")"
  rmfj_stats_st="$(jq -r 'if .wal_and_stats.stats_fv_json.passed then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_probes="$(jq -r '.liveness_and_hygiene.live_lock_probes' -- "$rmfj_json")"
  rmfj_false_dead="$(jq -r '.liveness_and_hygiene.false_dead_probes' -- "$rmfj_json")"
  rmfj_contend="$(jq -r '.liveness_and_hygiene.failfast_contention_exit' -- "$rmfj_json")"
  rmfj_live_st="$(jq -r 'if (.liveness_and_hygiene.false_dead_probes == 0 and .liveness_and_hygiene.failfast_contention_ok and .liveness_and_hygiene.gc_live_ok and .liveness_and_hygiene.live_run_ok and .liveness_and_hygiene.terminal_status_ok) then "PASS" else "FAIL" end' -- "$rmfj_json")"

  rmfj_leaks="$(jq -r '.liveness_and_hygiene.leaked_child_processes' -- "$rmfj_json")"
  rmfj_orphans="$(jq -r '.liveness_and_hygiene.orphaned_run_lock_files' -- "$rmfj_json")"
  rmfj_reaped="$(jq -r '.liveness_and_hygiene.gc_reaped_lock_files' -- "$rmfj_json")"
  rmfj_hmode="$(jq -r '.liveness_and_hygiene.home_dir_mode' -- "$rmfj_json")"
  rmfj_dmode="$(jq -r '.liveness_and_hygiene.db_file_mode' -- "$rmfj_json")"
  rmfj_hyg_st="$(jq -r 'if (.liveness_and_hygiene.leaked_child_processes == 0 and .liveness_and_hygiene.orphaned_run_lock_files == 0 and .liveness_and_hygiene.gc_reaped_lock_files >= 1 and .liveness_and_hygiene.permissions_ok and .liveness_and_hygiene.init_and_admit_push_ok) then "PASS" else "FAIL" end' -- "$rmfj_json")"

  "$TOOL_CAT" <<EOF > "$rmfj_out"
## \`vandv\` NFR Benchmark Summary (\`${rmfj_platform}\`)

- **Tool:** \`${rmfj_tool_ver}\` (commit \`${rmfj_commit}\`)
- **Workload:** \`N=${rmfj_iters}\` warm iterations (\`${rmfj_warmup}\` warmup), \`${rmfj_runs}\` synthetic v1 runs across \`${rmfj_mig_repos}\` repos, \`${rmfj_wal_n}\` durable WAL commits
- **Overall Verdict:** \`${rmfj_overall}\`

| NFR Metric | Measured | p95 / Detail | Target | Status |
| :--- | ---: | ---: | :--- | :---: |
| Production binary size | \`${rmfj_bin_mib} MiB\` (\`${rmfj_bin_bytes_fmt} B\`) | \`${rmfj_headroom_pct}%\` headroom | \`<= ${rmfj_max_mib} MiB\` (\`${rmfj_max_bytes_fmt} B\`) | ${rmfj_size_st} |
| Production \`Init\`/\`Std\` purity | \`${rmfj_nm_bad}\` disallowed (\`${rmfj_nm_inits}\` inits / \`${rmfj_nm_cnt}\` syms) | anchors=\`${rmfj_nm_anchors}\`; \`${rmfj_audit_detail}\` | Closed \`Init\`/\`Std\`/\`VandV*\` + anchors | ${rmfj_purity_st} |
| Warm CLI \`vandv --version\` | \`${rmfj_ver_med} ms\` median | \`${rmfj_ver_p95} ms\` p95 | \`< ${rmfj_ver_lim} ms\` median | ${rmfj_ver_st} |
| Warm CLI \`vandv capabilities --json\` | \`${rmfj_cap_med} ms\` median | \`${rmfj_cap_p95} ms\` p95 | \`< ${rmfj_cap_lim} ms\` median | ${rmfj_cap_st} |
| Cold RO \`vandv status --json\` | \`${rmfj_cold_med} ms\` median | \`${rmfj_cold_p95} ms\` p95; \`${rmfj_cold_files}\` files created | \`< ${rmfj_cold_lim} ms\` median & \`0\` files | ${rmfj_cold_st} |
| Warm RO \`vandv status --json\` (\`${rmfj_runs}+\` runs) | \`${rmfj_warm_med} ms\` median | \`${rmfj_warm_p95} ms\` p95 | \`< ${rmfj_warm_lim} ms\` median | ${rmfj_warm_st} |
| Durable WAL \`vandv migrate db\` (\`${rmfj_runs}\` runs) | \`${rmfj_mig_ms} ms\` | \`parity_ok=${rmfj_mig_par}\`, \`${rmfj_mig_repos}\` repos | \`<= ${rmfj_mig_lim} ms\` & parity | ${rmfj_mig_st} |
| Durable WAL commit (\`F_FULLFSYNC\`/\`fdatasync\`) | \`${rmfj_wal_med} ms\` median | \`${rmfj_wal_p95} ms\` p95 (\`n=${rmfj_wal_n}\`) | \`<= ${rmfj_wal_lim} ms\` median | ${rmfj_wal_st} |
| Warm indexed \`vandv stats --fv --json\` (\`${rmfj_alpha_runs}/${rmfj_runs}\` runs) | \`${rmfj_stats_med} ms\` median | \`${rmfj_stats_p95} ms\` p95 | \`< ${rmfj_stats_lim} ms\` median | ${rmfj_stats_st} |
| Live \`FailFast\` lock & terminal liveness | \`${rmfj_false_dead}\` false-\`dead\` (\`${rmfj_probes}\` probes) | contention exit \`${rmfj_contend}\` | \`0\` false-\`dead\` | ${rmfj_live_st} |
| Resource, permissions & GC hygiene | \`${rmfj_leaks}\` leaked procs, \`${rmfj_orphans}\` orphan locks | \`${rmfj_hmode}\`/\`${rmfj_dmode}\`, \`${rmfj_reaped}\` reaped | \`0\` leaks, \`0\` orphans, \`0700\`/\`0600\` | ${rmfj_hyg_st} |
EOF
}

run_inner_benchmark() {
  rib_repo_root="$1"
  rib_vandv_bin="$2"
  rib_audit_bin="$3"
  rib_require_audit="$4"
  rib_audit_explicit="$5"
  rib_emit_mode="$6"
  rib_out_json="$7"
  rib_out_md="$8"
  rib_iters="$9"
  rib_warmup="${10}"
  rib_wal_commits="${11}"
  rib_runs="${12}"
  rib_max_bytes="${13}"
  rib_max_startup_ms="${14}"
  rib_max_status_ms="${15}"
  rib_max_stats_ms="${16}"
  rib_max_wal_ms="${17}"
  rib_max_migrate_ms="${18}"

  case "$rib_require_audit" in
    0|1) ;;
    *) fail "internal error: invalid rib_require_audit flag" ;;
  esac
  case "$rib_audit_explicit" in
    0|1) ;;
    *) fail "internal error: invalid rib_audit_explicit flag" ;;
  esac

  require_tools
  tmp_base="$(resolve_tmp_base)"
  work_dir="$("$TOOL_MKTEMP" -d -- "${tmp_base}/vandv-bench-work-XXXXXX")"
  clean_tmp_dir=""
  live_tag="vvbench-${$}-${work_dir##*/}-live"
  active_bg_pid=""
  active_fake_dir=""

  cleanup_inner() {
    if [ -n "$active_fake_dir" ]; then
      "$TOOL_RM" -f -- "${active_fake_dir}/pause_on_review" 2>/dev/null || true
    fi
    if [ -n "$active_bg_pid" ]; then
      if is_pos_int "$active_bg_pid" && [ "$active_bg_pid" -gt 1 ]; then
        kill -s KILL -- "$active_bg_pid" 2>/dev/null || true
      fi
      wait "$active_bg_pid" 2>/dev/null || true
      active_bg_pid=""
    fi
    if [ -n "$active_fake_dir" ] && [ -f "${active_fake_dir}/agy.pid" ] && [ ! -L "${active_fake_dir}/agy.pid" ]; then
      ci_pid="$("$TOOL_CAT" -- "${active_fake_dir}/agy.pid" 2>/dev/null || true)"
      if is_pos_int "$ci_pid" && [ "$ci_pid" -gt 1 ] && kill -s 0 -- "$ci_pid" 2>/dev/null; then
        ci_cmd="$("$TOOL_PS" -ww -p "$ci_pid" -o args= 2>/dev/null || "$TOOL_PS" -p "$ci_pid" -o args= 2>/dev/null || true)"
        case "$ci_cmd" in
          *"$live_tag"*)
            kill_verified_pid_and_pgid "$ci_pid"
            ;;
        esac
      fi
      "$TOOL_RM" -f -- "${active_fake_dir}/agy.pid" 2>/dev/null || true
    fi
    ci_strays="$(find_tagged_pids "$live_tag")"
    for ci_spid in $ci_strays; do
      if is_pos_int "$ci_spid" && [ "$ci_spid" -gt 1 ]; then
        kill_verified_pid_and_pgid "$ci_spid"
      fi
    done
    "$TOOL_CHMOD" -R -- u+w "$work_dir" 2>/dev/null || true
    "$TOOL_RM" -rf -- "$work_dir" 2>/dev/null || true
    if [ -n "$clean_tmp_dir" ]; then
      "$TOOL_CHMOD" -R -- u+w "$clean_tmp_dir" 2>/dev/null || true
      "$TOOL_RM" -rf -- "$clean_tmp_dir" 2>/dev/null || true
    fi
  }
  trap cleanup_inner EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM

  if has_steering_ancestor "$work_dir"; then
    clean_tmp_base="$(CDPATH='' cd -- /tmp && pwd -P)"
    clean_tmp_dir="$("$TOOL_MKTEMP" -d -- "${clean_tmp_base%/}/vandv-bench-clean-XXXXXX")"
    normal_tmp="$clean_tmp_dir"
  else
    normal_tmp="${work_dir}/tmp"
  fi
  out_dir="${work_dir}/out"
  "$TOOL_MKDIR" -p -- "$normal_tmp" "$out_dir"

  # Compile or reuse SHA-256-verified tiny POSIX C helpers.
  rib_self_dir="$(CDPATH='' cd -- "$("$TOOL_DIRNAME" -- "$0")" && pwd -P)"
  rib_self_script="${rib_self_dir%/}/$("$TOOL_BASENAME" -- "$0")"
  resolve_build_cache_dir
  cache_dir="$BUILD_CACHE_DIR"

  bh_src_sha=""
  if [ -n "$cache_dir" ]; then
    bh_src_sha="$(cache_src_hash "bench_helper" "$rib_self_script" "$rib_repo_root")"
    cache_lookup_exec "$cache_dir" "bench_helper" "$bh_src_sha"
  else
    CACHE_LOOKUP_RESULT=""
  fi
  if [ -n "$CACHE_LOOKUP_RESULT" ]; then
    bench_helper="$CACHE_LOOKUP_RESULT"
  else
    bench_helper="${work_dir}/bench_helper"
    write_bench_helper_c "${work_dir}/bench_helper.c"
    "$TOOL_CC" \
      -std=c11 \
      -O2 \
      -Wall \
      -Wextra \
      -Werror \
      -Wpedantic \
      -o "$bench_helper" \
      "${work_dir}/bench_helper.c"
    "$TOOL_CHMOD" -- 0755 "$bench_helper"
    cache_install_exec "$bench_helper" "$cache_dir" "bench_helper" "$bh_src_sha"
  fi

  mk_src_sha=""
  if [ -n "$cache_dir" ]; then
    mk_src_sha="$(cache_src_hash "mk_v1_bench_db" "$rib_self_script" "$rib_repo_root")"
    cache_lookup_exec "$cache_dir" "mk_v1_bench_db" "$mk_src_sha"
  else
    CACHE_LOOKUP_RESULT=""
  fi
  if [ -n "$CACHE_LOOKUP_RESULT" ]; then
    mk_v1_bin="$CACHE_LOOKUP_RESULT"
  else
    sqlite_obj="${work_dir}/sqlite3.o"
    mk_v1_bin="${work_dir}/mk_v1_bench_db"
    write_mk_v1_bench_db_c "${work_dir}/mk_v1_bench_db.c"
    "$TOOL_CC" \
      -O1 \
      -fPIC \
      -DSQLITE_DISABLE_LFS \
      -DSQLITE_DQS=0 \
      -DSQLITE_DEFAULT_MEMSTATUS=0 \
      -DSQLITE_DEFAULT_FILE_PERMISSIONS=0600 \
      -DSQLITE_OMIT_LOAD_EXTENSION \
      -DSQLITE_OMIT_DEPRECATED \
      -DSQLITE_THREADSAFE=1 \
      -DSQLITE_USE_URI=0 \
      -DSQLITE_TEMP_STORE=2 \
      -I "${rib_repo_root}/csrc/sqlite3" \
      -c \
      -o "$sqlite_obj" \
      "${rib_repo_root}/csrc/sqlite3/sqlite3.c"
    "$TOOL_CC" \
      -std=c11 \
      -O1 \
      -Wall \
      -Wextra \
      -Werror \
      -Wpedantic \
      -isystem "${rib_repo_root}/csrc/sqlite3" \
      -o "$mk_v1_bin" \
      "$sqlite_obj" \
      "${work_dir}/mk_v1_bench_db.c" \
      -lpthread
    "$TOOL_CHMOD" -- 0755 "$mk_v1_bin"
    cache_install_exec "$mk_v1_bin" "$cache_dir" "mk_v1_bench_db" "$mk_src_sha"
  fi

  failures_file="${out_dir}/failures.txt"
  : > "$failures_file"
  add_failure() {
    printf '%s\n' "$1" >> "$failures_file"
  }

  # Environment metadata (strictly portable, zero local paths).
  os_name="$("$TOOL_UNAME" -s)"
  arch_name="$("$TOOL_UNAME" -m)"
  os_lower="$(printf '%s' "$os_name" | "$TOOL_TR" '[:upper:]' '[:lower:]')"
  platform_slug="${os_lower}-${arch_name}"
  git_commit="$(run_git "$rib_repo_root" rev-parse --short HEAD 2>/dev/null || printf 'unknown')"

  # =========================================================================
  # 1. Production binary footprint & purity
  # =========================================================================
  if [ -L "$rib_vandv_bin" ] || [ ! -f "$rib_vandv_bin" ] || [ ! -x "$rib_vandv_bin" ]; then
    fail "vandv binary missing, symlinked, or non-executable"
  fi
  bin_bytes="$("$bench_helper" size "$rib_vandv_bin")"
  if ! is_pos_int "$bin_bytes"; then
    fail "bench_helper size returned invalid byte count"
  fi
  bin_mib="$(B="$bin_bytes" awk 'BEGIN { printf "%.4f\n", (ENVIRON["B"] + 0) / 1048576.0 }')"
  headroom_bytes=$((rib_max_bytes - bin_bytes))
  headroom_pct="$(H="$headroom_bytes" M="$rib_max_bytes" awk 'BEGIN { printf "%.4f\n", ((ENVIRON["H"] + 0) * 100.0) / (ENVIRON["M"] + 0) }')"
  size_ok="true"
  if [ "$bin_bytes" -gt "$rib_max_bytes" ]; then
    size_ok="false"
    add_failure "binary size exceeds limit: ${bin_bytes} B > ${rib_max_bytes} B"
  fi

  nm_file="${out_dir}/nm_symbols.txt"
  nm_summary_file="${out_dir}/nm_summary.txt"
  nm_rc=0
  "$TOOL_NM" -g -- "$rib_vandv_bin" > "$nm_file" 2>"${out_dir}/nm.err" || nm_rc=$?
  nm_count="$("$TOOL_WC" -l < "$nm_file" | "$TOOL_TR" -d '[:space:]')"
  if ! is_nonneg_int "$nm_count"; then
    fail "failed to count nm symbols"
  fi
  nm_init_checked=0
  nm_bad_inits=0
  nm_forb_syms=0
  nm_a_init=0
  nm_a_core=0
  nm_a_shell=0
  nm_a_cli=0
  nm_first_bad="none"
  nm_first_forb="none"
  zero_lean_lake="true"
  nm_anchors_ok="true"
  if [ "$nm_rc" -ne 0 ] || [ "$nm_count" -eq 0 ]; then
    zero_lean_lake="false"
    nm_anchors_ok="false"
    add_failure "nm -g failed or returned 0 symbols (rc=${nm_rc})"
  else
    awk '
      NF < 2 { next }
      {
        sym_type = $(NF - 1)
        sym = $NF
        sub(/^_/, "", sym)
        sub(/@.*/, "", sym)
        is_def = (sym_type == "T" || sym_type == "W")
        if (sym ~ /^(runtime_|meta_)?initialize_/) {
          init_checked++
          mod = sym
          sub(/^(runtime_|meta_)?initialize_/, "", mod)
          if (mod == "Init" || mod ~ /^Init_/) {
            if (is_def) a_init = 1
          } else if (mod == "Std" || mod ~ /^Std_/) {
            # Allowed production standard library initializer.
          } else if (mod == "VandVCore" || mod ~ /^VandVCore_/ || mod == "vandv_VandVCore" || mod ~ /^vandv_VandVCore_/) {
            if (is_def) a_core = 1
          } else if (mod == "VandVShell" || mod ~ /^VandVShell_/ || mod == "vandv_VandVShell" || mod ~ /^vandv_VandVShell_/) {
            if (is_def) a_shell = 1
          } else if (mod == "VandVCLI" || mod ~ /^VandVCLI_/ || mod == "vandv_VandVCLI" || mod ~ /^vandv_VandVCLI_/) {
            if (is_def) a_cli = 1
          } else if (mod == "VandVFFI" || mod ~ /^VandVFFI_/ || mod == "vandv__ffi_VandVFFI" || mod ~ /^vandv__ffi_VandVFFI_/) {
            # Allowed FFI library initializer.
          } else {
            bad_init++
            if (first_bad == "") first_bad = sym
          }
        }
        if (sym ~ /^l_Lean_(Environment|Elab|Compiler|Parser|Core|Widget|Meta_MetaM)/ ||
            sym ~ /^l_Lake_/ ||
            sym == "l_VandVAudit" || sym ~ /^l_VandVAudit_/ ||
            sym == "lp_vandv_VandVAudit" || sym ~ /^lp_vandv_VandVAudit_/ ||
            sym ~ /__VandVAudit$/ || sym ~ /__VandVAudit_/) {
          forb++
          if (first_forb == "") first_forb = sym
        }
      }
      END {
        printf "%d|%d|%d|%d|%d|%d|%d|%s|%s\n",
          init_checked + 0, bad_init + 0, forb + 0,
          a_init + 0, a_core + 0, a_shell + 0, a_cli + 0,
          (first_bad == "" ? "none" : first_bad),
          (first_forb == "" ? "none" : first_forb)
      }
    ' < "$nm_file" > "$nm_summary_file"
    IFS='|' read -r nm_init_checked nm_bad_inits nm_forb_syms nm_a_init nm_a_core nm_a_shell nm_a_cli nm_first_bad nm_first_forb < "$nm_summary_file"
    for nm_chk in "$nm_init_checked" "$nm_bad_inits" "$nm_forb_syms" "$nm_a_init" "$nm_a_core" "$nm_a_shell" "$nm_a_cli"; do
      if ! is_nonneg_int "$nm_chk"; then
        fail "failed to parse nm symbol summary counts"
      fi
    done
    if [ "$nm_bad_inits" -gt 0 ]; then
      zero_lean_lake="false"
      add_failure "disallowed module initializer(s) outside closed Init/Std/VandV* allowlist: count=${nm_bad_inits}, first=${nm_first_bad}"
    fi
    if [ "$nm_forb_syms" -gt 0 ]; then
      zero_lean_lake="false"
      add_failure "forbidden Lean/Lake/VandVAudit runtime symbol(s) linked into production binary: count=${nm_forb_syms}, first=${nm_first_forb}"
    fi
    if [ "$nm_a_init" -ne 1 ] || [ "$nm_a_core" -ne 1 ] || [ "$nm_a_shell" -ne 1 ] || [ "$nm_a_cli" -ne 1 ]; then
      nm_anchors_ok="false"
      add_failure "missing required production initializer anchor(s) (Init=${nm_a_init}, VandVCore=${nm_a_core}, VandVShell=${nm_a_shell}, VandVCLI=${nm_a_cli})"
    fi
  fi

  validate_audit_bin_if_present "$rib_audit_bin"
  audit_required="false"
  if [ "$rib_require_audit" -eq 1 ] || [ "$rib_audit_explicit" -eq 1 ]; then
    audit_required="true"
  fi
  audit_ran="false"
  audit_passed="false"
  audit_skipped_ok="false"
  if [ -e "$rib_audit_bin" ]; then
    audit_ran="true"
    audit_rc=0
    ( cd -- "$rib_repo_root" && "$rib_audit_bin" > "${out_dir}/audit.out" 2>"${out_dir}/audit.err" ) || audit_rc=$?
    if [ "$audit_rc" -eq 0 ]; then
      audit_passed="true"
    else
      audit_passed="false"
      add_failure "vandv-audit failed (exit ${audit_rc})"
    fi
  elif [ "$audit_required" = "true" ]; then
    audit_ran="false"
    audit_passed="false"
    audit_skipped_ok="false"
    if [ "$rib_require_audit" -eq 1 ]; then
      add_failure "vandv-audit required (--require-audit) but binary is missing"
    else
      add_failure "explicit --audit-bin binary is missing"
    fi
  else
    audit_ran="false"
    audit_passed="false"
    audit_skipped_ok="true"
  fi

  # =========================================================================
  # 2. Warm CLI startup latency (< 20 ms median)
  # =========================================================================
  ver_home="${work_dir}/unused-version-home"
  ver_timer_json="${out_dir}/timer_version.json"
  ver_stdout="${out_dir}/version.out"
  TMPDIR="$normal_tmp" VANDV_HOME="$ver_home" "$bench_helper" timer \
    --warmup "$rib_warmup" \
    --iterations "$rib_iters" \
    --capture-stdout "$ver_stdout" \
    --capture-stderr "${out_dir}/version.err" \
    -- "$rib_vandv_bin" --version > "$ver_timer_json"
  tool_version="$("$TOOL_HEAD" -n 1 -- "$ver_stdout" | "$TOOL_TR" -d '\r\n')"
  ver_med="$(jq -r '.median_ms' -- "$ver_timer_json")"
  ver_pass="true"
  if [ -e "$ver_home" ] || [ -L "$ver_home" ]; then
    ver_pass="false"
    add_failure "vandv --version unexpectedly created VANDV_HOME"
  fi
  case "$tool_version" in
    vandv\ *) ;;
    *)
      ver_pass="false"
      add_failure "vandv --version output unexpected: ${tool_version}"
      ;;
  esac
  if ! jq -e --argjson lim "$rib_max_startup_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$ver_timer_json" >/dev/null 2>&1; then
    ver_pass="false"
    add_failure "vandv --version median ${ver_med}ms exceeds threshold < ${rib_max_startup_ms}ms"
  fi

  caps_home="${work_dir}/unused-caps-home"
  cap_timer_json="${out_dir}/timer_caps.json"
  cap_stdout="${out_dir}/caps.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$caps_home" "$bench_helper" timer \
    --warmup "$rib_warmup" \
    --iterations "$rib_iters" \
    --capture-stdout "$cap_stdout" \
    --capture-stderr "${out_dir}/caps.err" \
    -- "$rib_vandv_bin" capabilities --json > "$cap_timer_json"
  cap_med="$(jq -r '.median_ms' -- "$cap_timer_json")"
  cap_pass="true"
  if [ -e "$caps_home" ] || [ -L "$caps_home" ]; then
    cap_pass="false"
    add_failure "vandv capabilities --json unexpectedly created VANDV_HOME"
  fi
  if ! jq -e 'type == "object" and .tool == "vandv" and .no_daemon == true and .concurrency_mode == "fail-fast" and .stage_and_prompt_hook == true' -- "$cap_stdout" >/dev/null 2>&1; then
    cap_pass="false"
    add_failure "vandv capabilities --json schema check failed"
  fi
  if ! jq -e --argjson lim "$rib_max_startup_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$cap_timer_json" >/dev/null 2>&1; then
    cap_pass="false"
    add_failure "vandv capabilities --json median ${cap_med}ms exceeds threshold < ${rib_max_startup_ms}ms"
  fi

  # =========================================================================
  # 3. Cold read-only status --json (< 50 ms median, 0 files created)
  # =========================================================================
  cold_fixture="${work_dir}/cold-repo"
  init_fixture_repo "$cold_fixture"
  cold_src="${cold_fixture}/src"
  cold_home="${work_dir}/cold-absent-vandv-home"
  if [ -e "$cold_home" ] || [ -L "$cold_home" ]; then
    fail "cold_home unexpectedly pre-exists"
  fi

  cold_timer_json="${out_dir}/timer_status_cold.json"
  cold_stdout="${out_dir}/status_cold.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$cold_home" "$bench_helper" timer \
    --warmup "$rib_warmup" \
    --iterations "$rib_iters" \
    --capture-stdout "$cold_stdout" \
    --capture-stderr "${out_dir}/status_cold.err" \
    -- "$rib_vandv_bin" status --repo "$cold_src" --json > "$cold_timer_json"

  cold_files_created=0
  if [ -e "$cold_home" ] || [ -L "$cold_home" ]; then
    if [ -d "$cold_home" ] && [ ! -L "$cold_home" ]; then
      cold_files_created="$("$TOOL_FIND" "$cold_home" | "$TOOL_WC" -l | "$TOOL_TR" -d '[:space:]')"
      if ! is_nonneg_int "$cold_files_created"; then
        fail "failed to count cold_home entries"
      fi
    else
      cold_files_created=1
    fi
    add_failure "cold read-only probe created ${cold_files_created} entry(ies) under VANDV_HOME"
  fi
  cold_schema_ok="true"
  if ! jq -e 'type == "object" and .lock_state == "missing" and (.run | type == "object" and .status == "idle" and .liveness == "idle" and .parked == false)' -- "$cold_stdout" >/dev/null 2>&1; then
    cold_schema_ok="false"
    add_failure "cold status --json did not return missing/idle contract"
  fi
  cold_med="$(jq -r '.median_ms' -- "$cold_timer_json")"
  cold_pass="true"
  if [ "$cold_files_created" -ne 0 ] || [ "$cold_schema_ok" != "true" ] || \
     ! jq -e --argjson lim "$rib_max_status_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$cold_timer_json" >/dev/null 2>&1; then
    cold_pass="false"
    if ! jq -e --argjson lim "$rib_max_status_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$cold_timer_json" >/dev/null 2>&1; then
      add_failure "cold status --json median ${cold_med}ms exceeds threshold < ${rib_max_status_ms}ms"
    fi
  fi

  # =========================================================================
  # 4. Synthetic >= 250-run v1 SQLite migration, indexed stats --fv, and
  #    repeated durable F_FULLFSYNC/fdatasync WAL commits
  # =========================================================================
  v1_db="${work_dir}/v1_bench.sqlite3"
  now_epoch="$("$bench_helper" epoch-sec)"
  if ! is_pos_int "$now_epoch"; then
    fail "bench_helper epoch-sec returned invalid epoch"
  fi
  v1_meta_json="${out_dir}/v1_meta.json"
  "$mk_v1_bin" "$v1_db" "$rib_runs" "$now_epoch" > "$v1_meta_json"
  if ! jq -e 'type == "object" and (.alpha_runs | type == "number" and floor == . and . > 0)' -- "$v1_meta_json" >/dev/null 2>&1; then
    fail "mk_v1_bench_db emitted invalid metadata JSON"
  fi
  alpha_runs="$(jq -r '.alpha_runs' -- "$v1_meta_json")"

  bench_home="${work_dir}/bench-vandv-home"
  mig_timer_json="${out_dir}/timer_migrate.json"
  mig_stdout="${out_dir}/migrate_db.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" "$bench_helper" timer \
    --warmup 0 \
    --iterations 1 \
    --capture-stdout "$mig_stdout" \
    --capture-stderr "${out_dir}/migrate_db.err" \
    -- "$rib_vandv_bin" migrate db --from "$v1_db" --owner bench-owner --json > "$mig_timer_json"

  mig_ms="$(jq -r '.median_ms' -- "$mig_timer_json")"
  mig_pass="true"
  if jq -e --argjson exp_runs "$rib_runs" '
      type == "object" and
      .ok == true and
      .parity_ok == true and
      (.repo_count | type == "number" and floor == . and . == 3) and
      (.destination_counts | type == "object") and
      (.destination_counts.domain_changesets | type == "number" and floor == . and . == $exp_runs) and
      (.dropped_yaml_config_blobs | type == "number" and floor == . and . >= 0)
    ' -- "$mig_stdout" >/dev/null 2>&1; then
    mig_parity="true"
    mig_repos="$(jq -r '.repo_count' -- "$mig_stdout")"
    mig_cs="$(jq -r '.destination_counts.domain_changesets' -- "$mig_stdout")"
    mig_blobs="$(jq -r '.dropped_yaml_config_blobs' -- "$mig_stdout")"
  else
    mig_parity="false"
    mig_repos=0
    mig_cs=0
    mig_blobs=0
    mig_pass="false"
    add_failure "vandv migrate db schema or parity mismatch (expected 3 repos and ${rib_runs} changesets)"
  fi
  if ! jq -e --argjson lim "$rib_max_migrate_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . <= $lim)' -- "$mig_timer_json" >/dev/null 2>&1; then
    mig_pass="false"
    add_failure "vandv migrate db duration ${mig_ms}ms exceeds threshold <= ${rib_max_migrate_ms}ms"
  fi

  # Verify owner-only permissions (0700 home, 0600 state.sqlite3).
  home_mode="$("$bench_helper" mode "$bench_home")"
  db_mode="$("$bench_helper" mode "${bench_home}/state.sqlite3")"
  perms_ok="true"
  if [ "$home_mode" != "0700" ] || [ "$db_mode" != "0600" ]; then
    perms_ok="false"
    add_failure "custody permissions mismatch: home=${home_mode} (want 0700), db=${db_mode} (want 0600)"
  fi

  # Fixture repos matching migrated bench/alpha and bench/gamma slugs (zero network).
  alpha_fixture="${work_dir}/repo-alpha"
  init_fixture_repo "$alpha_fixture" "https://github.com/bench/alpha.git"
  alpha_src="${alpha_fixture}/src"

  gamma_fixture="${work_dir}/repo-gamma"
  init_fixture_repo "$gamma_fixture" "https://github.com/bench/gamma.git"
  gamma_src="${gamma_fixture}/src"
  gamma_head="$(run_git "$gamma_src" rev-parse HEAD)"

  # 4b. Warm indexed stats --fv --json across bench/alpha in >= 250-run DB.
  stats_timer_json="${out_dir}/timer_stats.json"
  stats_stdout="${out_dir}/stats_fv.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" "$bench_helper" timer \
    --warmup "$rib_warmup" \
    --iterations "$rib_iters" \
    --capture-stdout "$stats_stdout" \
    --capture-stderr "${out_dir}/stats_fv.err" \
    -- "$rib_vandv_bin" stats --fv --repo "$alpha_src" --json > "$stats_timer_json"

  stats_med="$(jq -r '.median_ms' -- "$stats_timer_json")"
  stats_pass="true"
  if jq -e --argjson exp_alpha "$alpha_runs" '
      type == "object" and
      (.lifetime | type == "object" and
        (.total_passed_changesets | type == "number" and floor == . and . == $exp_alpha) and
        (.total_confirmed_defects_observed | type == "number" and floor == . and . > 0)) and
      (.window_7d | type == "object" and .window_days == 7) and
      (.window_30d | type == "object" and .window_days == 30)
    ' -- "$stats_stdout" >/dev/null 2>&1; then
    stats_passed_cs="$(jq -r '.lifetime.total_passed_changesets' -- "$stats_stdout")"
  else
    stats_passed_cs=0
    stats_pass="false"
    add_failure "stats --fv --json schema or telemetry mismatch (expected passed_changesets=${alpha_runs})"
  fi
  if ! jq -e --argjson lim "$rib_max_stats_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$stats_timer_json" >/dev/null 2>&1; then
    stats_pass="false"
    add_failure "stats --fv --json median ${stats_med}ms exceeds threshold < ${rib_max_stats_ms}ms"
  fi

  # 4c. Repeated single-transaction durable WAL commits (F_FULLFSYNC / fdatasync)
  #     via vandv gate-escape against bench/gamma in the same >= 250-run DB.
  wal_warmup=2
  if [ "$rib_warmup" -lt "$wal_warmup" ]; then
    wal_warmup="$rib_warmup"
  fi
  wal_timer_json="${out_dir}/timer_wal_commit.json"
  wal_stdout="${out_dir}/wal_commit.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" "$bench_helper" timer \
    --warmup "$wal_warmup" \
    --iterations "$rib_wal_commits" \
    --capture-stdout "$wal_stdout" \
    --capture-stderr "${out_dir}/wal_commit.err" \
    -- "$rib_vandv_bin" gate-escape \
      --defect "esc-wal-@SEQ@" \
      --commit "$gamma_head" \
      --reason "Synthetic durable WAL commit benchmark verification" \
      --changeset "cs-gamma-0000" \
      --change "chg-gamma-0000" \
      --defect-class "unvalidated-boundary-input" \
      --scope "file:src/mod_0.txt" \
      --repo "$gamma_src" \
      --owner "bench-owner" \
      --json > "$wal_timer_json"

  wal_med="$(jq -r '.median_ms' -- "$wal_timer_json")"
  wal_pass="true"
  if ! jq -e --argjson min_n "$rib_wal_commits" 'type == "object" and .ok == true and (.gate_escape_count | type == "number" and floor == . and . >= $min_n)' -- "$wal_stdout" >/dev/null 2>&1; then
    wal_pass="false"
    add_failure "durable WAL gate-escape commit receipt invalid"
  fi
  if ! jq -e --argjson lim "$rib_max_wal_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . <= $lim)' -- "$wal_timer_json" >/dev/null 2>&1; then
    wal_pass="false"
    add_failure "durable WAL commit median ${wal_med}ms exceeds threshold <= ${rib_max_wal_ms}ms"
  fi

  # =========================================================================
  # 5. Live FailFast lock liveness, warm status --json, init+admit-push,
  #    0 leaked child processes, and 0 orphaned lock files after vandv gc
  # =========================================================================
  live_root="${work_dir}/${live_tag}"
  live_fixture="${live_root}/repo"
  fake_agy_dir="${live_root}/fake-agy"
  gh_state_dir="${live_root}/gh-state"
  shim_bin_dir="${live_root}/shims"
  "$TOOL_MKDIR" -p -- "$fake_agy_dir" "$gh_state_dir" "$shim_bin_dir"
  init_fixture_repo "$live_fixture"
  live_remote="${live_fixture}/origin.git"
  live_src="${live_fixture}/src"

  fake_cli_agy="${rib_repo_root}/tests/cli/fake-cli-agy.sh"
  fake_driver_agy="${rib_repo_root}/tests/driver/fake-driver-agy.sh"
  fake_driver_gh="${rib_repo_root}/tests/driver/fake-driver-gh.sh"
  fake_base_gh="${rib_repo_root}/tests/forge/fake-gh.sh"

  "$TOOL_CAT" <<'EOF' > "${gh_state_dir}/graphql.json"
{"data":{"repository":{"object":{"statusCheckRollup":{"contexts":{"nodes":[{"__typename":"CheckRun","name":"verify","status":"COMPLETED","conclusion":"SUCCESS","checkSuite":{"app":{"slug":"github-actions"}}}],"pageInfo":{"hasNextPage":false,"endCursor":""}}}}}}}
EOF

  "$TOOL_CP" -- "$fake_cli_agy" "${shim_bin_dir}/fake-cli-agy.sh"
  "$TOOL_CP" -- "$fake_driver_agy" "${shim_bin_dir}/fake-driver-agy.sh"
  "$TOOL_CHMOD" -- 0755 "${shim_bin_dir}/fake-cli-agy.sh" "${shim_bin_dir}/fake-driver-agy.sh"

  sq_fake_agy_dir="$(sh_sq "$fake_agy_dir")"
  sq_fake_driver_agy="$(sh_sq "${shim_bin_dir}/fake-driver-agy.sh")"
  sq_fake_cli_agy="$(sh_sq "${shim_bin_dir}/fake-cli-agy.sh")"
  sq_gh_state_dir="$(sh_sq "$gh_state_dir")"
  sq_live_remote="$(sh_sq "$live_remote")"
  sq_fake_base_gh="$(sh_sq "$fake_base_gh")"
  sq_fake_driver_gh="$(sh_sq "$fake_driver_gh")"

  "$TOOL_CAT" <<EOF > "${shim_bin_dir}/fake-agy-wrapped"
#!/bin/sh
set -eu
export VANDV_DRIVER_FAKE_DIR='${sq_fake_agy_dir}'
export VANDV_CLI_BASE_AGY='${sq_fake_driver_agy}'
export VANDV_FAKE_AGY_MODEL='gemini-4-neon-xhigh'
if [ -f '${sq_fake_agy_dir}/pause_on_review' ]; then
  printf '%s\n' "\$\$" > '${sq_fake_agy_dir}/agy.pid'
fi
exec '${sq_fake_cli_agy}' "\$@"
EOF
  "$TOOL_CHMOD" -- 0755 "${shim_bin_dir}/fake-agy-wrapped"

  "$TOOL_CAT" <<EOF > "${shim_bin_dir}/gh"
#!/bin/sh
set -eu
export FAKE_GH_STATE_DIR='${sq_gh_state_dir}'
export FAKE_DRIVER_REMOTE_REPO='${sq_live_remote}'
export FAKE_DRIVER_BASE_GH='${sq_fake_base_gh}'
exec '${sq_fake_driver_gh}' "\$@"
EOF
  "$TOOL_CHMOD" -- 0755 "${shim_bin_dir}/gh"

  init_admit_ok="true"
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" \
    "$rib_vandv_bin" init --repo "$live_src" --json > "${out_dir}/live_init.json"
  if ! jq -e 'type == "object" and .ok == true' -- "${out_dir}/live_init.json" >/dev/null 2>&1; then
    init_admit_ok="false"
    add_failure "vandv init failed on live benchmark fixture"
  fi

  run_git "$live_src" checkout -q -b "feat/bench-liveness"
  printf 'bench_liveness=1\n' > "${live_src}/src/app.txt"
  run_git "$live_src" add -A
  run_git "$live_src" commit -q -m "feat: benchmark liveness probe"

  push_rc=0
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" \
    run_git "$live_src" push gate "feat/bench-liveness" > "${out_dir}/push_gate.out" 2>"${out_dir}/push_gate.err" || push_rc=$?
  if [ "$push_rc" -ne 0 ]; then
    init_admit_ok="false"
    add_failure "git push gate (vandv admit-push pre-receive hook) failed with exit ${push_rc}"
  fi

  yaml_agy_override="$(jq -rn --arg p "${shim_bin_dir}/fake-agy-wrapped" '$p | tojson')"
  (
    umask 077
    "$TOOL_CAT" <<EOF > "${bench_home}/config.yaml"
agent_config:
  antigravity:
    model: gemini-4-neon-xhigh
    effort: xhigh
agent_path_override:
  antigravity: ${yaml_agy_override}
EOF
  )
  "$TOOL_CHMOD" -- 0600 "${bench_home}/config.yaml"

  live_path="${shim_bin_dir}:${PATH}"
  printf 'clean-pass' > "${fake_agy_dir}/scenario"
  printf '1' > "${fake_agy_dir}/pause_on_review"
  "$TOOL_RM" -f -- "${fake_agy_dir}/review_entered" "${fake_agy_dir}/agy.pid"
  active_fake_dir="$fake_agy_dir"

  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" PATH="$live_path" \
    VANDV_BENCH_MOCK_PAUSE_DIR="$fake_agy_dir" \
    "$rib_vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/bench-liveness" \
      --intent "Verify live FailFast lock liveness and clean teardown under NFR benchmark" \
      --author "bench-author" \
      --owner "bench-owner" \
      --json > "${out_dir}/run_live.json" 2>"${out_dir}/run_live.err" &
  active_bg_pid=$!

  if ! "$bench_helper" wait-file "${fake_agy_dir}/review_entered" 10000; then
    "$TOOL_RM" -f -- "${fake_agy_dir}/pause_on_review"
    wait "$active_bg_pid" 2>/dev/null || true
    active_bg_pid=""
    "$TOOL_CAT" -- "${out_dir}/run_live.json" "${out_dir}/run_live.err" >&2 || true
    fail "live vandv run never entered paused review turn"
  fi

  live_probes=10
  false_dead_probes=0
  probe_i=0
  while [ "$probe_i" -lt "$live_probes" ]; do
    TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" \
      "$rib_vandv_bin" status --repo "$live_src" --branch "feat/bench-liveness" --json > "${out_dir}/live_probe.json"
    if ! jq -e 'type == "object" and .lock_state == "held" and (.run | type == "object" and .status == "working" and .liveness == "working")' -- "${out_dir}/live_probe.json" >/dev/null 2>&1; then
      false_dead_probes=$((false_dead_probes + 1))
    fi
    probe_i=$((probe_i + 1))
  done
  if [ "$false_dead_probes" -gt 0 ]; then
    add_failure "observed ${false_dead_probes}/${live_probes} false-dead or non-working probes under live FailFast lock"
  fi

  contend_rc=0
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" PATH="$live_path" \
    "$rib_vandv_bin" run \
      --repo "$live_src" \
      --branch "feat/bench-liveness" \
      --intent "Contending same-branch run must hit FailFast exit 11" \
      --author "bench-author" \
      --owner "bench-owner" \
      --json > "${out_dir}/contend.json" 2>/dev/null || contend_rc=$?
  contend_ok="true"
  if [ "$contend_rc" -ne 11 ]; then
    contend_ok="false"
    add_failure "FailFast contention expected exit 11, got ${contend_rc}"
  fi

  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" \
    "$rib_vandv_bin" gc --retention-ms 0 --json > "${out_dir}/gc_live.json"
  gc_live_ok="true"
  if ! jq -e 'type == "object" and (.reaped_lock_files | type == "array" and length == 0)' -- "${out_dir}/gc_live.json" >/dev/null 2>&1; then
    gc_live_ok="false"
    add_failure "vandv gc reaped a lock file while run was still live"
  fi

  "$TOOL_RM" -f -- "${fake_agy_dir}/pause_on_review"
  live_run_rc=0
  wait "$active_bg_pid" || live_run_rc=$?
  active_bg_pid=""
  live_run_ok="true"
  if [ "$live_run_rc" -ne 0 ]; then
    live_run_ok="false"
    "$TOOL_CAT" -- "${out_dir}/run_live.json" "${out_dir}/run_live.err" >&2 || true
    add_failure "live vandv run failed to complete cleanly (exit ${live_run_rc})"
  fi

  # Clean terminal status check + Warm status --json latency on populated >= 250-run VANDV_HOME.
  warm_timer_json="${out_dir}/timer_status_warm.json"
  warm_stdout="${out_dir}/status_warm.json"
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" "$bench_helper" timer \
    --warmup "$rib_warmup" \
    --iterations "$rib_iters" \
    --capture-stdout "$warm_stdout" \
    --capture-stderr "${out_dir}/status_warm.err" \
    -- "$rib_vandv_bin" status --repo "$live_src" --branch "feat/bench-liveness" --json > "$warm_timer_json"

  terminal_ok="true"
  if ! jq -e 'type == "object" and .lock_state == "unlocked" and (.run | type == "object" and .status == "terminal" and .liveness == "terminal")' -- "$warm_stdout" >/dev/null 2>&1; then
    terminal_ok="false"
    add_failure "post-completion status --json did not report unlocked/terminal state"
  fi
  warm_med="$(jq -r '.median_ms' -- "$warm_timer_json")"
  warm_pass="true"
  if [ "$terminal_ok" != "true" ] || \
     ! jq -e --argjson lim "$rib_max_status_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$warm_timer_json" >/dev/null 2>&1; then
    warm_pass="false"
    if ! jq -e --argjson lim "$rib_max_status_ms" 'type == "object" and (.median_ms | type == "number" and . >= 0 and . < $lim)' -- "$warm_timer_json" >/dev/null 2>&1; then
      add_failure "warm status --json median ${warm_med}ms exceeds threshold < ${rib_max_status_ms}ms"
    fi
  fi

  # Check 0 leaked child processes referencing our unique live_tag or recorded agy.pid.
  "$bench_helper" sleep-ms 50
  leaked_pids="$(find_tagged_pids "$live_tag")"
  leaked_procs=0
  for lp_id in $leaked_pids; do
    if is_pos_int "$lp_id"; then
      leaked_procs=$((leaked_procs + 1))
    fi
  done
  if [ -f "${fake_agy_dir}/agy.pid" ] && [ ! -L "${fake_agy_dir}/agy.pid" ]; then
    agy_chk_pid="$("$TOOL_CAT" -- "${fake_agy_dir}/agy.pid" 2>/dev/null || true)"
    agy_still_live=0
    if is_pos_int "$agy_chk_pid" && [ "$agy_chk_pid" -gt 1 ] && kill -s 0 -- "$agy_chk_pid" 2>/dev/null; then
      agy_chk_cmd="$("$TOOL_PS" -ww -p "$agy_chk_pid" -o args= 2>/dev/null || "$TOOL_PS" -p "$agy_chk_pid" -o args= 2>/dev/null || true)"
      case "$agy_chk_cmd" in
        *"$live_tag"*)
          agy_still_live=1
          if [ "$leaked_procs" -eq 0 ]; then
            leaked_procs=1
          fi
          ;;
      esac
    fi
    if [ "$agy_still_live" -eq 0 ]; then
      "$TOOL_RM" -f -- "${fake_agy_dir}/agy.pid"
    fi
  fi
  if [ "$leaked_procs" -gt 0 ]; then
    add_failure "detected ${leaked_procs} leaked child process(es) after vandv run exit"
  fi

  # Run vandv gc and verify 0 orphaned run-*.lock files remain.
  TMPDIR="$normal_tmp" VANDV_HOME="$bench_home" \
    "$rib_vandv_bin" gc --retention-ms 0 --json > "${out_dir}/gc_post.json"
  if jq -e 'type == "object" and (.reaped_lock_files | type == "array")' -- "${out_dir}/gc_post.json" >/dev/null 2>&1; then
    gc_reaped="$(jq -r '.reaped_lock_files | length' -- "${out_dir}/gc_post.json")"
  else
    gc_reaped=0
    add_failure "vandv gc post-run JSON payload invalid"
  fi
  orphan_locks=0
  if [ -L "${bench_home}/locks" ] || { [ -e "${bench_home}/locks" ] && [ ! -d "${bench_home}/locks" ]; }; then
    fail "refusing symlink or non-directory locks path in VANDV_HOME"
  fi
  if [ -d "${bench_home}/locks" ]; then
    orphan_locks="$("$TOOL_FIND" "${bench_home}/locks" -maxdepth 1 -name 'run-*.lock' | "$TOOL_WC" -l | "$TOOL_TR" -d '[:space:]')"
    if ! is_nonneg_int "$orphan_locks"; then
      fail "failed to count orphaned run lock files"
    fi
  fi
  if [ "$orphan_locks" -gt 0 ]; then
    add_failure "detected ${orphan_locks} orphaned run lock file(s) remaining after vandv gc"
  fi
  if [ "$gc_reaped" -lt 1 ]; then
    add_failure "vandv gc reaped 0 run lock files after completed terminal run"
  fi

  # =========================================================================
  # Assemble JSON report & Markdown summary, enforce leak-free & fail-closed
  # =========================================================================
  failures_json="$(jq -R -s 'split("\n") | map(select(length > 0))' -- "$failures_file")"
  report_json="${out_dir}/report.json"
  report_md="${out_dir}/report.md"

  jq -n \
    --arg os "$os_name" \
    --arg arch "$arch_name" \
    --arg platform "$platform_slug" \
    --arg tool_version "$tool_version" \
    --arg git_commit "$git_commit" \
    --argjson iterations "$rib_iters" \
    --argjson warmup "$rib_warmup" \
    --argjson wal_commits "$rib_wal_commits" \
    --argjson synthetic_runs "$rib_runs" \
    --argjson alpha_runs "$alpha_runs" \
    --argjson max_bytes "$rib_max_bytes" \
    --argjson max_startup "$rib_max_startup_ms" \
    --argjson max_status "$rib_max_status_ms" \
    --argjson max_stats "$rib_max_stats_ms" \
    --argjson max_wal "$rib_max_wal_ms" \
    --argjson max_migrate "$rib_max_migrate_ms" \
    --argjson bin_bytes "$bin_bytes" \
    --argjson bin_mib "$bin_mib" \
    --argjson headroom_bytes "$headroom_bytes" \
    --argjson headroom_pct "$headroom_pct" \
    --argjson size_ok "$size_ok" \
    --argjson nm_count "$nm_count" \
    --argjson nm_init_checked "$nm_init_checked" \
    --argjson nm_bad_inits "$nm_bad_inits" \
    --argjson nm_forb_syms "$nm_forb_syms" \
    --argjson nm_anchors_ok "$nm_anchors_ok" \
    --argjson zero_ll "$zero_lean_lake" \
    --argjson audit_required "$audit_required" \
    --argjson audit_ran "$audit_ran" \
    --argjson audit_passed "$audit_passed" \
    --argjson audit_skipped_ok "$audit_skipped_ok" \
    --slurpfile ver_t "$ver_timer_json" \
    --argjson ver_pass "$ver_pass" \
    --slurpfile cap_t "$cap_timer_json" \
    --argjson cap_pass "$cap_pass" \
    --slurpfile cold_t "$cold_timer_json" \
    --argjson cold_files "$cold_files_created" \
    --argjson cold_pass "$cold_pass" \
    --slurpfile warm_t "$warm_timer_json" \
    --argjson warm_pass "$warm_pass" \
    --argjson mig_ms "$mig_ms" \
    --argjson mig_parity "$mig_parity" \
    --argjson mig_repos "$mig_repos" \
    --argjson mig_cs "$mig_cs" \
    --argjson mig_blobs "$mig_blobs" \
    --argjson mig_pass "$mig_pass" \
    --slurpfile wal_t "$wal_timer_json" \
    --argjson wal_pass "$wal_pass" \
    --slurpfile stats_t "$stats_timer_json" \
    --argjson stats_passed_cs "$stats_passed_cs" \
    --argjson stats_pass "$stats_pass" \
    --arg home_mode "$home_mode" \
    --arg db_mode "$db_mode" \
    --argjson perms_ok "$perms_ok" \
    --argjson init_admit_ok "$init_admit_ok" \
    --argjson live_probes "$live_probes" \
    --argjson false_dead "$false_dead_probes" \
    --argjson contend_rc "$contend_rc" \
    --argjson contend_ok "$contend_ok" \
    --argjson gc_live_ok "$gc_live_ok" \
    --argjson live_run_ok "$live_run_ok" \
    --argjson terminal_ok "$terminal_ok" \
    --argjson leaked_procs "$leaked_procs" \
    --argjson gc_reaped "$gc_reaped" \
    --argjson orphan_locks "$orphan_locks" \
    --argjson failures "$failures_json" \
    '
    {
      schema_version: 1,
      passed: (($failures | length) == 0),
      failures: $failures,
      environment: {
        os: $os,
        arch: $arch,
        platform: $platform,
        tool_version: $tool_version,
        git_commit: $git_commit,
        iterations: $iterations,
        warmup: $warmup,
        wal_commits: $wal_commits,
        synthetic_runs: $synthetic_runs
      },
      thresholds: {
        max_binary_bytes: $max_bytes,
        max_startup_ms: $max_startup,
        max_status_ms: $max_status,
        max_stats_ms: $max_stats,
        max_wal_commit_ms: $max_wal,
        max_migrate_ms: $max_migrate
      },
      footprint: {
        binary_bytes: $bin_bytes,
        binary_mib: $bin_mib,
        max_bytes: $max_bytes,
        headroom_bytes: $headroom_bytes,
        headroom_pct: $headroom_pct,
        size_ok: $size_ok,
        nm_symbols_checked: $nm_count,
        nm_initializers_checked: $nm_init_checked,
        nm_disallowed_initializers: $nm_bad_inits,
        nm_forbidden_symbols: $nm_forb_syms,
        nm_anchors_ok: $nm_anchors_ok,
        zero_lean_lake_symbols: $zero_ll,
        audit_required: $audit_required,
        audit_ran: $audit_ran,
        audit_passed: $audit_passed,
        passed: ($size_ok and $zero_ll and $nm_anchors_ok and (($audit_ran and $audit_passed) or (($audit_required | not) and ($audit_ran | not) and $audit_skipped_ok)))
      },
      startup: {
        version: ($ver_t[0] + { threshold_ms: $max_startup, passed: $ver_pass }),
        capabilities_json: ($cap_t[0] + { threshold_ms: $max_startup, passed: $cap_pass }),
        passed: ($ver_pass and $cap_pass)
      },
      status: {
        cold_absent_home: ($cold_t[0] + { threshold_ms: $max_status, cold_home_files_created: $cold_files, passed: $cold_pass }),
        warm_populated_home: ($warm_t[0] + { threshold_ms: $max_status, passed: $warm_pass }),
        passed: ($cold_pass and $warm_pass)
      },
      wal_and_stats: {
        synthetic_runs: $synthetic_runs,
        synthetic_repos: $mig_repos,
        alpha_repo_runs: $alpha_runs,
        migrate_db: {
          duration_ms: $mig_ms,
          threshold_ms: $max_migrate,
          parity_ok: $mig_parity,
          migrated_changesets: $mig_cs,
          dropped_yaml_blobs: $mig_blobs,
          passed: $mig_pass
        },
        wal_commit_gate_escape: ($wal_t[0] + { threshold_ms: $max_wal, sync_mode: "WAL+FULL+fullfsync", passed: $wal_pass }),
        stats_fv_json: ($stats_t[0] + { threshold_ms: $max_stats, passed_changesets_observed: $stats_passed_cs, passed: $stats_pass }),
        passed: ($mig_pass and $wal_pass and $stats_pass)
      },
      liveness_and_hygiene: {
        home_dir_mode: $home_mode,
        db_file_mode: $db_mode,
        permissions_ok: $perms_ok,
        init_and_admit_push_ok: $init_admit_ok,
        live_lock_probes: $live_probes,
        false_dead_probes: $false_dead,
        failfast_contention_exit: $contend_rc,
        failfast_contention_ok: $contend_ok,
        gc_live_ok: $gc_live_ok,
        live_run_ok: $live_run_ok,
        terminal_status_ok: $terminal_ok,
        leaked_child_processes: $leaked_procs,
        gc_reaped_lock_files: $gc_reaped,
        orphaned_run_lock_files: $orphan_locks,
        passed: ($perms_ok and $init_admit_ok and ($false_dead == 0) and $contend_ok and $gc_live_ok and $live_run_ok and $terminal_ok and ($leaked_procs == 0) and ($gc_reaped >= 1) and ($orphan_locks == 0))
      }
    }
    ' > "$report_json"

  render_markdown_from_json "$report_json" "$report_md"
  assert_no_machine_paths "$report_json" "JSON report" "$tmp_base" "$work_dir" "$rib_repo_root" "$clean_tmp_dir"
  assert_no_machine_paths "$report_md" "Markdown report" "$tmp_base" "$work_dir" "$rib_repo_root" "$clean_tmp_dir"

  if [ -n "$rib_out_json" ]; then
    write_output_file_safe "$report_json" "$rib_out_json" "JSON"
  fi
  if [ -n "$rib_out_md" ]; then
    write_output_file_safe "$report_md" "$rib_out_md" "Markdown"
  fi

  if [ "$rib_emit_mode" = "json" ]; then
    "$TOOL_CAT" -- "$report_json"
  else
    "$TOOL_CAT" -- "$report_md"
  fi

  overall_passed="$(jq -r '.passed' -- "$report_json")"
  trap - EXIT HUP INT TERM
  cleanup_inner
  if [ "$overall_passed" != "true" ]; then
    printf 'bench-nfr FAILED: one or more NFR thresholds or invariants violated\n' >&2
    exit 1
  fi
  exit 0
}

write_mock_vandv_c() {
  wmv_c="$1"
  wmv_mode="$2"
  cat <<'EOF' > "$wmv_c"
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE 1
#endif

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef void (*vv_anchor_fn)(void);
static volatile vv_anchor_fn vv_anchor_keep;
EOF
  if [ "$wmv_mode" != "no-anchors" ]; then
    cat <<'EOF' >> "$wmv_c"

void runtime_initialize_Init(void);
void runtime_initialize_vandv_VandVCore(void);
void runtime_initialize_vandv_VandVShell(void);
void runtime_initialize_vandv_VandVCLI(void);
void runtime_initialize_Init(void) {}
void runtime_initialize_vandv_VandVCore(void) {}
void runtime_initialize_vandv_VandVShell(void) {}
void runtime_initialize_vandv_VandVCLI(void) {}
EOF
  fi
  case "$wmv_mode" in
    lean)
      cat <<'EOF' >> "$wmv_c"

void initialize_Lean(void);
void initialize_Lean(void) {}
EOF
      ;;
    vandvaudit)
      cat <<'EOF' >> "$wmv_c"

void runtime_initialize_vandv_VandVAudit(void);
void runtime_initialize_vandv_VandVAudit(void) {}
EOF
      ;;
    vandvaudit-inlined)
      cat <<'EOF' >> "$wmv_c"

void lp_vandv_VandVAudit_run(void);
void lp_vandv_VandVAudit_run(void) {}
EOF
      ;;
    unknown-pkg)
      cat <<'EOF' >> "$wmv_c"

void runtime_initialize_ForeignPkg_Mod(void);
void runtime_initialize_ForeignPkg_Mod(void) {}
EOF
      ;;
  esac
  cat <<'EOF' >> "$wmv_c"

static int fmt_path(char *dst, size_t dst_sz, const char *a, const char *b) {
  int n = snprintf(dst, dst_sz, "%s%s", a, b);
  return (n >= 0 && (size_t)n < dst_sz);
}

static void fprint_sh_quoted(FILE *fp, const char *s) {
  fputc('\'', fp);
  for (const char *p = s; *p != '\0'; p++) {
    if (*p == '\'') {
      fputs("'\\''", fp);
    } else {
      fputc(*p, fp);
    }
  }
  fputc('\'', fp);
}

static void ensure_dir_0700(const char *path) {
  if (mkdir(path, 0700) != 0 && errno != EEXIST) {
    perror("mkdir");
    exit(1);
  }
  (void)chmod(path, 0700);
}

static int run_cmd(char *const argv[]) {
  pid_t pid = fork();
  if (pid < 0) return 1;
  if (pid == 0) {
    int dn = open("/dev/null", O_RDWR);
    if (dn >= 0) {
      (void)dup2(dn, STDOUT_FILENO);
      (void)dup2(dn, STDERR_FILENO);
      if (dn > 2) close(dn);
    }
    execvp(argv[0], argv);
    _exit(127);
  }
  int st = 0;
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
  return (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : 1;
}

static int env_flag(const char *name) {
  const char *v = getenv(name);
  return (v != NULL && strcmp(v, "1") == 0);
}

static const char *find_arg(int argc, char **argv, const char *key) {
  for (int i = 1; i + 1 < argc; i++) {
    if (strcmp(argv[i], key) == 0) return argv[i + 1];
  }
  return NULL;
}

static void sleep_ms_mock(long ms) {
  struct timespec ts;
  ts.tv_sec = ms / 1000;
  ts.tv_nsec = (ms % 1000) * 1000000L;
  (void)nanosleep(&ts, NULL);
}

int main(int argc, char **argv) {
  if (argc < 0) {
    (void)vv_anchor_keep;
EOF
  if [ "$wmv_mode" != "no-anchors" ]; then
    cat <<'EOF' >> "$wmv_c"
    vv_anchor_keep = runtime_initialize_Init;
    vv_anchor_keep = runtime_initialize_vandv_VandVCore;
    vv_anchor_keep = runtime_initialize_vandv_VandVShell;
    vv_anchor_keep = runtime_initialize_vandv_VandVCLI;
EOF
  fi
  case "$wmv_mode" in
    lean)
      printf '    vv_anchor_keep = initialize_Lean;\n' >> "$wmv_c"
      ;;
    vandvaudit)
      printf '    vv_anchor_keep = runtime_initialize_vandv_VandVAudit;\n' >> "$wmv_c"
      ;;
    vandvaudit-inlined)
      printf '    vv_anchor_keep = lp_vandv_VandVAudit_run;\n' >> "$wmv_c"
      ;;
    unknown-pkg)
      printf '    vv_anchor_keep = runtime_initialize_ForeignPkg_Mod;\n' >> "$wmv_c"
      ;;
  esac
  cat <<'EOF' >> "$wmv_c"
    if (vv_anchor_keep) vv_anchor_keep();
  }
  if (argc < 2) return 2;
  const char *cmd = argv[1];
  const char *home = getenv("VANDV_HOME");

  if (strcmp(cmd, "--version") == 0) {
    if (env_flag("VANDV_BENCH_MOCK_BAD_VERSION")) {
      printf("unexpected-tool 0.0.0\n");
      return 0;
    }
    if (env_flag("VANDV_BENCH_MOCK_LEAK_PATH")) {
      const char *leak = getenv("VANDV_HOME");
      printf("vandv 0.0.0-mock %s\n", (leak && leak[0]) ? leak : "/tmp/leaked-path");
      return 0;
    }
    printf("vandv 0.0.0-mock\n");
    return 0;
  }
  if (strcmp(cmd, "capabilities") == 0) {
    if (env_flag("VANDV_BENCH_MOCK_BAD_CAPS")) {
      printf("{\"tool\":\"wrong\"}\n");
      return 0;
    }
    printf("{\"tool\":\"vandv\",\"version\":\"0.0.0-mock\",\"schema_version\":2,\"no_daemon\":true,\"concurrency_mode\":\"fail-fast\",\"stage_and_prompt_hook\":true,\"formats\":[\"toon\",\"json\"],\"exit_codes\":{\"ok\":0,\"failed\":1,\"usage\":2,\"parked\":10,\"contention\":11},\"commands\":[\"init\",\"admit-push\",\"run\",\"status\",\"stats\",\"gate-escape\",\"gc\",\"migrate\",\"capabilities\"]}\n");
    return 0;
  }
  if (strcmp(cmd, "status") == 0) {
    struct stat st;
    if (!home || lstat(home, &st) != 0) {
      if (home && env_flag("VANDV_BENCH_MOCK_DIRTY_COLD")) {
        ensure_dir_0700(home);
      }
      printf("{\"repo\":\"local/mock\",\"lock_state\":\"missing\",\"reprobed\":false,\"run\":{\"id\":null,\"branch\":null,\"changeset_id\":null,\"status\":\"idle\",\"liveness\":\"idle\",\"parked\":false,\"awaiting_agent\":false,\"has_gate\":false,\"active_steps\":[],\"pending_recheck\":[],\"open_defect_count\":0,\"passed_with_override\":false,\"awaiting_effect_key\":null,\"parking_reasons\":[]}}\n");
      return 0;
    }
    char blk[1024], term[1024];
    if (!fmt_path(blk, sizeof(blk), home, "/locks/branch-mock.lock") ||
        !fmt_path(term, sizeof(term), home, "/locks/terminal.flag")) return 1;
    int fd = open(blk, O_RDONLY | O_NOFOLLOW);
    if (fd >= 0) {
      int held = (flock(fd, LOCK_SH | LOCK_NB) != 0 && (errno == EWOULDBLOCK || errno == EAGAIN));
      if (!held) (void)flock(fd, LOCK_UN);
      close(fd);
      if (held) {
        if (env_flag("VANDV_BENCH_MOCK_FALSE_DEAD")) {
          printf("{\"repo\":\"local/mock\",\"lock_state\":\"held\",\"reprobed\":false,\"run\":{\"id\":\"run-mock\",\"branch\":\"feat/bench-liveness\",\"changeset_id\":\"cs-mock\",\"status\":\"dead\",\"liveness\":\"dead\",\"parked\":false,\"awaiting_agent\":false,\"has_gate\":true,\"active_steps\":[],\"pending_recheck\":[],\"open_defect_count\":0,\"passed_with_override\":false,\"awaiting_effect_key\":null,\"parking_reasons\":[]}}\n");
          return 0;
        }
        printf("{\"repo\":\"local/mock\",\"lock_state\":\"held\",\"reprobed\":false,\"run\":{\"id\":\"run-mock\",\"branch\":\"feat/bench-liveness\",\"changeset_id\":\"cs-mock\",\"status\":\"working\",\"liveness\":\"working\",\"parked\":false,\"awaiting_agent\":true,\"has_gate\":true,\"active_steps\":[],\"pending_recheck\":[],\"open_defect_count\":0,\"passed_with_override\":false,\"awaiting_effect_key\":null,\"parking_reasons\":[]}}\n");
        return 0;
      }
    }
    if (lstat(term, &st) == 0) {
      printf("{\"repo\":\"local/mock\",\"lock_state\":\"unlocked\",\"reprobed\":false,\"run\":{\"id\":\"run-mock\",\"branch\":\"feat/bench-liveness\",\"changeset_id\":\"cs-mock\",\"status\":\"terminal\",\"liveness\":\"terminal\",\"parked\":false,\"awaiting_agent\":false,\"has_gate\":true,\"active_steps\":[],\"pending_recheck\":[],\"open_defect_count\":0,\"passed_with_override\":false,\"awaiting_effect_key\":null,\"parking_reasons\":[]}}\n");
      return 0;
    }
    printf("{\"repo\":\"local/mock\",\"lock_state\":\"missing\",\"reprobed\":false,\"run\":{\"id\":null,\"branch\":null,\"changeset_id\":null,\"status\":\"idle\",\"liveness\":\"idle\",\"parked\":false,\"awaiting_agent\":false,\"has_gate\":false,\"active_steps\":[],\"pending_recheck\":[],\"open_defect_count\":0,\"passed_with_override\":false,\"awaiting_effect_key\":null,\"parking_reasons\":[]}}\n");
    return 0;
  }
  if (strcmp(cmd, "migrate") == 0 && argc >= 3 && strcmp(argv[2], "db") == 0) {
    if (!home) return 1;
    ensure_dir_0700(home);
    char dbp[1024];
    if (!fmt_path(dbp, sizeof(dbp), home, "/state.sqlite3")) return 1;
    mode_t db_perm = env_flag("VANDV_BENCH_MOCK_BAD_PERMS") ? 0644 : 0600;
    int fd = open(dbp, O_RDWR | O_CREAT | O_TRUNC | O_NOFOLLOW, db_perm);
    if (fd < 0) return 1;
    (void)chmod(dbp, db_perm);
    const char *hdr = "mock-wal-v2\n";
    if (write(fd, hdr, strlen(hdr)) < 0) { close(fd); return 1; }
    (void)fsync(fd);
    close(fd);
    int runs = 250;
    const char *er = getenv("VANDV_BENCH_MOCK_RUNS");
    if (er && er[0]) runs = (int)strtol(er, NULL, 10);
    printf("{\"ok\":true,\"command\":\"migrate db\",\"dry_run\":false,\"parity_ok\":true,\"idempotent_replay\":false,\"repo_count\":3,\"dropped_yaml_config_blobs\":10,\"destination_counts\":{\"domain_changesets\":%d}}\n", runs);
    return 0;
  }
  if (strcmp(cmd, "stats") == 0) {
    int alpha_runs = 153;
    const char *ea = getenv("VANDV_BENCH_MOCK_ALPHA_RUNS");
    if (ea && ea[0]) alpha_runs = (int)strtol(ea, NULL, 10);
    printf("{\"lifetime\":{\"repo\":\"bench/alpha\",\"total_passed_changesets\":%d,\"pass1_clean_changesets\":100,\"total_changes_observed\":%d,\"total_confirmed_defects_observed\":30,\"total_fix_rework_rounds\":30},\"window_7d\":{\"window_days\":7,\"changes_entered\":20,\"confirmed_defects_observed\":5,\"fix_rework_rounds\":5,\"gate_escapes\":1},\"window_30d\":{\"window_days\":30,\"changes_entered\":90,\"confirmed_defects_observed\":20,\"fix_rework_rounds\":20,\"gate_escapes\":2}}\n",
           alpha_runs, alpha_runs);
    return 0;
  }
  if (strcmp(cmd, "gate-escape") == 0) {
    if (!home) return 1;
    char dbp[1024], cntp[1024];
    if (!fmt_path(dbp, sizeof(dbp), home, "/state.sqlite3") ||
        !fmt_path(cntp, sizeof(cntp), home, "/escape.cnt")) return 1;
    int fd = open(dbp, O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW, 0600);
    if (fd < 0) return 1;
    if (write(fd, "e\n", 2) < 0) { close(fd); return 1; }
    (void)fsync(fd);
    close(fd);
    int cnt = 0;
    FILE *fp = fopen(cntp, "r");
    if (fp) {
      if (fscanf(fp, "%d", &cnt) != 1) cnt = 0;
      fclose(fp);
    }
    cnt++;
    fp = fopen(cntp, "w");
    if (fp) {
      fprintf(fp, "%d\n", cnt);
      fclose(fp);
    }
    printf("{\"ok\":true,\"gate_escape_count\":%d}\n", cnt);
    return 0;
  }
  if (strcmp(cmd, "init") == 0) {
    const char *repo = find_arg(argc, argv, "--repo");
    if (!home || !repo) return 1;
    ensure_dir_0700(home);
    char gates[1024], gate_repo[1060], hook[1100];
    if (!fmt_path(gates, sizeof(gates), home, "/gates")) return 1;
    ensure_dir_0700(gates);
    if (!fmt_path(gate_repo, sizeof(gate_repo), gates, "/mock.git")) return 1;
    char *init_argv[] = { "git", "init", "--bare", "-q", gate_repo, NULL };
    if (run_cmd(init_argv) != 0) return 1;
    if (!fmt_path(hook, sizeof(hook), gate_repo, "/hooks/pre-receive")) return 1;
    FILE *hf = fopen(hook, "w");
    if (!hf) return 1;
    fputs("#!/bin/sh\nset -eu\nexec ", hf);
    fprint_sh_quoted(hf, argv[0]);
    fputs(" admit-push\n", hf);
    fclose(hf);
    (void)chmod(hook, 0700);
    char *rem_argv[] = { "git", "-C", (char *)repo, "remote", "add", "gate", gate_repo, NULL };
    if (run_cmd(rem_argv) != 0) return 1;
    printf("{\"ok\":true,\"repo\":\"local/mock\"}\n");
    return 0;
  }
  if (strcmp(cmd, "admit-push") == 0) {
    char buf[256];
    while (fgets(buf, sizeof(buf), stdin) != NULL) {}
    printf("vandv: staged mock branch. Run 'vandv run'\n");
    return 0;
  }
  if (strcmp(cmd, "run") == 0) {
    if (!home) return 1;
    char ldir[1024], blk[1060], rlk[1120], term[1060];
    if (!fmt_path(ldir, sizeof(ldir), home, "/locks")) return 1;
    ensure_dir_0700(ldir);
    if (!fmt_path(blk, sizeof(blk), ldir, "/branch-mock.lock") ||
        !fmt_path(rlk, sizeof(rlk), ldir, "/run-0000000000000000000000000000000000000000000000000000000000000000.lock") ||
        !fmt_path(term, sizeof(term), ldir, "/terminal.flag")) return 1;
    int bfd = open(blk, O_RDWR | O_CREAT | O_NOFOLLOW, 0600);
    if (bfd < 0) return 1;
    if (flock(bfd, LOCK_EX | LOCK_NB) != 0) {
      close(bfd);
      if (env_flag("VANDV_BENCH_MOCK_NO_CONTENTION")) {
        printf("{\"outcome\":\"checks-passed\",\"receipt\":{\"passed\":true}}\n");
        return 0;
      }
      printf("{\"ok\":false,\"exit_code\":11,\"error\":\"contentionRejected\"}\n");
      return 11;
    }
    int rfd = open(rlk, O_RDWR | O_CREAT | O_NOFOLLOW, 0600);
    if (rfd < 0) { close(bfd); return 1; }
    (void)flock(rfd, LOCK_EX | LOCK_NB);
    const char *pdir = getenv("VANDV_BENCH_MOCK_PAUSE_DIR");
    if (pdir && pdir[0]) {
      char ent[1060], pf[1060];
      if (!fmt_path(ent, sizeof(ent), pdir, "/review_entered") ||
          !fmt_path(pf, sizeof(pf), pdir, "/pause_on_review")) {
        close(rfd);
        close(bfd);
        return 1;
      }
      int efd = open(ent, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
      if (efd >= 0) close(efd);
      const char *stale_pid = getenv("VANDV_BENCH_MOCK_STALE_PID");
      if (stale_pid && stale_pid[0]) {
        char apf[1060];
        if (fmt_path(apf, sizeof(apf), pdir, "/agy.pid")) {
          FILE *ap = fopen(apf, "w");
          if (ap) {
            fprintf(ap, "%s\n", stale_pid);
            fclose(ap);
          }
        }
      }
      struct stat pst;
      for (int k = 0; k < 500 && lstat(pf, &pst) == 0; k++) {
        sleep_ms_mock(20);
      }
      if (env_flag("VANDV_BENCH_MOCK_LEAK_CHILD")) {
        pid_t lpid = fork();
        if (lpid == 0) {
          (void)setpgid(0, 0);
          int dn = open("/dev/null", O_RDWR);
          if (dn >= 0) {
            (void)dup2(dn, STDIN_FILENO);
            (void)dup2(dn, STDOUT_FILENO);
            (void)dup2(dn, STDERR_FILENO);
            if (dn > 2) close(dn);
          }
          char *const leak_argv[] = { "/bin/sh", "-c", "sleep 5; true", (char *)pdir, NULL };
          execvp(leak_argv[0], leak_argv);
          _exit(127);
        }
      }
    }
    int tfd = open(term, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
    if (tfd >= 0) close(tfd);
    (void)flock(rfd, LOCK_UN);
    close(rfd);
    (void)flock(bfd, LOCK_UN);
    close(bfd);
    printf("{\"outcome\":\"checks-passed\",\"receipt\":{\"passed\":true}}\n");
    return 0;
  }
  if (strcmp(cmd, "gc") == 0) {
    if (!home) return 1;
    char rlk[1120];
    if (!fmt_path(rlk, sizeof(rlk), home, "/locks/run-0000000000000000000000000000000000000000000000000000000000000000.lock")) return 1;
    int fd = open(rlk, O_RDWR | O_NOFOLLOW);
    if (fd < 0) {
      printf("{\"reaped_lock_files\":[],\"skipped_live_held\":[]}\n");
      return 0;
    }
    if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
      close(fd);
      if (env_flag("VANDV_BENCH_MOCK_GC_LIVE_REAP")) {
        printf("{\"reaped_lock_files\":[\"run-live.lock\"],\"skipped_live_held\":[]}\n");
        return 0;
      }
      printf("{\"reaped_lock_files\":[],\"skipped_live_held\":[\"0000\"]}\n");
      return 0;
    }
    if (env_flag("VANDV_BENCH_MOCK_ORPHAN_LOCK")) {
      (void)flock(fd, LOCK_UN);
      close(fd);
      printf("{\"reaped_lock_files\":[],\"skipped_live_held\":[]}\n");
      return 0;
    }
    (void)unlink(rlk);
    (void)flock(fd, LOCK_UN);
    close(fd);
    printf("{\"reaped_lock_files\":[\"run-0000000000000000000000000000000000000000000000000000000000000000.lock\"],\"skipped_live_held\":[]}\n");
    return 0;
  }
  return 2;
}
EOF
}

run_self_tests() {
  rst_self="$1"
  require_tools
  rst_repo_root="$(resolve_repo_root "$rst_self")"
  st_tmp_base="$(resolve_tmp_base)"

  st_root="$("$TOOL_MKTEMP" -d -- "${st_tmp_base}/vandv-bench-st-XXXXXX")"
  st_tmp_out_json=""
  st_innocent_pid=""
  st_cleanup() {
    if [ -n "$st_innocent_pid" ] && is_pos_int "$st_innocent_pid" && [ "$st_innocent_pid" -gt 1 ]; then
      kill -s KILL -- "$st_innocent_pid" 2>/dev/null || true
      wait "$st_innocent_pid" 2>/dev/null || true
      st_innocent_pid=""
    fi
    if [ -n "$st_tmp_out_json" ]; then
      "$TOOL_RM" -f -- "$st_tmp_out_json" 2>/dev/null || true
    fi
    "$TOOL_CHMOD" -R -- u+w "$st_root" 2>/dev/null || true
    "$TOOL_RM" -rf -- "$st_root" 2>/dev/null || true
  }
  trap st_cleanup EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM

  st_cache="${st_root}/cache"
  "$TOOL_MKDIR" -p -- "$st_cache"
  "$TOOL_CHMOD" -- 0700 "$st_cache"

  mock_clean="${st_root}/mock_vandv"
  mock_lean="${st_root}/mock_vandv_lean"
  mock_audit="${st_root}/mock_vandv_audit"
  mock_audit_inlined="${st_root}/mock_vandv_audit_inlined"
  mock_unknown="${st_root}/mock_vandv_unknown"
  mock_no_anchors="${st_root}/mock_vandv_no_anchors"
  mock_audit_ok="${st_root}/mock_audit_ok"
  mock_audit_fail="${st_root}/mock_audit_fail"
  write_mock_vandv_c "${st_root}/mock_clean.c" "clean"
  write_mock_vandv_c "${st_root}/mock_lean.c" "lean"
  write_mock_vandv_c "${st_root}/mock_audit.c" "vandvaudit"
  write_mock_vandv_c "${st_root}/mock_audit_inlined.c" "vandvaudit-inlined"
  write_mock_vandv_c "${st_root}/mock_unknown.c" "unknown-pkg"
  write_mock_vandv_c "${st_root}/mock_no_anchors.c" "no-anchors"
  printf 'int main(void) { return 0; }\n' > "${st_root}/mock_audit_ok.c"
  printf 'int main(void) { return 1; }\n' > "${st_root}/mock_audit_fail.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_clean" "${st_root}/mock_clean.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_lean" "${st_root}/mock_lean.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_audit" "${st_root}/mock_audit.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_audit_inlined" "${st_root}/mock_audit_inlined.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_unknown" "${st_root}/mock_unknown.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_no_anchors" "${st_root}/mock_no_anchors.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_audit_ok" "${st_root}/mock_audit_ok.c"
  "$TOOL_CC" -std=c11 -O1 -Wall -Wextra -Werror -Wpedantic -o "$mock_audit_fail" "${st_root}/mock_audit_fail.c"
  "$TOOL_CHMOD" -- 0755 "$mock_clean" "$mock_lean" "$mock_audit" "$mock_audit_inlined" "$mock_unknown" "$mock_no_anchors" "$mock_audit_ok" "$mock_audit_fail"

  # Disposable isolated repository without .lake or lakefile.toml so every
  # mock self-test invocation stays 100% isolated from the live checkout,
  # plus a trap lake stub on PATH that fails closed (exit 99) if invoked.
  st_trap_bin="${st_root}/trap-bin"
  "$TOOL_MKDIR" -p -- "$st_trap_bin"
  "$TOOL_CAT" <<'EOF' > "${st_trap_bin}/lake"
#!/bin/sh
printf 'bench-nfr --self-test TRAP: lake must never be invoked\n' >&2
exit 99
EOF
  "$TOOL_CHMOD" -- 0755 "${st_trap_bin}/lake"
  PATH="${st_trap_bin}:${PATH}"
  export PATH

  init_st_fixture_repo() {
    isfr_dir="$1"
    "$TOOL_MKDIR" -p -- "${isfr_dir}/scripts" "${isfr_dir}/tests/cli" "${isfr_dir}/tests/driver" "${isfr_dir}/tests/forge" "${isfr_dir}/csrc/sqlite3"
    run_git "$isfr_dir" init -q -b main
    "$TOOL_CP" -- "$rst_self" "${isfr_dir}/scripts/bench-nfr.sh"
    "$TOOL_CHMOD" -- 0755 "${isfr_dir}/scripts/bench-nfr.sh"
    "$TOOL_CP" -- "${rst_repo_root}/tests/cli/pty_runner.c" "${isfr_dir}/tests/cli/pty_runner.c"
    "$TOOL_CP" -- "${rst_repo_root}/tests/cli/fake-cli-agy.sh" "${isfr_dir}/tests/cli/fake-cli-agy.sh"
    "$TOOL_CP" -- "${rst_repo_root}/tests/driver/fake-driver-agy.sh" "${isfr_dir}/tests/driver/fake-driver-agy.sh"
    "$TOOL_CP" -- "${rst_repo_root}/tests/driver/fake-driver-gh.sh" "${isfr_dir}/tests/driver/fake-driver-gh.sh"
    "$TOOL_CP" -- "${rst_repo_root}/tests/forge/fake-gh.sh" "${isfr_dir}/tests/forge/fake-gh.sh"
    "$TOOL_CHMOD" -- 0755 "${isfr_dir}/tests/cli/fake-cli-agy.sh" "${isfr_dir}/tests/driver/fake-driver-agy.sh" "${isfr_dir}/tests/driver/fake-driver-gh.sh" "${isfr_dir}/tests/forge/fake-gh.sh"
    "$TOOL_LN" -- "${rst_repo_root}/csrc/sqlite3/sqlite3.c" "${isfr_dir}/csrc/sqlite3/sqlite3.c" 2>/dev/null || \
      "$TOOL_CP" -- "${rst_repo_root}/csrc/sqlite3/sqlite3.c" "${isfr_dir}/csrc/sqlite3/sqlite3.c"
    "$TOOL_LN" -- "${rst_repo_root}/csrc/sqlite3/sqlite3.h" "${isfr_dir}/csrc/sqlite3/sqlite3.h" 2>/dev/null || \
      "$TOOL_CP" -- "${rst_repo_root}/csrc/sqlite3/sqlite3.h" "${isfr_dir}/csrc/sqlite3/sqlite3.h"
  }

  st_iso_repo="${st_root}/isolated-repo"
  init_st_fixture_repo "$st_iso_repo"
  st_iso_self="${st_iso_repo}/scripts/bench-nfr.sh"

  # Pre-populate build cache once so all self-test invocations stay fast.
  export VANDV_BENCH_BUILD_CACHE="$st_cache"
  export VANDV_BENCH_MOCK_RUNS=250
  # For total_runs=250: n_gamma=35, n_beta=62, n_alpha=153.
  export VANDV_BENCH_MOCK_ALPHA_RUNS=153

  expect_usage_2() {
    eu_label="$1"
    shift
    eu_rc=0
    ( cd -- "$st_iso_repo" && "$TOOL_SH" "$st_iso_self" "$@" >/dev/null 2>&1 ) || eu_rc=$?
    if [ "$eu_rc" -ne 2 ]; then
      fail "self-test (${eu_label}): expected exit 2, got ${eu_rc}"
    fi
  }

  expect_usage_2 "unknown-flag" --not-a-real-flag
  expect_usage_2 "bare-double-dash" --
  expect_usage_2 "small-runs" --runs 100
  expect_usage_2 "leading-zero-runs" --runs 0280
  expect_usage_2 "both-stdout-formats" --json --markdown
  expect_usage_2 "invalid-startup-ms" --max-startup-ms notanumber
  expect_usage_2 "leading-zero-startup-ms" --max-startup-ms 020
  expect_usage_2 "empty-out-json" --out-json ""
  expect_usage_2 "blank-out-json" --out-json "   "
  expect_usage_2 "equals-empty-out-json" --out-json=
  expect_usage_2 "empty-out-markdown" --out-markdown ""
  expect_usage_2 "empty-bin" --bin ""
  expect_usage_2 "empty-audit-bin" --audit-bin ""
  expect_usage_2 "same-output-paths" --out-json "${st_root}/same.out" --out-markdown "${st_root}/./same.out"
  expect_usage_2 "self-test-with-extra-opt" --self-test --json

  # Symlink output file refusal safety probe.
  sym_target="${st_root}/sym_target.json"
  sym_link="${st_root}/sym_out.json"
  printf 'untouched\n' > "$sym_target"
  "$TOOL_LN" -s -- "$sym_target" "$sym_link"
  sym_rc=0
  ( cd -- "$st_iso_repo" && "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" --out-json "$sym_link" >/dev/null 2>&1 ) || sym_rc=$?
  if [ "$sym_rc" -eq 0 ] || [ "$("$TOOL_CAT" -- "$sym_target")" != "untouched" ]; then
    fail "self-test (symlink-out-refusal): expected non-zero refusal without mutating symlink target"
  fi

  # Symlink parent directory output refusal + trailing-slash TMPDIR symlink refusal probes.
  real_sub="${st_root}/real_sub"
  sym_sub="${st_root}/sym_sub"
  "$TOOL_MKDIR" -p -- "$real_sub"
  "$TOOL_LN" -s -- "$real_sub" "$sym_sub"
  sym_dir_rc=0
  ( cd -- "$st_iso_repo" && "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" --out-json "${sym_sub}/out.json" >/dev/null 2>&1 ) || sym_dir_rc=$?
  if [ "$sym_dir_rc" -eq 0 ] || [ -e "${real_sub}/out.json" ]; then
    fail "self-test (symlink-parent-dir-refusal): expected non-zero refusal on symlinked output parent dir"
  fi
  for sym_tmp_arg in "$sym_sub" "${sym_sub}/"; do
    sym_tmp_err="${st_root}/sym_tmp.err"
    sym_tmp_rc=0
    ( cd -- "$st_iso_repo" && TMPDIR="$sym_tmp_arg" "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" --iterations 3 --warmup 1 --wal-commits 2 --runs 250 >/dev/null 2>"$sym_tmp_err" ) || sym_tmp_rc=$?
    if [ "$sym_tmp_rc" -eq 0 ] || ! "$TOOL_GREP" -Fq -- "refusing symlink TMPDIR" "$sym_tmp_err"; then
      "$TOOL_CAT" -- "$sym_tmp_err" >&2 || true
      fail "self-test (symlink-tmpdir-refusal ${sym_tmp_arg}): expected fail-closed symlink TMPDIR refusal"
    fi
  done

  # Relative TMPDIR and hostile VANDV_BENCH_BUILD_CACHE fail-closed probes.
  expect_env_refusal() {
    eer_label="$1"
    eer_expect="$2"
    shift 2
    eer_err="${st_root}/ref_${eer_label}.err"
    eer_rc=0
    ( cd -- "$st_iso_repo" && "$@" --bin "$mock_clean" --audit-bin "$mock_audit_ok" --iterations 3 --warmup 1 --wal-commits 2 --runs 250 >/dev/null 2>"$eer_err" ) || eer_rc=$?
    if [ "$eer_rc" -eq 0 ] || ! "$TOOL_GREP" -Fq -- "$eer_expect" "$eer_err"; then
      "$TOOL_CAT" -- "$eer_err" >&2 || true
      fail "self-test (${eer_label}): expected fail-closed refusal matching '${eer_expect}'"
    fi
  }

  expect_audit_refusal() {
    ear_label="$1"
    ear_expect="$2"
    shift 2
    ear_err="${st_root}/ref_${ear_label}.err"
    ear_rc=0
    ( cd -- "$st_iso_repo" && "$@" --bin "$mock_clean" --iterations 3 --warmup 1 --wal-commits 2 --runs 250 >/dev/null 2>"$ear_err" ) || ear_rc=$?
    if [ "$ear_rc" -eq 0 ] || ! "$TOOL_GREP" -Fq -- "$ear_expect" "$ear_err"; then
      "$TOOL_CAT" -- "$ear_err" >&2 || true
      fail "self-test (${ear_label}): expected fail-closed refusal matching '${ear_expect}'"
    fi
  }

  expect_env_refusal "relative-tmpdir" "TMPDIR must be an absolute path" \
    "$TOOL_ENV" TMPDIR="relative-tmp" "$TOOL_SH" "$st_iso_self"
  expect_env_refusal "build-cache-symlink" "refusing symlink VANDV_BENCH_BUILD_CACHE" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="$sym_sub" "$TOOL_SH" "$st_iso_self"
  expect_env_refusal "build-cache-multiline" "contains line break" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="${st_root}${SCRIPT_NL}bad" "$TOOL_SH" "$st_iso_self"
  expect_env_refusal "build-cache-nondir" "is not an existing directory" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="$sym_target" "$TOOL_SH" "$st_iso_self"
  expect_env_refusal "build-cache-relative" "must be an absolute path" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="relative-cache" "$TOOL_SH" "$st_iso_self"

  perm_cache="${st_root}/perm_cache"
  "$TOOL_MKDIR" -p -- "$perm_cache"
  "$TOOL_CHMOD" -- 0755 "$perm_cache"
  expect_env_refusal "build-cache-permissive-mode" "must have owner-only permissions" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="$perm_cache" "$TOOL_SH" "$st_iso_self"

  unstamped_cache="${st_root}/unstamped_cache"
  "$TOOL_MKDIR" -p -- "$unstamped_cache"
  "$TOOL_CHMOD" -- 0700 "$unstamped_cache"
  printf '#!/bin/sh\nexit 0\n' > "${unstamped_cache}/pty_runner"
  "$TOOL_CHMOD" -- 0700 "${unstamped_cache}/pty_runner"
  expect_env_refusal "build-cache-unstamped-binary" "refusing untrusted unstamped binary" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="$unstamped_cache" "$TOOL_SH" "$st_iso_self"

  # Existing symlink, broken symlink, non-executable, and directory --audit-bin refusals.
  audit_sym="${st_root}/audit_sym"
  audit_broken_sym="${st_root}/audit_broken_sym"
  audit_nonexec="${st_root}/audit_nonexec"
  "$TOOL_LN" -s -- "$mock_audit_ok" "$audit_sym"
  "$TOOL_LN" -s -- /nonexistent-audit-target "$audit_broken_sym"
  "$TOOL_CP" -- "$mock_audit_ok" "$audit_nonexec"
  "$TOOL_CHMOD" -- 0644 "$audit_nonexec"
  expect_audit_refusal "explicit-audit-bin-symlink" "refusing symlink vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self" --audit-bin "$audit_sym"
  expect_audit_refusal "explicit-audit-bin-symlink-required" "refusing symlink vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self" --audit-bin "$audit_sym" --require-audit
  expect_audit_refusal "explicit-audit-bin-broken-symlink" "refusing symlink vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self" --audit-bin "$audit_broken_sym"
  expect_audit_refusal "explicit-audit-bin-nonexec" "refusing non-regular or non-executable vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self" --audit-bin "$audit_nonexec"
  expect_audit_refusal "explicit-audit-bin-dir" "refusing non-regular or non-executable vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self" --audit-bin "$real_sub"

  # 1. Positive pass test (validates JSON, Markdown, zero local paths, exit 0)
  #    inside a hostile TMPDIR with spaces and a leading-dash directory segment,
  #    also proving stale non-matching PIDs in agy.pid are never blindly killed
  #    and /tmp output target works on both macOS (/tmp -> private/tmp) and Linux.
  hostile_st_tmp="${st_root}/-hostile bench dir"
  "$TOOL_MKDIR" -p -- "$hostile_st_tmp"
  pos_json="${hostile_st_tmp}/-pos report.json"
  pos_md="${hostile_st_tmp}/-pos report.md"
  "$TOOL_SH" -c 'exec sleep 30' >/dev/null 2>&1 &
  st_innocent_pid=$!
  if ! ( cd -- "$st_iso_repo" && TMPDIR="$hostile_st_tmp" VANDV_BENCH_MOCK_STALE_PID="$st_innocent_pid" "$TOOL_SH" "$st_iso_self" \
      --bin "$mock_clean" \
      --audit-bin "$mock_audit_ok" \
      --iterations 5 \
      --warmup 1 \
      --wal-commits 3 \
      --runs 250 \
      --out-json "$pos_json" \
      --out-markdown "$pos_md" >/dev/null ); then
    fail "self-test (positive-pass): expected exit 0"
  fi
  if ! kill -s 0 -- "$st_innocent_pid" 2>/dev/null; then
    fail "self-test (stale-pid-safety): cleanup_inner killed an unrelated process from stale agy.pid"
  fi
  kill -s KILL -- "$st_innocent_pid" 2>/dev/null || true
  wait "$st_innocent_pid" 2>/dev/null || true
  st_innocent_pid=""

  # Verify --out-json directly under /tmp works cleanly on macOS (/tmp -> private/tmp) and Linux.
  st_tmp_out_json="$("$TOOL_MKTEMP" -- /tmp/vandv-nfr-st-tmpout-XXXXXX)"
  if ! ( cd -- "$st_iso_repo" && "$TOOL_SH" "$st_iso_self" \
      --bin "$mock_clean" \
      --audit-bin "$mock_audit_ok" \
      --iterations 3 \
      --warmup 1 \
      --wal-commits 2 \
      --runs 250 \
      --out-json "$st_tmp_out_json" >/dev/null ); then
    fail "self-test (macos-tmp-out-json): expected --out-json under /tmp to succeed"
  fi
  jq -e '.passed == true' -- "$st_tmp_out_json" >/dev/null || fail "self-test (macos-tmp-out-json): invalid JSON written under /tmp"
  "$TOOL_RM" -f -- "$st_tmp_out_json"
  st_tmp_out_json=""
  jq -e '
    .schema_version == 1 and
    .passed == true and
    (.failures | length) == 0 and
    .footprint.passed == true and
    .footprint.audit_required == true and
    .footprint.audit_ran == true and
    .footprint.audit_passed == true and
    .footprint.nm_anchors_ok == true and
    .footprint.nm_initializers_checked >= 4 and
    .footprint.nm_disallowed_initializers == 0 and
    .footprint.nm_forbidden_symbols == 0 and
    .startup.passed == true and
    .status.passed == true and
    .status.cold_absent_home.cold_home_files_created == 0 and
    .wal_and_stats.passed == true and
    .wal_and_stats.migrate_db.migrated_changesets == 250 and
    .liveness_and_hygiene.passed == true and
    .liveness_and_hygiene.false_dead_probes == 0 and
    .liveness_and_hygiene.leaked_child_processes == 0 and
    .liveness_and_hygiene.orphaned_run_lock_files == 0
  ' -- "$pos_json" >/dev/null || fail "self-test (positive-pass): JSON assertions failed"
  "$TOOL_GREP" -Fq -- "| NFR Metric |" "$pos_md" || fail "self-test (positive-pass): Markdown table header missing"
  "$TOOL_GREP" -Fq -- "Overall Verdict:** \`PASS\`" "$pos_md" || fail "self-test (positive-pass): Markdown PASS verdict missing"
  "$TOOL_GREP" -Fq -- "vandv-audit: pass" "$pos_md" || fail "self-test (positive-pass): Markdown missing vandv-audit: pass"

  # 1b. Tampered cached binary refusal (after positive-pass populated st_cache).
  tamper_cache="${st_root}/tamper_cache"
  "$TOOL_MKDIR" -p -- "$tamper_cache"
  "$TOOL_CHMOD" -- 0700 "$tamper_cache"
  for tc_f in "$st_cache"/*; do
    [ -f "$tc_f" ] || continue
    tc_base="$("$TOOL_BASENAME" -- "$tc_f")"
    "$TOOL_CP" -- "$tc_f" "${tamper_cache}/${tc_base}"
    case "$tc_base" in
      *.stamp) "$TOOL_CHMOD" -- 0600 "${tamper_cache}/${tc_base}" ;;
      *) "$TOOL_CHMOD" -- 0700 "${tamper_cache}/${tc_base}" ;;
    esac
  done
  tc_bh_mutated=0
  for tc_bh in "${tamper_cache}"/bench_helper.*.*; do
    if [ -f "$tc_bh" ]; then
      printf 'X' >> "$tc_bh"
      "$TOOL_CHMOD" -- 0700 "$tc_bh"
      tc_bh_mutated=1
    fi
  done
  if [ "$tc_bh_mutated" -ne 1 ]; then
    fail "self-test (build-cache-tampered-binary): expected populated bench_helper cache artifact"
  fi
  expect_env_refusal "build-cache-tampered-binary" "SHA-256 mismatch for cached binary" \
    "$TOOL_ENV" VANDV_BENCH_BUILD_CACHE="$tamper_cache" "$TOOL_SH" "$st_iso_self"

  # 1c. Positive hostile-environment regression probe: comma-decimal locale
  #     (LC_ALL/LC_NUMERIC=de_DE.UTF-8), hostile CDPATH/GREP_OPTIONS/POSIXLY_CORRECT/
  #     GH_REPO/GIT_DIR/ENV/BASH_ENV/TZ, relative script invocation, and fractional
  #     dot-decimal threshold must still emit valid dot-decimal JSON + Markdown + exit 0.
  loc_json="${st_root}/hostile_env.json"
  loc_md="${st_root}/hostile_env.md"
  loc_stdout="${st_root}/hostile_env.stdout"
  if ! ( cd -- "$st_iso_repo" && "$TOOL_ENV" \
      LC_ALL=de_DE.UTF-8 \
      LC_NUMERIC=de_DE.UTF-8 \
      LANG=de_DE.UTF-8 \
      TZ=Europe/Berlin \
      CDPATH="/tmp:${st_iso_repo}" \
      GREP_OPTIONS=--line-number \
      POSIXLY_CORRECT=1 \
      GH_REPO=evil/collision \
      GIT_DIR=/nonexistent-git-dir \
      ENV=/nonexistent-env-script \
      BASH_ENV=/nonexistent-bash-env-script \
      "$TOOL_SH" scripts/bench-nfr.sh \
        --bin "$mock_clean" \
        --audit-bin "$mock_audit_ok" \
        --iterations 3 \
        --warmup 1 \
        --wal-commits 2 \
        --runs 250 \
        --max-startup-ms 19.5 \
        --out-json "$loc_json" \
        --out-markdown "$loc_md" > "$loc_stdout" ); then
    fail "self-test (hostile-env-locale-cdpath): expected exit 0 under de_DE.UTF-8 and hostile CDPATH"
  fi
  jq -e '
    .schema_version == 1 and
    .passed == true and
    (.failures | length) == 0 and
    (.footprint.binary_mib | type == "number" and . > 0) and
    (.footprint.headroom_pct | type == "number") and
    (.startup.version.threshold_ms == 19.5) and
    (.startup.version.median_ms | type == "number" and . >= 0) and
    .liveness_and_hygiene.passed == true
  ' -- "$loc_json" >/dev/null || fail "self-test (hostile-env-locale-cdpath): invalid dot-decimal JSON under hostile env"
  "$TOOL_GREP" -Eq -- '[0-9]+\.[0-9]+ MiB' "$loc_md" || fail "self-test (hostile-env-locale-cdpath): Markdown missing dot-decimal MiB"
  "$TOOL_GREP" -Eq -- '[0-9]+\.[0-9]+ ms' "$loc_md" || fail "self-test (hostile-env-locale-cdpath): Markdown missing dot-decimal ms"
  if "$TOOL_GREP" -Eq -- '[0-9]+,[0-9]+ (MiB|ms|%)' "$loc_md"; then
    fail "self-test (hostile-env-locale-cdpath): Markdown leaked comma-decimal numbers"
  fi
  loc_first_line="$("$TOOL_HEAD" -n 1 -- "$loc_stdout")"
  case "$loc_first_line" in
    "## \`vandv\` NFR Benchmark Summary ("*")") ;;
    *) fail "self-test (hostile-env-locale-cdpath): unexpected stdout prefix (possible CDPATH pollution): ${loc_first_line}" ;;
  esac

  # 1d. Positive optional-audit skip probe: truly absent default vandv-audit
  #     without --require-audit or --audit-bin skips cleanly with honest booleans.
  opt_audit_json="${st_root}/opt_audit_skip.json"
  opt_audit_md="${st_root}/opt_audit_skip.md"
  if ! ( cd -- "$st_iso_repo" && "$TOOL_SH" "$st_iso_self" \
      --bin "$mock_clean" \
      --iterations 3 \
      --warmup 1 \
      --wal-commits 2 \
      --runs 250 \
      --out-json "$opt_audit_json" \
      --out-markdown "$opt_audit_md" >/dev/null ); then
    fail "self-test (default-absent-optional-audit): expected exit 0 when default vandv-audit is absent without --require-audit"
  fi
  jq -e '
    .schema_version == 1 and
    .passed == true and
    (.failures | length) == 0 and
    .footprint.passed == true and
    .footprint.audit_required == false and
    .footprint.audit_ran == false and
    .footprint.audit_passed == false
  ' -- "$opt_audit_json" >/dev/null || fail "self-test (default-absent-optional-audit): unexpected audit booleans"
  "$TOOL_GREP" -Fq -- "vandv-audit: skipped (not built)" "$opt_audit_md" || fail "self-test (default-absent-optional-audit): Markdown missing skipped (not built)"
  "$TOOL_GREP" -Eq -- "^\\| Production \`Init\`/\`Std\` purity \\|.*\\| PASS \\|\$" "$opt_audit_md" || fail "self-test (default-absent-optional-audit): Markdown purity row did not show PASS"

  # 1e. Positive read-only unbuilt checkout with lakefile.toml and trap lake on PATH:
  #     must never invoke lake or create .lake in the repository checkout.
  ro_lake_repo="${st_root}/ro-lake-repo"
  init_st_fixture_repo "$ro_lake_repo"
  if [ -f "${rst_repo_root}/lakefile.toml" ] && [ ! -L "${rst_repo_root}/lakefile.toml" ]; then
    "$TOOL_CP" -- "${rst_repo_root}/lakefile.toml" "${ro_lake_repo}/lakefile.toml"
  else
    printf 'name = "vandv-selftest"\n' > "${ro_lake_repo}/lakefile.toml"
  fi
  "$TOOL_CHMOD" -- 0555 "$ro_lake_repo"
  ro_lake_json="${st_root}/ro_lake.json"
  ro_lake_rc=0
  ( cd -- "$ro_lake_repo" && "$TOOL_SH" "${ro_lake_repo}/scripts/bench-nfr.sh" \
      --bin "$mock_clean" \
      --audit-bin "$mock_audit_ok" \
      --iterations 3 \
      --warmup 1 \
      --wal-commits 2 \
      --runs 250 \
      --out-json "$ro_lake_json" >/dev/null ) || ro_lake_rc=$?
  "$TOOL_CHMOD" -- 0755 "$ro_lake_repo"
  if [ "$ro_lake_rc" -ne 0 ] || [ -e "${ro_lake_repo}/.lake" ] || [ -L "${ro_lake_repo}/.lake" ]; then
    fail "self-test (readonly-unbuilt-lakefile-no-mutation): expected exit 0 with zero .lake creation (rc=${ro_lake_rc})"
  fi
  jq -e '.passed == true and .footprint.passed == true and .footprint.audit_ran == true and .footprint.audit_passed == true' -- "$ro_lake_json" >/dev/null || \
    fail "self-test (readonly-unbuilt-lakefile-no-mutation): invalid JSON report"

  expect_bench_fail() {
    ebf_label="$1"
    ebf_jq_check="$2"
    ebf_out_json="${st_root}/fail_${ebf_label}.json"
    shift 2
    ebf_rc=0
    ( cd -- "$st_iso_repo" && "$@" --out-json "$ebf_out_json" >/dev/null 2>"${st_root}/fail_${ebf_label}.err" ) || ebf_rc=$?
    if [ "$ebf_rc" -eq 0 ]; then
      fail "self-test (${ebf_label}): expected non-zero exit on deliberate break"
    fi
    if [ ! -s "$ebf_out_json" ]; then
      "$TOOL_CAT" -- "${st_root}/fail_${ebf_label}.err" >&2 || true
      fail "self-test (${ebf_label}): missing JSON report"
    fi
    if ! jq -e "$ebf_jq_check" -- "$ebf_out_json" >/dev/null 2>&1; then
      "$TOOL_CAT" -- "$ebf_out_json" >&2
      fail "self-test (${ebf_label}): JSON did not match expected failure predicate: ${ebf_jq_check}"
    fi
  }

  # 2. Deliberate-break: binary size threshold exceeded
  expect_bench_fail "size-exceeded" \
    '.passed == false and .footprint.size_ok == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-binary-bytes 1024

  # 3. Deliberate-break: forbidden Lean/Lake symbol linked into binary
  expect_bench_fail "lean-symbol-leak" \
    '.passed == false and .footprint.zero_lean_lake_symbols == false and .footprint.nm_disallowed_initializers >= 1' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_lean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 3b. Deliberate-break: forbidden VandVAudit initializer linked into binary
  expect_bench_fail "vandvaudit-init-leak" \
    '.passed == false and .footprint.zero_lean_lake_symbols == false and .footprint.nm_disallowed_initializers >= 1' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_audit" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 3c. Deliberate-break: LTO-inlined VandVAudit runtime symbol without initializer
  expect_bench_fail "vandvaudit-inlined-leak" \
    '.passed == false and .footprint.zero_lean_lake_symbols == false and .footprint.nm_forbidden_symbols >= 1' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_audit_inlined" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 3d. Deliberate-break: unknown package initializer rejected by strict closed allowlist
  expect_bench_fail "unknown-pkg-allowlist" \
    '.passed == false and .footprint.zero_lean_lake_symbols == false and .footprint.nm_disallowed_initializers >= 1' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_unknown" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 3e. Deliberate-break: stripped/stub binary missing required Init/VandV* anchors
  expect_bench_fail "missing-nm-anchors" \
    '.passed == false and .footprint.nm_anchors_ok == false and .footprint.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_no_anchors" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 4. Deliberate-break: warm startup latency threshold exceeded
  expect_bench_fail "startup-threshold" \
    '.passed == false and .startup.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-startup-ms 0.0001

  # 5. Deliberate-break: cold status creates VANDV_HOME files
  expect_bench_fail "cold-status-mutation" \
    '.passed == false and .status.cold_absent_home.cold_home_files_created > 0 and .status.passed == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_DIRTY_COLD=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 6. Deliberate-break: status latency threshold exceeded
  expect_bench_fail "status-threshold" \
    '.passed == false and .status.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-status-ms 0.0001

  # 7. Deliberate-break: stats --fv latency threshold exceeded
  expect_bench_fail "stats-threshold" \
    '.passed == false and .wal_and_stats.stats_fv_json.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-stats-ms 0.0001

  # 8. Deliberate-break: WAL commit latency threshold exceeded
  expect_bench_fail "wal-threshold" \
    '.passed == false and .wal_and_stats.wal_commit_gate_escape.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-wal-commit-ms 0.0001

  # 9. Deliberate-break: false-dead probe under live FailFast lock
  expect_bench_fail "false-dead-probe" \
    '.passed == false and .liveness_and_hygiene.false_dead_probes > 0' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_FALSE_DEAD=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 10. Deliberate-break: orphaned run lock left after vandv gc
  expect_bench_fail "orphaned-lock-after-gc" \
    '.passed == false and .liveness_and_hygiene.orphaned_run_lock_files > 0' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_ORPHAN_LOCK=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 11. Deliberate-break: leaked child process after vandv run exit inside a
  #     TMPDIR path containing 'awk' ('hawk'), plus verify cleanup_inner reaped it.
  hawk_tmp="${st_root}/hawk-leak-tmp"
  "$TOOL_MKDIR" -p -- "$hawk_tmp"
  expect_bench_fail "leaked-child-process" \
    '.passed == false and .liveness_and_hygiene.leaked_child_processes > 0 and .liveness_and_hygiene.passed == false' \
    "$TOOL_ENV" TMPDIR="$hawk_tmp" VANDV_BENCH_MOCK_LEAK_CHILD=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250
  hawk_strays="$(find_tagged_pids "$hawk_tmp")"
  if [ -n "$hawk_strays" ]; then
    fail "self-test (leaked-child-reap): cleanup_inner left stray process(es) alive: ${hawk_strays}"
  fi

  # 12. Deliberate-break: --require-audit with missing explicit vandv-audit binary
  #     must keep audit_ran=false, audit_required=true, and render missing (required).
  req_audit_md="${st_root}/fail_missing_req_audit.md"
  expect_bench_fail "missing-required-audit" \
    '.passed == false and .footprint.passed == false and .footprint.audit_required == true and .footprint.audit_ran == false and .footprint.audit_passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin /nonexistent-audit-for-mock --require-audit \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$req_audit_md"
  "$TOOL_GREP" -Fq -- "vandv-audit: missing (required)" "$req_audit_md" || fail "self-test (missing-required-audit): Markdown missing 'vandv-audit: missing (required)'"
  "$TOOL_GREP" -Eq -- "^\\| Production \`Init\`/\`Std\` purity \\|.*\\| FAIL \\|\$" "$req_audit_md" || fail "self-test (missing-required-audit): Markdown purity row did not show FAIL"

  # 12b. Deliberate-break: --require-audit with absent default .lake/build/bin/vandv-audit
  def_req_audit_md="${st_root}/fail_default_missing_req_audit.md"
  expect_bench_fail "default-missing-required-audit" \
    '.passed == false and .footprint.passed == false and .footprint.audit_required == true and .footprint.audit_ran == false and .footprint.audit_passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --require-audit \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$def_req_audit_md"
  "$TOOL_GREP" -Fq -- "vandv-audit: missing (required)" "$def_req_audit_md" || fail "self-test (default-missing-required-audit): Markdown missing 'vandv-audit: missing (required)'"
  "$TOOL_GREP" -Eq -- "^\\| Production \`Init\`/\`Std\` purity \\|.*\\| FAIL \\|\$" "$def_req_audit_md" || fail "self-test (default-missing-required-audit): Markdown purity row did not show FAIL"

  # 12c. Deliberate-break: explicit missing --audit-bin WITHOUT --require-audit must fail closed
  exp_miss_audit_md="${st_root}/fail_explicit_missing_audit.md"
  expect_bench_fail "explicit-missing-audit-no-require" \
    '.passed == false and .footprint.passed == false and .footprint.audit_required == true and .footprint.audit_ran == false and .footprint.audit_passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin /nonexistent-audit-for-mock \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$exp_miss_audit_md"
  "$TOOL_GREP" -Fq -- "vandv-audit: missing (required)" "$exp_miss_audit_md" || fail "self-test (explicit-missing-audit-no-require): Markdown missing 'vandv-audit: missing (required)'"
  "$TOOL_GREP" -Eq -- "^\\| Production \`Init\`/\`Std\` purity \\|.*\\| FAIL \\|\$" "$exp_miss_audit_md" || fail "self-test (explicit-missing-audit-no-require): Markdown purity row did not show FAIL"

  # 12d. Deliberate-break: failing vandv-audit binary sets audit_ran=true, audit_passed=false
  fail_audit_md="${st_root}/fail_audit_bin.md"
  expect_bench_fail "failing-audit-binary" \
    '.passed == false and .footprint.passed == false and .footprint.audit_required == true and .footprint.audit_ran == true and .footprint.audit_passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_fail" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$fail_audit_md"
  "$TOOL_GREP" -Fq -- "vandv-audit: fail" "$fail_audit_md" || fail "self-test (failing-audit-binary): Markdown missing 'vandv-audit: fail'"
  "$TOOL_GREP" -Eq -- "^\\| Production \`Init\`/\`Std\` purity \\|.*\\| FAIL \\|\$" "$fail_audit_md" || fail "self-test (failing-audit-binary): Markdown purity row did not show FAIL"

  # Default .lake/build/bin/vandv-audit symlink & non-executable refusals without --require-audit.
  "$TOOL_MKDIR" -p -- "${st_iso_repo}/.lake/build/bin"
  "$TOOL_LN" -s -- "$mock_audit_ok" "${st_iso_repo}/.lake/build/bin/vandv-audit"
  expect_audit_refusal "default-audit-bin-symlink" "refusing symlink vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self"
  "$TOOL_RM" -f -- "${st_iso_repo}/.lake/build/bin/vandv-audit"
  "$TOOL_CP" -- "$mock_audit_ok" "${st_iso_repo}/.lake/build/bin/vandv-audit"
  "$TOOL_CHMOD" -- 0644 "${st_iso_repo}/.lake/build/bin/vandv-audit"
  expect_audit_refusal "default-audit-bin-nonexec" "refusing non-regular or non-executable vandv-audit binary path" \
    "$TOOL_SH" "$st_iso_self"
  "$TOOL_RM" -rf -- "${st_iso_repo}/.lake"

  # 13. Deliberate-break: migrate db duration threshold exceeded
  expect_bench_fail "migrate-threshold" \
    '.passed == false and .wal_and_stats.migrate_db.passed == false' \
    "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --max-migrate-ms 0.0001

  # 14. Deliberate-break: non-0600 custody DB permissions rejected fail-closed
  expect_bench_fail "bad-custody-perms" \
    '.passed == false and .liveness_and_hygiene.permissions_ok == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_BAD_PERMS=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 15. Deliberate-break: missing FailFast contention exit 11 rejected fail-closed
  expect_bench_fail "contention-bypass" \
    '.passed == false and .liveness_and_hygiene.failfast_contention_ok == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_NO_CONTENTION=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 16. Deliberate-break: machine-local path leak rejected BEFORE writing --out-json
  leak_out_json="${st_root}/fail_path_leak.json"
  leak_err="${st_root}/fail_path_leak.err"
  leak_rc=0
  ( cd -- "$st_iso_repo" && "$TOOL_ENV" VANDV_BENCH_MOCK_LEAK_PATH=1 "$TOOL_SH" "$st_iso_self" \
      --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 \
      --out-json "$leak_out_json" >/dev/null 2>"$leak_err" ) || leak_rc=$?
  if [ "$leak_rc" -eq 0 ] || [ -e "$leak_out_json" ] || ! "$TOOL_GREP" -Fq -- "leaked" "$leak_err"; then
    "$TOOL_CAT" -- "$leak_err" >&2 || true
    fail "self-test (machine-path-leak): expected non-zero fail-closed refusal before writing output"
  fi

  # 17. Deliberate-break: non-latency --version output mismatch flips startup & Markdown FAIL
  bad_ver_md="${st_root}/fail_bad_ver.md"
  expect_bench_fail "bad-version-output" \
    '.passed == false and .startup.version.passed == false and .startup.passed == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_BAD_VERSION=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$bad_ver_md"
  "$TOOL_GREP" -Fq -- "| Warm CLI \`vandv --version\` |" "$bad_ver_md" || fail "self-test (bad-version-output): Markdown version row missing"
  "$TOOL_GREP" -Eq -- "^\\| Warm CLI \`vandv --version\` \\|.*\\| FAIL \\|\$" "$bad_ver_md" || fail "self-test (bad-version-output): Markdown version row did not show FAIL"

  # 18. Deliberate-break: non-latency capabilities schema mismatch flips startup.capabilities_json.passed
  expect_bench_fail "bad-caps-schema" \
    '.passed == false and .startup.capabilities_json.passed == false and .startup.passed == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_BAD_CAPS=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250

  # 19. Deliberate-break: live vandv gc reaping held lock flips liveness_and_hygiene & Markdown FAIL
  bad_gc_md="${st_root}/fail_bad_gc_live.md"
  expect_bench_fail "gc-reaped-live-lock" \
    '.passed == false and .liveness_and_hygiene.gc_live_ok == false and .liveness_and_hygiene.passed == false' \
    "$TOOL_ENV" VANDV_BENCH_MOCK_GC_LIVE_REAP=1 "$TOOL_SH" "$st_iso_self" --bin "$mock_clean" --audit-bin "$mock_audit_ok" \
      --iterations 3 --warmup 1 --wal-commits 2 --runs 250 --out-markdown "$bad_gc_md"
  "$TOOL_GREP" -Eq -- "^\\| Live \`FailFast\` lock & terminal liveness \\|.*\\| FAIL \\|\$" "$bad_gc_md" || fail "self-test (gc-reaped-live-lock): Markdown liveness row did not show FAIL"

  unset VANDV_BENCH_BUILD_CACHE VANDV_BENCH_MOCK_RUNS VANDV_BENCH_MOCK_ALPHA_RUNS
  trap - EXIT HUP INT TERM
  st_cleanup
  printf 'bench-nfr --self-test: OK (4 positive + 34 usage/safety + 25 deliberate-break probes passed)\n'
  exit 0
}

# Internal detached entry point.
if [ "${1:-}" = "--inner" ]; then
  shift
  if [ "$#" -ne 18 ]; then
    fail "internal --inner invocation requires 18 arguments, got $#"
  fi
  run_inner_benchmark "$@"
fi

# Parse CLI arguments.
orig_argc="$#"
opt_json=0
opt_md=0
opt_out_json=""
opt_out_md=""
opt_bin=""
opt_audit_bin=""
opt_audit_explicit=0
opt_require_audit=0
opt_self_test=0
opt_iters="$DEFAULT_ITERATIONS"
opt_warmup="$DEFAULT_WARMUP"
opt_wal_commits="$DEFAULT_WAL_COMMITS"
opt_runs="$DEFAULT_SYNTHETIC_RUNS"
opt_max_bytes="$DEFAULT_MAX_BINARY_BYTES"
opt_max_startup="$DEFAULT_MAX_STARTUP_MS"
opt_max_status="$DEFAULT_MAX_STATUS_MS"
opt_max_stats="$DEFAULT_MAX_STATS_MS"
opt_max_wal="$DEFAULT_MAX_WAL_COMMIT_MS"
opt_max_migrate="$DEFAULT_MAX_MIGRATE_MS"

need_val() {
  if [ "$2" -lt 2 ] || [ -z "${3:-}" ]; then
    printf 'bench-nfr: %s requires a non-empty value\n' "$1" >&2
    usage
    exit 2
  fi
  if has_line_break "$3"; then
    printf 'bench-nfr: %s value must not contain line breaks\n' "$1" >&2
    usage
    exit 2
  fi
  case "$3" in
    *[![:space:]]*) ;;
    *)
      printf 'bench-nfr: %s requires a non-blank value\n' "$1" >&2
      usage
      exit 2
      ;;
  esac
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --json)
      opt_json=1
      shift
      ;;
    --markdown)
      opt_md=1
      shift
      ;;
    --out-json)
      need_val "$1" "$#" "${2:-}"
      opt_out_json="$2"
      shift 2
      ;;
    --out-markdown)
      need_val "$1" "$#" "${2:-}"
      opt_out_md="$2"
      shift 2
      ;;
    --bin)
      need_val "$1" "$#" "${2:-}"
      opt_bin="$2"
      shift 2
      ;;
    --audit-bin)
      need_val "$1" "$#" "${2:-}"
      opt_audit_bin="$2"
      opt_audit_explicit=1
      shift 2
      ;;
    --require-audit)
      opt_require_audit=1
      shift
      ;;
    --iterations)
      need_val "$1" "$#" "${2:-}"
      opt_iters="$2"
      shift 2
      ;;
    --warmup)
      need_val "$1" "$#" "${2:-}"
      opt_warmup="$2"
      shift 2
      ;;
    --wal-commits)
      need_val "$1" "$#" "${2:-}"
      opt_wal_commits="$2"
      shift 2
      ;;
    --runs)
      need_val "$1" "$#" "${2:-}"
      opt_runs="$2"
      shift 2
      ;;
    --max-binary-bytes)
      need_val "$1" "$#" "${2:-}"
      opt_max_bytes="$2"
      shift 2
      ;;
    --max-startup-ms)
      need_val "$1" "$#" "${2:-}"
      opt_max_startup="$2"
      shift 2
      ;;
    --max-status-ms)
      need_val "$1" "$#" "${2:-}"
      opt_max_status="$2"
      shift 2
      ;;
    --max-stats-ms)
      need_val "$1" "$#" "${2:-}"
      opt_max_stats="$2"
      shift 2
      ;;
    --max-wal-commit-ms)
      need_val "$1" "$#" "${2:-}"
      opt_max_wal="$2"
      shift 2
      ;;
    --max-migrate-ms)
      need_val "$1" "$#" "${2:-}"
      opt_max_migrate="$2"
      shift 2
      ;;
    --self-test)
      opt_self_test=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      printf 'bench-nfr: unknown option: %s\n' "$1" >&2
      usage
      exit 2
      ;;
  esac
done

require_tools
self_dir="$(CDPATH='' cd -- "$("$TOOL_DIRNAME" -- "$0")" && pwd -P)"
self_script="${self_dir%/}/$("$TOOL_BASENAME" -- "$0")"

if [ "$opt_self_test" -eq 1 ]; then
  if [ "$orig_argc" -ne 1 ]; then
    printf 'bench-nfr: --self-test cannot be combined with other options\n' >&2
    usage
    exit 2
  fi
  run_self_tests "$self_script"
fi

if [ "$opt_json" -eq 1 ] && [ "$opt_md" -eq 1 ]; then
  printf 'bench-nfr: --json and --markdown cannot both write to stdout; use --out-json and/or --out-markdown\n' >&2
  exit 2
fi
if ! is_pos_int "$opt_iters" || [ "$opt_iters" -gt 100000 ]; then
  printf 'bench-nfr: --iterations must be a canonical positive integer <= 100000\n' >&2
  exit 2
fi
if ! is_nonneg_int "$opt_warmup" || [ "$opt_warmup" -gt 100000 ]; then
  printf 'bench-nfr: --warmup must be a canonical non-negative integer <= 100000\n' >&2
  exit 2
fi
if ! is_pos_int "$opt_wal_commits" || [ "$opt_wal_commits" -gt 100000 ]; then
  printf 'bench-nfr: --wal-commits must be a canonical positive integer <= 100000\n' >&2
  exit 2
fi
if ! is_pos_int "$opt_runs" || [ "$opt_runs" -lt "$MIN_SYNTHETIC_RUNS" ] || [ "$opt_runs" -gt "$MAX_SYNTHETIC_RUNS" ]; then
  printf 'bench-nfr: --runs must be a canonical integer in [%d, %d]\n' "$MIN_SYNTHETIC_RUNS" "$MAX_SYNTHETIC_RUNS" >&2
  exit 2
fi
if ! is_pos_int "$opt_max_bytes"; then
  printf 'bench-nfr: --max-binary-bytes must be a canonical positive integer\n' >&2
  exit 2
fi
for num_opt in "$opt_max_startup" "$opt_max_status" "$opt_max_stats" "$opt_max_wal" "$opt_max_migrate"; do
  if ! is_pos_num "$num_opt"; then
    printf 'bench-nfr: threshold must be a canonical positive number: %s\n' "$num_opt" >&2
    exit 2
  fi
done

orig_pwd="$(pwd)"
repo_root="$(resolve_repo_root "$self_script")"
cd -- "$repo_root"

if [ -n "$opt_bin" ]; then
  vandv_bin="$(resolve_abs_path "$orig_pwd" "$opt_bin")"
else
  vandv_bin="${repo_root}/.lake/build/bin/vandv"
fi
if [ -n "$opt_audit_bin" ]; then
  audit_bin="$(resolve_abs_path "$orig_pwd" "$opt_audit_bin")"
else
  audit_bin="${repo_root}/.lake/build/bin/vandv-audit"
fi
if [ -n "$opt_out_json" ]; then
  opt_out_json="$(resolve_abs_path "$orig_pwd" "$opt_out_json")"
  validate_output_target "$opt_out_json" "JSON"
fi
if [ -n "$opt_out_md" ]; then
  opt_out_md="$(resolve_abs_path "$orig_pwd" "$opt_out_md")"
  validate_output_target "$opt_out_md" "Markdown"
fi
if [ -n "$opt_out_json" ] && [ -n "$opt_out_md" ]; then
  canon_out_json="$(CDPATH='' cd -- "$(resolve_output_dir "$opt_out_json" "JSON")" && pwd -P)/${opt_out_json##*/}"
  canon_out_md="$(CDPATH='' cd -- "$(resolve_output_dir "$opt_out_md" "Markdown")" && pwd -P)/${opt_out_md##*/}"
  if [ "$canon_out_json" = "$canon_out_md" ]; then
    printf 'bench-nfr: --out-json and --out-markdown must point to distinct files\n' >&2
    exit 2
  fi
fi

if [ "$opt_json" -eq 1 ]; then
  emit_mode="json"
else
  emit_mode="markdown"
fi

if [ -L "$vandv_bin" ] || [ ! -f "$vandv_bin" ] || [ ! -x "$vandv_bin" ]; then
  fail "compiled vandv binary missing, symlinked, or non-executable (run 'make build' first)"
fi
validate_audit_bin_if_present "$audit_bin"

outer_tmp_base="$(resolve_tmp_base)"
outer_dir="$("$TOOL_MKTEMP" -d -- "${outer_tmp_base}/vandv-bench-outer-XXXXXX")"
cleanup_outer() {
  "$TOOL_RM" -rf -- "$outer_dir"
}
trap cleanup_outer EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

pty_runner="${outer_dir}/pty_runner"
resolve_build_cache_dir
outer_cache="$BUILD_CACHE_DIR"
pty_src_sha=""
if [ -n "$outer_cache" ]; then
  pty_src_sha="$(cache_src_hash "pty_runner" "$self_script" "$repo_root")"
  cache_lookup_exec "$outer_cache" "pty_runner" "$pty_src_sha"
else
  CACHE_LOOKUP_RESULT=""
fi
if [ -n "$CACHE_LOOKUP_RESULT" ]; then
  pty_runner="$CACHE_LOOKUP_RESULT"
else
  "$TOOL_CC" \
    -std=c11 \
    -O1 \
    -Wall \
    -Wextra \
    -Werror \
    -Wpedantic \
    -o "$pty_runner" \
    "${repo_root}/tests/cli/pty_runner.c"
  "$TOOL_CHMOD" -- 0755 "$pty_runner"
  cache_install_exec "$pty_runner" "$outer_cache" "pty_runner" "$pty_src_sha"
fi

run_rc=0
"$TOOL_ENV" \
  -u LC_NUMERIC \
  -u LC_CTYPE \
  -u LC_COLLATE \
  -u LC_MESSAGES \
  -u LC_TIME \
  -u LC_MONETARY \
  -u LANGUAGE \
  -u CDPATH \
  -u ENV \
  -u BASH_ENV \
  -u GREP_OPTIONS \
  -u POSIXLY_CORRECT \
  -u AWKPATH \
  -u AWKLIBPATH \
  -u VANDV_HOME \
  -u VANDV_AGENT_TURN \
  -u VANDV_REPO_COMMAND \
  -u NO_MISTAKES_GATE \
  -u LD_PRELOAD \
  -u DYLD_INSERT_LIBRARIES \
  -u GH_DEBUG \
  -u DEBUG \
  -u GH_REPO \
  -u GH_HOST \
  -u GH_CONFIG_DIR \
  -u GITHUB_TOKEN \
  -u GH_ENTERPRISE_TOKEN \
  -u GITHUB_ENTERPRISE_TOKEN \
  -u SSH_AUTH_SOCK \
  -u GIT_DIR \
  -u GIT_WORK_TREE \
  -u GIT_COMMON_DIR \
  -u GIT_INDEX_FILE \
  -u GIT_OBJECT_DIRECTORY \
  -u GIT_ALTERNATE_OBJECT_DIRECTORIES \
  -u GIT_CONFIG \
  -u GIT_CONFIG_COUNT \
  -u GIT_CONFIG_PARAMETERS \
  -u GIT_CONFIG_GLOBAL \
  -u GIT_CONFIG_SYSTEM \
  -u GIT_TEMPLATE_DIR \
  -u GIT_HTTP_EXTRAHEADER \
  -u GIT_SSH_COMMAND \
  -u GIT_EXTERNAL_DIFF \
  -u GIT_PAGER \
  -u GIT_EDITOR \
  LC_ALL=C \
  LANG=C \
  TZ=UTC \
  TMPDIR="$outer_tmp_base" \
  GH_TOKEN="fake-gh-auth-ok" \
  "$pty_runner" \
    --detach \
    "$TOOL_SH" "$self_script" --inner \
      "$repo_root" \
      "$vandv_bin" \
      "$audit_bin" \
      "$opt_require_audit" \
      "$opt_audit_explicit" \
      "$emit_mode" \
      "$opt_out_json" \
      "$opt_out_md" \
      "$opt_iters" \
      "$opt_warmup" \
      "$opt_wal_commits" \
      "$opt_runs" \
      "$opt_max_bytes" \
      "$opt_max_startup" \
      "$opt_max_status" \
      "$opt_max_stats" \
      "$opt_max_wal" \
      "$opt_max_migrate" || run_rc=$?

trap - EXIT HUP INT TERM
cleanup_outer
exit "$run_rc"
