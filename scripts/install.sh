#!/bin/sh
# Fail-closed local CLI installer and uninstaller for vandv.
# Enforces closed-allowlist path validation (PREFIX, DESTDIR, $HOME),
# ancestor symlink/non-directory refusal, <= 10 MiB binary check, pre-swap and
# post-swap cold read-only verification (--version, --help, capabilities --json,
# doctor --json against absent VANDV_HOME), atomic replacement with zero-drain
# inode swap, and automatic rollback if post-swap verification fails.
set -eu

usage() {
  echo "usage: $0 {preflight|install|uninstall} [--src <path>] [--prefix <path>] [--destdir <path>]" >&2
  exit 2
}

require_tools() {
  for req_tool in awk jq mktemp mv cp chmod rm wc tr uname readlink; do
    if ! command -v "$req_tool" >/dev/null 2>&1; then
      printf '%s\n' "${cmd_label}: ${req_tool} is required on PATH" >&2
      exit 1
    fi
  done
}

validate_abs_path() {
  vap_label="$1"
  vap_val="$2"
  if [ -z "$vap_val" ]; then
    printf '%s\n' "${cmd_label}: ${vap_label} must not be empty" >&2
    return 1
  fi
  vap_nl='
'
  vap_cr="$(printf '\r')"
  case "$vap_val" in
    *"$vap_nl"*|*"$vap_cr"*)
      printf '%s\n' "${cmd_label}: ${vap_label} must not contain control line breaks" >&2
      return 1
      ;;
  esac
  case "$vap_val" in
    //*)
      printf '%s\n' "${cmd_label}: ${vap_label} must not begin with '//': ${vap_val}" >&2
      return 1
      ;;
    /*) ;;
    *)
      printf '%s\n' "${cmd_label}: ${vap_label} must be an absolute path: ${vap_val}" >&2
      return 1
      ;;
  esac
  if ! VAP_VAL="$vap_val" LC_ALL=C awk 'BEGIN { s = ENVIRON["VAP_VAL"]; exit (s ~ /^[A-Za-z0-9\/._+@:~,= -]+$/ ? 0 : 1) }'; then
    printf '%s\n' "${cmd_label}: ${vap_label} contains disallowed characters outside safe path allowlist: ${vap_val}" >&2
    return 1
  fi
  case "${vap_val}/" in
    */../*|*/./*)
      printf '%s\n' "${cmd_label}: ${vap_label} must not contain '.' or '..' traversal segments: ${vap_val}" >&2
      return 1
      ;;
  esac
  vap_val="$(VAP_VAL="$vap_val" LC_ALL=C awk 'BEGIN { s = ENVIRON["VAP_VAL"]; gsub(/\/+/, "/", s); print s }')"
  case "${vap_val}/" in
    */../*|*/./*)
      printf '%s\n' "${cmd_label}: ${vap_label} must not contain '.' or '..' traversal segments: ${vap_val}" >&2
      return 1
      ;;
  esac
  while [ "$vap_val" != "/" ] && [ "${vap_val%/}" != "$vap_val" ]; do
    vap_val="${vap_val%/}"
  done
  if [ "$vap_val" = "/" ]; then
    printf '%s\n' "${cmd_label}: refusing ${vap_label}='/'" >&2
    return 1
  fi
  validated_path="$vap_val"
  return 0
}

is_allowed_os_root_symlink() {
  if [ "$(uname -s)" != "Darwin" ]; then
    return 1
  fi
  case "$1" in
    /tmp)
      [ "$(readlink /tmp 2>/dev/null || true)" = "private/tmp" ]
      ;;
    /var)
      [ "$(readlink /var 2>/dev/null || true)" = "private/var" ]
      ;;
    /etc)
      [ "$(readlink /etc 2>/dev/null || true)" = "private/etc" ]
      ;;
    *)
      return 1
      ;;
  esac
}

check_ancestor_components() {
  cac_path="$1"
  cac_rest="${cac_path#/}"
  cac_cur=""
  while [ -n "$cac_rest" ]; do
    case "$cac_rest" in
      */*)
        cac_seg="${cac_rest%%/*}"
        cac_rest="${cac_rest#*/}"
        ;;
      *)
        cac_seg="$cac_rest"
        cac_rest=""
        ;;
    esac
    [ -n "$cac_seg" ] || continue
    cac_cur="${cac_cur}/${cac_seg}"
    if [ -L "$cac_cur" ]; then
      if ! is_allowed_os_root_symlink "$cac_cur"; then
        printf '%s\n' "${cmd_label}: refusing symlink path component: ${cac_cur}" >&2
        return 1
      fi
    elif [ -e "$cac_cur" ] && [ ! -d "$cac_cur" ]; then
      printf '%s\n' "${cmd_label}: refusing non-directory path component: ${cac_cur}" >&2
      return 1
    fi
  done
  return 0
}

check_dst_safety() {
  cds_dst="$1"
  if [ -L "$cds_dst" ]; then
    printf '%s\n' "${cmd_label}: refusing symlink target: ${cds_dst}" >&2
    return 1
  fi
  if [ -d "$cds_dst" ]; then
    printf '%s\n' "${cmd_label}: refusing directory target: ${cds_dst}" >&2
    return 1
  fi
  if [ -e "$cds_dst" ] && [ ! -f "$cds_dst" ]; then
    printf '%s\n' "${cmd_label}: refusing non-regular target: ${cds_dst}" >&2
    return 1
  fi
  return 0
}

resolve_install_paths() {
  rip_prefix="$1"
  rip_destdir="$2"
  if [ -z "$rip_prefix" ]; then
    if [ -z "${HOME:-}" ]; then
      echo "${cmd_label}: HOME must be set when PREFIX is empty" >&2
      return 1
    fi
    rip_prefix="${HOME}/.local"
  fi
  validate_abs_path "PREFIX" "$rip_prefix"
  norm_prefix="$validated_path"

  norm_destdir=""
  if [ -n "$rip_destdir" ]; then
    validate_abs_path "DESTDIR" "$rip_destdir"
    norm_destdir="$validated_path"
  fi

  install_prefix="${norm_destdir}${norm_prefix}"
  bin_dir="${install_prefix}/bin"
  dst_path="${bin_dir}/vandv"

  if [ -n "$norm_destdir" ]; then
    check_ancestor_components "$norm_destdir"
  fi
  check_ancestor_components "$bin_dir"
  check_dst_safety "$dst_path"
  return 0
}

active_probe_dir=""
stage_file=""
backup_file=""

cleanup_install_temps() {
  if [ -n "$active_probe_dir" ]; then
    rm -rf -- "$active_probe_dir"
    active_probe_dir=""
  fi
  if [ -n "$stage_file" ]; then
    rm -f -- "$stage_file"
    stage_file=""
  fi
  if [ -n "$backup_file" ]; then
    rm -f -- "$backup_file"
    backup_file=""
  fi
}

mk_tmp_dir() {
  mtd_base="${TMPDIR:-/tmp}"
  while [ "$mtd_base" != "/" ] && [ "${mtd_base%/}" != "$mtd_base" ]; do
    mtd_base="${mtd_base%/}"
  done
  mktemp -d "${mtd_base%/}/vandv-install.XXXXXX"
}

verify_binary() {
  vb_bin="$1"
  vb_phase="$2"
  active_probe_dir="$(mk_tmp_dir)"
  vb_probe_home="${active_probe_dir}/absent-vandv-home"
  vb_ok=1
  vb_ver=""

  if ! vb_ver="$(VANDV_HOME="$vb_probe_home" "$vb_bin" --version 2>&1)"; then
    printf '%s\n' "install: ${vb_phase} verification failed (--version): ${vb_ver}" >&2
    vb_ok=0
  else
    case "$vb_ver" in
      "vandv "?*) ;;
      *)
        printf '%s\n' "install: ${vb_phase} verification failed (unexpected --version output): ${vb_ver}" >&2
        vb_ok=0
        ;;
    esac
  fi

  if [ "$vb_ok" -eq 1 ]; then
    vb_help=""
    if ! vb_help="$(VANDV_HOME="$vb_probe_home" "$vb_bin" --help 2>&1)"; then
      echo "install: ${vb_phase} verification failed (--help)" >&2
      vb_ok=0
    else
      case "$vb_help" in
        *"Usage: vandv"*) ;;
        *)
          echo "install: ${vb_phase} verification failed (unexpected --help output)" >&2
          vb_ok=0
          ;;
      esac
    fi
  fi

  if [ "$vb_ok" -eq 1 ]; then
    vb_caps=""
    if ! vb_caps="$(VANDV_HOME="$vb_probe_home" "$vb_bin" capabilities --json 2>&1)"; then
      echo "install: ${vb_phase} verification failed (capabilities --json)" >&2
      vb_ok=0
    elif ! printf '%s\n' "$vb_caps" | jq -e '.tool == "vandv" and .no_daemon == true and (.commands | length > 0)' >/dev/null 2>&1; then
      echo "install: ${vb_phase} verification failed (invalid capabilities --json payload)" >&2
      vb_ok=0
    fi
  fi

  if [ "$vb_ok" -eq 1 ]; then
    vb_doc=""
    if ! vb_doc="$(cd / && VANDV_HOME="$vb_probe_home" "$vb_bin" doctor --json 2>&1)"; then
      echo "install: ${vb_phase} verification failed (doctor --json)" >&2
      vb_ok=0
    elif ! printf '%s\n' "$vb_doc" | jq -e '.healthy == true' >/dev/null 2>&1; then
      echo "install: ${vb_phase} verification failed (doctor --json reported unhealthy)" >&2
      vb_ok=0
    fi
  fi

  if [ "$vb_ok" -eq 1 ]; then
    if [ -e "$vb_probe_home" ] || [ -L "$vb_probe_home" ]; then
      echo "install: ${vb_phase} verification failed: cold-RO probes created VANDV_HOME" >&2
      vb_ok=0
    fi
  fi

  rm -rf -- "$active_probe_dir"
  active_probe_dir=""

  if [ "$vb_ok" -eq 1 ]; then
    verified_version="$vb_ver"
    return 0
  fi
  return 1
}

do_install() {
  di_src="$1"
  di_prefix="$2"
  di_destdir="$3"

  if [ -z "$di_src" ]; then
    echo "install: --src <path> is required" >&2
    exit 2
  fi
  resolve_install_paths "$di_prefix" "$di_destdir"

  if [ -L "$di_src" ]; then
    printf '%s\n' "install: refusing symlink source binary: ${di_src}" >&2
    exit 1
  fi
  if [ ! -f "$di_src" ] || [ ! -x "$di_src" ]; then
    printf '%s\n' "install: source binary missing, non-regular, or non-executable: ${di_src}" >&2
    exit 1
  fi

  di_size="$(wc -c < "$di_src" | tr -d '[:space:]')"
  di_max=10485760
  if [ "$di_size" -gt "$di_max" ]; then
    echo "install: source binary exceeds 10 MiB limit: ${di_size} > ${di_max}" >&2
    exit 1
  fi

  mkdir -p -- "$bin_dir"
  check_ancestor_components "$bin_dir"
  bin_dir_abs="$(CDPATH='' cd -- "$bin_dir" && pwd)"
  dst="${bin_dir_abs}/vandv"
  check_dst_safety "$dst"

  trap cleanup_install_temps EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  stage_file="$(mktemp "${bin_dir_abs}/.vandv.install.XXXXXX")"
  cp -- "$di_src" "$stage_file"
  chmod 0755 "$stage_file"

  if ! verify_binary "$stage_file" "pre-swap"; then
    exit 1
  fi

  check_dst_safety "$dst"

  had_existing=0
  if [ -f "$dst" ] && [ ! -L "$dst" ]; then
    had_existing=1
    backup_file="$(mktemp "${bin_dir_abs}/.vandv.backup.XXXXXX")"
    cp -- "$dst" "$backup_file"
    chmod 0755 "$backup_file"
  fi

  mv -f -- "$stage_file" "$dst"
  stage_file=""

  post_ok=1
  if [ -L "$dst" ] || [ ! -f "$dst" ] || [ ! -x "$dst" ]; then
    printf '%s\n' "install: post-swap verification failed: installed target missing, symlinked, or non-executable: ${dst}" >&2
    post_ok=0
  elif ! verify_binary "$dst" "post-swap"; then
    post_ok=0
  fi

  if [ "$post_ok" -ne 1 ]; then
    if [ "$had_existing" -eq 1 ] && [ -n "$backup_file" ] && [ -f "$backup_file" ] && [ ! -L "$backup_file" ]; then
      mv -f -- "$backup_file" "$dst"
      backup_file=""
      printf '%s\n' "install: rolled back previous binary at ${dst}" >&2
    else
      rm -f -- "$dst"
      printf '%s\n' "install: rolled back fresh install by removing unverified ${dst}" >&2
    fi
    exit 1
  fi

  if [ -n "$backup_file" ]; then
    rm -f -- "$backup_file"
    backup_file=""
  fi
  trap - EXIT INT TERM

  printf '%s\n' "$verified_version"
  printf '%s\n' "installed ${dst}"
}

do_uninstall() {
  du_prefix="$1"
  du_destdir="$2"

  resolve_install_paths "$du_prefix" "$du_destdir"
  if [ ! -e "$dst_path" ]; then
    printf '%s\n' "vandv not installed at ${dst_path}"
    exit 0
  fi
  rm -f -- "$dst_path"
  printf '%s\n' "uninstalled ${dst_path}"
}

if [ "$#" -lt 1 ]; then
  usage
fi

mode="$1"
shift

case "$mode" in
  preflight|install|uninstall)
    cmd_label="$mode"
    ;;
  *)
    usage
    ;;
esac

require_tools

arg_src=""
arg_prefix=""
arg_destdir=""
seen_src=0
seen_prefix=0
seen_destdir=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --src)
      [ "$#" -ge 2 ] || usage
      [ "$seen_src" -eq 0 ] || usage
      seen_src=1
      arg_src="$2"
      shift 2
      ;;
    --prefix)
      [ "$#" -ge 2 ] || usage
      [ "$seen_prefix" -eq 0 ] || usage
      seen_prefix=1
      arg_prefix="$2"
      shift 2
      ;;
    --destdir)
      [ "$#" -ge 2 ] || usage
      [ "$seen_destdir" -eq 0 ] || usage
      seen_destdir=1
      arg_destdir="$2"
      shift 2
      ;;
    *)
      usage
      ;;
  esac
done

case "$mode" in
  preflight)
    [ "$seen_src" -eq 0 ] || usage
    resolve_install_paths "$arg_prefix" "$arg_destdir"
    ;;
  install)
    do_install "$arg_src" "$arg_prefix" "$arg_destdir"
    ;;
  uninstall)
    [ "$seen_src" -eq 0 ] || usage
    do_uninstall "$arg_prefix" "$arg_destdir"
    ;;
esac
