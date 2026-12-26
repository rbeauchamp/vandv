#!/bin/sh
# End-to-end verification of Makefile install/uninstall and scripts/install.sh:
# fresh install, portable $HOME / PREFIX / DESTDIR handling, cold-RO verification
# against absent VANDV_HOME (--version, --help, capabilities --json, status --json,
# doctor --json), atomic zero-drain inode replacement, pre-swap rejection and
# post-swap automatic rollback on failure, fail-closed symlink/non-dir/FIFO/traversal/
# disallowed-character refusals with non-vacuous stderr assertions, and idempotent
# uninstall.
set -eu

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

orig_home="${HOME:-}"
orig_elan_home="${ELAN_HOME:-}"

mk_tmp_dir() {
  mtd_base="${TMPDIR:-/tmp}"
  while [ "$mtd_base" != "/" ] && [ "${mtd_base%/}" != "$mtd_base" ]; do
    mtd_base="${mtd_base%/}"
  done
  mktemp -d "${mtd_base%/}/vandv-test-install.XXXXXX"
}

tmp_root="$(mk_tmp_dir)"
cleanup() {
  rm -rf -- "$tmp_root"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

expect_fail() {
  ef_label="$1"
  ef_expect="$2"
  shift 2
  ef_log="${tmp_root}/probe.log"
  ef_rc=0
  "$@" >"$ef_log" 2>&1 || ef_rc=$?
  if [ "$ef_rc" -eq 0 ]; then
    echo "test-install FAILED (${ef_label}): expected non-zero exit" >&2
    cat "$ef_log" >&2 || true
    exit 1
  fi
  if [ -n "$ef_expect" ] && ! grep -Fq -- "$ef_expect" "$ef_log"; then
    echo "test-install FAILED (${ef_label}): expected '${ef_expect}', got (rc=${ef_rc}):" >&2
    cat "$ef_log" >&2
    exit 1
  fi
}

assert_no_temp_leftovers() {
  ant_dir="$1"
  ant_label="$2"
  for ant_f in "$ant_dir"/.vandv.install.* "$ant_dir"/.vandv.backup.*; do
    if [ -e "$ant_f" ] || [ -L "$ant_f" ]; then
      echo "test-install FAILED (${ant_label}): leftover temp file in ${ant_dir}: ${ant_f}" >&2
      exit 1
    fi
  done
}

verify_cold_ro_binary() {
  vcr_bin="$1"
  vcr_home="$2"
  vcr_label="$3"
  vcr_ver="$(VANDV_HOME="$vcr_home" "$vcr_bin" --version)"
  case "$vcr_ver" in
    "vandv "?*) ;;
    *)
      echo "test-install FAILED (${vcr_label}): unexpected --version output: ${vcr_ver}" >&2
      exit 1
      ;;
  esac
  vcr_help="$(VANDV_HOME="$vcr_home" "$vcr_bin" --help)"
  case "$vcr_help" in
    *"Usage: vandv"*) ;;
    *)
      echo "test-install FAILED (${vcr_label}): unexpected --help output" >&2
      exit 1
      ;;
  esac
  VANDV_HOME="$vcr_home" "$vcr_bin" capabilities --json | jq -e '.tool == "vandv" and .no_daemon == true' >/dev/null
  ( cd / && VANDV_HOME="$vcr_home" "$vcr_bin" status --json ) | jq -e '.run.status == "idle"' >/dev/null
  ( cd / && VANDV_HOME="$vcr_home" "$vcr_bin" doctor --json ) | jq -e '.healthy == true' >/dev/null
  if [ -e "$vcr_home" ] || [ -L "$vcr_home" ]; then
    echo "test-install FAILED (${vcr_label}): cold-RO commands unexpectedly created VANDV_HOME: ${vcr_home}" >&2
    exit 1
  fi
}

prefix="${tmp_root}/prefix"
dst="${prefix}/bin/vandv"
cold_home="${tmp_root}/absent-vandv-home"

# 1. Fresh install into isolated PREFIX via Makefile
make --no-print-directory install PREFIX="$prefix"

if [ -L "$dst" ] || [ ! -f "$dst" ] || [ ! -x "$dst" ]; then
  echo "test-install: installed binary missing, symlinked, or non-executable: ${dst}" >&2
  exit 1
fi
perm_oct="$(ruby -e 'printf "%04o\n", File.lstat(ARGV.fetch(0)).mode & 07777' "$dst")"
if [ "$perm_oct" != "0755" ]; then
  echo "test-install: expected mode 0755 on fresh ${dst}, got ${perm_oct}" >&2
  exit 1
fi
assert_no_temp_leftovers "${prefix}/bin" "fresh-install"
verify_cold_ro_binary "$dst" "$cold_home" "fresh-install"

# 2. Zero-drain atomic overwrite upgrade (old open fd stays valid; path gets new inode)
inode_before="$(ruby -e 'puts File.lstat(ARGV.fetch(0)).ino' "$dst")"
if [ -z "$inode_before" ]; then
  echo "test-install: failed reading inode before upgrade" >&2
  exit 1
fi

exec 3<"$dst"
make --no-print-directory install PREFIX="$prefix"
inode_after="$(ruby -e 'puts File.lstat(ARGV.fetch(0)).ino' "$dst")"
if [ -z "$inode_after" ] || [ "$inode_before" = "$inode_after" ]; then
  exec 3<&-
  echo "test-install: upgrade did not atomically replace binary inode (before=${inode_before}, after=${inode_after})" >&2
  exit 1
fi
if ! dd bs=16 count=1 <&3 >/dev/null 2>&1; then
  exec 3<&-
  echo "test-install: prior binary open fd became unreadable after atomic upgrade" >&2
  exit 1
fi
exec 3<&-

perm_oct="$(ruby -e 'printf "%04o\n", File.lstat(ARGV.fetch(0)).mode & 07777' "$dst")"
if [ "$perm_oct" != "0755" ]; then
  echo "test-install: expected mode 0755 on upgraded ${dst}, got ${perm_oct}" >&2
  exit 1
fi
assert_no_temp_leftovers "${prefix}/bin" "atomic-upgrade"
verify_cold_ro_binary "$dst" "$cold_home" "atomic-upgrade"

# 3. Portable DESTDIR + PREFIX install and uninstall via Makefile (including path with spaces)
stage_root="${tmp_root}/destdir stage"
destdir_dst="${stage_root}/usr/local/bin/vandv"
make --no-print-directory install DESTDIR="$stage_root" PREFIX="/usr/local"
if [ -L "$destdir_dst" ] || [ ! -f "$destdir_dst" ] || [ ! -x "$destdir_dst" ]; then
  echo "test-install: DESTDIR install did not create ${destdir_dst}" >&2
  exit 1
fi
assert_no_temp_leftovers "${stage_root}/usr/local/bin" "destdir-install"
verify_cold_ro_binary "$destdir_dst" "$cold_home" "destdir-install"
make --no-print-directory uninstall DESTDIR="$stage_root" PREFIX="/usr/local"
if [ -e "$destdir_dst" ] || [ -L "$destdir_dst" ]; then
  echo "test-install: DESTDIR uninstall did not remove ${destdir_dst}" >&2
  exit 1
fi
make --no-print-directory uninstall DESTDIR="$stage_root" PREFIX="/usr/local"

# 4. Portable default $HOME/.local install and uninstall (unset PREFIX and DESTDIR)
iso_home="${tmp_root}/isolated-home"
mkdir -p "$iso_home"
iso_dst="${iso_home}/.local/bin/vandv"
if [ -n "$orig_elan_home" ]; then
  env HOME="$iso_home" ELAN_HOME="$orig_elan_home" make --no-print-directory install PREFIX="" DESTDIR=""
elif [ -n "$orig_home" ] && [ -d "${orig_home}/.elan" ]; then
  env HOME="$iso_home" ELAN_HOME="${orig_home}/.elan" make --no-print-directory install PREFIX="" DESTDIR=""
else
  env HOME="$iso_home" make --no-print-directory install PREFIX="" DESTDIR=""
fi
if [ -L "$iso_dst" ] || [ ! -f "$iso_dst" ] || [ ! -x "$iso_dst" ]; then
  echo "test-install: default HOME install did not create ${iso_dst}" >&2
  exit 1
fi
verify_cold_ro_binary "$iso_dst" "$cold_home" "default-home-install"
env HOME="$iso_home" make --no-print-directory uninstall PREFIX="" DESTDIR=""
if [ -e "$iso_dst" ] || [ -L "$iso_dst" ]; then
  echo "test-install: default HOME uninstall did not remove ${iso_dst}" >&2
  exit 1
fi

# 5. Pre-swap verification failure refuses broken binary without touching existing dst
real_bin="${repo_root}/.lake/build/bin/vandv"
rb_prefix="${tmp_root}/rollback-prefix"
rb_dst="${rb_prefix}/bin/vandv"
./scripts/install.sh install --src "$real_bin" --prefix "$rb_prefix" --destdir ""
rb_inode_orig="$(ruby -e 'puts File.lstat(ARGV.fetch(0)).ino' "$rb_dst")"

bad_ver_bin="${tmp_root}/bad-version-bin"
cat <<'EOF' > "$bad_ver_bin"
#!/bin/sh
echo "broken binary" >&2
exit 1
EOF
chmod 0755 "$bad_ver_bin"

expect_fail "pre-swap-bad-version" "pre-swap verification failed (--version)" \
  ./scripts/install.sh install --src "$bad_ver_bin" --prefix "$rb_prefix" --destdir ""
rb_inode_after_preswap="$(ruby -e 'puts File.lstat(ARGV.fetch(0)).ino' "$rb_dst")"
if [ "$rb_inode_orig" != "$rb_inode_after_preswap" ]; then
  echo "test-install: pre-swap failure mutated existing installed binary inode" >&2
  exit 1
fi
assert_no_temp_leftovers "${rb_prefix}/bin" "pre-swap-bad-version"

make_fault_bin() {
  mfb_path="$1"
  mfb_mode="$2"
  cat <<EOF > "$mfb_path"
#!/bin/sh
set -eu
case "\${1:-}" in
  --version)
    if [ "${mfb_mode}" = "bad-version-out" ]; then
      echo "other-tool 1.0"
      exit 0
    fi
    ;;
  --help)
    if [ "${mfb_mode}" = "bad-help-rc" ]; then
      exit 1
    elif [ "${mfb_mode}" = "bad-help-out" ]; then
      echo "no usage banner"
      exit 0
    fi
    ;;
  capabilities)
    if [ "${mfb_mode}" = "bad-caps-rc" ]; then
      exit 1
    elif [ "${mfb_mode}" = "bad-caps-json" ]; then
      echo '{"tool":"vandv","no_daemon":false,"commands":[]}'
      exit 0
    fi
    ;;
  doctor)
    if [ "${mfb_mode}" = "bad-doctor-rc" ]; then
      exit 1
    elif [ "${mfb_mode}" = "bad-doctor-unhealthy" ]; then
      echo '{"healthy":false}'
      exit 0
    fi
    ;;
esac
exec "${real_bin}" "\$@"
EOF
  chmod 0755 "$mfb_path"
}

for fault_spec in \
  "bad-version-out:pre-swap verification failed (unexpected --version output)" \
  "bad-help-rc:pre-swap verification failed (--help)" \
  "bad-help-out:pre-swap verification failed (unexpected --help output)" \
  "bad-caps-rc:pre-swap verification failed (capabilities --json)" \
  "bad-caps-json:pre-swap verification failed (invalid capabilities --json payload)" \
  "bad-doctor-rc:pre-swap verification failed (doctor --json)" \
  "bad-doctor-unhealthy:pre-swap verification failed (doctor --json reported unhealthy)"; do
  fault_mode="${fault_spec%%:*}"
  fault_expect="${fault_spec#*:}"
  fault_bin="${tmp_root}/fault-${fault_mode}"
  make_fault_bin "$fault_bin" "$fault_mode"
  expect_fail "pre-swap-${fault_mode}" "$fault_expect" \
    ./scripts/install.sh install --src "$fault_bin" --prefix "$rb_prefix" --destdir ""
  rb_inode_now="$(ruby -e 'puts File.lstat(ARGV.fetch(0)).ino' "$rb_dst")"
  if [ "$rb_inode_orig" != "$rb_inode_now" ]; then
    echo "test-install: pre-swap ${fault_mode} mutated existing installed binary inode" >&2
    exit 1
  fi
  assert_no_temp_leftovers "${rb_prefix}/bin" "pre-swap-${fault_mode}"
done

# 5b. Pre-swap cold-RO violation rejected before swap
dirty_ro_bin="${tmp_root}/dirty-ro-bin"
cat <<EOF > "$dirty_ro_bin"
#!/bin/sh
set -eu
mkdir -m 0700 -p "\${VANDV_HOME}"
exec "${real_bin}" "\$@"
EOF
chmod 0755 "$dirty_ro_bin"

expect_fail "pre-swap-cold-ro-violation" "cold-RO probes created VANDV_HOME" \
  ./scripts/install.sh install --src "$dirty_ro_bin" --prefix "$rb_prefix" --destdir ""
assert_no_temp_leftovers "${rb_prefix}/bin" "pre-swap-cold-ro-violation"

# 6. Post-swap verification failure triggers automatic rollback on upgrade
trapdoor_bin="${tmp_root}/trapdoor-post-swap-bin"
cat <<EOF > "$trapdoor_bin"
#!/bin/sh
set -eu
case "\$0" in
  */bin/vandv)
    echo "simulated post-swap failure" >&2
    exit 1
    ;;
  *)
    exec "${real_bin}" "\$@"
    ;;
esac
EOF
chmod 0755 "$trapdoor_bin"

expect_fail "post-swap-rollback-upgrade" "rolled back previous binary" \
  ./scripts/install.sh install --src "$trapdoor_bin" --prefix "$rb_prefix" --destdir ""
if ! grep -Fq "post-swap verification failed (--version)" "${tmp_root}/probe.log"; then
  echo "test-install: post-swap rollback did not fail in post-swap verification phase" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi
if ! cmp -s "$real_bin" "$rb_dst"; then
  echo "test-install: rolled-back binary does not match original binary byte-for-byte" >&2
  exit 1
fi
rb_perm="$(ruby -e 'printf "%04o\n", File.lstat(ARGV.fetch(0)).mode & 07777' "$rb_dst")"
if [ "$rb_perm" != "0755" ]; then
  echo "test-install: rolled-back binary expected mode 0755, got ${rb_perm}" >&2
  exit 1
fi
assert_no_temp_leftovers "${rb_prefix}/bin" "post-swap-rollback-upgrade"
verify_cold_ro_binary "$rb_dst" "$cold_home" "post-swap-rollback-upgrade"

# 6b. Post-swap verification failure removes unverified binary on fresh install
rb_fresh="${tmp_root}/rollback-fresh-prefix"
expect_fail "post-swap-rollback-fresh" "rolled back fresh install by removing unverified" \
  ./scripts/install.sh install --src "$trapdoor_bin" --prefix "$rb_fresh" --destdir ""
if [ -e "${rb_fresh}/bin/vandv" ] || [ -L "${rb_fresh}/bin/vandv" ]; then
  echo "test-install: fresh-install rollback left unverified binary behind" >&2
  exit 1
fi
assert_no_temp_leftovers "${rb_fresh}/bin" "post-swap-rollback-fresh"

# 7. Symlink target refusal (live and broken symlinks) on install and uninstall
sym_prefix="${tmp_root}/sym-prefix"
mkdir -p "${sym_prefix}/bin"
printf 'keep-decoy\n' > "${sym_prefix}/decoy"
ln -s "${sym_prefix}/decoy" "${sym_prefix}/bin/vandv"

expect_fail "install-live-symlink-target" "refusing symlink target" \
  make --no-print-directory install PREFIX="$sym_prefix"
if [ "$(cat "${sym_prefix}/decoy")" != "keep-decoy" ]; then
  echo "test-install: install clobbered symlink target" >&2
  exit 1
fi
expect_fail "uninstall-live-symlink-target" "refusing symlink target" \
  make --no-print-directory uninstall PREFIX="$sym_prefix"
if [ ! -L "${sym_prefix}/bin/vandv" ]; then
  echo "test-install: uninstall removed live symlink target" >&2
  exit 1
fi

broken_sym_prefix="${tmp_root}/broken-sym-prefix"
mkdir -p "${broken_sym_prefix}/bin"
ln -s "${tmp_root}/does-not-exist" "${broken_sym_prefix}/bin/vandv"
expect_fail "install-broken-symlink-target" "refusing symlink target" \
  make --no-print-directory install PREFIX="$broken_sym_prefix"
expect_fail "uninstall-broken-symlink-target" "refusing symlink target" \
  make --no-print-directory uninstall PREFIX="$broken_sym_prefix"
if [ ! -L "${broken_sym_prefix}/bin/vandv" ]; then
  echo "test-install: uninstall removed broken symlink target" >&2
  exit 1
fi

# 8. Directory and FIFO (non-regular) target refusal on install and uninstall
dir_prefix="${tmp_root}/dir-prefix"
mkdir -p "${dir_prefix}/bin/vandv"
expect_fail "install-dir-target" "refusing directory target" \
  make --no-print-directory install PREFIX="$dir_prefix"
expect_fail "uninstall-dir-target" "refusing directory target" \
  make --no-print-directory uninstall PREFIX="$dir_prefix"
if [ ! -d "${dir_prefix}/bin/vandv" ]; then
  echo "test-install: uninstall removed directory target" >&2
  exit 1
fi

fifo_prefix="${tmp_root}/fifo-prefix"
mkdir -p "${fifo_prefix}/bin"
mkfifo "${fifo_prefix}/bin/vandv"
expect_fail "install-fifo-target" "refusing non-regular target" \
  make --no-print-directory install PREFIX="$fifo_prefix"
expect_fail "uninstall-fifo-target" "refusing non-regular target" \
  make --no-print-directory uninstall PREFIX="$fifo_prefix"
if [ ! -p "${fifo_prefix}/bin/vandv" ]; then
  echo "test-install: uninstall removed FIFO target" >&2
  exit 1
fi

# 9. Symlink bin dir, symlink PREFIX, symlink ancestor, symlink DESTDIR, non-dir ancestor
symbin_prefix="${tmp_root}/symbin-prefix"
mkdir -p "${symbin_prefix}/real-bin"
ln -s "${symbin_prefix}/real-bin" "${symbin_prefix}/bin"
expect_fail "install-symbin" "refusing symlink path component" \
  make --no-print-directory install PREFIX="$symbin_prefix"
expect_fail "uninstall-symbin" "refusing symlink path component" \
  make --no-print-directory uninstall PREFIX="$symbin_prefix"
if [ -e "${symbin_prefix}/real-bin/vandv" ]; then
  echo "test-install: install followed symlink bin directory" >&2
  exit 1
fi

sym_top_real="${tmp_root}/real-prefix-target"
sym_top_link="${tmp_root}/sym-prefix-link"
mkdir -p "$sym_top_real"
ln -s "$sym_top_real" "$sym_top_link"
expect_fail "install-sym-prefix" "refusing symlink path component" \
  make --no-print-directory install PREFIX="$sym_top_link"
expect_fail "install-sym-ancestor" "refusing symlink path component" \
  make --no-print-directory install PREFIX="${sym_top_link}/nested"
expect_fail "install-sym-destdir" "refusing symlink path component" \
  make --no-print-directory install DESTDIR="$sym_top_link" PREFIX="/usr/local"
if [ -e "${sym_top_real}/bin" ] || [ -e "${sym_top_real}/nested" ] || [ -e "${sym_top_real}/usr" ]; then
  echo "test-install: install followed symlink PREFIX/ancestor/DESTDIR" >&2
  exit 1
fi

nondir_anc="${tmp_root}/regular-ancestor-file"
printf 'not-a-dir\n' > "$nondir_anc"
expect_fail "install-nondir-ancestor" "refusing non-directory path component" \
  make --no-print-directory install PREFIX="${nondir_anc}/sub"

# 10. Traversal, relative path, root '/', disallowed characters, missing HOME, symlink --src, bad args
expect_fail "install-prefix-dotdot" "must not contain '.' or '..' traversal segments" \
  make --no-print-directory install PREFIX="${tmp_root}/a/../b"
expect_fail "install-prefix-dot" "must not contain '.' or '..' traversal segments" \
  make --no-print-directory install PREFIX="${tmp_root}/a/."
expect_fail "install-prefix-relative" "must be an absolute path" \
  make --no-print-directory install PREFIX="relative/prefix"
expect_fail "install-prefix-root" "refusing PREFIX='/'" \
  make --no-print-directory install PREFIX="/"
expect_fail "install-prefix-disallowed-char" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install PREFIX="${tmp_root}/bad;inject"
expect_fail "install-prefix-double-slash" "must not begin with '//'" \
  make --no-print-directory install PREFIX="//network/share"
expect_fail "install-destdir-double-slash" "must not begin with '//'" \
  make --no-print-directory install DESTDIR="//network/share" PREFIX="/usr/local"

inj_canary="${tmp_root}/inj-canary"
bt="$(printf '\140')"
dlr="$(printf '\044')"
inj_quote="${tmp_root}/a\";touch ${inj_canary};\""
inj_bt="${tmp_root}/${bt}touch ${inj_canary}${bt}"
inj_subst="${tmp_root}/${dlr}(touch ${inj_canary})\";touch ${inj_canary};\""
bs_oct="${tmp_root}/foo\\0141bar\\tbaz"

expect_fail "make-install-prefix-quote-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install PREFIX="$inj_quote"
expect_fail "make-uninstall-prefix-quote-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall PREFIX="$inj_quote"
expect_fail "make-install-destdir-quote-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install DESTDIR="$inj_quote" PREFIX="/usr/local"
expect_fail "make-uninstall-destdir-quote-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall DESTDIR="$inj_quote" PREFIX="/usr/local"

expect_fail "make-install-prefix-backtick-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install PREFIX="$inj_bt"
expect_fail "make-uninstall-prefix-backtick-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall PREFIX="$inj_bt"
expect_fail "make-install-destdir-backtick-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install DESTDIR="$inj_bt" PREFIX="/usr/local"
expect_fail "make-uninstall-destdir-backtick-inj" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall DESTDIR="$inj_bt" PREFIX="/usr/local"

expect_fail "make-install-env-prefix-subst-inj" "disallowed characters outside safe path allowlist" \
  env PREFIX="$inj_subst" make --no-print-directory install
expect_fail "make-uninstall-env-prefix-subst-inj" "disallowed characters outside safe path allowlist" \
  env PREFIX="$inj_subst" make --no-print-directory uninstall
expect_fail "make-install-env-destdir-subst-inj" "disallowed characters outside safe path allowlist" \
  env DESTDIR="$inj_subst" PREFIX="/usr/local" make --no-print-directory install
expect_fail "make-uninstall-env-destdir-subst-inj" "disallowed characters outside safe path allowlist" \
  env DESTDIR="$inj_subst" PREFIX="/usr/local" make --no-print-directory uninstall

if [ -e "$inj_canary" ]; then
  echo "test-install: Make recipe shell injection created canary file: ${inj_canary}" >&2
  exit 1
fi

expect_fail "make-install-prefix-bs-octal" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install PREFIX="$bs_oct"
if ! grep -Fq -- 'foo\0141bar\tbaz' "${tmp_root}/probe.log"; then
  printf '%s\n' "test-install: make install did not preserve literal '\\0141'/'\\t' in stderr" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi
expect_fail "make-uninstall-prefix-bs-octal" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall PREFIX="$bs_oct"
if ! grep -Fq -- 'foo\0141bar\tbaz' "${tmp_root}/probe.log"; then
  printf '%s\n' "test-install: make uninstall did not preserve literal '\\0141'/'\\t' in stderr" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi
expect_fail "make-install-destdir-bs-octal" "disallowed characters outside safe path allowlist" \
  make --no-print-directory install DESTDIR="$bs_oct" PREFIX="/usr/local"
if ! grep -Fq -- 'foo\0141bar\tbaz' "${tmp_root}/probe.log"; then
  printf '%s\n' "test-install: make install DESTDIR did not preserve literal '\\0141'/'\\t' in stderr" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi
expect_fail "make-uninstall-destdir-bs-octal" "disallowed characters outside safe path allowlist" \
  make --no-print-directory uninstall DESTDIR="$bs_oct" PREFIX="/usr/local"
if ! grep -Fq -- 'foo\0141bar\tbaz' "${tmp_root}/probe.log"; then
  printf '%s\n' "test-install: make uninstall DESTDIR did not preserve literal '\\0141'/'\\t' in stderr" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi

expect_fail "install-prefix-backslash-octal-a" "disallowed characters outside safe path allowlist" \
  ./scripts/install.sh install --src "$real_bin" --prefix "$bs_oct" --destdir ""
if ! grep -Fq -- 'foo\0141bar\tbaz' "${tmp_root}/probe.log"; then
  printf '%s\n' "test-install: backslash diagnostic did not preserve literal '\\0141'/'\\t' in stderr" >&2
  cat "${tmp_root}/probe.log" >&2
  exit 1
fi
if [ -e "${tmp_root}/fooabar" ]; then
  echo "test-install: backslash octal escape silently expanded into ${tmp_root}/fooabar" >&2
  exit 1
fi
expect_fail "install-prefix-backslash-octal-slash" "disallowed characters outside safe path allowlist" \
  ./scripts/install.sh preflight --prefix "${tmp_root}/foo\\057bar" --destdir ""
expect_fail "install-prefix-literal-backslash" "disallowed characters outside safe path allowlist" \
  ./scripts/install.sh preflight --prefix "${tmp_root}/foo\\bar" --destdir ""
expect_fail "install-destdir-backslash-octal" "disallowed characters outside safe path allowlist" \
  ./scripts/install.sh preflight --prefix "/usr/local" --destdir "$bs_oct"
tab_char="$(printf '\t')"
expect_fail "install-prefix-tab-char" "disallowed characters outside safe path allowlist" \
  ./scripts/install.sh preflight --prefix "${tmp_root}/bad${tab_char}tab" --destdir ""
nl_char='
'
expect_fail "install-prefix-newline" "must not contain control line breaks" \
  ./scripts/install.sh preflight --prefix "${tmp_root}/bad${nl_char}line" --destdir ""
cr_char="$(printf '\r')"
expect_fail "install-prefix-cr" "must not contain control line breaks" \
  ./scripts/install.sh preflight --prefix "${tmp_root}/bad${cr_char}cr" --destdir ""
expect_fail "install-destdir-cr" "must not contain control line breaks" \
  ./scripts/install.sh preflight --prefix "/usr/local" --destdir "${tmp_root}/bad${cr_char}cr"
expect_fail "install-destdir-dotdot" "must not contain '.' or '..' traversal segments" \
  make --no-print-directory install DESTDIR="${tmp_root}/a/../escape" PREFIX="/usr/local"
expect_fail "install-destdir-relative" "must be an absolute path" \
  make --no-print-directory install DESTDIR="relative/destdir" PREFIX="/usr/local"
expect_fail "install-destdir-root" "refusing DESTDIR='/'" \
  make --no-print-directory install DESTDIR="/" PREFIX="/usr/local"
expect_fail "install-missing-home" "HOME must be set when PREFIX is empty" \
  env -u HOME ./scripts/install.sh preflight --prefix "" --destdir ""

sym_src="${tmp_root}/sym-src-vandv"
ln -s "$real_bin" "$sym_src"
expect_fail "install-symlink-src" "refusing symlink source binary" \
  ./scripts/install.sh install --src "$sym_src" --prefix "${tmp_root}/sym-src-prefix" --destdir ""

noexec_src="${tmp_root}/noexec-src-vandv"
cp -- "$real_bin" "$noexec_src"
chmod 0644 "$noexec_src"
expect_fail "install-nonexec-src" "source binary missing, non-regular, or non-executable" \
  ./scripts/install.sh install --src "$noexec_src" --prefix "${tmp_root}/noexec-src-prefix" --destdir ""

oversize_src="${tmp_root}/oversize-src-vandv"
ruby -e 'File.open(ARGV.fetch(0), "wb") { |f| f.truncate(10485761) }' "$oversize_src"
chmod 0755 "$oversize_src"
expect_fail "install-oversize-src" "exceeds 10 MiB limit: 10485761 > 10485760" \
  ./scripts/install.sh install --src "$oversize_src" --prefix "${tmp_root}/oversize-prefix" --destdir ""
rm -f -- "$oversize_src"
if [ -e "${tmp_root}/oversize-prefix/bin/vandv" ]; then
  echo "test-install: oversize binary was unexpectedly installed" >&2
  exit 1
fi

bad_arg_rc=0
./scripts/install.sh --unknown-flag >"${tmp_root}/bad-arg.log" 2>&1 || bad_arg_rc=$?
if [ "$bad_arg_rc" -ne 2 ] || ! grep -Fq "usage:" "${tmp_root}/bad-arg.log"; then
  echo "test-install: expected exit 2 + usage for unknown flag, got rc=${bad_arg_rc}" >&2
  exit 1
fi

# 11. Clean uninstall and idempotent second uninstall
make --no-print-directory uninstall PREFIX="$prefix"
if [ -e "$dst" ] || [ -L "$dst" ]; then
  echo "test-install: uninstall did not remove ${dst}" >&2
  exit 1
fi
make --no-print-directory uninstall PREFIX="$prefix"

echo "test-install: OK"
