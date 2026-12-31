#!/bin/sh
# Single authoritative SHA-256 content-addressed builder for ASan+UBSan sqlite3.o
# shared by tests/store/run-store-tests.sh and tests/migrate/run-migrate-tests.sh.
# Eliminates duplicate 250K-line sqlite3.c compilation while enforcing symlink-safe
# atomic staging under .lake/build/c/.
set -eu

usage() {
  echo "usage: $0 [--self-test]" >&2
  exit 2
}

sha256_stream() {
  if [ "$(uname -s)" = "Linux" ]; then
    sha256sum | awk '{print $1}'
  else
    shasum -a 256 | awk '{print $1}'
  fi
}

require_safe_dir_chain() {
  rsdc_root="$1"
  for rsdc_rel in ".lake" ".lake/build" ".lake/build/c"; do
    rsdc_p="${rsdc_root}/${rsdc_rel}"
    if [ -L "$rsdc_p" ] || { [ -e "$rsdc_p" ] && [ ! -d "$rsdc_p" ]; }; then
      echo "build-sqlite-asan: refusing symlink or non-directory ${rsdc_rel}" >&2
      return 1
    fi
  done
  return 0
}

build_sqlite_asan_in_repo() {
  bsa_root="$1"
  bsa_cc="${CC:-cc}"
  bsa_src_c="${bsa_root}/csrc/sqlite3/sqlite3.c"
  bsa_src_h="${bsa_root}/csrc/sqlite3/sqlite3.h"

  for bsa_f in "$bsa_src_c" "$bsa_src_h"; do
    if [ -L "$bsa_f" ] || [ ! -f "$bsa_f" ]; then
      echo "build-sqlite-asan: missing, symlinked, or non-regular source file: ${bsa_f}" >&2
      return 1
    fi
  done

  require_safe_dir_chain "$bsa_root" || return 1

  bsa_cc_path="$(command -v "$bsa_cc" 2>/dev/null || true)"
  if [ -z "$bsa_cc_path" ]; then
    echo "build-sqlite-asan: C compiler not found on PATH: ${bsa_cc}" >&2
    return 1
  fi
  bsa_cc_ver="$("$bsa_cc" --version 2>&1 | head -n 1 || true)"
  bsa_os="$(uname -s)"
  bsa_arch="$(uname -m)"

  bsa_flags="-O1 -g -fno-omit-frame-pointer -fPIC -fsanitize=address,undefined -DSQLITE_DISABLE_LFS -DSQLITE_DQS=0 -DSQLITE_DEFAULT_MEMSTATUS=0 -DSQLITE_DEFAULT_FILE_PERMISSIONS=0600 -DSQLITE_OMIT_LOAD_EXTENSION -DSQLITE_OMIT_DEPRECATED -DSQLITE_THREADSAFE=1 -DSQLITE_USE_URI=0 -DSQLITE_TEMP_STORE=2"
  bsa_key="$(
    {
      printf 'v1|%s|%s|%s|%s|%s\n' "$bsa_os" "$bsa_arch" "$bsa_cc_path" "$bsa_cc_ver" "$bsa_flags"
      cat -- "$bsa_src_c" "$bsa_src_h"
    } | sha256_stream
  )"
  case "$bsa_key" in
    *[!0123456789abcdef]*|'')
      echo "build-sqlite-asan: failed to compute SHA-256 cache key" >&2
      return 1
      ;;
  esac
  if [ "${#bsa_key}" -ne 64 ]; then
    echo "build-sqlite-asan: unexpected SHA-256 cache key length" >&2
    return 1
  fi

  bsa_cache_dir="${bsa_root}/.lake/build/c"
  bsa_obj="${bsa_cache_dir}/sqlite3_asan.${bsa_key}.o"

  if [ -L "$bsa_obj" ] || { [ -e "$bsa_obj" ] && [ ! -f "$bsa_obj" ]; }; then
    echo "build-sqlite-asan: refusing symlink or non-regular cache object: ${bsa_obj}" >&2
    return 1
  fi

  if [ -f "$bsa_obj" ] && [ -s "$bsa_obj" ]; then
    printf '%s\n' "$bsa_obj"
    return 0
  fi

  mkdir -p -- "$bsa_cache_dir"
  require_safe_dir_chain "$bsa_root" || return 1

  bsa_stage=""
  bsa_cleanup() {
    if [ -n "$bsa_stage" ]; then
      rm -f -- "$bsa_stage"
      bsa_stage=""
    fi
  }
  trap bsa_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  bsa_stage="$(mktemp "${bsa_cache_dir}/.sqlite3_asan.tmp.XXXXXX")"
  "$bsa_cc" \
    -O1 \
    -g \
    -fno-omit-frame-pointer \
    -fPIC \
    -fsanitize=address,undefined \
    -DSQLITE_DISABLE_LFS \
    -DSQLITE_DQS=0 \
    -DSQLITE_DEFAULT_MEMSTATUS=0 \
    -DSQLITE_DEFAULT_FILE_PERMISSIONS=0600 \
    -DSQLITE_OMIT_LOAD_EXTENSION \
    -DSQLITE_OMIT_DEPRECATED \
    -DSQLITE_THREADSAFE=1 \
    -DSQLITE_USE_URI=0 \
    -DSQLITE_TEMP_STORE=2 \
    -I "${bsa_root}/csrc/sqlite3" \
    -c \
    -o "$bsa_stage" \
    "$bsa_src_c"

  if [ ! -f "$bsa_stage" ] || [ ! -s "$bsa_stage" ]; then
    echo "build-sqlite-asan: compiler produced missing or empty object file" >&2
    exit 1
  fi

  require_safe_dir_chain "$bsa_root" || exit 1
  if [ -L "$bsa_obj" ] || { [ -e "$bsa_obj" ] && [ ! -f "$bsa_obj" ]; }; then
    echo "build-sqlite-asan: refusing symlink or non-regular cache object: ${bsa_obj}" >&2
    exit 1
  fi
  mv -f -- "$bsa_stage" "$bsa_obj"
  bsa_stage=""
  trap - EXIT INT TERM

  printf '%s\n' "$bsa_obj"
}

run_self_tests() {
  self_script="$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")"
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_COMMON_DIR

  tmp_base="${TMPDIR:-/tmp}"
  tmp_base="${tmp_base%/}"
  st_root="$(mktemp -d "${tmp_base}/vandv-sqlite-asan-st-XXXXXX")"
  st_cleanup() {
    rm -rf -- "$st_root"
  }
  trap st_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  expect_fail() {
    ef_label="$1"
    ef_expect="$2"
    shift 2
    ef_log="${st_root}/probe-${ef_label}.log"
    ef_rc=0
    "$@" >"$ef_log" 2>&1 || ef_rc=$?
    if [ "$ef_rc" -eq 0 ]; then
      echo "build-sqlite-asan --self-test FAILED (${ef_label}): expected non-zero exit" >&2
      exit 1
    fi
    if [ -n "$ef_expect" ] && ! grep -Fq -- "$ef_expect" "$ef_log"; then
      echo "build-sqlite-asan --self-test FAILED (${ef_label}): expected '${ef_expect}', got:" >&2
      cat "$ef_log" >&2
      exit 1
    fi
  }

  expect_fail "unknown-flag" "usage:" "$self_script" --bogus-flag

  make_fixture_repo() {
    mfr_dir="$1"
    mkdir -p "${mfr_dir}/csrc/sqlite3"
    git init -q "$mfr_dir"
    printf 'int sqlite3_stub_fn(void) { return 42; }\n' > "${mfr_dir}/csrc/sqlite3/sqlite3.c"
    printf 'int sqlite3_stub_fn(void);\n' > "${mfr_dir}/csrc/sqlite3/sqlite3.h"
  }

  # 1. Cold build + warm cache hit + invalidation on source edit.
  st_repo="${st_root}/repo-ok"
  make_fixture_repo "$st_repo"
  obj1="$( cd "$st_repo" && "$self_script" )"
  if [ ! -f "$obj1" ] || [ ! -s "$obj1" ]; then
    echo "build-sqlite-asan --self-test FAILED (cold-build): missing or empty object ${obj1}" >&2
    exit 1
  fi
  for leftover in "${st_repo}/.lake/build/c"/.sqlite3_asan.tmp.*; do
    if [ -e "$leftover" ] || [ -L "$leftover" ]; then
      echo "build-sqlite-asan --self-test FAILED: leftover staging file ${leftover}" >&2
      exit 1
    fi
  done

  real_cc="$(command -v "${CC:-cc}")"
  # Verify warm cache hit does not re-invoke CC using a counter wrapper.
  st_count_file="${st_root}/cc-count"
  : > "$st_count_file"
  st_count_cc="${st_root}/count-cc"
  cat <<EOF > "$st_count_cc"
#!/bin/sh
if [ "\${1:-}" = "--version" ]; then
  exec "${real_cc}" --version
fi
printf 'x\n' >> "${st_count_file}"
exec "${real_cc}" "\$@"
EOF
  chmod 0755 "$st_count_cc"
  obj_c1="$( cd "$st_repo" && CC="$st_count_cc" "$self_script" )"
  obj_c2="$( cd "$st_repo" && CC="$st_count_cc" "$self_script" )"
  if [ "$obj_c1" != "$obj_c2" ]; then
    echo "build-sqlite-asan --self-test FAILED (cache-hit): path changed (${obj_c1} != ${obj_c2})" >&2
    exit 1
  fi
  cc_calls="$(wc -l < "$st_count_file" | tr -d '[:space:]')"
  if [ "$cc_calls" -ne 1 ]; then
    echo "build-sqlite-asan --self-test FAILED (cache-hit): expected 1 CC compile call, got ${cc_calls}" >&2
    exit 1
  fi

  # Modifying sqlite3.h must change the content-addressed key and trigger a fresh compile.
  printf 'int sqlite3_stub_fn2(void);\n' >> "${st_repo}/csrc/sqlite3/sqlite3.h"
  obj_c3="$( cd "$st_repo" && CC="$st_count_cc" "$self_script" )"
  if [ "$obj_c3" = "$obj_c1" ]; then
    echo "build-sqlite-asan --self-test FAILED (invalidation): key did not change after sqlite3.h edit" >&2
    exit 1
  fi
  cc_calls_after="$(wc -l < "$st_count_file" | tr -d '[:space:]')"
  if [ "$cc_calls_after" -ne 2 ]; then
    echo "build-sqlite-asan --self-test FAILED (invalidation): expected 2 CC compile calls, got ${cc_calls_after}" >&2
    exit 1
  fi

  run_in_dir() {
    rid_dir="$1"
    shift
    ( cd "$rid_dir" && "$@" )
  }

  # 2. Live-symlink refusals on .lake, .lake/build, .lake/build/c, sqlite3.c, sqlite3.h, and cached object.
  # Every target below is a real existing directory or regular file so removing any [ -L ] guard fails --self-test.
  st_real_dir="${st_root}/real-target-dir"
  mkdir -p "$st_real_dir"
  st_real_c="${st_root}/real-sqlite3.c"
  st_real_h="${st_root}/real-sqlite3.h"
  printf 'int sqlite3_stub_fn(void) { return 42; }\n' > "$st_real_c"
  printf 'int sqlite3_stub_fn(void);\n' > "$st_real_h"

  st_sym="${st_root}/repo-sym-lake"
  make_fixture_repo "$st_sym"
  ln -s "$st_real_dir" "${st_sym}/.lake"
  expect_fail "symlink-lake" "refusing symlink or non-directory .lake" \
    run_in_dir "$st_sym" "$self_script"

  st_sym="${st_root}/repo-sym-build"
  make_fixture_repo "$st_sym"
  mkdir -p "${st_sym}/.lake"
  ln -s "$st_real_dir" "${st_sym}/.lake/build"
  expect_fail "symlink-lake-build" "refusing symlink or non-directory .lake/build" \
    run_in_dir "$st_sym" "$self_script"

  st_sym="${st_root}/repo-sym-c"
  make_fixture_repo "$st_sym"
  mkdir -p "${st_sym}/.lake/build"
  ln -s "$st_real_dir" "${st_sym}/.lake/build/c"
  expect_fail "symlink-lake-build-c" "refusing symlink or non-directory .lake/build/c" \
    run_in_dir "$st_sym" "$self_script"

  st_sym="${st_root}/repo-sym-src-c"
  make_fixture_repo "$st_sym"
  rm -f "${st_sym}/csrc/sqlite3/sqlite3.c"
  ln -s "$st_real_c" "${st_sym}/csrc/sqlite3/sqlite3.c"
  expect_fail "symlink-sqlite-src-c" "missing, symlinked, or non-regular source file" \
    run_in_dir "$st_sym" "$self_script"

  st_sym="${st_root}/repo-sym-src-h"
  make_fixture_repo "$st_sym"
  rm -f "${st_sym}/csrc/sqlite3/sqlite3.h"
  ln -s "$st_real_h" "${st_sym}/csrc/sqlite3/sqlite3.h"
  expect_fail "symlink-sqlite-src-h" "missing, symlinked, or non-regular source file" \
    run_in_dir "$st_sym" "$self_script"

  st_sym="${st_root}/repo-sym-obj"
  make_fixture_repo "$st_sym"
  obj_s="$( cd "$st_sym" && "$self_script" )"
  st_real_obj="${st_root}/real-sqlite3-asan.o"
  cp -- "$obj_s" "$st_real_obj"
  rm -f -- "$obj_s"
  ln -s "$st_real_obj" "$obj_s"
  expect_fail "symlink-cache-obj" "refusing symlink or non-regular cache object" \
    run_in_dir "$st_sym" "$self_script"

  echo "build-sqlite-asan --self-test: OK"
}

case "$#" in
  0)
    repo_root="$(git rev-parse --show-toplevel)"
    build_sqlite_asan_in_repo "$repo_root"
    ;;
  1)
    case "$1" in
      --self-test)
        run_self_tests "$0"
        ;;
      *)
        usage
        ;;
    esac
    ;;
  *)
    usage
    ;;
esac
