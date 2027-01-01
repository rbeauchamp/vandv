#!/usr/bin/env bash
set -euo pipefail

# Deterministic TLA+/TLC shell-protocol verification suite for `vandv`:
# 1. Resolves and SHA-256-verifies pinned `tla2tools.jar v1.7.4` with symlink-safe atomic staging.
# 2. Audits every `spec/tla/*.cfg` to enforce `CHECK_DEADLOCK TRUE` (stripping both `\*` and
#    nested `(* ... *)` comments) and rejects symlinks/non-regular `.cfg` files.
# 3. Runs all 3 deadlock-free TLC baselines (`BaselineFailFast.cfg`, `BaselineRebaseRecovery.cfg`,
#    `BaselineStatusProbe.cfg`) with isolated `-Djava.io.tmpdir` and `-workers 1`.
# 4. Runs all 9 deliberate fault-injection TLC falsifications asserting exact expected exit codes
#    (`11` for deadlock, `12` for invariant violation) and exact expected violation names.
# 5. Enforces exact executed-`.cfg` completeness against `spec/tla/*.cfg` on disk and runs
#    disposable-temp negative probes verifying every guard fails closed.

readonly TLA_VERSION="v1.7.4"
readonly TLA_URL="https://github.com/tlaplus/tlaplus/releases/download/${TLA_VERSION}/tla2tools.jar"
readonly TLA_SHA256="936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
readonly TLC_WORKERS="1"
readonly TLC_FP="0"
readonly TLC_SEED="1"

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
TLA_DIR="${SCRIPT_DIR}/tla"
SHELL_SPEC_FILE="${TLA_DIR}/ShellProtocol.tla"
REBASE_SPEC_FILE="${TLA_DIR}/RebaseRecovery.tla"
STATUS_SPEC_FILE="${TLA_DIR}/StatusProbe.tla"

TLA_JAR=""
TMP_META_ROOT=""
TMP_DOWNLOAD_JAR=""
CURL_PID=""

cleanup() {
    if [[ -n "$CURL_PID" ]]; then
        kill "$CURL_PID" 2>/dev/null || true
        wait "$CURL_PID" 2>/dev/null || true
        CURL_PID=""
    fi
    if [[ -n "$TMP_DOWNLOAD_JAR" ]]; then
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
    fi
    if [[ -n "$TMP_META_ROOT" ]]; then
        rm -rf -- "$TMP_META_ROOT"
        TMP_META_ROOT=""
    fi
}

on_signal() {
    local sig="$1"
    local code="$2"
    cleanup
    trap - "$sig" EXIT
    exit "$code"
}

trap cleanup EXIT
trap 'on_signal INT 130' INT
trap 'on_signal TERM 143' TERM

if [[ $# -ne 0 ]]; then
    echo "Error: spec/check.sh does not accept command-line arguments (got $#)" >&2
    exit 2
fi

echo "==> 1. Resolving SHA-256-verified tla2tools.jar (${TLA_VERSION})"
if ! command -v java >/dev/null 2>&1 || ! java -version >/dev/null 2>&1; then
    echo "Error: java (JDK 17+) is required to run TLC" >&2
    exit 1
fi

for spec_f in "$SHELL_SPEC_FILE" "$REBASE_SPEC_FILE" "$STATUS_SPEC_FILE"; do
    if [[ -L "$spec_f" || ! -f "$spec_f" ]]; then
        echo "Error: TLA+ specification missing or non-regular at ${spec_f}" >&2
        exit 1
    fi
done

compute_sha256() {
    local target="$1"
    if [[ -L "$target" || ! -f "$target" ]]; then
        echo "Error: refusing non-regular or symlink file for SHA-256 check: ${target}" >&2
        return 1
    fi
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -- "$target" | awk '{sub(/^\\/, "", $1); print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 -- "$target" | awk '{sub(/^\\/, "", $1); print $1}'
    else
        echo "Error: neither sha256sum nor shasum is available to verify tla2tools.jar" >&2
        return 2
    fi
}

verify_jar_sha256() {
    local jar_path="$1"
    local actual_sha
    if ! actual_sha="$(compute_sha256 "$jar_path")"; then
        return 1
    fi
    if [[ "$actual_sha" != "$TLA_SHA256" ]]; then
        echo "Error: SHA-256 mismatch for ${jar_path}" >&2
        echo "  expected: ${TLA_SHA256}" >&2
        echo "  actual:   ${actual_sha}" >&2
        return 1
    fi
}

resolve_tla_jar() {
    local jar_path
    local custom_cache=0
    if [[ -n "${TLA2TOOLS_CACHE:-}" ]]; then
        custom_cache=1
        jar_path="$TLA2TOOLS_CACHE"
        if [[ -z "${jar_path//[[:space:]]/}" || "$jar_path" == */ ]]; then
            echo "Error: TLA2TOOLS_CACHE must be a non-empty regular file path: ${jar_path}" >&2
            return 1
        fi
    else
        local cache_root
        local cache_suffix=""
        if [[ -n "${XDG_CACHE_HOME:-}" ]]; then
            cache_root="$XDG_CACHE_HOME"
        elif [[ -n "${HOME:-}" ]]; then
            cache_root="$HOME"
            cache_suffix="/.cache"
        else
            echo "Error: TLA2TOOLS_CACHE, XDG_CACHE_HOME, or HOME must be set" >&2
            return 1
        fi
        if [[ -z "${cache_root//[[:space:]]/}" ]]; then
            echo "Error: cache directory must not be empty or whitespace" >&2
            return 1
        fi
        jar_path="${cache_root%/}${cache_suffix}/vandv/tla2tools-${TLA_VERSION}.jar"
    fi

    local jar_dir
    jar_dir="$(dirname -- "$jar_path")" || return 1
    if [[ -e "$jar_dir" && ! -d "$jar_dir" ]]; then
        echo "Error: cache parent path exists and is not a directory: ${jar_dir}" >&2
        return 1
    fi
    if [[ "$custom_cache" -eq 0 && -L "$jar_dir" ]]; then
        echo "Error: refusing symlink default cache directory: ${jar_dir}" >&2
        return 1
    fi

    if [[ -L "$jar_path" || ( -e "$jar_path" && ! -f "$jar_path" ) ]]; then
        echo "Error: TLA2TOOLS_CACHE path exists and is not a regular file: ${jar_path}" >&2
        return 1
    fi

    if [[ -f "$jar_path" ]]; then
        if ! verify_jar_sha256 "$jar_path"; then
            echo "Error: cached jar failed SHA-256 verification at ${jar_path}; remove it and re-run." >&2
            return 1
        fi
        TLA_JAR="$jar_path"
        return 0
    fi

    if ! command -v curl >/dev/null 2>&1; then
        echo "Error: curl is required to download tla2tools.jar ${TLA_VERSION}" >&2
        return 1
    fi

    mkdir -p -- "$jar_dir" || return 1
    TMP_DOWNLOAD_JAR="$(mktemp "${jar_dir%/}/tla2tools.jar.XXXXXX")" || return 1

    echo "Downloading tla2tools.jar (${TLA_VERSION}) to ${jar_path}..." >&2
    local curl_rc=0
    curl --disable --proto '=https' --tlsv1.2 \
        --connect-timeout 15 --max-time 120 \
        --location --fail --silent --show-error \
        --retry 3 --retry-delay 2 \
        --output "$TMP_DOWNLOAD_JAR" \
        "$TLA_URL" &
    CURL_PID=$!
    wait "$CURL_PID" || curl_rc=$?
    CURL_PID=""

    if [[ "$curl_rc" -ne 0 ]]; then
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
        echo "Error: failed to download ${TLA_URL}" >&2
        return 1
    fi

    if ! verify_jar_sha256 "$TMP_DOWNLOAD_JAR"; then
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
        return 1
    fi

    chmod -- 0644 "$TMP_DOWNLOAD_JAR" || {
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
        return 1
    }

    if [[ -L "$jar_path" || ( -e "$jar_path" && ! -f "$jar_path" ) ]]; then
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
        echo "Error: refusing to overwrite non-regular or symlink cache path: ${jar_path}" >&2
        return 1
    fi

    if ! mv -f -- "$TMP_DOWNLOAD_JAR" "$jar_path"; then
        rm -f -- "$TMP_DOWNLOAD_JAR"
        TMP_DOWNLOAD_JAR=""
        return 1
    fi
    TMP_DOWNLOAD_JAR=""
    TLA_JAR="$jar_path"
}

resolve_tla_jar
if [[ -z "$TLA_JAR" ]]; then
    echo "Error: failed to resolve tla2tools.jar" >&2
    exit 1
fi
echo "  [PASS] verified tla2tools.jar (${TLA_VERSION})"

tmp_base="${TMPDIR:-/tmp}"
while [[ "$tmp_base" != "/" && "$tmp_base" == */ ]]; do
    tmp_base="${tmp_base%/}"
done
if [[ "$tmp_base" == "/" ]]; then
    TMP_META_ROOT="$(mktemp -d "/vandv_spec_tla.XXXXXX")"
else
    TMP_META_ROOT="$(mktemp -d "${tmp_base}/vandv_spec_tla.XXXXXX")"
fi

verify_cfg_deadlock_true() {
    local cfg_path="$1"
    if [[ -L "$cfg_path" || ! -f "$cfg_path" ]]; then
        echo "Error: refusing non-regular or symlink TLA+ .cfg file: ${cfg_path}" >&2
        return 1
    fi
    local err_msg=""
    if ! err_msg="$(awk '
        BEGIN {
            depth = 0
            seen = 0
            expect = 0
            bad = 0
        }
        {
            line = $0
            sub(/\r$/, "", line)
            n = length(line)
            out = ""
            i = 1
            while (i <= n) {
                c2 = substr(line, i, 2)
                if (depth > 0) {
                    if (c2 == "(*") {
                        depth++
                        i += 2
                    } else if (c2 == "*)") {
                        depth--
                        out = out " "
                        i += 2
                    } else {
                        i++
                    }
                } else {
                    if (c2 == "(*") {
                        depth = 1
                        i += 2
                    } else if (c2 == "\\*") {
                        break
                    } else {
                        out = out substr(line, i, 1)
                        i++
                    }
                }
            }
            nt = split(out, toks, /[ \t]+/)
            for (k = 1; k <= nt; k++) {
                t = toks[k]
                if (t == "") {
                    continue
                }
                if (expect) {
                    if (t != "TRUE") {
                        printf "sets CHECK_DEADLOCK %s (must be TRUE)\n", t
                        bad = 1
                        exit 1
                    }
                    seen++
                    expect = 0
                } else if (t == "CHECK_DEADLOCK") {
                    expect = 1
                }
            }
        }
        END {
            if (bad) {
                exit 1
            }
            if (depth > 0) {
                print "contains an unterminated (* ... *) block comment"
                exit 1
            }
            if (expect || seen == 0) {
                print "must explicitly declare CHECK_DEADLOCK TRUE"
                exit 1
            }
        }
    ' < "$cfg_path")"; then
        if [[ -n "$err_msg" ]]; then
            echo "Error: ${cfg_path} ${err_msg}" >&2
        else
            echo "Error: failed to audit CHECK_DEADLOCK in ${cfg_path}" >&2
        fi
        return 1
    fi
}

audit_all_tla_cfgs() {
    local target_tla_dir="${1:-$TLA_DIR}"
    local found=0
    local rc=0
    local cfg

    if [[ ! -d "$target_tla_dir" ]]; then
        echo "Error: TLA+ directory not found: ${target_tla_dir}" >&2
        return 1
    fi
    while [[ "$target_tla_dir" != "/" && "$target_tla_dir" == */ ]]; do
        target_tla_dir="${target_tla_dir%/}"
    done

    while IFS= read -r cfg; do
        [[ -n "$cfg" ]] || continue
        found=$((found + 1))
        if ! verify_cfg_deadlock_true "$cfg"; then
            rc=1
        fi
    done < <(find "$target_tla_dir" -name '*.cfg' | LC_ALL=C sort)

    if [[ "$found" -eq 0 ]]; then
        echo "Error: no TLA+ .cfg files found under ${target_tla_dir}" >&2
        return 1
    fi
    return "$rc"
}

run_tlc() {
    local spec_file="$1"
    local cfg_path="$2"
    local meta_dir="$3"
    local out_file="$4"
    local java_tmp_dir="${meta_dir}-tmp"

    mkdir -p -- "$java_tmp_dir"
    TMPDIR="$java_tmp_dir" java -XX:+UseParallelGC \
        "-Djava.io.tmpdir=${java_tmp_dir}" \
        -cp "$TLA_JAR" \
        tlc2.TLC \
        -workers "$TLC_WORKERS" \
        -fp "$TLC_FP" \
        -seed "$TLC_SEED" \
        -cleanup \
        -metadir "$meta_dir" \
        -config "$cfg_path" \
        "$spec_file" >"$out_file" 2>&1
}

print_tlc_summary() {
    local label="$1"
    local out_file="$2"
    local stats
    local elapsed
    stats="$(grep -E '^[0-9]+ states generated,' "$out_file" | tail -n 1 || true)"
    elapsed="$(grep -E '^Finished in ' "$out_file" | tail -n 1 || true)"
    echo "  [PASS] ${label}: ${stats:-ok} (${elapsed:-done})"
}

format_csv_lines() {
    awk 'NR > 1 { printf ", " } { printf "%s", $0 }'
}

verify_executed_cfgs_complete() {
    local target_tla_dir="$1"
    shift

    if [[ ! -d "$target_tla_dir" ]]; then
        echo "Error: TLA+ directory not found: ${target_tla_dir}" >&2
        return 1
    fi
    while [[ "$target_tla_dir" != "/" && "$target_tla_dir" == */ ]]; do
        target_tla_dir="${target_tla_dir%/}"
    done

    if [[ $# -eq 0 ]]; then
        echo "Error: no executed TLA+ .cfg entries recorded" >&2
        return 1
    fi

    local check_dir
    check_dir="$(mktemp -d "${TMP_META_ROOT}/cfgcheck.XXXXXX")"
    local exec_sorted_file="${check_dir}/exec.sorted"
    local exec_uniq_file="${check_dir}/exec.uniq"
    local disc_sorted_file="${check_dir}/disc.sorted"
    local prefix
    if [[ "$target_tla_dir" == "/" ]]; then
        prefix="/"
    else
        prefix="${target_tla_dir}/"
    fi

    local item
    : > "$exec_sorted_file"
    for item in "$@"; do
        printf '%s\n' "$item" >> "$exec_sorted_file"
    done
    LC_ALL=C sort -o "$exec_sorted_file" "$exec_sorted_file"

    local dups
    dups="$(LC_ALL=C uniq -d "$exec_sorted_file")"
    if [[ -n "$dups" ]]; then
        echo "Error: duplicate executed TLA+ .cfg entries: $(printf '%s\n' "$dups" | format_csv_lines)" >&2
        rm -rf -- "$check_dir"
        return 1
    fi
    LC_ALL=C uniq "$exec_sorted_file" > "$exec_uniq_file"

    : > "$disc_sorted_file"
    while IFS= read -r item; do
        [[ -n "$item" ]] || continue
        if [[ -L "$item" || ! -f "$item" ]]; then
            echo "Error: refusing non-regular or symlink TLA+ .cfg file: ${item}" >&2
            rm -rf -- "$check_dir"
            return 1
        fi
        printf '%s\n' "${item#"$prefix"}" >> "$disc_sorted_file"
    done < <(find "$target_tla_dir" -name '*.cfg' | LC_ALL=C sort)

    if [[ ! -s "$disc_sorted_file" ]]; then
        echo "Error: no TLA+ .cfg files found under ${target_tla_dir}" >&2
        rm -rf -- "$check_dir"
        return 1
    fi
    LC_ALL=C sort -u -o "$disc_sorted_file" "$disc_sorted_file"

    local unexecuted
    local missing
    unexecuted="$(LC_ALL=C comm -23 "$disc_sorted_file" "$exec_uniq_file")"
    missing="$(LC_ALL=C comm -13 "$disc_sorted_file" "$exec_uniq_file")"
    rm -rf -- "$check_dir"

    if [[ -n "$unexecuted" || -n "$missing" ]]; then
        if [[ -n "$unexecuted" ]]; then
            echo "Error: unexecuted TLA+ .cfg file(s) on disk: $(printf '%s\n' "$unexecuted" | format_csv_lines)" >&2
        fi
        if [[ -n "$missing" ]]; then
            echo "Error: executed TLA+ .cfg entry missing on disk: $(printf '%s\n' "$missing" | format_csv_lines)" >&2
        fi
        return 1
    fi
}

EXECUTED_CFGS=()

verify_baseline() {
    local spec_file="$1"
    local cfg_name="$2"
    local cfg_path="${TLA_DIR}/${cfg_name}"
    local out_file="${TMP_META_ROOT}/${cfg_name}.log"
    local rc=0

    verify_cfg_deadlock_true "$cfg_path"
    run_tlc "$spec_file" "$cfg_path" "${TMP_META_ROOT}/meta-${cfg_name}" "$out_file" || rc=$?
    if [[ "$rc" -ne 0 ]] || ! grep -Fqx "Model checking completed. No error has been found." "$out_file"; then
        echo "Error: ${cfg_name} failed baseline TLC verification (exit code ${rc})." >&2
        cat "$out_file" >&2
        exit 1
    fi
    EXECUTED_CFGS+=("$cfg_name")
    print_tlc_summary "${cfg_name}" "$out_file"
}

verify_fault_injection() {
    local spec_file="$1"
    local cfg_name="$2"
    local expected_invariant="$3"
    local cfg_path="${TLA_DIR}/${cfg_name}"
    local out_file="${TMP_META_ROOT}/${cfg_name}.log"
    local expected_line="Error: Invariant ${expected_invariant} is violated."
    local rc=0

    verify_cfg_deadlock_true "$cfg_path"
    run_tlc "$spec_file" "$cfg_path" "${TMP_META_ROOT}/meta-${cfg_name}" "$out_file" || rc=$?
    if [[ "$rc" -ne 12 ]]; then
        echo "Error: ${cfg_name} exited with code ${rc}; expected 12 (invariant violation for ${expected_invariant})." >&2
        cat "$out_file" >&2
        exit 1
    fi
    if ! grep -Fq "$expected_line" "$out_file"; then
        echo "Error: ${cfg_name} did not report expected violation: ${expected_line}" >&2
        cat "$out_file" >&2
        exit 1
    fi
    EXECUTED_CFGS+=("$cfg_name")
    print_tlc_summary "${cfg_name} -> ${expected_invariant} counterexample (exit 12)" "$out_file"
}

verify_deadlock_fault() {
    local spec_file="$1"
    local cfg_name="$2"
    local cfg_path="${TLA_DIR}/${cfg_name}"
    local out_file="${TMP_META_ROOT}/${cfg_name}.log"
    local expected_line="Error: Deadlock reached."
    local rc=0

    verify_cfg_deadlock_true "$cfg_path"
    run_tlc "$spec_file" "$cfg_path" "${TMP_META_ROOT}/meta-${cfg_name}" "$out_file" || rc=$?
    if [[ "$rc" -ne 11 ]]; then
        echo "Error: ${cfg_name} exited with code ${rc}; expected 11 (real TLC deadlock reached)." >&2
        cat "$out_file" >&2
        exit 1
    fi
    if ! grep -Fq "$expected_line" "$out_file"; then
        echo "Error: ${cfg_name} did not report expected deadlock: ${expected_line}" >&2
        cat "$out_file" >&2
        exit 1
    fi
    EXECUTED_CFGS+=("$cfg_name")
    print_tlc_summary "${cfg_name} -> Deadlock reached counterexample (exit 11)" "$out_file"
}

echo "==> 2. Auditing all spec/tla/*.cfg and running baseline TLC checks (CHECK_DEADLOCK TRUE)"
audit_all_tla_cfgs "$TLA_DIR"
verify_baseline "$SHELL_SPEC_FILE" "BaselineFailFast.cfg"
verify_baseline "$REBASE_SPEC_FILE" "BaselineRebaseRecovery.cfg"
verify_baseline "$STATUS_SPEC_FILE" "BaselineStatusProbe.cfg"

echo "==> 3. Running deliberate fault-injection TLC falsifications (9 configs)"
verify_fault_injection "$SHELL_SPEC_FILE" "Fault403LockUnlink.cfg" "NoSplitLockOrOrphanLease"
verify_deadlock_fault "$SHELL_SPEC_FILE" "Fault408SiblingCollision.cfg"
verify_fault_injection "$SHELL_SPEC_FILE" "Fault409GlobalVerdictKey.cfg" "NoVerdictSM1Pollution"
verify_fault_injection "$SHELL_SPEC_FILE" "Fault90UnsafeOrphanReap.cfg" "NoUnsafeOrphanReap"
verify_fault_injection "$SHELL_SPEC_FILE" "FaultRT08ParkedPreemption.cfg" "SingleNonTerminalRunPerBranch"
verify_fault_injection "$SHELL_SPEC_FILE" "FaultRT08CrashedPreemption.cfg" "NoNewRunOverCrashedPendingEffect"
verify_fault_injection "$SHELL_SPEC_FILE" "FaultRT08PushedRunStranded.cfg" "NoPushedRunStrandedBySibling"
verify_fault_injection "$REBASE_SPEC_FILE" "FaultRT07TruncatedRebase.cfg" "NeverCommitTruncatedRebase"
verify_fault_injection "$STATUS_SPEC_FILE" "FaultRT17StatusToctou.cfg" "NeverMisclassifyLiveWriterAsDead"
verify_executed_cfgs_complete "$TLA_DIR" "${EXECUTED_CFGS[@]+"${EXECUTED_CFGS[@]}"}"
echo "  [PASS] executed TLA+ .cfg set matches all ${#EXECUTED_CFGS[@]} spec/tla/*.cfg files on disk"

echo "==> 4. Running disposable-temp negative probes for .cfg completeness, CHECK_DEADLOCK, and SHA-256"
assert_guard_rejects() {
    local label="$1"
    local expected_substr="$2"
    shift 2
    local err_out
    local rc=0
    err_out="$("$@" 2>&1)" || rc=$?
    if [[ "$rc" -eq 0 ]]; then
        echo "Error: guard negative probe '${label}' unexpectedly passed (expected failure containing '${expected_substr}')" >&2
        return 1
    fi
    if [[ "$err_out" != *"$expected_substr"* ]]; then
        echo "Error: guard negative probe '${label}' failed for unexpected reason:" >&2
        echo "  expected substring: ${expected_substr}" >&2
        echo "  actual output:      ${err_out}" >&2
        return 1
    fi
}

run_guard_self_tests() {
    local probe_root="${TMP_META_ROOT}/guard-probes"
    mkdir -p -- "$probe_root"

    local tla_probe="${probe_root}/tla"
    mkdir -p -- "$tla_probe"

    printf 'SPECIFICATION Spec\n(* outer (* inner *) comment *)\n\\* line comment\nCHECK_DEADLOCK TRUE\n' \
        > "${tla_probe}/ValidWithComments.cfg"
    verify_cfg_deadlock_true "${tla_probe}/ValidWithComments.cfg"

    printf 'SPECIFICATION Spec\n(* CHECK_DEADLOCK TRUE *)\n' > "${tla_probe}/CommentedOnly.cfg"
    assert_guard_rejects "tla-block-comment-bypass" "must explicitly declare CHECK_DEADLOCK TRUE" \
        verify_cfg_deadlock_true "${tla_probe}/CommentedOnly.cfg"

    printf 'SPECIFICATION Spec\n(* outer (* inner *) CHECK_DEADLOCK TRUE *)\n' > "${tla_probe}/NestedComment.cfg"
    assert_guard_rejects "tla-nested-block-comment-bypass" "must explicitly declare CHECK_DEADLOCK TRUE" \
        verify_cfg_deadlock_true "${tla_probe}/NestedComment.cfg"

    printf 'SPECIFICATION Spec\n\\* CHECK_DEADLOCK TRUE\n' > "${tla_probe}/LineComment.cfg"
    assert_guard_rejects "tla-line-comment-bypass" "must explicitly declare CHECK_DEADLOCK TRUE" \
        verify_cfg_deadlock_true "${tla_probe}/LineComment.cfg"

    printf 'SPECIFICATION Spec\n(* unterminated\nCHECK_DEADLOCK TRUE\n' > "${tla_probe}/Unterminated.cfg"
    assert_guard_rejects "tla-unterminated-block-comment" "unterminated (* ... *) block comment" \
        verify_cfg_deadlock_true "${tla_probe}/Unterminated.cfg"

    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n' > "${tla_probe}/DeadlockFalse.cfg"
    assert_guard_rejects "tla-deadlock-false" "sets CHECK_DEADLOCK FALSE (must be TRUE)" \
        verify_cfg_deadlock_true "${tla_probe}/DeadlockFalse.cfg"

    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\nCHECK_DEADLOCK FALSE\n' > "${tla_probe}/DeadlockSecondFalse.cfg"
    assert_guard_rejects "tla-deadlock-second-false" "sets CHECK_DEADLOCK FALSE (must be TRUE)" \
        verify_cfg_deadlock_true "${tla_probe}/DeadlockSecondFalse.cfg"

    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK\n' > "${tla_probe}/DeadlockMissingVal.cfg"
    assert_guard_rejects "tla-deadlock-missing-value" "must explicitly declare CHECK_DEADLOCK TRUE" \
        verify_cfg_deadlock_true "${tla_probe}/DeadlockMissingVal.cfg"

    ln -s "${tla_probe}/ValidWithComments.cfg" "${tla_probe}/Symlink.cfg"
    assert_guard_rejects "tla-symlink-cfg" "refusing non-regular or symlink TLA+ .cfg" \
        verify_cfg_deadlock_true "${tla_probe}/Symlink.cfg"

    local tla_scope="${probe_root}/tla-scope"
    mkdir -p -- "$tla_scope"
    cp "${TLA_DIR}"/*.cfg "${tla_scope}/"
    printf 'SPECIFICATION Spec\n' > "${tla_scope}/ExtraUnpinned.cfg"
    assert_guard_rejects "tla-scope-extra-cfg" "ExtraUnpinned.cfg" \
        audit_all_tla_cfgs "$tla_scope"

    local tla_exec_scope="${probe_root}/tla-exec-scope"
    mkdir -p -- "$tla_exec_scope"
    cp "${TLA_DIR}"/*.cfg "${tla_exec_scope}/"
    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\n' > "${tla_exec_scope}/ExtraUnexecuted.cfg"
    audit_all_tla_cfgs "$tla_exec_scope"
    assert_guard_rejects "tla-executed-cfg-extra-unexecuted" "unexecuted TLA+ .cfg" \
        verify_executed_cfgs_complete "$tla_exec_scope" "${EXECUTED_CFGS[@]+"${EXECUTED_CFGS[@]}"}"

    rm -f -- "${tla_exec_scope}/ExtraUnexecuted.cfg"
    mkdir -p -- "${tla_exec_scope}/nested"
    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\n' > "${tla_exec_scope}/nested/ExtraNested.cfg"
    audit_all_tla_cfgs "$tla_exec_scope"
    assert_guard_rejects "tla-executed-cfg-nested-unexecuted" "nested/ExtraNested.cfg" \
        verify_executed_cfgs_complete "$tla_exec_scope" "${EXECUTED_CFGS[@]+"${EXECUTED_CFGS[@]}"}"

    assert_guard_rejects "tla-executed-cfg-missing-on-disk" "missing on disk" \
        verify_executed_cfgs_complete "$TLA_DIR" "${EXECUTED_CFGS[@]+"${EXECUTED_CFGS[@]}"}" "MissingListed.cfg"
    assert_guard_rejects "tla-executed-cfg-empty-executed" "no executed TLA+ .cfg entries recorded" \
        verify_executed_cfgs_complete "$TLA_DIR"
    assert_guard_rejects "tla-executed-cfg-duplicate-executed" "duplicate executed TLA+ .cfg entries" \
        verify_executed_cfgs_complete "$TLA_DIR" "${EXECUTED_CFGS[@]+"${EXECUTED_CFGS[@]}"}" "${EXECUTED_CFGS[0]}"

    local tla_empty_dir="${probe_root}/tla-empty"
    mkdir -p -- "$tla_empty_dir"
    assert_guard_rejects "tla-executed-cfg-empty-dir" "no TLA+ .cfg files found" \
        verify_executed_cfgs_complete "$tla_empty_dir" "${EXECUTED_CFGS[0]}"

    local bad_jar="${probe_root}/bad.jar"
    printf 'not-a-valid-tla2tools-jar\n' > "$bad_jar"
    assert_guard_rejects "sha256-mismatch-guard" "SHA-256 mismatch" \
        verify_jar_sha256 "$bad_jar"

    ln -s "$TLA_JAR" "${probe_root}/link.jar"
    assert_guard_rejects "sha256-symlink-guard" "refusing non-regular or symlink" \
        verify_jar_sha256 "${probe_root}/link.jar"

    probe_resolve_with_cache() {
        TLA2TOOLS_CACHE="$1" resolve_tla_jar
    }
    probe_resolve_with_xdg() {
        TLA2TOOLS_CACHE="" XDG_CACHE_HOME="$1" resolve_tla_jar
    }

    assert_guard_rejects "cache-symlink-jar" "not a regular file" \
        probe_resolve_with_cache "${probe_root}/link.jar"
    assert_guard_rejects "cache-trailing-slash" "non-empty regular file path" \
        probe_resolve_with_cache "${probe_root}/dir/"
    assert_guard_rejects "cache-corrupted-jar" "failed SHA-256 verification" \
        probe_resolve_with_cache "$bad_jar"
    if [[ ! -f "$bad_jar" ]]; then
        echo "Error: corrupted cache probe unexpectedly deleted ${bad_jar}" >&2
        return 1
    fi

    local xdg_probe="${probe_root}/xdg"
    local xdg_real="${probe_root}/xdg-real"
    mkdir -p -- "$xdg_probe" "$xdg_real"
    ln -s "$xdg_real" "${xdg_probe}/vandv"
    assert_guard_rejects "cache-symlink-default-dir" "refusing symlink default cache directory" \
        probe_resolve_with_xdg "$xdg_probe"

    echo "  [PASS] all disposable-temp guard probes verified"
}
run_guard_self_tests

echo "All TLA+/TLC baseline runs, fault falsifications, completeness checks, and guard probes passed."
