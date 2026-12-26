#!/bin/sh
# Static anti-logic boundary guard for VandVShell.
# Runnable locally (make check-shell-boundaries) and in CI (.github/workflows/ci.yml).
set -eu

is_phase_allowlisted() {
  case "$1" in
    VandVShell/Store/Codec.lean) return 0 ;;
    *) return 1 ;;
  esac
}

is_sqlite_allowlisted() {
  case "$1" in
    VandVShell/Store.lean) return 0 ;;
    *) return 1 ;;
  esac
}

check_regex_in_file() {
  crf_label="$1"
  crf_pattern="$2"
  crf_file="$3"
  crf_rc=0
  crf_out="$(grep -n -E -- "$crf_pattern" "$crf_file")" || crf_rc=$?
  if [ "$crf_rc" -eq 0 ]; then
    echo "check-shell-boundaries: forbidden ${crf_label} in ${crf_file}:" >&2
    printf '%s\n' "$crf_out" | head -n 10 >&2
    return 1
  fi
  if [ "$crf_rc" -ne 1 ]; then
    echo "check-shell-boundaries: grep error while scanning ${crf_file} for ${crf_label} (exit ${crf_rc})" >&2
    return 1
  fi
  return 0
}

check_multiline_phase_and_destructure() {
  cmp_file="$1"
  cmp_out="$(awk -v sq="'" '
    function strip_literals(s, sq_ch,    out, i, len, c, prev, nxt, in_str, esc) {
      out = ""
      in_str = 0
      esc = 0
      prev = " "
      len = length(s)
      for (i = 1; i <= len; i++) {
        c = substr(s, i, 1)
        if (in_str) {
          if (esc) {
            esc = 0
          } else if (c == "\\") {
            esc = 1
          } else if (c == "\"") {
            in_str = 0
            out = out " "
            prev = " "
          }
        } else {
          if (c == "\"") {
            in_str = 1
            out = out " "
            prev = " "
          } else if (c == sq_ch && prev !~ /[A-Za-z0-9_]/ && prev != sq_ch) {
            nxt = substr(s, i + 1, 1)
            if (nxt == "\\" && i + 3 <= len && substr(s, i + 3, 1) == sq_ch) {
              out = out " "
              i += 3
              prev = " "
            } else if (nxt != "" && nxt != sq_ch && i + 2 <= len && substr(s, i + 2, 1) == sq_ch) {
              out = out " "
              i += 2
              prev = " "
            } else {
              out = out c
              prev = c
            }
          } else {
            out = out c
            prev = c
          }
        }
      }
      return out
    }
    BEGIN {
      in_match = 0
      match_line = 0
      brace_depth = 0
      prev_delim = 0
      after_assign = 0
      pending_phase_assign = 0
      pending_phase_pun = 0
      pending_phase_line = 0
      pending_phase_text = ""
      err = 0
    }
    {
      clean = strip_literals($0, sq)
      if (brace_depth > 0 && !after_assign) {
        prev_delim = 1
      }
      tclean = clean
      gsub(/\{/, " { ", tclean)
      gsub(/\}/, " } ", tclean)
      gsub(/,/, " , ", tclean)
      gsub(/\(/, " ( ", tclean)
      gsub(/\)/, " ) ", tclean)
      gsub(/;/, " ; ", tclean)
      gsub(/\[/, " [ ", tclean)
      gsub(/\]/, " ] ", tclean)
      gsub(/:=/, " := ", tclean)
      n = split(tclean, toks, /[[:space:]]+/)
      for (i = 1; i <= n; i++) {
        t = toks[i]
        if (t == "") continue

        if (pending_phase_assign && t == ":=") {
          printf "%d:%s\n", pending_phase_line, pending_phase_text
          err = 1
        } else if (pending_phase_pun && (t == "," || t == "}")) {
          printf "%d:%s\n", pending_phase_line, pending_phase_text
          err = 1
        }
        pending_phase_assign = 0
        pending_phase_pun = 0

        if (t == "{") {
          brace_depth++
          prev_delim = 1
          after_assign = 0
        } else if (t == "}") {
          if (brace_depth > 0) brace_depth--
          prev_delim = 0
          after_assign = 0
        } else if (t == ",") {
          prev_delim = 1
          after_assign = 0
        } else if (t == "with") {
          if (brace_depth > 0) prev_delim = 1
          after_assign = 0
        } else if (t == ":=") {
          prev_delim = 0
          after_assign = 1
        } else if (t == "phase" && brace_depth > 0) {
          pending_phase_assign = 1
          if (prev_delim) {
            pending_phase_pun = 1
          }
          pending_phase_line = NR
          pending_phase_text = $0
          prev_delim = 0
          after_assign = 0
        } else {
          prev_delim = 0
          after_assign = 0
        }

        if (t == "match") {
          in_match = 1
          match_line = NR
        } else if (in_match) {
          if (t == "with" || t == "def" || t == "private" || t == "theorem" || t == "structure" || t == "inductive" || t == "namespace" || t == "end") {
            in_match = 0
          } else if (t == "phase" || t ~ /\.phase$/) {
            printf "%d:%s (match started line %d)\n", NR, $0, match_line
            err = 1
            in_match = 0
          }
        }
      }
    }
    END { exit err }
  ' "$cmp_file")" || {
    echo "check-shell-boundaries: forbidden multiline match on phase or phase destructuring in ${cmp_file}:" >&2
    printf '%s\n' "$cmp_out" | head -n 10 >&2
    return 1
  }
  return 0
}

run_boundary_checks() {
  repo_root="$(git rev-parse --show-toplevel)"
  cd "$repo_root"

  tmp_dir="$(mktemp -d)"
  cleanup() {
    rm -rf -- "$tmp_dir"
  }
  trap cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  shell_files="${tmp_dir}/shell_lean_files.txt"
  git -c core.quotePath=false ls-files -- 'VandVShell.lean' 'VandVShell/*.lean' | sort -u > "$shell_files"
  if [ ! -s "$shell_files" ]; then
    echo "check-shell-boundaries: no tracked Lean files found under VandVShell/" >&2
    exit 1
  fi

  non_core_files="${tmp_dir}/non_core_lean_files.txt"
  git -c core.quotePath=false ls-files -- '*.lean' ':(exclude)VandVCore/**' ':(exclude)VandVCore.lean' | sort -u > "$non_core_files"

  phase_type_re='(^|[^[:alnum:]_])(BranchPhase|SM2Phase|SM1State)([^[:alnum:]_]|$)'
  phase_match_re='(^|[^[:alnum:]_])match[[:space:]](.*[^[:alnum:]_])?phase([^[:alnum:]_]|$)'
  phase_field_re='\.phase([^[:alnum:]_]|$)'
  phase_pred_re='\.(isTerminal|isGatePassed)([^[:alnum:]_]|$)'
  phase_ctor_re='(\.|SM2Phase\.|SM1State\.)(awaitingEffect|sweeping|firstPrinciplesRCA|awaitingCI|parkedForOwner|cleanPass|passedWithClosure|aborted|defectDetected|eliminatedUpstream|eliminationFalsified|deferredActive|deferredExpired|ownerAcceptedRisk|reopenedByOwner)([^[:alnum:]_]|$)'
  sqlite_ffi_re='(^|[^[:alnum:]_])(VandVFFI\.Sqlite|Sqlite\.|open[[:space:]]+([[:alnum:]_.]*[[:space:]]+)*VandVFFI([^[:alnum:]_.]|$))'
  io_process_re='(^|[^[:alnum:]_])(IO\.Process|Process\.(output|spawn|Child|SpawnArgs|Stdio|Output)|open[[:space:]]+([[:alnum:]_.]*[[:space:]]+)*IO([^[:alnum:]_.]|$))'
  witness_ctor_re='(^|[^[:alnum:]_])(ValidatedRepoConfig|TrustedPolicySnapshot|PushSafetyWitness|PrePushSafetyPlan|ReviewStepReport|OwnerAuthorityProof|IndependentCheckerProof|NeutralizationDecision|OccurrenceKey|RootCause|BranchRef|NonVacuousIntent|NonVacuousRationale|CommitSha|RepoPathScope|VerifiedBlobPath|TrackingRef|RepoId|ChangeSetId|ChangeId|RunId|ActorId|FindingId|DefectId|PullRequestRef|PolicyDigest)\.mk([^[:alnum:]_]|$)'

  checked_shell=0
  failed=0

  while IFS= read -r lean_file; do
    [ -n "$lean_file" ] || continue
    if [ -L "$lean_file" ]; then
      echo "check-shell-boundaries: refusing symlink Lean file: ${lean_file}" >&2
      failed=1
      continue
    fi
    if [ ! -e "$lean_file" ] || [ ! -f "$lean_file" ]; then
      echo "check-shell-boundaries: tracked Lean file missing or non-regular: ${lean_file}" >&2
      failed=1
      continue
    fi
    checked_shell=$((checked_shell + 1))

    if ! is_phase_allowlisted "$lean_file"; then
      check_regex_in_file "BranchPhase/SM2Phase/SM1State reference" "$phase_type_re" "$lean_file" || failed=1
      check_regex_in_file "shell-side match on phase" "$phase_match_re" "$lean_file" || failed=1
      check_regex_in_file "direct .phase field inspection" "$phase_field_re" "$lean_file" || failed=1
      check_regex_in_file "direct .isTerminal/.isGatePassed phase predicate" "$phase_pred_re" "$lean_file" || failed=1
      check_regex_in_file "SM2Phase/SM1State constructor switch" "$phase_ctor_re" "$lean_file" || failed=1
      check_multiline_phase_and_destructure "$lean_file" || failed=1
    fi

    if ! is_sqlite_allowlisted "$lean_file"; then
      check_regex_in_file "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" "$sqlite_ffi_re" "$lean_file" || failed=1
    fi

    check_regex_in_file "IO.Process reference inside VandVShell" "$io_process_re" "$lean_file" || failed=1
  done < "$shell_files"

  checked_non_core=0
  while IFS= read -r lean_file; do
    [ -n "$lean_file" ] || continue
    if [ -L "$lean_file" ]; then
      echo "check-shell-boundaries: refusing symlink Lean file: ${lean_file}" >&2
      failed=1
      continue
    fi
    if [ ! -e "$lean_file" ] || [ ! -f "$lean_file" ]; then
      echo "check-shell-boundaries: tracked Lean file missing or non-regular: ${lean_file}" >&2
      failed=1
      continue
    fi
    checked_non_core=$((checked_non_core + 1))
    case "$lean_file" in
      VandVCLI/*|VandVCLI.lean)
        check_regex_in_file "BranchPhase/SM2Phase/SM1State reference" "$phase_type_re" "$lean_file" || failed=1
        check_regex_in_file "shell-side match on phase" "$phase_match_re" "$lean_file" || failed=1
        check_regex_in_file "direct .phase field inspection" "$phase_field_re" "$lean_file" || failed=1
        check_regex_in_file "direct .isTerminal/.isGatePassed phase predicate" "$phase_pred_re" "$lean_file" || failed=1
        check_regex_in_file "SM2Phase/SM1State constructor switch" "$phase_ctor_re" "$lean_file" || failed=1
        check_multiline_phase_and_destructure "$lean_file" || failed=1
        check_regex_in_file "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" "$sqlite_ffi_re" "$lean_file" || failed=1
        check_regex_in_file "IO.Process reference inside VandVCLI" "$io_process_re" "$lean_file" || failed=1
        ;;
    esac
    check_regex_in_file "VandVCore capability/witness constructor bypass" "$witness_ctor_re" "$lean_file" || failed=1
  done < "$non_core_files"

  if [ "$failed" -ne 0 ]; then
    exit 1
  fi

  echo "check-shell-boundaries: OK (${checked_shell} VandVShell file(s), ${checked_non_core} non-core file(s) checked)"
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
    mkdir -p "${mfr_dir}/VandVCore" "${mfr_dir}/VandVShell/Store" "${mfr_dir}/VandVShell/Driver" "${mfr_dir}/VandVCLI"
    git init -q "$mfr_dir"
    git -C "$mfr_dir" config user.name "Boundary Fixture"
    git -C "$mfr_dir" config user.email "boundary-fixture@example.invalid"
    git -C "$mfr_dir" config commit.gpgsign false
    cat <<'EOF' > "${mfr_dir}/VandVCore/Types.lean"
def coreOk : Nat := 1
EOF
    cat <<'EOF' > "${mfr_dir}/VandVShell/Store/Codec.lean"
def encPhase (p : SM2Phase) : String :=
  match p with
  | .parkedForOwner _ _ => "parked"
  | _ => "other"
def encSm1 (s : SM1State) : String :=
  match s with
  | .defectDetected => "detected"
  | _ => "other"
EOF
    cat <<'EOF' > "${mfr_dir}/VandVShell/Store.lean"
import VandVFFI.Sqlite
def storeOk : Nat := 1
EOF
    cat <<'EOF' > "${mfr_dir}/VandVShell/Driver.lean"
def driveOk : Nat := 1
EOF
    cat <<'EOF' > "${mfr_dir}/VandVShell/Driver/Effects.lean"
def effectOk : Nat := 1
EOF
    cat <<'EOF' > "${mfr_dir}/VandVCLI/Main.lean"
def cliOk : Nat := 1
EOF
    git -C "$mfr_dir" add -A
    git -C "$mfr_dir" commit -q -m "chore: baseline boundary fixture"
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
      echo "check-shell-boundaries --self-test FAILED (${ef_label}): expected non-zero exit" >&2
      exit 1
    fi
    if [ -n "$ef_expect" ] && ! grep -Fq -- "$ef_expect" "$ef_log"; then
      echo "check-shell-boundaries --self-test FAILED (${ef_label}): expected '${ef_expect}', got:" >&2
      cat "$ef_log" >&2
      exit 1
    fi
  }

  st_base="${st_root}/case-clean"
  make_fixture_repo "$st_base"
  if ! ( cd "$st_base" && "$self_script" ) >/dev/null 2>&1; then
    echo "check-shell-boundaries --self-test FAILED: clean baseline fixture did not pass" >&2
    exit 1
  fi

  expect_fail_in_repo "unknown-flag" "$st_base" "usage:" \
    "$self_script" --unknown-flag

  st_case="${st_root}/case-match-phase"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badSwitch (phase : Nat) : Nat :=
  match phase with
  | 0 => 1
  | _ => 2
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-match-phase" "$st_case" "shell-side match on phase" \
    "$self_script"

  st_case="${st_root}/case-sm2phase-type"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver/Effects.lean"
def badType (p : SM2Phase) : Nat := 0
EOF
  git -C "$st_case" add VandVShell/Driver/Effects.lean
  expect_fail_in_repo "injected-sm2phase-type" "$st_case" "BranchPhase/SM2Phase/SM1State reference" \
    "$self_script"

  st_case="${st_root}/case-branchphase-type"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badBranch (p : BranchPhase) : Nat := 0
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-branchphase-type" "$st_case" "BranchPhase/SM2Phase/SM1State reference" \
    "$self_script"

  st_case="${st_root}/case-sm1state-type"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badSm1 (s : SM1State) : Nat := 0
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-sm1state-type" "$st_case" "BranchPhase/SM2Phase/SM1State reference" \
    "$self_script"

  st_case="${st_root}/case-phase-field"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badField (br : Nat) : Nat := br.phase
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-dot-phase" "$st_case" "direct .phase field inspection" \
    "$self_script"

  st_case="${st_root}/case-phase-ctor"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badCtor (x : Nat) : Bool := x == .parkedForOwner
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-phase-ctor" "$st_case" "SM2Phase/SM1State constructor switch" \
    "$self_script"

  st_case="${st_root}/case-sqlite-bypass"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
import VandVFFI.Sqlite
def bypass : Nat := 0
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-sqlite-bypass" "$st_case" "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" \
    "$self_script"

  st_case="${st_root}/case-io-process-driver"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badProc : IO Unit := do
  let _ ← IO.Process.output { cmd := "true" }
  pure ()
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-io-process-driver" "$st_case" "IO.Process reference inside VandVShell" \
    "$self_script"

  st_case="${st_root}/case-io-process-store"
  make_fixture_repo "$st_case"
  cat <<'EOF' >> "${st_case}/VandVShell/Store.lean"
def badStoreProc : IO Unit := do
  let _ ← IO.Process.spawn { cmd := "true" }
  pure ()
EOF
  git -C "$st_case" add VandVShell/Store.lean
  expect_fail_in_repo "injected-io-process-store" "$st_case" "IO.Process reference inside VandVShell" \
    "$self_script"

  for ctor in ValidatedRepoConfig.mk PushSafetyWitness.mk ReviewStepReport.mk OwnerAuthorityProof.mk TrustedPolicySnapshot.mk; do
    st_case="${st_root}/case-ctor-${ctor}"
    make_fixture_repo "$st_case"
    printf 'def forgeWitness : Nat := %s 0\n' "$ctor" > "${st_case}/VandVShell/Driver.lean"
    git -C "$st_case" add VandVShell/Driver.lean
    expect_fail_in_repo "injected-${ctor}" "$st_case" "VandVCore capability/witness constructor bypass" \
      "$self_script"
  done

  st_case="${st_root}/case-cli-io-process"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCli : IO Unit := do
  let _ ← IO.Process.output { cmd := "true" }
  pure ()
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-io-process" "$st_case" "IO.Process reference inside VandVCLI" \
    "$self_script"

  st_case="${st_root}/case-open-io-process"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badOpenIo : IO Unit := do
  open IO in
  let _ ← Process.output { cmd := "true" }
  pure ()
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-open-io-process" "$st_case" "IO.Process reference inside VandVShell" \
    "$self_script"

  st_case="${st_root}/case-open-vandvffi-sqlite"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
open VandVFFI in
def badOpenSqlite : Nat :=
  let _ := Sqlite.exec
  0
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-open-vandvffi-sqlite" "$st_case" "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" \
    "$self_script"

  st_case="${st_root}/case-phase-destructure"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badDestruct (br : Nat) : Nat :=
  let { phase := p, .. } := br
  p
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-phase-destructure" "$st_case" "phase destructuring" \
    "$self_script"

  st_case="${st_root}/case-multiline-phase-destructure"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badMultiDestruct (br : Nat) : Nat :=
  let {
    phase := p
  } := br
  p
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-multiline-phase-destructure" "$st_case" "phase destructuring" \
    "$self_script"

  st_case="${st_root}/case-multiline-phase-pun"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badMultiPun (br : Nat) : Nat :=
  let {
    branch,
    phase
  } := br
  phase
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-multiline-phase-pun" "$st_case" "phase destructuring" \
    "$self_script"

  st_case="${st_root}/case-phase-pred"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badPred (p : Nat) : Bool := p.isGatePassed
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-phase-pred" "$st_case" "direct .isTerminal/.isGatePassed phase predicate" \
    "$self_script"

  st_case="${st_root}/case-multiline-match-phase"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVShell/Driver.lean"
def badMulti (phase : Nat) : Nat :=
  match
    phase
  with
  | 0 => 1
  | _ => 2
EOF
  git -C "$st_case" add VandVShell/Driver.lean
  expect_fail_in_repo "injected-multiline-match-phase" "$st_case" "multiline match on phase" \
    "$self_script"

  st_case="${st_root}/case-cli-phase-type"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliType (p : SM2Phase) : Nat := 0
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-phase-type" "$st_case" "BranchPhase/SM2Phase/SM1State reference" \
    "$self_script"

  st_case="${st_root}/case-cli-match-phase"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliMatch (phase : Nat) : Nat :=
  match phase with
  | 0 => 1
  | _ => 2
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-match-phase" "$st_case" "shell-side match on phase" \
    "$self_script"

  st_case="${st_root}/case-cli-phase-field"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliField (br : Nat) : Nat := br.phase
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-phase-field" "$st_case" "direct .phase field inspection" \
    "$self_script"

  st_case="${st_root}/case-cli-phase-pred"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliPred (p : Nat) : Bool := p.isTerminal
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-phase-pred" "$st_case" "direct .isTerminal/.isGatePassed phase predicate" \
    "$self_script"

  st_case="${st_root}/case-cli-phase-ctor"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliCtor (x : Nat) : Bool := x == .parkedForOwner
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-phase-ctor" "$st_case" "SM2Phase/SM1State constructor switch" \
    "$self_script"

  st_case="${st_root}/case-cli-multiline-destructure"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliMultiDestruct (br : Nat) : Nat :=
  let {
    phase := p
  } := br
  p
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-multiline-destructure" "$st_case" "phase destructuring" \
    "$self_script"

  st_case="${st_root}/case-cli-sqlite-bypass"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
import VandVFFI.Sqlite
def badCliSqlite : Nat := 0
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-sqlite-bypass" "$st_case" "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" \
    "$self_script"

  st_case="${st_root}/case-cli-witness-ctor"
  make_fixture_repo "$st_case"
  cat <<'EOF' > "${st_case}/VandVCLI/Main.lean"
def badCliWitness : Nat := PushSafetyWitness.mk 0
EOF
  git -C "$st_case" add VandVCLI/Main.lean
  expect_fail_in_repo "injected-cli-witness-ctor" "$st_case" "VandVCore capability/witness constructor bypass" \
    "$self_script"

  st_case="${st_root}/case-allowlist-store-phase"
  make_fixture_repo "$st_case"
  cat <<'EOF' >> "${st_case}/VandVShell/Store.lean"
def badStorePhase (br : Nat) : Nat := br.phase
EOF
  git -C "$st_case" add VandVShell/Store.lean
  expect_fail_in_repo "allowlist-store-phase" "$st_case" "direct .phase field inspection" \
    "$self_script"

  st_case="${st_root}/case-allowlist-codec-sqlite"
  make_fixture_repo "$st_case"
  cat <<'EOF' >> "${st_case}/VandVShell/Store/Codec.lean"
def badCodecSqlite : Nat := VandVFFI.Sqlite.exec
EOF
  git -C "$st_case" add VandVShell/Store/Codec.lean
  expect_fail_in_repo "allowlist-codec-sqlite" "$st_case" "direct VandVFFI.Sqlite bypass outside VandVShell/Store.lean" \
    "$self_script"

  st_case="${st_root}/case-allowlist-codec-io-process"
  make_fixture_repo "$st_case"
  cat <<'EOF' >> "${st_case}/VandVShell/Store/Codec.lean"
def badCodecProc : IO Unit := do
  let _ ← IO.Process.output { cmd := "true" }
  pure ()
EOF
  git -C "$st_case" add VandVShell/Store/Codec.lean
  expect_fail_in_repo "allowlist-codec-io-process" "$st_case" "IO.Process reference inside VandVShell" \
    "$self_script"

  st_case="${st_root}/case-scope-nested-shell-witness"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/VandVShell/Sub"
  cat <<'EOF' > "${st_case}/VandVShell/Sub/Helper.lean"
def badNestedWitness : Nat := OwnerAuthorityProof.mk 0
EOF
  git -C "$st_case" add VandVShell/Sub/Helper.lean
  expect_fail_in_repo "scope-nested-shell-witness" "$st_case" "VandVCore capability/witness constructor bypass" \
    "$self_script"

  st_case="${st_root}/case-scope-nested-shell-phase"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/VandVShell/Sub"
  cat <<'EOF' > "${st_case}/VandVShell/Sub/Helper.lean"
def badNestedPhase (br : Nat) : Nat :=
  let {
    phase := p
  } := br
  p
EOF
  git -C "$st_case" add VandVShell/Sub/Helper.lean
  expect_fail_in_repo "scope-nested-shell-phase" "$st_case" "phase destructuring" \
    "$self_script"

  st_case="${st_root}/case-scope-tests-witness"
  make_fixture_repo "$st_case"
  mkdir -p "${st_case}/tests"
  cat <<'EOF' > "${st_case}/tests/Helper.lean"
def badTestWitness : Nat := ValidatedRepoConfig.mk 0
EOF
  git -C "$st_case" add tests/Helper.lean
  expect_fail_in_repo "scope-tests-witness" "$st_case" "VandVCore capability/witness constructor bypass" \
    "$self_script"

  st_case="${st_root}/case-symlink-lean"
  make_fixture_repo "$st_case"
  ln -s /nonexistent-lean "${st_case}/VandVShell/BadLink.lean"
  git -C "$st_case" add VandVShell/BadLink.lean
  expect_fail_in_repo "symlink-lean" "$st_case" "refusing symlink Lean file" \
    "$self_script"

  echo "check-shell-boundaries --self-test: OK"
}

case "$#" in
  0)
    run_boundary_checks
    ;;
  1)
    case "$1" in
      --self-test)
        run_self_tests "$0"
        ;;
      *)
        echo "usage: $0 [--self-test]" >&2
        exit 2
        ;;
    esac
    ;;
  *)
    echo "usage: $0 [--self-test]" >&2
    exit 2
    ;;
esac
