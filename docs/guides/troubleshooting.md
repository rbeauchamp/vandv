# Troubleshooting & Recovery

This guide maps `vandv` exit codes, error envelopes, and parked states to concrete diagnosis and recovery steps. Always start unfamiliar investigations with the two cold read-only probes:

```sh
vandv doctor --repo . --json
vandv status --branch current --repo . --json
```

## 1. Exit Code `10` — Run Parked Fail-Closed (`outcome: "parked"`)

Exit `10` is not a crash; it means the gate intentionally paused awaiting explicit authorized Owner action via `vandv respond`. Inspect `run.parking_reasons` and `run.open_defect_count` in `vandv status --branch current --json`, and inspect `status`, `parked`, `parking_reasons`, actionable `defects`, `entries[].detail`, and secret-redacted `step_logs` read-only via `vandv logs --branch current --json`:

| `parking_reasons` Pattern | Meaning | Resolution |
| :--- | :--- | :--- |
| `ParkingReason.deferredExpired(...)` / `ParkingReason.eliminationFalsified(...)` / `ParkingReason.reopenedByOwner(...)` / `ParkingReason.chronicChurn(...)` / `ParkingReason.recurrenceOwnerResolution(...)` | Reserved Owner trigger or recurrence resolution on a scoped `DefectSource`. Expired deferrals and falsified eliminations cannot return to `deferred-within-bounds`. | Land a permanent upstream fix (and pin it if cross-repo) and submit `--owner-resolution '{"kind":"eliminated-upstream",...}'` (certified by a non-author), or accept risk via `--owner-resolution '{"kind":"owner-accepted-risk","source":"...","rationale":"..."}'`. |
| `ParkingReason.scopedShippedExceptionApproval(...)` / `ParkingReason.ownerAcceptedRiskApproval(...)` | Defect requires explicit non-automated Owner approval. | Run `vandv respond` with `--owner-resolution` (`scoped-shipped-exception` or `owner-accepted-risk`) or `--action approve --reason "..."`. |
| `ParkingReason.missingTwoPartClosure(...)` | Open confirmed defect lacks valid Instance + Systemic closure. | Submit `--two-part-proposal <json>` (or `--two-part-proposals-file <path>`) covering every open defect. |
| `ParkingReason.externalFixRequired(...)` | `disable_project_settings: true` blocked an in-gate mutating fixer turn (`O10`). | Apply and commit the fix inside the parked run's active gate worktree (`worktree_dir` from `vandv run --json`, under `$VANDV_HOME/worktrees/<repo-key>/`), leave it clean with an advanced `HEAD`, then run `vandv respond --branch current --action fix --external --reason "..."`. |
| `ParkingReason.cleanVerifyNoSurface(...)` | `verify` reported clean `no-surface` under `verify.no_surface: park`. | Inspect the diff; if truly no runtime surface exists, run `vandv respond --branch current --action approve --reason "..."`. |
| `ParkingReason.protectedPathModified(...)` | A rebase/merge, pass-1 auto-edit, in-gate repair, external fix, or author re-sweep (`vandv run` on a non-reserved `autoFixBudgetExhausted` / `boundedEffortExhausted` park, inspecting diffed paths from `parkedHead` to the new `HEAD` against `protected_paths`) modified a path matching `protected_paths`. | Review the diff and run `vandv respond --branch current --action approve --reason "..."` (or `--owner-resolution '{"kind":"approve-protected-path","rationale":"..."}'`). |
| `ParkingReason.forgeCIBlocking(...)` | Forge CI checks failed, timed out, returned empty with `no_ci: false`, or a review bot parked. | Fix the branch or retry (`--action retry`), or explicitly override blocking CI via `--owner-resolution '{"kind":"override-blocking-ci","rationale":"..."}'`. |
| `ParkingReason.autoFixBudgetExhausted(...)` / `ParkingReason.boundedEffortExhausted(...)` | Non-reserved in-gate auto-fix or repair-ceiling limit hit (parked on `ParkedResumeTarget.resumeTwoPartClosure`, alongside interrupted-RCA resume limits and upstream-commit verify reconcile limits), or worktree-prepare/rebase/repair-commit reconcile-limit or interrupted-sweep-step resume-limit hit (parked on `ParkedResumeTarget.resumeWorktreePrepare` or `ParkedResumeTarget.resumeSweepStep`). | For `resumeTwoPartClosure` parks with zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody: inspect `vandv logs --branch current --json`, commit your local fix on the same branch (advancing `HEAD` past `parkedHead`, initial `submittedHead`, and every prior `resweepSubmittedHeads` entry), and re-run `vandv run` to re-sweep the incumbent run in place (inspecting diffed paths against `protected_paths` and parking on `protectedPathModified` if a protected path is modified, preserving `ChangeId`s and avoiding fabricated SM1 recurrence; actor-certifier conflicts fail closed with exit `1`), or resolve interactively via `vandv respond` (`--action fix`, `--two-part-proposal`/`--owner-resolution`, or `--action abort --reason "..."`; `--action retry` fails closed with `DomainRejection.invalidPhase` on `resumeTwoPartClosure`). For `resumeWorktreePrepare` or `resumeSweepStep` parks (where `vandv run` author re-sweep fails closed with exit `11` `branchHasNonTerminalRun`), resolve interactively via `vandv respond --action retry` (or `--action abort --reason "..."`). |
| `ParkingReason.verifyInconclusive(...)` / `ParkingReason.verifyUntrackedOpenClaim(...)` / `ParkingReason.checkerProtocolViolation(...)` / `ParkingReason.unresolvedInfrastructureFlake(...)` | Malformed checker output after schema correction, or external flake/open claim needs judgment. | Inspect `vandv logs --branch current --json`, then resolve with `--action fix`, `--action retry`, or `--action abort --reason "..."`. |
| `ParkingReason.pushSafetyBlocked(...)` | Guarded push refused (unclean worktree, CAS conflict, or mid-run missing containment reporting `proposed_head` and `remote_head` SHAs), author re-sweep worktree prepare/reconciliation failed (`ParkedResumeTarget.resumeResweepPrepare`), or worktree cleanup parked. | Inspect custody and recover with `vandv sync` (see [Section 6](#6-push-cas-conflicts--custody-recovery-vandv-sync)), retry a parked author re-sweep prepare with `vandv respond --action retry` (or cancel safely without deleting the worktree via `--action abort --reason "..."`), or retry parked worktree cleanup with `--owner-resolution '{"kind":"retry-cleanup"}'`. |

## 2. Exit Code `11` — `FailFast` Contention or Crashed Run

Exit `11` occurs in four cases:

1. **Active writer holds `branch-<sha256>.lock` (`status: "working"`, `lock_state: "held"`):** Another foreground `vandv run` is actively executing on this branch. Wait for it to finish; never launch overlapping runs on the same branch.
2. **Existing parked run (`status: "parked"`):** `enterChangeSet` refuses a new run while a non-terminal run exists on the branch (including unchanged or reused `HEAD` on any parked run, non-`resumeTwoPartClosure` `boundedEffortExhausted` parks, and every reserved or non-resweepable pause). Only when the incumbent run is parked on `ParkedResumeTarget.resumeTwoPartClosure` strictly on non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody) and local `HEAD` has advanced past `parkedHead`, initial `submittedHead`, and every prior `resweepSubmittedHeads` entry does `vandv run` dispatch `InputEvent.authorResweep` to re-sweep the incumbent run in place (actor-certifier conflicts fail closed in `handleAuthorResweep` with exit `1`); otherwise resolve the incumbent run with `vandv respond` or cancel it explicitly with `vandv abort --run <id> --reason "..."`.
3. **Crashed/interrupted writer (`status: "dead"`, `lock_state: "unlocked"` or `"missing"`):** A prior foreground run terminated abruptly (for example `SIGKILL` or power loss). Recover deterministically from the write-ahead SQLite journal:

```sh
vandv respond --run <run-id> --action retry --json
```

If the run is provably orphaned (unlocked, strictly clean at `curHead == submittedHead`, and either its source branch has been deleted both locally and on the configured remote or it is a crashed `dead` run at least `--retention-ms` old, failing closed on negative clock skew), `vandv gc --repo . --remote origin --json` re-validates custody and cleanliness under `repo.lock`, archives `submittedHead` under `refs/vandv/archive/...`, commits an audit-preserving `.aborted` transition leaving `s.ledger`/`SM1`/FV telemetry unchanged, and removes any clean internal pipeline worktree only after the SQLite commit succeeds (uniform across `human_only_governance: true`, while keeping active-branch parked, live-locked, and dirty/moved runs strictly under Fork 4 interactive TTY `vandv abort`).

4. **Live `vandv migrate db` contention:** An active gate run or GC holds locks in `VANDV_HOME/locks/`. Wait until `vandv status` shows no active runs and retry migration.

## 3. Fork 4 Owner Authentication & Fork 5a Self-Certification Errors

### `nonInteractiveTtyRequired` / `nestedAgentEnvironment` / `agentProcessAncestryDetected`

- **Cause:** `vandv respond`, `vandv abort`, and `vandv eject-change` require an interactive stdin TTY and controlling TTY, zero nested-gate env markers (`VANDV_AGENT_TURN`, `VANDV_REPO_COMMAND`, `NO_MISTAKES_GATE`), and zero blocked agent ancestor processes (`vandv`, `no-mistakes`, `agy`, `claude`, `codex`, `gemini`, `aider`, `opencode`, `acpx`, `cursor-agent`, `copilot-agent`).
- **Fix:** Run the command directly from your interactive terminal shell (not piped through a non-TTY script and not from inside a coding-agent turn).

### `authorFixerConflict` / Authoring Human Owner Self-Certification

- **Cause (Fork 5a):** Under `O3`, no actor — including a solo authoring human owner — may certify `eliminated-upstream` on a Change they authored or fixed, and an `authorized-owner-coordinator` cannot act on any Change where they appear in `authorsAndFixers` (or when `--human-only` is active).
- **Fix:** Have an independent checker or distinct non-author owner certify `eliminated-upstream`, or (for a solo human owner) record `owner-accepted-risk` or `scoped-shipped-exception` as appropriate.

## 4. Hostile-Repo Isolation & Neutralization Refusals

### `git repository check failed` / Disallowed `.git/config` Key or Remote URL

- **Cause:** `VandVShell/Git.lean` scanned `.git/config`, `config.worktree`, populated submodules, or `<commonDir>/modules` and rejected a non-allowlisted key (for example `include.path`, `http.*`, `core.fsmonitor`, `filter.*`, `credential.helper`, `alias.*`, `gpg.*.program`; safe editor/branch keys such as `branch.<name>.vscode-merge-base` are allowlisted), a legacy `remotes/`/`branches/` directory, a symlink, or an unsupported remote URL (such as `<helper>::<address>` or leading `~`).
- **Fix:** Inspect `.git/config` and move personal Git settings (`credential.helper`, `http.*`, `alias.*`, `gpg.*.program`, `include.*`, or operator signing config) into your global `~/.gitconfig` instead of the target repository's `.git/config` (`vandv` reads operator identity and signing settings safely from your confined symlink-free global gitconfig for gate-created commits/merges/rebases), and ensure remote URLs use standard `https://`, `ssh://`, SCP `git@host:owner/repo.git`, or absolute `file:///` paths.

### `neutralizationRefused` Under `disable_project_settings: true`

- **Cause:** One of four checks failed before launching a read-only agent turn:
  1. An ancestor of `TMPDIR` (or `/tmp`) contains a forbidden workspace marker (`.git`, `AGENTS.md`, `GEMINI.md`, `.agents`, `.agent`, `_agents`, `_agent`).
  2. `agent_args_override` in `~/.vandv/config.yaml` includes a flag outside the closed allowlist (see [Harnesses Guide](harnesses.md#neutralized-cli-flag-allowlist)).
  3. The session was marked resumed (`isResumedSession: true`).
  4. A mutating fixer turn was requested under `disable_project_settings: true`.
- **Fix:** Point `TMPDIR` at a clean temporary directory outside any Git repo or agent workspace, remove non-allowlisted flags from `agent_args_override`, and use `vandv respond --action fix --external` for repairs.

## 5. `vandv doctor --json` Failures, Permissions & `EMFILE`

- **`vandv_home_mode` or `sqlite_store` mode failure:** `VANDV_HOME` must be a non-symlink `0700` directory and `state.sqlite3` must be a regular non-symlink `0600` file (SQLite WAL store opens also enforce `0600` regular non-symlink permissions on `-wal`/`-shm` sidecars). Fix with `chmod 0700 "$VANDV_HOME"` and `chmod 0600 "$VANDV_HOME/state.sqlite3"` (plus any existing `-wal`/`-shm` sidecars).
- **`vandv_home_fs` non-local filesystem failure:** `flock` locks are unsafe over NFS/SMB/FUSE. Point `VANDV_HOME` to a local disk volume.
- **`repo_policy` warning:** Checks for a regular `.vandv.yaml` blob on the local default branch (`refs/heads/<default-branch>`). Commit a valid `.vandv.yaml` regular file on your default branch and push it to your upstream remote so `vandv init` and `vandv run` fetch it cleanly.
- **`EMFILE` / `ENFILE` (`too many open files`):** `vandv` raises its soft `RLIMIT_NOFILE` up to `65536` at startup, bounded by the OS hard limit. If your shell or container hard limit is low, raise `ulimit -n` before running `vandv`.
- **Exit `2` (`usage`) on legacy flags/commands:** `vandv` intentionally rejects `axi`, `--wait`, `daemon`, `update`, `tui`, `wizard`, and `help` subcommands. Use `vandv --help` and [CLI Reference](../reference/cli.md).

## 6. Push CAS Conflicts & Custody Recovery (`vandv sync`)

If a remote branch changed concurrently during push, `vandv` archives the gate's commits under `refs/vandv/archive/<branch>/...` and transitions custody to `strandedRecoverable` without losing commits.

Check out the branch in your working copy and choose one mutually exclusive recovery mode:

- **Adopt the archived gate commits (fast-forward or tree-equivalent reset with pre-recover archive):**

```sh
vandv sync --recover --branch current --repo . --json
```

- **Keep your local branch commits and sync the bare gate repo (preserving the stranded archive ref):**

```sh
vandv sync --keep-local --branch current --repo . --json
```

- **Adopt a branch head already verified on the remote (`ls-remote` must equal local `HEAD` on a clean worktree):**

```sh
vandv sync --adopt-published --branch current --repo . --json
```

## 7. `vandv admit` Exit Codes (`124`–`127`) & `unreadable_claims`

Inspect current admission budget, active claims, and FIFO queue without mutating `VANDV_HOME`:

```sh
vandv admit status --json
```

- **Exit `124`:** Wait or command execution exceeded `--timeout` / `--timeout-ms` (default `30m`). Increase `--timeout` or raise `heavy_work.default_timeout` in `~/.vandv/config.yaml` (which also governs gate agent and repository-command timeouts).
- **Exit `125`:** Requested `--memory` exceeds `budget_bytes` (`physical_ram_bytes - reserve_bytes`), invalid machine settings, or admission POSIX failure. Lower `--memory` or adjust `heavy_work.memory_reserve`.
- **Exit `126` / `127`:** Wrapped command after `--` is not executable (`126`) or not found on `PATH` (`127`).
- **Stuck behind `unreadable_claims > 0`:** A live `flock`-held claim file in `$VANDV_HOME/admission/` could not be parsed and conservatively counts as full budget until its owning process exits and releases its kernel lock. Identify the holding process (`lsof "$VANDV_HOME/admission"`) rather than deleting live lock files.
