---
name: vandv
description: >-
  Operate the local vandv Verification and Validation gate across repositories: synchronous
  foreground gate runs, Two-Part Closure and reserved Owner pause responses (Fork 4 PTY and
  Fork 5a non-self-certification), cold-RO watchdog status probing, Git custody recovery,
  flock memory admission, v1 DB and config migration, stage-and-prompt pre-receive hook setup,
  per-Change FV telemetry, archive-before-reap orphan and terminal-only GC, and zero-drain atomic upgrades.
---

# `vandv` Local Verification & Validation Gate

Use `vandv` as the opt-in local gate between private feature-branch work and shared repositories. `vandv` is a standalone, multi-harness CLI with no root `plugin.json`, zero resident background process, sole `FailFast` same-branch concurrency, and one unified command tree that emits deterministic TOON by default and typed JSON with `--json`.

## Core Runtime Model & Exit Codes

- **Synchronous foreground execution:** `vandv run` executes in the foreground and exits immediately when checks pass (`outcome: checks-passed`, exit `0`). There is no background polling flag, no multi-day PR babysitting, no separate agent subcommand prefix, no interactive terminal UI or setup assistant, and no in-binary self-updater.
- **Cold read-only guarantee:** `vandv --version`, `vandv -V`, `vandv --help`, `vandv -h`, `vandv capabilities --json`, `vandv status --json`, `vandv status --all --json`, `vandv logs --json`, `vandv stats --fv --json`, `vandv doctor --json`, `vandv admit status --json`, and cold `vandv gc --json` never create `VANDV_HOME` or any files when `VANDV_HOME` is absent.
- **Trusted policy source:** `.vandv.yaml` is always read from the trusted default branch (never from the untrusted feature branch being checked). Repository commands under `commands.*` stay stripped unless `allow_repo_commands: true` is explicitly set on the default branch.
- **Exit codes:**
  - `0` (`ok`): gate passed (`checks-passed`), or command/abort completed cleanly.
  - `1` (`failed`): execution, verification, auth, custody, or config failure.
  - `2` (`usage`): invalid command, missing required flag, or unsupported argument.
  - `10` (`parked`): gate run parked fail-closed awaiting explicit authorized Owner resolution via `vandv respond`.
  - `11` (`contention`): `FailFast` same-branch lock contention or an existing non-terminal run on the branch.
  - `vandv admit -- <cmd...>` additionally maps `124` (timed out), `125` (refused / exceeds memory budget), `126` (command not executable), `127` (command not found), or returns the wrapped command's exit code.

Check live capabilities and version at any time:

```sh
vandv --version
vandv --help
vandv capabilities --json
```

## 1. Repository Onboarding, Config Migration & Stage-and-Prompt Hook

Choose a canonical `.vandv.yaml` template on the default branch:

- Proved Lean 4 repositories (`verify.tests_as_evidence.policy: forbid`): copy `examples/vandv-lean-proved.yaml` to `.vandv.yaml`.
- Test-backed repositories (`verify.tests_as_evidence.policy: allow`): copy `examples/vandv-test-backed.yaml` to `.vandv.yaml`.

Migrate a legacy v1 `.no-mistakes.yaml`, validate an existing `.vandv.yaml`, or strip retired global keys from `config.yaml` fail-closed:

```sh
vandv migrate config --from /path/to/repo --json
vandv migrate config --from /path/to/repo --write --json
vandv migrate config --from "$HOME/.vandv/config.yaml" --write --json
```

Migrate a legacy v1 SQLite database (`--dry-run` first for cold read-only 10-table and 7d/30d FV parity verification without writing `VANDV_HOME`, then live import with automatic `0600` pre-migration backup):

```sh
vandv migrate db --from /path/to/v1/state.sqlite3 --dry-run --json
vandv migrate db --from /path/to/v1/state.sqlite3 --owner owner-id --as-of-ms 1770000000000 --json
```

Initialize the repository's local bare worktree store, push-gate bare repo, executable `0700` stage-and-prompt `hooks/pre-receive`, gate remote, and trusted `.vandv.yaml` bootstrap check:

```sh
vandv init --repo . --remote gate --upstream origin --default-branch main --json
```

When a developer or agent pushes a feature branch to the configured `gate` remote, `hooks/pre-receive` runs `vandv admit-push`:

```sh
vandv admit-push --repo-id owner/repo --default-branch main --gate-dir /path/to/gate.git --json
```

`vandv admit-push` validates non-default-branch targeting, non-nested gate context, quarantine commit/fast-forward ancestry, and SQLite WAL branch state, then stages the ref and prints `Run 'vandv run'` without spawning any detached background process.

Verify local environment and repository health without mutating state:

```sh
vandv doctor --repo . --remote origin --default-branch main --json
```

## 2. Gate Entry (`vandv run`)

Run the gate synchronously on a non-default branch with an explicit, non-vacuous owner intent (`--intent` or `--intent-file`, mutually exclusive) and optional single-line PR title override (`--title`, validated fail-closed against multiline, control characters, and outbound leak hygiene):

```sh
vandv run \
  --intent "Enforce atomic binary replacement and verify cold read-only doctor probes" \
  --title "feat(install): enforce atomic binary replacement and cold-RO doctor probes" \
  --branch current \
  --closes "#22" \
  --repo . \
  --remote origin \
  --default-branch main \
  --json
```

For multi-Change batches (such as a merge train), supply stable per-Change identities and intents via repeatable `--change <id>=<intent>`, or pass an intent file with `--intent-file` (PR intent publication is controlled by `~/.vandv/config.yaml` `intent.publish_intent` and trusted `.vandv.yaml` `pr.publish_intent`):

```sh
vandv run \
  --intent-file ./intent.txt \
  --change "chg-auth=Require non-agent process ancestry on owner pauses" \
  --change "chg-docs=Document Two-Part Closure payload fields" \
  --author author-id \
  --json
```

Only when initializing a new repository under strict human-only governance (`human_only_governance: true`, forbidding `authorized-owner-coordinator`) or explicitly asserting that governance mode, opt in with `--owner` and `--human-only`:

```sh
vandv run \
  --intent "Initialize strict human-only governance repository" \
  --branch current \
  --repo . \
  --owner owner-id \
  --human-only \
  --json
```

Omitting `--owner` and `--human-only` on `run`, `respond`, `sync`, `abort`, `eject-change`, or `gate-escape` adopts persisted repository `owners` and `human_only_governance` read-only from `VANDV_HOME` without creating files when cold (inspect persisted settings via `vandv status --json`; explicit `--owner` or mismatched `--human-only` still fails closed). Gate agent and repository-command timeouts read `~/.vandv/config.yaml` `heavy_work.default_timeout` (default `30m`), while `.vandv.yaml` `heavy_steps.<step>.timeout` overrides per-step command timeouts and `heavy_steps.<step>.limit` populates `vandv admit` claim/waiter `limit` records (see `spec/shell-contract.md` for driver timeout, polling, and rehydration invariants).

If exit code is `11`, inspect the incumbent non-terminal run via `vandv status --json` rather than launching overlapping same-branch runs. If exit code is `10`, inspect `parking_reasons`: when parked on `ParkedResumeTarget.resumeTwoPartClosure` strictly on non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (with zero reserved Owner triggers, zero reserved/recurring SM1 states, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody), committing a local fix on the same branch advancing `HEAD` past `parkedHead`, initial `submittedHead`, and every prior `resweepSubmittedHeads` entry and re-running `vandv run` re-sweeps the incumbent run in place while preserving existing `ChangeId`s and avoiding fabricated SM1 recurrence (actor-certifier conflicts fail closed with exit `1`); non-`resumeTwoPartClosure` parks (such as worktree/rebase/repair reconcile-limit or interrupted-sweep-step pauses), unchanged or reused `HEAD`, and all reserved or non-resweepable pauses fail closed (exit `11` on `vandv run`) until resolved via `vandv respond`.

## 3. Two-Part Closure & Reserved Owner Pauses (`vandv respond`)

Every confirmed Change Defect (including pass-1 factual documentation and lint auto-repairs; excluding deterministic mechanical formatting) requires **Two-Part Closure**:

1. **Instance closure:** `fixed-before-landing` or Owner-approved `scoped-shipped-exception` (with non-vacuous `instance_rationale`).
2. **Systemic closure (bound to the defect's scoped Defect Source):**
   - `eliminated-upstream` with at least one structural `forms` entry (`deleted-surface`, `unrepresentable-type`, `intent-spec-contract`, `formal-proof`, `deterministic-check`, `owned-versioned-contract`, or `fail-closed-edge`) and a verified `landed_commit` 40-hex SHA.
   - `deferred-within-bounds` with at least one `bounds` object (`{"kind":"guard-bloat"}`, `{"kind":"external-reality-limit"}`, `{"kind":"proportionality"}`, or `{"kind":"pending-cross-repo-landing","tracking_ref":"<ref>"}`).
   - `owner-accepted-risk` with a non-vacuous `systemic_rationale`.
   - `keep-standing` when an existing standing systemic closure remains valid.

### Fork 4 (PTY & Ancestry Floor) and Fork 5a (Non-Self-Certification)

- **Fork 4 Owner authentication:** `vandv respond`, `vandv abort`, and `vandv eject-change` verify an interactive TTY on stdin plus a controlling TTY, reject nested agent/command environment markers (`VANDV_AGENT_TURN`, `VANDV_REPO_COMMAND`, `NO_MISTAKES_GATE`) and blocked agent process ancestors, and scrub operator credentials (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`) from checking/fixer/command subprocesses. Do not attempt to bypass interactive PTY authentication from inside a coding-agent subprocess; escalate reserved Owner pauses to an interactive operator terminal. See `SECURITY.md` for the documented same-UID residual TCB.
- **Fork 5a strict non-self-certification:** No role — not even a solo authoring human owner — may self-certify `eliminated-upstream` on a Change they authored or fixed. An `authorized-owner-coordinator` (`--principal authorized-owner-coordinator`) must be distinct from all Change authors and fixers and is forbidden when `--human-only` governance is active.
- **Six reserved Owner pause triggers:** `scoped-shipped-exception`, `owner-accepted-risk`, expired deferral, falsified elimination, reopened accepted risk, and chronic-churn breach always park fail-closed (`exit 10`) for explicit authorized Owner action. Neither an expired deferral nor a falsified elimination may re-enter `deferred-within-bounds`.

### Submitting Two-Part Closure Proposals

Pass inline JSON via repeatable `--two-part-proposal` or a file via `--two-part-proposals-file` (JSON object, array, or `{"proposals":[...]}`):

```sh
vandv respond \
  --run run-feature-01 \
  --branch current \
  --actor reviewer-owner \
  --principal human-owner \
  --two-part-proposal '{"defect_id":"def-1","instance_action":"fixed-before-landing","systemic_action":"eliminated-upstream","forms":["deterministic-check"],"landed_commit":"1111111111111111111111111111111111111111","fixer_actor":"fixer-id"}' \
  --json
```

```sh
vandv respond \
  --branch current \
  --two-part-proposals-file ./proposals.json \
  --json
```

### Submitting Reserved Owner Resolutions & Direct Actions

Use either `--action` (`fix`, `approve`, `abort`, `retry`) **or** `--two-part-proposal`/`--two-part-proposals-file` and/or `--owner-resolution`/`--owner-resolutions-file` (`--action` cannot be combined with `--two-part-proposal`, `--two-part-proposals-file`, `--owner-resolution`, or `--owner-resolutions-file`):

```sh
vandv respond \
  --run run-feature-01 \
  --action fix \
  --fixer fixer-id \
  --reason "Tighten boundary validation before re-running active step" \
  --json

vandv respond \
  --run run-feature-01 \
  --action fix \
  --external \
  --fixer fixer-id \
  --reason "Applied external branch fix after disable_project_settings pause" \
  --json

vandv respond \
  --run run-feature-01 \
  --action approve \
  --reason "Verified clean no-surface documentation-only change" \
  --json

vandv respond \
  --run run-feature-01 \
  --action retry \
  --json

vandv respond \
  --run run-feature-01 \
  --action abort \
  --reason "Superseded by split branch redesign" \
  --json
```

Structured `--owner-resolution` / `--owner-resolutions-file` payloads (JSON object, array, or `{"resolutions":[...]}`) accept `kind` values `clean-no-surface`, `scoped-shipped-exception`, `owner-accepted-risk`, `reopen-accepted-risk`, `eliminated-upstream`, `direct-repair` (optional `step`, `fixer_actor`, `churn_ack`), `resume-after-external-fix`, `retry-parked-step`, `retry-cleanup`, `override-blocking-ci`, `approve-protected-path`, and `abort-run`:

```sh
vandv respond \
  --run run-feature-01 \
  --owner-resolution '{"kind":"owner-accepted-risk","source":"owner/repo/unvalidated-boundary-input@file:src/cli.lean","rationale":"Manual boundary review accepted until upstream schema v2 lands"}' \
  --repo . \
  --remote origin \
  --default-branch main \
  --json

vandv respond \
  --run run-feature-01 \
  --owner-resolutions-file ./resolutions.json \
  --json
```

## 4. Watchdog Status (`vandv status --json`) & Logs (`vandv logs`)

Probe run liveness without mutating `VANDV_HOME` (`O_RDONLY` `flock(LOCK_SH | LOCK_NB)` probe-before-read with `ENOENT`-to-`working` TOCTOU re-probe):

```sh
vandv status --branch current --repo . --remote origin --json
vandv status --run run-feature-01 --repo . --json
vandv status --all --repo . --remote origin --json
vandv status --all --json
```

Watchdog `status --json` schema:

```json
{
  "repo": "owner/repo",
  "ownership": {
    "owners": ["owner-id"],
    "human_only_governance": false
  },
  "lock_state": "missing|held|unlocked",
  "reprobed": false,
  "run": {
    "id": "run-feature-01",
    "branch": "feature/example",
    "changeset_id": "cs-feature-01",
    "status": "idle|working|parked|dead|terminal",
    "liveness": "idle|working|parked|dead|terminal",
    "parked": false,
    "awaiting_agent": false,
    "has_gate": true,
    "active_steps": [
      {
        "step": "rebase|review|document|verify|lint",
        "status": "working",
        "active_seconds": 12,
        "round_active_seconds": 12,
        "round": 0,
        "fix_round": 0,
        "fix_budget": 3,
        "last_activity": 1770000000000
      }
    ],
    "pending_recheck": ["document", "verify", "lint"],
    "open_defect_count": 0,
    "passed_with_override": false,
    "awaiting_effect_key": null,
    "parking_reasons": []
  }
}
```

- `ownership` is `null` when cold or uninitialized (`0` files created) and `{"owners": [...], "human_only_governance": bool}` once repository state is persisted; inspect `ownership.owners` and `ownership.human_only_governance` before preparing interactive `vandv respond`, `vandv abort`, or `vandv eject-change` commands.
- `status: "working"` with `lock_state: "held"` means an active writer holds the kernel lease.
- `status: "parked"` means the run awaits `vandv respond` (inspect `parking_reasons`).
- `status: "dead"` means the writer exited abnormally while non-terminal; recover via `vandv respond --run <id> --action retry`.
- `status: "terminal"` or `"idle"` means no active gate work is running.
- `vandv status --all` (mutually exclusive with `--branch` and `--run`, exit `2`) enumerates every non-terminal run (`working`, `parked`, and `flock`-probed `dead`) for the target repo or across all repos in `VANDV_HOME` when `--repo` is omitted outside a Git repo, emitting `{repo, cold_missing_home, runs[]}` where each entry includes `repo`, `run_id`, `branch`, `status`, `liveness`, `parked`, `lock_state`, `parking_reasons`, and the same `ownership` object (`{"owners": [...], "human_only_governance": bool}` or `null`).

Inspect journal summaries, actionable defect details (`status`, `parked`, `parking_reasons`, `defects`, and entry `detail`), and secret-redacted confined step artifact logs read-only:

```sh
vandv logs --run run-feature-01 --branch current --repo . --remote origin --json
vandv logs --all --repo . --json
```

## 5. Custody Recovery (`vandv sync`), Cancellation (`vandv abort`), Ejection & Gate Escapes

Recover held branch custody after a push conflict, interruption, or published rewrite without losing commits (`refs/vandv/archive/...` archives commits before ref updates; `--recover`, `--keep-local`, and `--adopt-published` are mutually exclusive):

```sh
vandv sync --recover --branch current --repo . --remote origin --default-branch main --json
vandv sync --keep-local --branch current --repo . --json
vandv sync --adopt-published --branch current --repo . --json
```

Cancel a non-terminal run explicitly with interactive Owner auth (clean worktrees at `submittedHead` or archived heads clean up automatically; dirty, head-mismatched, unarchived, or `resumeResweepPrepare` worktrees are preserved on disk):

> **Flag & persisted-owner pitfall:** The run selector flag is `--run <id>` (never invent alternate flag names from memory). Before handing off an interactive `vandv respond`, `vandv abort`, or `vandv eject-change` command, inspect the run and `ownership` (`owners`, `human_only_governance`) via `vandv status --run <id> --repo <path> --json`: pass `--actor <persisted-owner> --principal human-owner` (omitting `--actor` defaults to `$USER`, which fails Fork 4 when persisted ownership differs, such as `repo-owner` on v1-migrated repositories), and omit both `--owner` and `--human-only` on initialized repositories to adopt persisted `owners` and `human_only_governance` automatically in both `false` and `true` governance modes (explicit `--owner` must match the full persisted `owners` list in order, and `--human-only` fails closed whenever `ownership.human_only_governance` is `false`).

```sh
vandv abort --run run-feature-01 --branch current --reason "Abandoning superseded branch" --actor owner-id --principal human-owner --repo . --remote origin --default-branch main --json
```

Eject a parked Change out of a multi-Change batch so clean siblings can land while preserving the ejected Change's defect history under its stable identity (perform Git branch splitting outside `vandv`):

```sh
vandv eject-change \
  --change chg-auth \
  --run run-batch-01 \
  --branch current \
  --reason "Split parked change out so clean siblings land independently" \
  --actor owner-id \
  --principal human-owner \
  --repo . \
  --remote origin \
  --default-branch main \
  --json
```

Record a post-land gate escape against a previously gate-passed ChangeSet to keep Anti-Goodhart telemetry honest:

```sh
vandv gate-escape \
  --defect esc-2026-01 \
  --commit 1111111111111111111111111111111111111111 \
  --changeset cs-feature-01 \
  --change chg-auth \
  --defect-class unvalidated-boundary-input \
  --scope file:src/cli.lean \
  --reason "Missed malformed header edge case discovered after merge" \
  --repo . \
  --remote origin \
  --default-branch main \
  --json
```

## 6. Heavy-Step Admission (`vandv admit`), Telemetry (`vandv stats --fv`) & GC (`vandv gc`)

Coordinate memory-heavy commands across concurrent worktrees using standalone zero-daemon `flock` admission (default reserve is half of host physical RAM; FIFO waiter queue):

```sh
vandv admit status --json
vandv admit --memory 8GiB --limit "Lean 4 build and audit bound" --timeout 15m -- make check
vandv admit --memory 4GiB --limit "Focused integration suite" --timeout-ms 600000 -- make test-cli
```

Inspect lifetime plus rolling 7-day and 30-day per-Change FV telemetry (cold read-only):

```sh
vandv stats --fv --repo . --remote origin --json
```

Archive and reap provably harmless clean, unlocked orphaned runs (uniform across `human_only_governance: true`, preserving `s.ledger`/`SM1`/FV telemetry, archiving `submittedHead` under `refs/vandv/archive/...`, committing `.aborted` first, and removing any clean internal pipeline worktree only after the SQLite commit succeeds) and reclaim expired terminal run lock files and confined run artifacts safely under `gc.lock` (never unlinks `branch-*.lock`, `repo-*.lock`, or live/non-terminal `run-*.lock`; bare `vandv gc` outside a repository stays offline-safe and skips branch-deletion reaping fail-closed, while Fork 4 TTY remains strictly required for real Owner judgments and aborting active-branch parked, live-locked, or dirty/moved runs):

```sh
vandv gc --retention-ms 604800000 --repo . --remote origin --json
```

## 7. Local Installation & Zero-Drain Atomic Upgrade

Install or upgrade `vandv` locally from a checkout into `${DESTDIR}${PREFIX:-$HOME/.local}/bin/vandv`:

```sh
make install
make install PREFIX="$HOME/.local"
make install DESTDIR="/path/to/staging" PREFIX="/usr/local"
make uninstall PREFIX="$HOME/.local"
make uninstall DESTDIR="/path/to/staging" PREFIX="/usr/local"
```

Because `vandv` has zero resident background process and `make install` (`scripts/install.sh`) validates `PREFIX`/`DESTDIR` against a closed path allowlist (refusing relative paths, `.`/`..` traversal, symlinks, and non-regular targets), verifies the staged binary (`<= 10 MiB`, cold read-only `--version`, `--help`, `capabilities --json`, and `doctor --json` against an absent `VANDV_HOME`) before and after atomic `mv` replacement, and automatically rolls back the prior binary if post-swap verification fails, any foreground `vandv` process already executing keeps running cleanly on its open inode while every subsequent invocation immediately uses the new binary with **zero drain window**.
