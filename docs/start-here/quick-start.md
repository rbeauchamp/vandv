# Quick Start

This walkthrough takes a repository from zero to a verified gate pass, shows how to resolve a parked Two-Part Closure pause, and introduces the stage-and-prompt `gate` remote and per-Change FV telemetry.

## 1. Add Trusted `.vandv.yaml` on Your Default Branch

`vandv` loads `.vandv.yaml` strictly from a regular blob on your trusted default branch (never from the untrusted feature branch being checked). Start from one of the two canonical templates:

- **Test-backed repository (`verify.tests_as_evidence.policy: allow`):** copy [`examples/vandv-test-backed.yaml`](../../examples/vandv-test-backed.yaml) to `.vandv.yaml`.
- **Proved Lean 4 repository (`verify.tests_as_evidence.policy: forbid`):** copy [`examples/vandv-lean-proved.yaml`](../../examples/vandv-lean-proved.yaml) to `.vandv.yaml`.
- **Migrating from `.no-mistakes.yaml`:** run `vandv migrate config --from . --write` (see [Migration from `no-mistakes`](../guides/migration-from-no-mistakes.md)).

Commit and push `.vandv.yaml` to your default branch (for example `main`). Note that repository commands under `commands.*` and `verify.tests_as_evidence.list_command` remain stripped unless you explicitly set `allow_repo_commands: true` on the trusted default branch.

## 2. Initialize the Repository and Run `vandv doctor`

Initialize `vandv`'s local bare worktree store, push-gate bare repo (`hooks/pre-receive`), `gate` Git remote, and trusted `.vandv.yaml` bootstrap check:

```sh
vandv init --repo . --remote gate --upstream origin --default-branch main --json
```

Verify local permissions (`0700`/`0600`), local filesystem mount, `RLIMIT_NOFILE`, `.git/config` hostile-config allowlist, trusted `.vandv.yaml`, and external tools without mutating state:

```sh
vandv doctor --repo . --remote origin --default-branch main --json
```

## 3. Run the Gate on a Feature Branch

Check out a non-default feature branch with your committed changes and invoke `vandv run` with an explicit, non-vacuous `--intent` (or `--intent-file`):

```sh
git checkout -b feat/validate-header-bounds
# ... make and commit your changes ...

vandv run \
  --intent "Validate HTTP header byte limits and return typed parse errors on overflow" \
  --branch current \
  --closes "#42" \
  --repo . \
  --remote origin \
  --default-branch main \
  --json
```

`vandv run` runs synchronously in the foreground in an isolated disposable worktree under `VANDV_HOME/worktrees/` and exits immediately when complete:

- **Exit `0` (`outcome: "checks-passed"`):** Verification, Validation, guarded push, PR publication/attestation, and foreground CI checks succeeded cleanly.
- **Exit `10` (`outcome: "parked"`):** The run parked fail-closed. When parked on `ParkedResumeTarget.resumeTwoPartClosure` strictly on non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody), commit your local fix advancing `HEAD` past `parkedHead`, initial `submittedHead`, and prior `resweepSubmittedHeads` on the same branch and re-run `vandv run` to re-sweep in place (preserving `ChangeId`s); for non-`resumeTwoPartClosure` parks (such as worktree/rebase/repair reconcile-limit or interrupted-sweep-step pauses), reserved triggers, or non-resweepable pauses, resolve explicitly via `vandv respond`.
- **Exit `11`:** `FailFast` contention — another writer holds the branch lease or a non-terminal run already exists on the branch.

## 4. Inspect Status and Resolve a Parked Run

Check run state at any time without mutating `VANDV_HOME` (`< 50 ms` warm `O_RDONLY` probe):

```sh
vandv status --branch current --repo . --json
vandv logs --branch current --repo . --json
```

Inspect `run.status` (`idle`, `working`, `parked`, `dead`, `terminal`), `run.parking_reasons`, and `run.open_defect_count` in `vandv status --json`, or inspect actionable `defects`, `entries[].detail`, and secret-redacted `step_logs` read-only via `vandv logs --json`.

When a run parks (`exit 10`), resolve it from an interactive terminal (Fork 4 rejects non-TTY or nested coding-agent calls) using `vandv respond`:

### Option A: Direct Action Shortcuts (`--action`)

```sh
# Direct an in-gate repair on the active step
vandv respond --branch current --action fix --reason "Fix boundary check in parser" --json

# Resume after committing a fix inside the run's active gate worktree (worktree_dir, clean with advanced HEAD; required when disable_project_settings: true)
vandv respond --branch current --action fix --external --reason "Applied fix in active gate worktree" --json

# Approve a clean no-surface verify pause, protected-path change, or parked owner trigger
vandv respond --branch current --action approve --reason "Verified documentation-only change" --json

# Retry a parked step or recover a dead/SIGKILL-interrupted run
vandv respond --branch current --action retry --json

# Abort a non-terminal run cleanly while preserving unarchived/dirty work
vandv respond --branch current --action abort --reason "Superseded by new design" --json
```

### Option B: Explicit Two-Part Closure Proposal or Owner Resolution

Submit structured Two-Part Closure (`--two-part-proposal`) or reserved Owner resolution (`--owner-resolution`) JSON payloads directly:

```sh
vandv respond \
  --branch current \
  --two-part-proposal '{"defect_id":"def-1","instance_action":"fixed-before-landing","systemic_action":"eliminated-upstream","forms":["deterministic-check"],"landed_commit":"1111111111111111111111111111111111111111","fixer_actor":"fixer-id"}' \
  --json
```

> **Fork 5a reminder:** No role — including a solo authoring human owner — may self-certify `eliminated-upstream` on a Change they authored or fixed. See [CLI Reference](../reference/cli.md#vandv-respond) for all proposal and resolution fields.

## 5. Optional: Stage-and-Prompt `git push gate`

Because `vandv init` configured a local `gate` remote with an executable `0700` `hooks/pre-receive` calling `vandv admit-push`, pushing a feature branch to `gate` validates branch targeting, non-nested gate context, commit ancestry, and SQLite WAL branch state, then stages the ref and prompts you without spawning any background daemon:

```sh
git push gate HEAD
# vandv: staged refs/heads/feat/validate-header-bounds (111111111111). Run 'vandv run'
```

## 6. Inspect Per-Change FV Telemetry and Reclaim Old Artifacts

Track lifetime plus rolling 7-day and 30-day defects, rework, and gate escapes per Change:

```sh
vandv stats --fv --repo . --json
```

Periodically archive-before-reap provably orphaned runs and reclaim expired terminal run lock files and confined run artifacts (default `--retention-ms` `7` days):

```sh
vandv gc --json
```

Inside a Git repository, `vandv gc --json` auto-detects the enclosing repository (override with `--repo <path>` and `--remote <name>`) and archive-before-reaps unlocked, strictly clean (`curHead == submittedHead`) non-terminal runs whose source branch is verified absent both locally and on the configured remote — archiving `submittedHead` under `refs/vandv/archive/...`, committing an audit-preserving `.aborted` transition (leaving `s.ledger`/`SM1`/FV telemetry unchanged), and removing any clean internal pipeline worktree only after the SQLite commit succeeds — and (even outside a repository, where branch deletion checks fail closed offline) reaps unlocked, clean crashed `dead` non-terminal runs at least `--retention-ms` old (failing closed on negative clock skew), before reclaiming expired terminal `run-*.lock` files and confined run artifacts. It never unlinks live or non-terminal run lock files and never touches live-locked, active-branch parked, dirty, moved, mid-push, stranded, or unverifiable parked/within-retention runs (see [CLI Reference](../reference/cli.md#vandv-gc)).

## Next Steps

- Tune repository and global settings: [Configuration Guide](../guides/configuration.md)
- Configure agent harnesses and `disable_project_settings`: [Harnesses Guide](../guides/harnesses.md)
- Connect coding agents via [`skills/vandv/SKILL.md`](../../skills/vandv/SKILL.md) or external supervisors via [Supervisor Integration](../guides/supervisor-integration.md)
