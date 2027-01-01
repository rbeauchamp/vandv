# CLI Reference

`vandv` provides one unified headless command tree for humans, coding agents, and external supervisors (`VandVCLI/Args.lean`).

## Global Syntax, Formats & Parsing Rules

```text
vandv --version | -V
vandv --help | -h
vandv <command> [options]
```

- **Flag forms:** Both `--flag value` and `--flag=value` are accepted for value flags. Boolean flags reject `=value`. Passing `--help` or `-h` on any subcommand (before `--` in `vandv admit`) prints full usage and exits `0`.
- **Output formats:** All inspection and control commands emit deterministic **TOON** by default and typed **JSON** with `--json`, except:
  - `vandv admit -- <cmd...>` forwards wrapped-command `stdout` and `stderr` directly (binding `stdin` to `/dev/null`) and rejects `--json` (use `vandv admit status --json`).
  - `vandv admit status` without `--json` prints a concise human-readable text summary.
  - `vandv admit-push` without `--json` prints a plain stage-and-prompt line (`vandv: staged refs/heads/<branch> (<short-sha>). Run 'vandv run'`).
  - `vandv migrate config --from <path>` without `--write` or `--json` prints migration guidance to stderr and canonical `.vandv.yaml` (or global `config.yaml`) to stdout.
- **JSON error envelope:** When `--json` is passed (before `--`), errors print a single JSON object to stdout alongside the process exit code:

```json
{"ok":false,"exit_code":11,"error":"branch 'feat/example' is currently locked by an active gate run"}
```

- **Cold zero-file-creation guarantee:** `--version`, `--help`, `capabilities`, `status`, `logs`, `stats --fv`, `doctor`, `admit status`, `admit --help`, cold `gc`, `migrate db --dry-run`, and preview `migrate config` never create `VANDV_HOME` or any file when `VANDV_HOME` is absent.
- **Explicitly rejected legacy surface (exit `2`):** `axi`, `--wait` (or `--wait=...`), `daemon`, `update`, `tui`, `wizard`, and the `help` subcommand.

## Exit Codes

| Code | Name | Meaning |
| :--- | :--- | :--- |
| `0` | `ok` | Command succeeded, or `vandv run` / `vandv respond` reached `outcome: "checks-passed"`, or `vandv abort` / `vandv eject-change` completed. |
| `1` | `failed` | Execution, verification, Fork 4 auth, Git custody, SQLite/lock, forge, or config failure. |
| `2` | `usage` | Invalid subcommand, missing/conflicting flag, invalid argument value, or retired v1 flag/command. |
| `10` | `parked` | Gate run parked fail-closed awaiting explicit authorized Owner action via `vandv respond`. |
| `11` | `contention` | `FailFast` same-branch lock contention, existing non-terminal run on branch, or live `vandv migrate db` lock contention. |
| `124` | `admit` timeout | `vandv admit -- <cmd...>` wait or execution exceeded `--timeout` / `--timeout-ms`. |
| `125` | `admit` refused | `vandv admit -- <cmd...>` refused due to memory budget, invalid runtime settings, POSIX error, or `-1` wait status (`admit` CLI parse/syntax errors exit `2`). |
| `126` | `admit` cannot run | Wrapped command under `vandv admit -- <cmd...>` exists but is not executable. |
| `127` | `admit` not found | Wrapped command under `vandv admit -- <cmd...>` was not found on `PATH`. |

When a wrapped command under `vandv admit -- <cmd...>` runs without timing out, `vandv` returns its exact exit status (or `128 + signal` on signal termination).

---

## Subcommands

### `vandv capabilities`

Report tool version, schema version (`2`), runtime invariants, exit codes, and supported subcommands (cold read-only).

```sh
vandv capabilities [--json]
```

JSON fields: `tool`, `version`, `schema_version`, `no_daemon`, `concurrency_mode` (`"fail-fast"`), `stage_and_prompt_hook`, `formats` (`["toon","json"]`), `exit_codes`, `commands`.

---

### `vandv init`

Initialize local bare worktree storage (`VANDV_HOME/repos/<key>.git`), push-gate bare repo (`VANDV_HOME/gates/<key>.git`), executable `0700` stage-and-prompt `hooks/pre-receive`, gate Git remote (refusing to clobber an existing remote pointing elsewhere), and trusted default-branch `.vandv.yaml` bootstrap verification.

```sh
vandv init [--repo <path>] [--remote <name>] [--upstream <name>] [--default-branch <name>] [--json]
```

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--repo <path>` | enclosing Git repo | Target repository path. |
| `--remote <name>` | `gate` | Local Git remote name created for stage-and-prompt pushes. |
| `--upstream <name>` | `origin` | Upstream remote used to derive repo identity and load trusted `.vandv.yaml`. |
| `--default-branch <name>` | auto-detected (`HEAD`/local/remote `main`/`master`) | Trusted default branch name. |
| `--json` | `false` | Emit JSON (`ok`, `repo`, `default_branch`, `gate_remote`, `gate_repo`, `worktree_repo`, `hook_path`, `trusted_commit_sha`, `policy_digest`). |

---

### `vandv admit-push`

Stage-and-prompt `pre-receive` hook handler invoked by `hooks/pre-receive` when pushing to the `gate` remote. Reads `<oldrev> <newrev> <refname>` lines from stdin (up to `1 MiB` / `4096` lines), validates non-nested gate context, non-default `refs/heads/*` branch (refusing deletions), confined quarantine commit object and fast-forward ancestry, and SQLite WAL branch liveness (`idle` or `terminal`), then stages the ref and prints `Run 'vandv run'` without spawning background processes.

```sh
vandv admit-push [--repo-id <id>] [--default-branch <name>] [--gate-dir <path>] [--json]
```

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--repo-id <id>` | derived from repo | Canonical repository ID (for example `owner/repo`). |
| `--default-branch <name>` | `main` | Default branch name refused for direct gate push. |
| `--gate-dir <path>` | detected repo / `VANDV_HOME/gates/<key>.git` | Bare push-gate repository directory. |
| `--json` | `false` | Emit JSON (`ok`, `repo`, `staged[{branch,commit,next_command}]`, `prompt`). |

---

### `vandv run`

Execute the gate synchronously in the foreground on a non-default feature branch and exit immediately at `checks-passed` (`0`), `parked` (`10`), or `FailFast` contention (`11`). When no active or non-terminal run already exists on the branch (preserving `FailFast` exit `11` precedence), `vandv run` runs a read-only pre-entry remote containment preflight before writing SQLite state: if `<remote>/<branch>` already exists and satisfies none of `remote_head == submitted_head`, `isAncestor(remote_head, submitted_head)`, `isAncestor(remote_head, target_default_base)`, or `identicalTree(remote_head, submitted_head)`, it fails fast (exit `1`) reporting `branch`, `submitted_head`, `remote_head`, and recovery options (`merge <remote>/<branch>`, use a fresh branch name, or reconcile with `vandv sync`). When the branch has an incumbent run parked on `ParkedResumeTarget.resumeTwoPartClosure` strictly on non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody) and local `HEAD` has advanced cleanly (`newHead != parkedHead` and `!br.allSubmittedHeads.contains newHead`, rejecting `parkedHead`, initial `submittedHead`, and every prior `resweepSubmittedHeads` entry), re-running `vandv run` dispatches `InputEvent.authorResweep` to re-sweep the incumbent run in place (failing closed with exit `1` on actor-certifier conflicts), inspects diffed paths against `protected_paths` (parking on `protectedPathModified` if matched), preserves existing `ChangeId`s, and increments `fix_rework_rounds` honestly without fabricating a new Change or SM1 recurrence.

```sh
vandv run (--intent <text> | --intent-file <path>) [--title <text>] [--change <spec>]... [--closes <ref>]... \
          [--branch <b|current>] [--repo <path>] [--remote <name>] [--default-branch <name>] \
          [--author <actor>]... [--owner <actor>]... [--human-only] [--json]
```

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--intent <text>` | *(required unless `--intent-file` or all `--change` have `=<intent>`)* | Non-vacuous owner intent (`<= 65,536` bytes). Mutually exclusive with `--intent-file`. |
| `--intent-file <path>` | none | Regular non-symlink file (`<= 64 KiB`) containing owner intent. Mutually exclusive with `--intent`. |
| `--title <text>` | synthesized (`PRNarrativeDraft.title` -> sanitized Conventional Commit intent line 1 -> latest non-internal branch commit's Conventional Commit subject when intent line 1 lacks one -> sanitized intent line 1) | Optional explicit single-line PR title override (`<= 256` chars), validated fail-closed at entry against empty/whitespace-only, multiline, control characters, and outbound leak hygiene (exit `2` on violation). When omitted, synthesis filters out internal gate commits (`fix(vandv): repair ...`, `fix(vandv): pass-1 lint repair`, `style(vandv): mechanical format normalization`) before selecting the latest non-internal branch commit's Conventional Commit subject, and strips Markdown `#` heading markers, unclosed delimiters, and dangling trailing connectors within `72` chars (falling back to `feat: update <branch>` if empty). |
| `--change <spec>` | single auto-generated `chg-...` | Repeatable stable Change entry (`<change-id>=<intent>` or `<change-id>` falling back to `--intent`/`--intent-file`) for multi-Change batches. |
| `--closes <ref>` | `[]` | Repeatable issue reference (`#123`, `123`, or `owner/repo#123`) verified as standalone `Closes ...` lines in the published PR body. |
| `--branch <b\|current>` | current checked-out branch | Non-default branch to gate (`current` resolves `HEAD`; detached `HEAD` requires explicit `--branch`). |
| `--repo <path>` | enclosing Git repo | Repository working tree path. |
| `--remote <name>` | `origin` | Upstream remote name. |
| `--default-branch <name>` | auto-detected | Trusted default branch name. |
| `--author <actor>` | current `$USER`/`$LOGNAME` or `owner` | Repeatable Change author actor ID(s) recorded monotonically for Fork 5a separation. |
| `--owner <actor>` | persisted repo owners from `VANDV_HOME` (cold read-only), or `$USER`/`$LOGNAME` / `owner` when uninitialized | Repeatable authorized repository owner actor ID(s). Omitting `--owner` adopts persisted owners and `humanOnlyGovernance` read-only without creating files when cold; explicit `--owner` still fails closed on mismatch. |
| `--human-only` | persisted `humanOnlyGovernance` (when `--owner` omitted) or `false` | Restrict Owner authority strictly to `human-owner` (forbidding `authorized-owner-coordinator`). When `--owner` is omitted, combined as `humanOnly \|\| persisted.humanOnlyGovernance` so explicit `--human-only` against persisted `false` fails closed. |
| `--json` | `false` | Emit JSON (`outcome`, `run_id`, `final_seq_no`, `commands_executed`, `worktree_dir`, `status`, `receipt`). |

---

### `vandv respond`

Submit an explicit interactive Owner decision, Two-Part Closure proposal(s), or crash recovery retry for a parked or dead run. Enforces **Fork 4** interactive TTY + non-agent ancestry authentication and **Fork 5a** strict non-self-certification on `eliminated-upstream`.

```sh
vandv respond [--run <id>] [--branch <b|current>] [--action fix|approve|abort|retry] \
              [--two-part-proposal <json>]... [--two-part-proposals-file <path>] \
              [--owner-resolution <json>]... [--owner-resolutions-file <path>] \
              [--reason <text>] [--fixer <actor>] [--external] \
              [--actor <actor>] [--owner <actor>]... \
              [--principal human-owner|authorized-owner-coordinator] \
              [--human-only] [--repo <path>] [--remote <name>] [--default-branch <name>] [--json]
```

**Mutual exclusion:** Requires at least one of `--action`, `--two-part-proposal`/`--two-part-proposals-file`, or `--owner-resolution`/`--owner-resolutions-file`. `--action` cannot be combined with `--two-part-proposal*` or `--owner-resolution*`.

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--run <id>` | latest run on `--branch` | Target run ID. |
| `--branch <b\|current>` | current checked-out branch | Branch name (verified against `--run` if both are supplied). |
| `--action <act>` | none | Shortcut action: `fix` (direct repair or `--external` resume), `approve` (infers clean no-surface, protected path, blocking CI, shipped exception, or accepted risk from `parking_reasons`), `abort` (requires non-empty `--reason`), or `retry` (re-drives a retryable parked step via `retry-parked-step` or recovers a `dead` run; for parked worktree cleanup, use `--owner-resolution '{"kind":"retry-cleanup"}'`). |
| `--two-part-proposal <json>` | `[]` | Repeatable inline JSON proposal object, array, or `{"proposals":[...]}` (schema below). |
| `--two-part-proposals-file <path>` | none | Regular non-symlink JSON file (`<= 1 MiB`) containing proposal(s). |
| `--owner-resolution <json>` | `[]` | Repeatable inline JSON owner resolution object, array, or `{"resolutions":[...]}` (schema below). |
| `--owner-resolutions-file <path>` | none | Regular non-symlink JSON file (`<= 1 MiB`) containing resolution(s). |
| `--reason <text>` | none | Non-vacuous rationale or abort reason for `--action`. |
| `--fixer <actor>` | `vandv-fixer` | Fixer actor ID for `--action fix`. |
| `--external` | `false` | With `--action fix`, resumes after committing a fix inside the run's active gate worktree (`worktree_dir` under `$VANDV_HOME/worktrees/<repo-key>/`, clean with an advanced `HEAD`; required under `disable_project_settings: true`). |
| `--actor <actor>` | first `--owner` or `$USER`/`$LOGNAME` | Acting Owner principal's actor ID. |
| `--owner <actor>` | persisted repo owners from `VANDV_HOME` (cold read-only), or `--actor` / `$USER` / `$LOGNAME` / `owner` when uninitialized | Repeatable authorized repository owner actor ID(s). Omitting `--owner` adopts persisted owners and `humanOnlyGovernance` read-only without creating files when cold. |
| `--principal <p>` | `human-owner` | `human-owner` or `authorized-owner-coordinator` (shorthand `coordinator` is rejected). |
| `--human-only` | persisted `humanOnlyGovernance` (when `--owner` omitted) or `false` | Require `human-owner` governance (combined as `humanOnly \|\| persisted.humanOnlyGovernance` when `--owner` is omitted). |
| `--repo` / `--remote` / `--default-branch` / `--json` | same as `run` | Repository context and JSON output (`driverResultToJson`). |

#### `--two-part-proposal` JSON Schema

Strict allowed keys: `defect_id`, `instance_action`, `instance_rationale`, `systemic_action`, `forms`, `landed_commit`, `bounds`, `systemic_rationale`, `fixer_actor`, `churn_ack`.

| Field | Required / Allowed Rules |
| :--- | :--- |
| `defect_id` | Required string matching an open `DefectId`. |
| `instance_action` | Required: `"fixed-before-landing"` (forbids `instance_rationale`) or `"scoped-shipped-exception"` (requires non-vacuous `instance_rationale`). |
| `systemic_action` | Required: `"eliminated-upstream"`, `"deferred-within-bounds"`, `"owner-accepted-risk"`, or `"keep-standing"`. |
| `forms` | Required non-empty array under `"eliminated-upstream"` (forbidden otherwise): values from the `7` `EliminationForm` wire names (see [Config Reference](config.md#3-closed-domain-enumerations--limits)). |
| `landed_commit` | Required 40-hex commit SHA under `"eliminated-upstream"` (forbidden otherwise). |
| `bounds` | Required non-empty array under `"deferred-within-bounds"` (forbidden otherwise): objects `{"kind":"guard-bloat"}`, `{"kind":"external-reality-limit"}`, `{"kind":"proportionality"}`, or `{"kind":"pending-cross-repo-landing","tracking_ref":"<non-placeholder-ref>"}`. |
| `systemic_rationale` | Required non-vacuous rationale under `"owner-accepted-risk"` (forbidden otherwise). |
| `fixer_actor` | Optional actor ID (defaults to `vandv-fixer` for `fixed-before-landing`). |
| `churn_ack` | Optional non-vacuous rationale acknowledging a chronic-churn watermark advance. |

#### `--owner-resolution` JSON Schema (All `12` Kinds)

Each resolution object selects a strict closed key set keyed by `kind`:

| `kind` | Allowed Keys (Strict) | Notes |
| :--- | :--- | :--- |
| `clean-no-surface` | `kind` | Approves `cleanVerifyNoSurface` and clears `.verify` from `pendingRecheck`. |
| `scoped-shipped-exception` | `kind`, `defect_id`, `rationale` | Approves scoped shipped exception on `defect_id`. |
| `owner-accepted-risk` | `kind`, `source`, `rationale` | Records standing Owner-Accepted Risk for scoped `source`. |
| `reopen-accepted-risk` | `kind`, `source`, `rationale` | Revokes standing Owner-Accepted Risk on `source`. |
| `eliminated-upstream` | `kind`, `source`, `forms`, `landed_commit`, `churn_ack` (opt) | Verifies `landed_commit` ancestry and certifies upstream elimination (Fork 5a non-author required). |
| `direct-repair` | `kind`, `step` (opt, default `review`), `fixer_actor` (opt), `churn_ack` (opt) | Directs in-gate repair on `rebase\|review\|document\|verify\|lint`. |
| `resume-after-external-fix` | `kind`, `fixer_actor` (opt), `churn_ack` (opt) | Resumes sweep after committing a fix inside the run's active gate worktree (`worktree_dir`, clean with an advanced `HEAD`). |
| `retry-parked-step` | `kind` | Retries the parked step. |
| `retry-cleanup` | `kind` | Retries parked worktree cleanup. |
| `override-blocking-ci` | `kind`, `rationale` | Explicit one-run Owner override over blocking CI (`passed_with_override: true`). |
| `approve-protected-path` | `kind`, `rationale` | Approves modification of a `protected_paths` entry. |
| `abort-run` | `kind`, `reason` | Explicitly aborts the non-terminal run. |

The `source` field accepts either a string (`[owner/repo/]<defect-class>[@<scope>]` or `[owner/repo/]unclassified@<scope>`, where `<scope>` is `file:<path>`, `dir:<path>`, or `rule:<id>`) or an object `{"repo": "...", "defect_class": "...", "scope": "file:..." | {"kind":"repo-file|package-dir|known-rule","value":"..."}}`.

---

### `vandv status`

Cold read-only watchdog probe (`O_RDONLY` `flock(LOCK_SH | LOCK_NB)` with `ENOENT`->`working` TOCTOU re-probe; `< 50 ms` warm; `0` files created when cold; fails closed if persisted ownership metadata or status snapshots are corrupt).

```sh
vandv status [--branch <b|current>] [--run <id>] [--repo <path>] [--remote <name>] [--json]
vandv status --all [--repo <path>] [--remote <name>] [--json]
```

**Mutual exclusion:** `--all` cannot be combined with `--branch` (including `--branch current`) or `--run` (exits `2`).

- **Single-run / single-branch mode (default):** JSON fields: `repo`, `ownership` (`null` when cold/uninitialized or `{"owners": [...], "human_only_governance": bool}` once repository state is persisted), `lock_state` (`"missing"|"held"|"unlocked"`), `reprobed`, `run` (`id`, `branch`, `changeset_id`, `status`, `liveness`, `parked`, `awaiting_agent`, `has_gate`, `active_steps[{step,status,active_seconds,round_active_seconds,round,fix_round,fix_budget,last_activity}]`, `pending_recheck`, `open_defect_count`, `passed_with_override`, `awaiting_effect_key`, `parking_reasons`).
- **All non-terminal runs mode (`--all`):** Enumerates all non-terminal runs (`working`, `parked`, and live `flock`-probed crashed `dead` runs; excludes `terminal` runs) in `run_status_index` for the target repository (when `--repo` is supplied or invoked inside a Git repository) or across every repository in `VANDV_HOME` (when `--repo` is omitted outside a Git repository). Returns exit `0` with an empty `runs` array on cold/absent `VANDV_HOME`, missing `state.sqlite3`, or all-terminal stores, and fails closed if any inspected repository snapshot, status index row, or lock file is corrupt or unsafe. JSON fields: `repo` (`null` across all repositories or canonical repo ID when scoped), `cold_missing_home` (boolean), `runs[{repo,run_id,branch,changeset_id,status,liveness,parked,awaiting_agent,has_gate,lock_state,reprobed,active_steps,pending_recheck,open_defect_count,passed_with_override,awaiting_effect_key,parking_reasons,ownership}]`, where `ownership` uses the exact same `null` or `{"owners": [...], "human_only_governance": bool}` schema as single-run `vandv status --json`.

See [External Supervisor Integration](../guides/supervisor-integration.md) for supervisor decision rules.

---

### `vandv logs`

Inspect run liveness/parking state, actionable defects, persisted journal entry summaries (`detail`), and confined step artifact logs read-only (cold zero-file-creation safe, with secret redaction).

```sh
vandv logs [--run <id>] [--branch <b|current>] [--repo <path>] [--remote <name>] [--all] [--json]
```

JSON fields: `repo`, `run_id`, `cold_missing_home`, `status` (`null` or `"idle"|"working"|"parked"|"dead"|"terminal"`), `parked` (boolean), `parking_reasons` (array of strings), `defects[{defect_id,run_id,branch,source,attributed_changes,description,root_causes[{stage,summary}],repair_introduced,detected_at_head,status,instance_closure,systemic_closure}]` (`status`: `"open"|"closed"|"historical"`), `entries[{seq_no,timestamp_ms,run_id,kind,detail}]`, `step_logs[{file,content}]`. Credential token patterns (`gh[pousr]_`, GitHub fine-grained PATs, `xox[bpaos]-`, and `AKIA`/`ASIA` access-key IDs) are redacted as `[REDACTED]`, PEM private-key blocks as `[REDACTED_PRIVATE_KEY]`, and control characters as `?` across `parking_reasons`, `defects[].description`, `defects[].root_causes[].summary`, `entries[].detail`, and `step_logs[].content`.

---

### `vandv sync`

Recover held branch custody after a push conflict, interruption, or published rewrite without losing commits. Acquires `branch-<sha256>.lock` via `FailFast` (exit `11` if locked).

```sh
vandv sync [--recover | --keep-local | --adopt-published] [--branch <b|current>] [--repo <path>] \
           [--remote <name>] [--default-branch <name>] [--owner <actor>]... [--human-only] [--json]
```

- `--recover` *(default)*, `--keep-local`, and `--adopt-published` are mutually exclusive. Omitting `--owner` adopts persisted repository ownership (`owners` and `humanOnlyGovernance`) read-only from `VANDV_HOME` (same rule applies to `abort`, `eject-change`, and `gate-escape`).
- JSON fields: `repo`, `branch`, `mode`, `changed`, `resulting_custody`, `local_archive_ref`.

---

### `vandv abort`

Explicitly cancel a non-terminal run under Fork 4 interactive Owner authentication. Clean worktrees at `submittedHead` or archived heads are removed automatically; dirty, head-mismatched, unarchived, or `resumeResweepPrepare` worktrees are preserved on disk.

```sh
vandv abort [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>] \
            [--remote <name>] [--default-branch <name>] [--actor <actor>] [--owner <actor>]... \
            [--principal human-owner|authorized-owner-coordinator] [--human-only] [--json]
```

JSON fields: `ok`, `run_id`, `branch`, `reason`, `status`, `receipt`.

---

### `vandv eject-change`

Eject a parked Change from a multi-Change batch under Fork 4 interactive Owner authentication so clean sibling Changes can land while preserving the ejected Change's defect history under its stable identity (branch splitting is performed externally in Git).

```sh
vandv eject-change --change <id> [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>] \
                   [--remote <name>] [--default-branch <name>] [--actor <actor>] [--owner <actor>]... \
                   [--principal human-owner|authorized-owner-coordinator] [--human-only] [--json]
```

JSON fields: `ok`, `repo`, `run_id`, `branch`, `ejected_change_id`, `destination_changeset_id`, `reason`, `status`, `receipt`.

---

### `vandv gate-escape`

Record a post-land gate escape traced to specific landed Change(s) of a gate-passed ChangeSet to preserve Anti-Goodhart telemetry.

```sh
vandv gate-escape --defect <id> --commit <sha> --reason <text> [--changeset <id>] [--change <id>]... \
                  [--defect-class <class>] [--scope <kind:value>] [--repo <path>] \
                  [--remote <name>] [--default-branch <name>] [--owner <actor>]... [--human-only] [--json]
```

- `--commit <sha>` must be a valid 40-hex commit existing in the repository.
- If `--scope` and `--defect-class` are omitted, `vandv` attempts to derive a `file:<path>` scope from files touched by `--commit`.
- `--scope` accepts `file:<path>`, `dir:<path>`, `rule:<id>`, or a repo-relative file path.
- JSON fields: `ok`, `escape_id`, `repo`, `commit`, `origin_changeset_id`, `attributed_changes`, `source`, `description`, `gate_escape_count`.

---

### `vandv stats --fv`

Inspect lifetime plus rolling 7-day and 30-day per-Change Verification/Validation metrics (cold read-only). `--fv` is required.

```sh
vandv stats --fv [--repo <path>] [--remote <name>] [--json]
```

JSON fields: `lifetime` (`repo`, `total_passed_changesets`, `pass1_clean_changesets`, `total_changes_observed`, `total_confirmed_defects_observed`, `total_fix_rework_rounds`, `total_refuted_false_positives`, `total_non_blocking_observations`, `false_positive_rule_targets`, `standing_eliminated_count`, `standing_deferred_active_count`, `standing_deferred_expired_count`, `standing_falsified_count`, `standing_accepted_risk_count`, `gate_escape_count`, `confirmed_defects_per_1000_changes`, `fix_rework_per_1000_changes`, `gate_escapes_per_1000_changes`), `window_7d`, and `window_30d`.

---

### `vandv doctor`

Verify environment health, `RLIMIT_NOFILE`, `VANDV_HOME` mode (`0700`) and local filesystem, `state.sqlite3` mode (`0600`), global `config.yaml`, required/optional executables (`git`, `gh`, configured harness), repository `.git/config` allowlist, default-branch `.vandv.yaml`, and `hooks/pre-receive` without mutating state (cold read-only).

```sh
vandv doctor [--repo <path>] [--remote <name>] [--default-branch <name>] [--json]
```

JSON fields: `healthy` (boolean; `false` exits `1`), `vandv_home`, `nofile_limit`, `checks[{name,status,detail}]` (`status`: `"ok"|"warn"|"fail"`).

---

### `vandv admit`

Standalone zero-daemon `flock` memory admission for heavy build/test steps across worktrees (default reserve `50%` physical RAM, default timeout `30m`).

```sh
vandv admit status [--json]
vandv admit --memory <size> --limit <policy> [--timeout-ms <ms> | --timeout <dur>] -- <cmd...>
```

- `--memory <size>` accepts decimals with explicit unit `B`, `KB`, `MB`, `GB`, `TB`, `KiB`, `MiB`, `GiB`, or `TiB` (must be `> 0`).
- `--limit <policy>` names what enforces the memory bound (`<= 512` bytes, no control chars).
- `--timeout <dur>` accepts compound positive durations using `ms`, `s`, `m`, or `h` (up to `31,536,000,000` ms); `--timeout-ms <ms>` accepts a positive integer in milliseconds.
- `admit status --json` fields: `budget_bytes`, `physical_ram_bytes`, `reserve_bytes`, `default_timeout_ms`, `default_timeout`, `admitted_count`, `admitted_bytes`, `unreadable_claims`, `waiting_count`, `admitted[]`, `waiting[]`.

---

### `vandv gc`

Archive and reap clean, unlocked orphaned runs (non-destructive, uniform across `human_only_governance: true`, leaving `s.ledger`/`SM1`/FV telemetry unchanged) and reclaim expired terminal `run-<sha256>.lock` files and confined run artifacts under `gc.lock` (cold read-only `0`-file creation when `VANDV_HOME` is absent; never unlinks `branch-*`, `repo-*`, `gc.lock`, `migrate.lock`, or live/non-terminal run locks).

```sh
vandv gc [--retention-ms <ms>] [--repo <path>] [--remote <name>] [--json]
```

- Default `--retention-ms`: `604800000` (`7` days).
- Optional `--repo <path>` and `--remote <name>` (default `origin`; auto-detected from the enclosing Git repository when `--repo` is omitted): resolves repository context used both to verify source-branch absence locally and on the configured remote (failing closed when offline, unreachable, unconfigured, or outside a repository) and, for matching candidates with no internal worktree on disk when `$VANDV_HOME/repos/<repo-key>.git` is absent or fails archiving, as the fallback archive repository (`fallbackRepoDir?`) to write `refs/vandv/archive/<branch>/gc-<runKey>/<submittedHead>` via `Custody.ensureArchiveRef`. Passing an explicit empty, invalid, or non-repository `--repo <path>` fails closed with exit `1`, whereas bare `vandv gc` outside a Git repository (or when implicit CWD repository resolution fails) degrades offline (`repoContext = none`), skipping branch-deletion reaping fail-closed while still reaping unlocked, clean crashed `dead` runs at least `--retention-ms` old (without negative clock skew) and expired terminal locks/artifacts.
- Non-terminal orphan reaping runs only when `lock_state != held`, persisted and on-disk custody are strictly clean at `curHead == submittedHead` (never reaping dirty, moved, unreadable, stranded, or mid-push runs), and either (a) the run's source branch is verified absent locally and on the configured remote or (b) the run is crashed `dead` and at least `--retention-ms` old (failing closed on negative clock skew); under `repo.lock`, GC re-validates custody and cleanliness, archives `submittedHead` under `refs/vandv/archive/...` (required whenever a worktree exists on disk or custody is `pipelineOwned`), commits the journaled `.aborted` transition via `VandVCore.step` first, and removes any clean internal pipeline worktree only after the SQLite commit succeeds. Aborting active-branch parked, live-locked, or dirty/moved runs and all real Owner judgments remain strictly Fork 4 interactive TTY.
- JSON fields: `skipped_contended`, `cold_missing_home`, `scanned_keys`, `reaped_lock_files`, `reaped_artifacts`, `reaped_orphan_runs[{repo,run_id,branch,trigger,reason,archive_ref,worktree_removed}]`, `skipped_live_held`, `skipped_non_terminal`, `skipped_active_branch`, `skipped_unverifiable`, `skipped_dirty_or_moved`, `skipped_within_retention`, `skipped_unknown`, `skipped_unsafe`.

---

### `vandv migrate db` & `vandv migrate config`

One-shot deterministic migration from legacy v1 `no-mistakes` SQLite databases, `.no-mistakes.yaml` repository configs, and global `config.yaml` files. See [Migration Guide](../guides/migration-from-no-mistakes.md).

```sh
vandv migrate db --from <v1-db> [--dry-run] [--owner <actor>]... [--as-of-ms <ms>] [--json]
vandv migrate config --from <repo-or-file> [--write] [--json]
```

- `migrate db --json` fields: `ok`, `command`, `dry_run`, `parity_ok`, `idempotent_replay`, `source_path`, `source_sha256`, `destination_db_path`, `backup` (`null` or `{path,sha256,bytes,mode,wal_path,wal_sha256}`), `as_of_ms`, `repo_count`, `repos`, `dropped_yaml_config_blobs`, `source_counts`, `destination_counts`, `per_repo[]`.
- `migrate config --json` fields: `ok`, `command`, `source_path`, `target_path`, `source_was_canonical`, `written`, `already_canonical`, `policy_digest`, `renames[{from,to,detail}]`, `retired[{key,category,guidance}]`, `notes[{key,category,guidance}]`, `canonical_yaml`.
