# Migrating from Legacy `no-mistakes` (v1) to `vandv`

`vandv` includes deterministic, fail-closed one-shot migration tooling for both legacy v1 `.no-mistakes.yaml` repository configs and v1 SQLite custody databases (`state.sqlite3`).

## What Changed Between v1 `no-mistakes` and `vandv`

| Area | Legacy v1 `no-mistakes` | `vandv` |
| :--- | :--- | :--- |
| **Runtime model** | Background daemon + IPC socket | **Zero resident daemon**; foreground synchronous execution |
| **CLI command tree** | Separate `axi` agent subcommands + human commands | **One unified headless CLI** emitting deterministic TOON by default and typed `--json` |
| **Gate completion** | `--wait` polling / multi-day PR CI babysitting | Exits `0` immediately at `checks-passed` (`--wait`, `daemon`, `update`, `tui`, `wizard`, `axi` rejected with exit `2`) |
| **Same-branch concurrency** | Supersession / overlapping cancel modes | Sole **`FailFast`** concurrency (exit `11` on lock or non-terminal run contention) |
| **Local state directory** | `NO_MISTAKES_HOME` (`~/.no-mistakes`) | **`VANDV_HOME`** (`~/.vandv`, mode `0700`/`0600`) |
| **Repository config** | `.no-mistakes.yaml` (`test.*` naming) | **`.vandv.yaml`** (`verify.*` naming; `allow_repo_commands: false` default) |
| **Raw `git push` hook** | Background detached trigger | **Stage-and-prompt** `hooks/pre-receive` (`vandv admit-push`) printing `Run 'vandv run'` |
| **Owner authentication** | Flag-driven responses | **Fork 4** interactive TTY + non-agent ancestry + credential scrubbing; **Fork 5a** strict non-self-certification on `eliminated-upstream` |

## Step 1: Migrate Repository Config (`.no-mistakes.yaml` -> `.vandv.yaml`)

Preview the canonical translation first without writing any file (`--from` accepts either a repository directory or a direct config file path):

```sh
vandv migrate config --from /path/to/repo
vandv migrate config --from /path/to/repo --json
```

When `--write` is omitted without `--json`, `vandv` prints migration guidance (renames, retired keys, and security notes) to stderr and the validated canonical `.vandv.yaml` to stdout. When ready, write `.vandv.yaml` atomically (`0644`):

```sh
vandv migrate config --from /path/to/repo --write --json
```

### Automatic Translations Performed

| Legacy v1 Key / Value | Canonical `.vandv.yaml` Target |
| :--- | :--- |
| `test.*` | `verify.*` |
| `commands.test` | `commands.verify` |
| `lint.covered_by_test` | `lint.covered_by_verify` |
| `auto_fix.test` | `auto_fix.verify` |
| `heavy_steps.test` | `heavy_steps.verify` |
| `{test,verify}.tests_as_evidence.list_timeout` | `verify.tests_as_evidence.list_timeout_sec` (converted to integer seconds) |
| `{test,verify}.open_claims: report` | `verify.open_claims: allow` |
| `pr.appendix: collapsed` | `pr.appendix: full` (non-weakening; change to `minimal` manually if desired) |
| String `allow_approve_over_failure` / `require_reason` | Canonical boolean |
| Compound Go durations in `heavy_steps.<step>.timeout` (for example `1h30m`) | Canonical seconds (for example `5400s`) |

### Retired Keys Removed with Guidance

`vandv migrate config` removes retired keys and records explicit guidance in `retired[]`:

- `build_outputs` and `*.tests_as_evidence.list_reads_build_outputs` -> move caching/setup into `commands.prepare`.
- `ci` and `ci.release_after_checks_pass` -> retired because zero-daemon `vandv` always exits at `checks-passed` (use `no_ci: true` only for 0-workflow repos).
- `daemon`, `daemon_*`, `ipc`, `ipc_*` (other unlisted `daemon*`/`ipc*` keys fail closed in `migrate config`), `update`, `jev`, `fv`, `commit`, `worktree`, `pr.title_format`, `auto_fix.ci` (blocking forge CI always parks fail-closed as `forgeCIBlocking`), `auto_fix.rebase`, `review.lenses`, `review.agent_timeout`, `{test,verify}.{prepare,base_attribution,evidence}`.
- Repo-level `agent` and `providers` -> move harness and GitHub draft PR settings to `~/.vandv/config.yaml`.

### Keys Refused Fail-Closed (Manual Review Required)

To guarantee migration never silently weakens enforcement, `vandv migrate config` **refuses** (exiting non-zero) on:

- `gates` and `auto_fix.gates` -> fold required custom gate commands into `commands.verify` or `commands.lint` and configure `auto_fix.verify` / `auto_fix.lint`.
- `review.path_instructions[].verify_fast_path` -> configure explicit `verify.no_surface_fast_path` (`mode: exhaustive-deterministic`, `allow_paths`, `require_reason: true`).
- Conflicting legacy and canonical keys present simultaneously (for example both `test` and `verify`, or both `commands.test` and `commands.verify`).
- Any unrecognized top-level or nested key.

> **Important `allow_repo_commands` check:** If your migrated `.vandv.yaml` contains `commands.*` without `allow_repo_commands: true`, `vandv migrate config` emits a note reminding you that `vandv` strips repo commands by default until `allow_repo_commands: true` is explicitly committed on the trusted default branch.

### Global Config (`~/.no-mistakes/config.yaml` -> `~/.vandv/config.yaml`)

Migrate an existing global `config.yaml` directly with `vandv migrate config` (preview first, then `--write` to update atomically with mode `0600`):

```sh
vandv migrate config --from "$HOME/.no-mistakes/config.yaml" --json
vandv migrate config --from "$HOME/.vandv/config.yaml" --write --json
```

Only the `7` runtime-wired global keys documented in [Configuration Reference](../reference/config.md#2-global-operator-config-vandv_homeconfigyaml) are accepted. During migration, `vandv migrate config` drops retired global keys (`log_level`, `auto_fix` including nested `auto_fix.test`, `review`, `verify`, `rebase`, `daemon`, `daemon_*`, `ipc`, `ipc_*`, `update`, `eval`, `quota_routing`, `acpx_path`, `acp_registry_overrides`, `forgejo_axi_path`, `forge_profiles`, `provider_plugins`, `gate_reconcile_interval`, `gate_reconcile_timeout`, `ci_timeout`, `ci` / `ci.*`, `build_outputs`, `jev`, `test`, `agent_config.antigravity.quota_provider`, and `intent.{enabled,threshold,slack_days,disabled_readers}`) with explicit guidance and fails closed on other unlisted keys (including other `daemon*`/`ipc*` keys such as `daemonize` or `ipc-socket`). At runtime, all of these retired keys, all `daemon*`/`ipc*` prefixes, and any other unlisted key are rejected fail-closed. Verify cleanly via `vandv doctor --json`.

## Step 2: Migrate v1 SQLite Custody Database (`vandv migrate db`)

`vandv migrate db` imports all `10` domain custody tables (`domain_changesets`, `domain_changes`, `domain_run_swept_changes`, `domain_change_defects`, `domain_change_defect_attributions`, `domain_two_part_closures`, `domain_standing_closures`, `domain_churn_watermarks`, `domain_gate_escapes`, `domain_gate_escape_changes`), drops legacy raw YAML config blobs (`dropped_yaml_config_blobs`), and enforces exact per-repo 10-table row-count parity plus rolling 7-day and 30-day per-Change FV telemetry parity.

### 1. Run Cold Read-Only Dry-Run First

`--dry-run` verifies source integrity, table counts, and 7d/30d FV parity without creating `VANDV_HOME` or mutating any file:

```sh
vandv migrate db \
  --from "$HOME/.no-mistakes/state.sqlite3" \
  --dry-run \
  --json
```

Inspect `parity_ok`, `repo_count`, `repos`, `source_counts`, `destination_counts`, `dropped_yaml_config_blobs`, and `per_repo[]`.

### 2. Run Live Import with Verified `0600` Pre-Migration Backup

Ensure no active `vandv` gate run or GC is holding locks on `VANDV_HOME` (live migration acquires `gc.lock`, `migrate.lock`, and existing `repo-*`/`branch-*`/`run-*` locks non-blockingly and exits `11` on contention):

```sh
vandv migrate db \
  --from "$HOME/.no-mistakes/state.sqlite3" \
  --owner owner-id \
  --json
```

Optional flags:

- `--owner <actor>` (repeatable): add repository owner actor IDs to imported ownership records.
- `--as-of-ms <epoch-ms>`: pin the evaluation timestamp for deterministic 7d/30d parity verification.

Safety guarantees on live import:

- On every live import, `vandv` creates an atomic byte-for-byte SHA-256-verified `0600` backup under `$VANDV_HOME/backups/` (backing up `$VANDV_HOME/state.sqlite3` and its non-empty `-wal` when the destination DB already exists, or backing up the source v1 DB and its non-empty `-wal` when initializing a new destination DB) before modifying the destination database.
- Legacy repository slug/URL variants in the source database are canonically grouped per `owner/repo` `RepoId` before parity verification.
- Re-running against the exact same source fingerprint is idempotent (`"idempotent_replay": true`).
- Any corrupt source row or post-commit parity mismatch aborts the transaction fail-closed without leaving partial state.

## Step 3: Commit `.vandv.yaml`, Re-Initialize Hooks & Cut Over

1. Commit `.vandv.yaml` on your repository's default branch (and retire `.no-mistakes.yaml` once all collaborators have switched to `vandv`).
2. Re-initialize the local bare worktree store and stage-and-prompt `gate` remote hook:

```sh
vandv init --repo . --remote gate --upstream origin --default-branch main --json
vandv doctor --repo . --json
vandv stats --fv --repo . --json
```

3. Update any external supervisors, watchdogs, or automation scripts from legacy `no-mistakes axi ...` TOON scraping to typed `vandv ... --json` commands using the command mapping table in [External Supervisor Integration](supervisor-integration.md#migration-mapping-from-legacy-no-mistakes-toon-probes).
