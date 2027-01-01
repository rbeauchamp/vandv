# External Supervisor Integration Guide

This guide defines the machine-readable CLI contracts for external supervisors, watchdogs, and multi-repository orchestrators integrating with `vandv`. All contracts below are continuously verified against the compiled `vandv` binary under both normal and hostile (`>= 92`-byte git-parented) `TMPDIR` by `make test-supervisor` ([tests/supervisor/run-supervisor-tests.sh](../../tests/supervisor/run-supervisor-tests.sh)).

## Environment Variables & Binary Discovery

- **`VANDV_HOME`** *(read by `vandv`; default `$HOME/.vandv`):* Owner-only (`0700`) state directory holding `state.sqlite3`, `locks/`, `admission/`, `artifacts/`, `repos/`, `worktrees/`, `gates/`, `backups/`, and `config.yaml`. Must be a non-empty local-filesystem path without `.` or `..` segments and never `/`.
- **`VANDV_BIN`** *(recommended supervisor override convention):* Optional absolute path to the compiled `vandv` executable used by wrapper scripts, capability probes, and `make test-supervisor` / `scripts/check-skill-drift.sh` before falling back to `command -v vandv` or `${PREFIX:-$HOME/.local}/bin/vandv`.
- **Nested-gate markers (`VANDV_AGENT_TURN`, `VANDV_REPO_COMMAND`, `NO_MISTAKES_GATE`):** Reserved for inner gate turns and repository commands. External top-level supervisors should not export these markers when invoking `vandv`; inner gate agents must never unset or spoof them.

## Cold Read-Only & Latency Guarantees

- **Zero side effects when cold:** `vandv --version`, `vandv --help`, `vandv capabilities --json`, `vandv status --json`, `vandv status --all --json`, `vandv logs --json`, `vandv stats --fv --json`, `vandv doctor --json`, `vandv admit --help`, `vandv admit status --json`, and cold `vandv gc --json` never create `VANDV_HOME` or any file under it when `VANDV_HOME` is absent, and remain safe under hostile (`>= 92`-byte git-parented) `TMPDIR`.
- **`O_RDONLY` probe-before-read locking:** `vandv status --json` and `vandv status --all --json` open lock files read-only (`O_RDONLY | O_NOFOLLOW`) and probe `flock(LOCK_SH | LOCK_NB)` before reading SQLite WAL status, performing a bounded `ENOENT`-to-`working` TOCTOU re-probe (`reprobed: true`) if a run lock file appears concurrently. They never create, touch, or unlink lock files.
- **Warm latency bar (`< 50 ms`):** Warm `vandv status --json` and `vandv status --all --json` median latency is enforced strictly `< 50 ms` across `>= 11` invocations (both cold-idle and populated live states) so external watchdogs can poll without maintaining a persistent daemon or IPC socket.

## Exit Codes & JSON Error Envelope

Unified inspection and control commands emit deterministic TOON by default and typed JSON with `--json` (`vandv admit -- <cmd...>` forwards wrapped-command stdout/stderr directly (stdin is bound to /dev/null) and rejects `--json`; preview `vandv migrate config` without `--write` or `--json` prints canonical YAML). When `--json` is supplied before `--`, failures emit a single JSON error envelope on stdout alongside the exit code:

```json
{"ok":false,"exit_code":11,"error":"branch 'feat/example' is currently locked by an active gate run"}
```

| Exit Code | Symbolic Name | Meaning for Supervisors |
| :--- | :--- | :--- |
| `0` | `ok` | Command succeeded or gate reached `outcome: "checks-passed"` (exits immediately; zero background PR polling). |
| `1` | `failed` | Execution, verification, Fork 4 auth, Git custody, SQLite/lock, or config error. |
| `2` | `usage` | Invalid subcommand, missing required flag, retired v1 flag/command (`--wait`, `axi`, `daemon`, `update`, `tui`, `wizard`, `help`), or malformed argument. |
| `10` | `parked` | Gate run parked fail-closed awaiting explicit authorized Owner resolution via `vandv respond` (inspect `parking_reasons`). |
| `11` | `contention` | `FailFast` same-branch lock contention, an existing non-terminal (`working`, `parked`, or `dead`) run on the branch, or live `vandv migrate db` lock contention; inspect `vandv status --json` instead of retrying blindly. |
| `124` | `admit` timed out | `vandv admit -- <cmd...>` wait or command execution exceeded `--timeout` / `--timeout-ms`. |
| `125` | `admit` refused | `vandv admit -- <cmd...>` rejected invalid runtime settings, a claim exceeding machine memory budget, a runtime admission/POSIX refusal, or an unrecognized `-1` wait status (all `admit` CLI parse/syntax errors, including `--memory`, `--limit`, and `--timeout`/`--timeout-ms`, exit `2`). |
| `126` | `admit` cannot run | Wrapped command under `vandv admit -- <cmd...>` exists but is not executable. |
| `127` | `admit` not found | Wrapped command under `vandv admit -- <cmd...>` was not found on `PATH`. |

When `vandv admit -- <cmd...>` executes the wrapped command without timing out, it returns the wrapped command's exact exit code on normal exit or `128 + signal` on signal termination (for example `143` on `SIGTERM`, `137` on `SIGKILL`).

## Machine-Readable JSON Schemas

### 1. Capability Discovery (`vandv capabilities --json`)

Run once at supervisor startup to confirm `vandv` runtime semantics and exit codes without touching `VANDV_HOME`:

```json
{
  "tool": "vandv",
  "version": "0.1.0",
  "schema_version": 2,
  "no_daemon": true,
  "concurrency_mode": "fail-fast",
  "stage_and_prompt_hook": true,
  "formats": ["toon", "json"],
  "exit_codes": {
    "ok": 0,
    "failed": 1,
    "usage": 2,
    "parked": 10,
    "contention": 11
  },
  "commands": [
    "init",
    "admit-push",
    "run",
    "respond",
    "status",
    "logs",
    "sync",
    "abort",
    "eject-change",
    "gate-escape",
    "stats",
    "doctor",
    "admit",
    "gc",
    "migrate",
    "capabilities"
  ]
}
```

### 2. Watchdog Liveness Probe (`vandv status [--repo <path>] [--branch <b|current> | --run <id>] --json`)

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
    "branch": "feat/example",
    "changeset_id": "cs-feature-01",
    "status": "idle|working|parked|dead|terminal",
    "liveness": "idle|working|parked|dead|terminal",
    "parked": false,
    "awaiting_agent": true,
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

Supervisor decision rules on `status --json`:

- **`ownership` (`null` or `{"owners": [...], "human_only_governance": bool}`):** Read cold read-only (`O_RDONLY`, `0` files created when cold, fails closed if persisted ownership metadata is corrupt). `null` when `VANDV_HOME` or persisted repository state is absent; populated once repository state exists so supervisors and operators can inspect persisted `owners` and `human_only_governance` (omit both `--owner` and `--human-only` on initialized repositories to adopt persisted ownership in both `false` and `true` governance modes — explicit `--owner` must match the full persisted `owners` list in order and `--human-only` fails closed whenever `human_only_governance` is `false` — and pass `--actor <persisted-owner> --principal human-owner` for interactive `vandv respond`/`vandv abort`/`vandv eject-change`).
- **`idle` (`has_gate: false`, `lock_state: "missing"`):** No run recorded for the repository/branch (including when `VANDV_HOME` is absent). Safe to launch `vandv run`.
- **`working` (`lock_state: "held"`):** Active foreground writer holds the kernel `flock` lease. Monitor `active_steps[0].active_seconds`, `round_active_seconds`, and `last_activity` when `active_steps` is non-empty (plus `awaiting_effect_key` and `awaiting_agent` during effect, RCA, or CI phases); never launch an overlapping same-branch run or mutate the worktree.
- **`parked` (`parked: true`):** Run paused fail-closed. When the incumbent run is parked on `ParkedResumeTarget.resumeTwoPartClosure` with strictly non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody), a local author fix advancing `HEAD` past `parkedHead`, initial `submittedHead`, and prior `resweepSubmittedHeads` followed by `vandv run` re-sweeps the incumbent run in place without Fork 4 PTY intervention (actor-certifier conflicts fail closed with exit `1`); for non-`resumeTwoPartClosure` `boundedEffortExhausted` parks (such as worktree/rebase/repair reconcile-limit or interrupted-sweep-step pauses), reserved triggers, or unchanged/reused heads, `vandv run` fails closed with exit `11` and the run must be surfaced to the Owner or authorized coordinator for explicit `vandv respond` over an interactive TTY per Fork 4.
- **`dead` (`lock_state: "unlocked"` or `"missing"` while persisted run was `working`):** Foreground writer terminated abnormally (for example `SIGKILL`). Recover explicitly via `vandv respond --run <id> --action retry` or cancel via `vandv abort --run <id> --reason "..."`; if provably orphaned (unlocked, strictly clean at `curHead == submittedHead`, and either its source branch is verified absent locally and on the configured remote or it is at least `--retention-ms` old without negative clock skew), `vandv gc --json` archives `submittedHead` under `refs/vandv/archive/...`, commits `.aborted` (leaving `s.ledger`/`SM1`/FV telemetry unchanged), and removes any clean internal pipeline worktree only after the SQLite commit succeeds (uniform across `human_only_governance: true`, without requiring Fork 4 TTY).
- **`terminal` (`active_steps: []`):** Run finished (`clean-pass` or `passed-with-closure` — both reported as `outcome: "checks-passed"` by `vandv run`/`vandv respond` — or `aborted`). Reclaim old terminal lock/artifact files (and archive-before-reap provably orphaned runs) periodically via `vandv gc --json`.

#### Non-Terminal Run Enumeration (`vandv status --all [--repo <path>] [--remote <name>] --json`)

List every non-terminal run (`working`, `parked`, and `flock`-probed crashed `dead` runs; terminal runs excluded) for the target repository (when `--repo` is supplied or invoked inside a Git repository) or across all repositories in `VANDV_HOME` (when `--repo` is omitted outside a Git repository). Combining `--all` with `--branch` or `--run` exits `2`.

```json
{
  "repo": null,
  "cold_missing_home": false,
  "runs": [
    {
      "repo": "owner/repo",
      "run_id": "run-feature-01",
      "branch": "feat/example",
      "changeset_id": "cs-feature-01",
      "status": "working|parked|dead",
      "liveness": "working|parked|dead",
      "parked": false,
      "awaiting_agent": false,
      "has_gate": true,
      "lock_state": "missing|held|unlocked",
      "reprobed": false,
      "active_steps": [],
      "pending_recheck": [],
      "open_defect_count": 0,
      "passed_with_override": false,
      "awaiting_effect_key": null,
      "parking_reasons": [],
      "ownership": {
        "owners": ["owner-id"],
        "human_only_governance": false
      }
    }
  ]
}
```

- When `VANDV_HOME` is absent, `status --all --json` exits `0` with `cold_missing_home: true`, `runs: []`, and `0` files created; when `state.sqlite3` is absent or all runs are terminal, it exits `0` with `cold_missing_home: false` and `runs: []`.
- Each entry's `ownership` object matches single-run `vandv status --json` (`null` or `{"owners": [...], "human_only_governance": bool}`), failing closed on corrupt persisted snapshots.

### 3. Per-Change FV Telemetry (`vandv stats --fv [--repo <path>] [--remote <name>] --json`)

Returns lifetime aggregates plus rolling 7-day and 30-day per-Change Verification/Validation metrics (zeroed cleanly when cold):

```json
{
  "lifetime": {
    "repo": "owner/repo",
    "total_passed_changesets": 0,
    "pass1_clean_changesets": 0,
    "total_changes_observed": 0,
    "total_confirmed_defects_observed": 0,
    "total_fix_rework_rounds": 0,
    "total_refuted_false_positives": 0,
    "total_non_blocking_observations": 0,
    "false_positive_rule_targets": [],
    "standing_eliminated_count": 0,
    "standing_deferred_active_count": 0,
    "standing_deferred_expired_count": 0,
    "standing_falsified_count": 0,
    "standing_accepted_risk_count": 0,
    "gate_escape_count": 0,
    "confirmed_defects_per_1000_changes": 0,
    "fix_rework_per_1000_changes": 0,
    "gate_escapes_per_1000_changes": 0
  },
  "window_7d": {
    "window_days": 7,
    "changes_entered": 0,
    "confirmed_defects_observed": 0,
    "fix_rework_rounds": 0,
    "gate_escapes": 0,
    "confirmed_defects_per_1000_changes": 0,
    "fix_rework_per_1000_changes": 0,
    "gate_escapes_per_1000_changes": 0
  },
  "window_30d": {
    "window_days": 30,
    "changes_entered": 0,
    "confirmed_defects_observed": 0,
    "fix_rework_rounds": 0,
    "gate_escapes": 0,
    "confirmed_defects_per_1000_changes": 0,
    "fix_rework_per_1000_changes": 0,
    "gate_escapes_per_1000_changes": 0
  }
}
```

### 4. Heavy-Step Admission (`vandv admit --help` & `vandv admit status --json`)

Inspect machine memory budget, reserve, active claims, and FIFO waiters without creating `VANDV_HOME`:

```json
{
  "budget_bytes": 68719476736,
  "physical_ram_bytes": 137438953472,
  "reserve_bytes": 68719476736,
  "default_timeout_ms": 1800000,
  "default_timeout": "30m",
  "admitted_count": 0,
  "admitted_bytes": 0,
  "unreadable_claims": 0,
  "waiting_count": 0,
  "admitted": [],
  "waiting": []
}
```

Each object in `admitted[]` carries `name`, `memory_bytes`, `limit`, `timeout_ms`, `owner`, `worktree`, `pid`, `created_at_ms`, and `readable`; each object in `waiting[]` carries those same fields plus `queue_pos`. Wrap heavy build/test steps with `vandv admit --memory <size> --limit <policy> [--timeout <dur> | --timeout-ms <ms>] -- <cmd...>`.

## Migration Mapping from Legacy `no-mistakes` TOON Probes

External supervisors migrating from v1 `no-mistakes` should switch from scraping TOON text to parsing typed `vandv --json` payloads:

| Legacy v1 `no-mistakes` Probe / Action | Canonical `vandv` Equivalent | Key Behavioral Difference |
| :--- | :--- | :--- |
| `no-mistakes daemon status` | `vandv capabilities --json` | Zero resident daemon (`no_daemon: true`); verify binary capabilities and `vandv doctor --json` instead of checking a socket. |
| `no-mistakes axi status` (TOON scraping) | `vandv status --repo <path> --branch <b\|current> --json` | Typed JSON via `O_RDONLY` `flock` probe (`< 50 ms`, `0` files created cold) distinguishing `idle`, `working`, `parked`, `dead`, and `terminal`. |
| `no-mistakes axi run ...` | `vandv run --intent ... --repo <path> --json` | Synchronous foreground execution; exits `0` immediately at `checks-passed`, `10` on `parked`, `11` on `FailFast` contention (no `--wait` or background CI babysitting). |
| `no-mistakes axi respond ...` | `vandv respond --run <id> ... --json` | Enforces Fork 4 interactive TTY + non-agent ancestry check and Fork 5a non-self-certification on `eliminated-upstream`. |
| `no-mistakes axi sync ...` | `vandv sync --recover\|--keep-local\|--adopt-published --json` | Mutually exclusive custody recovery modes archiving commits under `refs/vandv/archive/...` before ref updates. |
| `no-mistakes axi logs` | `vandv logs --run <id> --repo <path> --json` | Cold read-only JSON journal summary, actionable defect/parking details (`status`, `parked`, `parking_reasons`, `defects`, entry `detail`), and secret-redacted confined step artifact logs. |
| `no-mistakes stats --fv` | `vandv stats --fv --repo <path> --json` | Cold read-only JSON exposing `lifetime`, `window_7d`, and `window_30d` per-Change FV telemetry. |
| `no-mistakes admit status` / `admit -- ...` | `vandv admit status --json` / `vandv admit --memory <size> --limit <policy> -- <cmd...>` | Standalone zero-daemon `flock` admission under `VANDV_HOME/admission` with `0` side effects on cold `status` and `--help`. |
| `NO_MISTAKES_HOME` (legacy v1 state dir) | `VANDV_HOME` (`$HOME/.vandv`) | One-shot custody import via `vandv migrate db --from <v1-db> --dry-run --json` then live import; one-shot config translation via `vandv migrate config --from <repo> --write --json`. |
