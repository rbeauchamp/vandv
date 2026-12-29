# Configuration & Domain Enum Reference

This reference documents the exact grammar and fail-closed validation rules implemented in `VandVCore/Yaml.lean`, `VandVCore/Decoders.lean`, `VandVCore/Types.lean`, and `VandVCore/Domain.lean`.

## Zero-Anchor YAML Subset Grammar (`VandVCore/Yaml.lean`)

Both `.vandv.yaml` and `$VANDV_HOME/config.yaml` are parsed by a pure, total Lean 4 YAML subset parser:

- **Supported syntax:** Block mappings (`key: value`), block sequences (`- item`), plain scalars, single-quoted and double-quoted strings, block literal/folded scalars (`|`, `|-`, `|+`, `>`, `>-`, `>+`), `null` / `~`, booleans (`true` / `false`), integers, and `#` comments. Top-level empty/null documents decode to defaults; any other non-mapping top-level value fails closed.
- **Rejected fail-closed:** Tab indentation, anchors (`&`), aliases (`*`), merge keys (`<<`), tags (`!`), unquoted flow collections (`{`, `}`, `[`, `]`), directives (`%`), explicit complex keys (`?`), multi-document streams (`---` / `...`), duplicate mapping keys, empty keys, invalid escapes or UTF-16 surrogates, unescaped `: ` or `- ` in plain scalars, and nesting exceeding parser depth limits.
- **Portable POSIX path globs (`ignore_patterns`, `protected_paths`, `review.path_instructions[].path`, `verify.no_surface_fast_path.allow_paths`):** Support `**` (must occupy an entire path segment), `*`, `?`, and `[...]` character classes. Reject empty patterns, empty path segments (`//`), control characters, backslashes (`\`), braces (`{`, `}`), and `.` / `..` segments. Patterns without `/` match the basename; patterns with `/` match the full repo-relative path.

---

## 1. Repository Policy Schema (`.vandv.yaml`)

Loaded exclusively from a verified regular blob (`100644`/`100755`) on the trusted default branch. All `15` allowed top-level keys and their nested keys are strictly allowlisted:

| Key | Type | Default | Constraints & Semantics |
| :--- | :--- | :--- | :--- |
| `allow_repo_commands` | `bool` | `false` | When `false`, all `commands.*` entries and `verify.tests_as_evidence.list_command` are stripped by core. Opt in (`true`) only on trusted repositories. |
| `disable_project_settings` | `bool` | `false` | When `true`, read-only agent checks run in an isolated `0700` empty temp `cwd` with ancestor-marker verification, and in-gate fixer turns park as `externalFixRequired`. |
| `no_ci` | `bool` | `false` | Set `true` only on repositories with zero CI workflows; otherwise an empty forge CI check list fails closed. |
| `ignore_patterns` | `list<string>` | `[]` | Valid POSIX globs excluded from required review file coverage. |
| `protected_paths` | `list<string>` | `[]` | Valid POSIX globs; modifications during rebase/merge, pass-1 auto-edit, in-gate repair, or external fix park for Owner `approve-protected-path`. |
| `commands.prepare` | `string?` | `null` | Setup command executed before checks (requires `allow_repo_commands: true`). |
| `commands.verify` | `string?` | `null` | Verification command executed in the `verify` step (requires `allow_repo_commands: true`). |
| `commands.lint` | `string?` | `null` | Lint command executed in the `lint` step (requires `allow_repo_commands: true`). |
| `commands.format` | `string?` | `null` | Deterministic mechanical formatter command (requires `allow_repo_commands: true`). |
| `review.max_fix_rounds` | `nat` | `3` | Must be `>= 1`. |
| `review.path_instructions` | `list<{path, instructions}>` | `[]` | Each entry requires non-empty valid POSIX glob `path` and non-empty `instructions` (newlines/tabs allowed). |
| `document.instructions` | `string?` | `null` | Non-empty repository-specific documentation guidance (newlines/tabs allowed). |
| `verify.instructions` | `string?` | `null` | Non-empty repository-specific verification guidance (newlines/tabs allowed). |
| `verify.max_fix_rounds` | `nat` | `3` | Must be `>= 1`. |
| `verify.no_surface` | `park \| proceed` | `park` | Behavior on a clean `no-surface` verdict: `park` always parks as `cleanVerifyNoSurface` (even when `no_surface_fast_path` qualifies); `proceed` advances automatically to `lint`. |
| `verify.no_surface_fast_path.mode` | `off \| exhaustive-deterministic` | `off` | When `exhaustive-deterministic` and all changed paths match `allow_paths`, sets `no_surface_fast_path_allowed: true` on the verify turn and enforces `require_reason: true` (parking as `checkerProtocolViolation` if `claims` is empty); does not bypass `verify.no_surface: park`. When `off`, `allow_paths` and `require_reason` are forbidden. |
| `verify.no_surface_fast_path.allow_paths` | `list<string>` | `[]` | Required non-empty (`1..64` valid POSIX globs) when `mode: exhaustive-deterministic`. |
| `verify.no_surface_fast_path.require_reason` | `bool` | `false` | Must be literal `true` when `mode: exhaustive-deterministic` (cannot be omitted or `false`). |
| `verify.open_claims` | `allow \| park` | `allow` | `park` parks whenever an `open` claim lacks a verified `tracked_by` regular blob at `HEAD`. |
| `verify.allow_approve_over_failure` | `bool` | `false` | Schema-validated boolean persisted in `TrustedPolicySnapshot` (reserved; does not currently alter Owner-step transitions). |
| `verify.tests_as_evidence.policy` | `allow \| forbid` | `allow` | Methodology neutrality switch (`forbid` disallows tests as correctness evidence). |
| `verify.tests_as_evidence.list_command` | `string?` | `null` | Only valid when `policy: forbid`; command enumerating forbidden test files (stripped by core unless `allow_repo_commands: true`). |
| `verify.tests_as_evidence.list_timeout_sec` | `nat?` | `null` | Only valid when `policy: forbid`; must be positive (`>= 1`). |
| `lint.covered_by_verify` | `bool` | `false` | When `true` alongside `allow_repo_commands: true` and `commands.verify` (with neither `commands.lint` nor `commands.format` set), a clean `verify` **`go`** verdict (`handleVerifyGo`) covers `lint` and skips a separate `lint` turn. Clean `no-surface` verify outcomes (under `verify.no_surface: proceed` or after `approveCleanNoSurface`) still execute `lint`. |
| `pr.template` | `string?` | `null` | Repo-relative path; must resolve to a verified regular blob on the trusted default branch. |
| `pr.base_branch` | `string?` | `null` | Optional override for new PR base branch (existing open PRs keep their live base branch). |
| `pr.publish_intent` | `bool` | `true` | Publishes intent into PR body when both repo `pr.publish_intent` and global `intent.publish_intent` are `true`. |
| `pr.appendix` | `full \| minimal` | `full` | PR managed appendix verbosity. |
| `rebase.strategy` | `rebase \| merge` | `rebase` | Strategy for syncing the feature branch against target base during the `rebase` step. |
| `auto_fix.review` | `nat` | `0` | Cap `0..20`. |
| `auto_fix.verify` | `nat` | `3` | Cap `0..20`. |
| `auto_fix.lint` | `nat` | `3` | Cap `0..20`. |
| `auto_fix.document` | `nat` | `3` | Cap `0..20`. |
| `auto_fix.ci` | `nat` | `3` | Cap `0..20` (schema-validated and persisted in `AutoFixBudgets`; reserved — blocking forge CI currently parks fail-closed as `forgeCIBlocking`). |
| `heavy_steps.<step>.memory` | `string` | *(required per step)* | Positive integer + unit (`KiB`, `MiB`, `GiB`, `TiB`, `KB`, `MB`, `GB`, `TB`); bare numbers forbidden. Step name `test` is forbidden (use `verify`). Wired into `vandv admit` memory claims. |
| `heavy_steps.<step>.limit` | `string` | *(required per step)* | Required non-empty description of what enforces the declared memory bound (validated fail-closed; runtime admission claim label uses `heavy_step:<step> (<estimatedMemMiB>MiB)`). |
| `heavy_steps.<step>.timeout` | `string?` | `null` | Optional positive integer + unit (`s`, `m`, or `h`), validated fail-closed only (runtime step command timeout uses `heavy_work.default_timeout` / `DriverConfig.repoCommandTimeoutMs`, or `verify.tests_as_evidence.list_timeout_sec` for `list_command`). |
| `chronic_churn_threshold` | `nat` | `3` | Must be `>= 2`. |

**Fail-closed retired v1 repository keys:** `test`, `commands.test`, `auto_fix.test`, `lint.covered_by_test`, `heavy_steps.test`, `build_outputs`, `daemon*`, `ipc*`, `ci`, `ci.release_after_checks_pass`, `jev`, and any unlisted key are rejected with actionable `vandv migrate config` errors.

---

## 2. Global Operator Config (`$VANDV_HOME/config.yaml`)

Optional regular non-symlink file (`0600`, `<= 1 MiB`) at `$VANDV_HOME/config.yaml` (default `~/.vandv/config.yaml`). Absent file loads built-in defaults. All `12` top-level keys are strictly allowlisted (`7` are wired into runtime behavior; `5` are schema-validated fail-closed and reserved, not yet overriding `.vandv.yaml` defaults or runtime log verbosity):

| Key | Type | Default | Runtime Status & Constraints |
| :--- | :--- | :--- | :--- |
| `agent` | `auto \| antigravity` | `auto` | **Runtime-wired:** Active inner-gate agent harness (`auto` and `antigravity` both select the built-in Antigravity adapter). |
| `agent_config.antigravity.model` | `string?` | `null` | **Runtime-wired:** Pinned model identifier; silent swaps or omitted model fail closed (`modelSwapDetected`). |
| `agent_config.antigravity.effort` | `string?` | `null` | **Runtime-wired:** Pinned reasoning effort; conflicting override flags fail closed (`effortConflict`). |
| `agent_path_override.antigravity` | `string?` | `null` | **Runtime-wired:** Explicit path or executable name overriding default `agy` lookup on `PATH` (used by gate runs and `vandv doctor`). |
| `agent_args_override.antigravity` | `list<string>` | `[]` | **Runtime-wired:** Extra CLI flags validated against the closed neutralization allowlist (see [Harnesses](../guides/harnesses.md#neutralized-cli-flag-allowlist)). |
| `intent.publish_intent` | `bool` | `true` | **Runtime-wired:** Global toggle for publishing owner intent into PR descriptions (requires repo `pr.publish_intent: true` too). |
| `heavy_work.memory_reserve` | `string?` | `50%` physical RAM | **Runtime-wired:** Positive integer + unit (`KiB`, `MiB`, `GiB`, `TiB`, `KB`, `MB`, `GB`, `TB`) setting the `vandv admit` memory reserve. |
| `heavy_work.default_timeout` | `string?` | `30m` | **Runtime-wired:** Positive integer + unit (`s`, `m`, or `h`), validated positive and `<= 31,536,000,000` ms (`365` days). Wired into `vandv admit` default timeout as well as gate `DriverConfig` `repoCommandTimeoutMs` and `agentTimeoutMs`. |
| `providers.github.draft_pull_requests` | `bool` | `false` | **Runtime-wired:** Create new GitHub PRs in draft state when `true`. |
| `log_level` | `debug \| info \| warn \| error` | `info` | **Schema-validated only (reserved):** Validated fail-closed on load; does not yet change runtime log verbosity. |
| `auto_fix.{review,verify,lint,document,ci}` | `nat` | `0, 3, 3, 3, 3` | **Schema-validated only (reserved):** Each capped at `20`; validated fail-closed on load, but does not yet override `.vandv.yaml` `auto_fix.*` defaults (configure `auto_fix.*` in `.vandv.yaml`). |
| `review.max_fix_rounds` | `nat` | `3` | **Schema-validated only (reserved):** Must be `>= 1`; validated fail-closed on load, but does not yet override `.vandv.yaml` `review.max_fix_rounds`. |
| `verify.max_fix_rounds` | `nat` | `3` | **Schema-validated only (reserved):** Must be `>= 1`; validated fail-closed on load, but does not yet override `.vandv.yaml` `verify.max_fix_rounds`. |
| `rebase.strategy` | `rebase \| merge` | `rebase` | **Schema-validated only (reserved):** Validated fail-closed on load, but does not yet override `.vandv.yaml` `rebase.strategy`. |

**Fail-closed retired v1 global keys:** `daemon*`, `ipc*`, `jev`, `ci`, `ci.release_after_checks_pass`, `test`, `auto_fix.test`, `build_outputs`, `update`, `eval`, `quota_routing`, `acpx_path`, `acp_registry_overrides`, `forgejo_axi_path`, `forge_profiles`, `provider_plugins`, `gate_reconcile_interval`, `gate_reconcile_timeout`, `ci_timeout`, `intent.{enabled,threshold,slack_days,disabled_readers}`, `agent_config.antigravity.quota_provider`, and any unlisted key.

---

## 3. Closed Domain Enumerations & Limits

### `DefectClass` (`13` Structural Families)

`overloaded-boolean-state`, `missing-exhaustiveness`, `vacuous-assertion`, `unvalidated-boundary-input`, `adhoc-multipass-scanner`, `mirror-oracle-test`, `missing-write-boundary-clear`, `uninhabited-fixture`, `concurrency-race`, `proof-hole-or-vacuous-spec`, `unsafe-or-type-escape`, `shell-or-command-injection`, `unpinned-or-trust-boundary-drift`.

### `KnownRuleId` (`16` Closed Rule Scopes)

`rule:go-vet`, `rule:staticcheck`, `rule:exhaustive`, `rule:lean-no-sorry`, `rule:lean-audit-purity`, `rule:lean-no-comments`, `rule:regula-standard-logical`, `rule:shellcheck`, `rule:hygiene-boundary`, `rule:trusted-config-boundary`, `rule:protected-path-boundary`, `rule:neutralization-boundary`, `rule:push-safety-boundary`, `rule:verify-claim-contract`, `rule:review-coverage-contract`, `rule:doc-factual-accuracy`.

**Forbidden synthetic scopes (`11`):** `verify/test-verdict`, `verify/test-command`, `verify/verify-verdict`, `verify/verify-command`, `verify/general`, `verify/verdict`, `review/general`, `test/verdict`, `test/command`, `general`, `unclassified`.

### `EliminationForm` (`7` Valid Structural Forms)

`deleted-surface`, `unrepresentable-type`, `intent-spec-contract`, `formal-proof`, `deterministic-check`, `owned-versioned-contract`, `fail-closed-edge`.

### `DeferralBound` (`4` Bounds)

`guard-bloat`, `external-reality-limit`, `proportionality`, `pending-cross-repo-landing` (requires non-placeholder `tracking_ref`).

### `SDLCStage` (`6` Stages) & Other Wire Enums

- **`SDLCStage`:** `intent`, `spec`, `design`, `code`, `check`, `instruction`.
- **`GateFinding` categories:** `confirmed-defect`, `refuted-false-positive`, `non-blocking-observation`, `infrastructure-flake`.
- **`Pass1AutoEditKind`:** `document-factual-defect` (emits confirmed defect), `lint-factual-defect` (emits confirmed defect), `deterministic-mechanical-format` (exempt; emits no confirmed defect).
- **`VerifyClaimStatus`:** `pass` (live), `fail` (live), `machine-checked`, `argued`, `assumed`, `open` (optional `tracked_by` verified regular blob at `HEAD`). `untested` is rejected to a correction turn.
- **`VerifyVerdict`:** `go` (requires `>= 1` primary-evidence claim: `pass`, `machine-checked`, or `argued`; forbids `fail` or confirmed defects), `no-go` (requires `>= 1` confirmed defect), `inconclusive`, `no-surface` (forbids live `pass`/`fail` or confirmed defects).

### Core & Shell Bounds and Constants

Core domain limits live in `VandVCore/{Types,Events}.lean`; driver, forge-polling, store, GC, and admission defaults live in `VandVShell/{Driver/Types,Host,Store,GC,Admit}.lean`:

| Constant | Value |
| :--- | :--- |
| `currentSchemaVersion` | `2` |
| `maxIdentifierBytes` | `256` |
| `maxDefectScopeBytes` | `128` |
| `maxTrackingRefBytes` | `512` |
| `maxOwnerIntentBytes` | `65536` (`64 KiB`) |
| `maxRationaleBytes` | `16384` (`16 KiB`) |
| `defaultChronicChurnThreshold` | `3` (minimum `2`) |
| `defaultMaxReconcileAttempts` | `3` |
| `defaultMaxStepResumeAttempts` | `3` |
| `defaultMaxEmptyCIPollAttempts` | `4` (transient empty-check grace before fail-closed `forgeCIBlocking` when `no_ci: false`) |
| `defaultMaxCIPollAttempts` | `240` |
| `ciPollIntervalMs` (`DriverConfig`) | `15000` (`15` seconds; `Host.CIPollConfig` default `5000` ms / `600000` ms timeout) |
| `maxDriverSteps` (`DriverConfig`) | `512` |
| `defaultSnapshotInterval` | `16` events (retaining `4` snapshots per repo) |
| `defaultRetentionMs` (`vandv gc`) | `604800000` (`7` days) |
| `defaultAdmitTimeoutMs` (`vandv admit` / `DriverConfig`) | `1800000` (`30` minutes; maximum `maxDurationMs = 31536000000` ms) |
