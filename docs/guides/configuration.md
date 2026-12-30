# Configuration Guide

`vandv` splits configuration strictly along a trust boundary:

1. **Repository policy (`.vandv.yaml`):** Committed on the repository's **trusted default branch** (never loaded from the untrusted feature branch under check). Controls verification methodology, repo commands opt-in, path instructions, protected paths, auto-fix budgets, heavy-step memory bounds, PR options, and chronic-churn thresholds.
2. **Global operator config (`$VANDV_HOME/config.yaml`, default `~/.vandv/config.yaml`):** Local to the operator's machine (`0600` regular non-symlink file, `<= 1 MiB`). Configures agent harness selection, pinned model/effort, PR intent publication, machine memory reserve and default runtime timeouts, and GitHub draft PR preferences (all `7` top-level keys are runtime-wired; repository policy lives solely in trusted default-branch `.vandv.yaml`).

Both files use `vandv`'s strict zero-anchor YAML subset and fail closed on any unknown or retired key. For the complete key-by-key grammar, defaults, and closed enums, see [Configuration Reference](../reference/config.md).

## 1. Choosing a Repository Starting Point

Start from one of the two canonical templates tracked in `examples/`:

- **Proved Lean 4 repositories:** [`examples/vandv-lean-proved.yaml`](../../examples/vandv-lean-proved.yaml) (`verify.tests_as_evidence.policy: forbid`, `lint.covered_by_verify: true`, `pr.appendix: minimal`).
- **Test-backed repositories:** [`examples/vandv-test-backed.yaml`](../../examples/vandv-test-backed.yaml) (`verify.tests_as_evidence.policy: allow`, `commands.{prepare,verify,lint,format}`, optional `verify.no_surface_fast_path`).

Validate any `.vandv.yaml` locally without writing files:

```sh
vandv migrate config --from . --json
```

## 2. Trusted Policy & `allow_repo_commands`

Every policy read fetches the default branch commit and verifies via `git ls-tree` that `.vandv.yaml` (and `pr.template`, when configured) is a regular blob (`100644` or `100755`, rejecting symlinks and gitlinks) before reading bytes via `git cat-file`.

By default, **`allow_repo_commands` is `false`**. Even if `.vandv.yaml` defines `commands.prepare`, `commands.verify`, `commands.lint`, `commands.format`, or `verify.tests_as_evidence.list_command`, `vandv` strips them unless `allow_repo_commands: true` is explicitly set on the trusted default branch.

```yaml
allow_repo_commands: true
commands:
  prepare: make deps
  verify: make check
  lint: make lint
  format: make fmt
```

> **Security note (Fork 4 same-UID TCB):** Repository commands execute via `/bin/sh -c` with credentials (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`) scrubbed and `VANDV_REPO_COMMAND=1` set, but under your OS user UID without OS-level sandboxing. Enable `allow_repo_commands: true` only on repositories whose trusted default branch you control. See [SECURITY.md](../../SECURITY.md#out-of-scope-and-trusted-computing-base).

## 3. Methodology Neutrality: `verify.tests_as_evidence`

`vandv` stays neutral between formally proved and test-backed repositories:

- **`policy: allow`** *(default)*: Test suites and live executable checks serve as primary verification evidence (`pass` claims). `list_command` and `list_timeout_sec` are forbidden under `allow`.
- **`policy: forbid`**: Disallows test files as correctness evidence for proved targets (`machine-checked` claims). Optionally pair `list_command` (requires `allow_repo_commands: true` to execute; otherwise stripped by core) and positive `list_timeout_sec` to detect unexpected test files and refuse `go` / `no-surface` verdicts if any appear:

```yaml
verify:
  tests_as_evidence:
    policy: forbid
    list_command: git ls-files '*Test*.lean' '*Tests*.lean'
    list_timeout_sec: 30
```

## 4. `no_surface`, Fast Paths & `open_claims`

When a change has no live runtime verification surface (for example documentation-only edits):

- **`verify.no_surface: park`** *(default)* always parks clean `no-surface` verdicts as `cleanVerifyNoSurface` awaiting explicit Owner approval (`vandv respond --action approve`), which clears `.verify` from `pendingRecheck` (`O8`) without looping — even when `verify.no_surface_fast_path` qualifies.
- **`verify.no_surface: proceed`** advances clean `no-surface` verdicts automatically to `lint` (clean `no-surface` outcomes still execute `lint` even when `lint.covered_by_verify: true`).
- **`verify.no_surface_fast_path`** enables deterministic fast-path signaling for strictly enumerated path globs: when `mode: exhaustive-deterministic` and every observed changed path matches `allow_paths`, core passes `no_surface_fast_path_allowed: true` into the verify turn and enforces `require_reason: true` (parking fail-closed as `checkerProtocolViolation` if a `no-surface` verdict omits `claims`). It does **not** bypass `verify.no_surface: park`; pair it with `verify.no_surface: proceed` if you want clean `no-surface` runs on matching paths to continue automatically to `lint`:

```yaml
verify:
  no_surface: proceed # use "park" (default) to always require Owner approval
  no_surface_fast_path:
    mode: exhaustive-deterministic
    allow_paths:
      - README.md
      - docs/**
    require_reason: true
  open_claims: park
```

Rules enforced fail-closed by `VandVCore/Decoders.lean`:

- Under `mode: exhaustive-deterministic`, `allow_paths` must be non-empty (`<= 64` valid POSIX globs without `\`, `.`, or `..`) and `require_reason` must be boolean `true`.
- Under `mode: off`, neither `allow_paths` nor `require_reason` may be set.
- `verify.open_claims: park` parks whenever an untracked `open` verification claim lacks a verified `tracked_by` regular blob at `HEAD` (`allow` is the default).

## 5. Scoped Review Guidance, Ignore Patterns & Protected Paths

```yaml
ignore_patterns:
  - vendor/**
  - "*.generated.md"
protected_paths:
  - .github/workflows/**
  - .vandv.yaml
review:
  max_fix_rounds: 3
  path_instructions:
    - path: src/auth/**
      instructions: |
        Enforce fail-closed input decoding and zero ambient credential reads.
```

- **`ignore_patterns`:** Excludes matching files from required review coverage.
- **`protected_paths`:** Parks fail-closed on `protectedPathModified` if a rebase/merge, pass-1 auto-edit, in-gate repair, external fix, or author re-sweep (`vandv run` on a non-reserved `autoFixBudgetExhausted` / `boundedEffortExhausted` park, inspecting diffed paths from `parkedHead` to the new `HEAD` against `protected_paths`) modifies a matching path, requiring explicit Owner `approve-protected-path` resolution.
- **`review.path_instructions`:** Matches changed paths via portable POSIX globs (`**` as full segment, `*`, `?`, `[...]`) and injects targeted reviewer guidance.

## 6. Auto-Fix Budgets, Heavy Steps, CI & Chronic Churn

```yaml
lint:
  covered_by_verify: false
auto_fix:
  review: 0
  verify: 3
  lint: 3
  document: 3
heavy_steps:
  verify:
    memory: 8GiB
    limit: Lean 4 build, lint, and audit memory bound
    timeout: 15m
chronic_churn_threshold: 3
no_ci: false
disable_project_settings: false
rebase:
  strategy: rebase
pr:
  template: .github/pull_request_template.md
  base_branch: main
  publish_intent: true
  appendix: minimal
```

- **`auto_fix.*`:** Defaults are `review: 0`, `verify: 3`, `lint: 3`, `document: 3` (each capped at `20`; blocking forge CI always parks fail-closed as `forgeCIBlocking`). Review fixes stay `0` by default so architectural and intent flaws route to Owner judgment rather than silent rework loops.
- **`heavy_steps.<step>`:** Declares memory claims coordinated via `vandv admit`: `memory` requires an explicit unit such as `4GiB` or `512MiB` (bare numbers are refused); `limit` is a required non-empty policy string (`<= 512` bytes) recorded directly in `vandv admit` claims and waiters; optional `timeout` (`s`, `m`, or `h`, bounded `<= 31,536,000,000` ms) overrides `heavy_work.default_timeout` / `DriverConfig.repoCommandTimeoutMs` for that heavy step (explicit `verify.tests_as_evidence.list_timeout_sec` still takes precedence for `list_command`).
- **`chronic_churn_threshold`:** Minimum `2`, default `3`. Controls how many distinct occurrences past the Owner-acknowledged churn watermark trip a chronic-churn pause on a scoped `DefectSource`.
- **`no_ci`:** Default `false`. When `false`, an empty CI check list on the forge fails closed (`emptyChecksRefused`); set `no_ci: true` only on repositories with zero CI workflows.
- **`pr.publish_intent`:** Publishes ChangeSet intent into the PR body only when **both** global `intent.publish_intent` and repo `pr.publish_intent` are `true` (both default to `true`).

## 7. Global Operator Configuration (`~/.vandv/config.yaml`)

Create `$VANDV_HOME/config.yaml` (mode `0600`) to configure runtime-wired operator settings across repositories (`agent`, `agent_config.antigravity`, `agent_path_override.antigravity`, `agent_args_override.antigravity`, `intent.publish_intent`, `heavy_work`, and `providers.github.draft_pull_requests`):

```yaml
agent: antigravity
agent_config:
  antigravity:
    model: gemini-2.5-pro
    effort: high
agent_path_override:
  antigravity: /opt/bin/agy
agent_args_override:
  antigravity:
    - --sandbox=true
intent:
  publish_intent: true
heavy_work:
  memory_reserve: 16GiB
  default_timeout: 30m
providers:
  github:
    draft_pull_requests: false
```

Repository policy keys (`auto_fix`, `review`, `verify`, `rebase`) and retired `log_level` are rejected fail-closed in `~/.vandv/config.yaml` so repository verification rules remain single-authoritative in trusted default-branch `.vandv.yaml`. If upgrading a legacy global config file, run `vandv migrate config --from ~/.vandv/config.yaml --write --json` to strip retired keys cleanly while preserving mode `0600`.

If `~/.vandv/config.yaml` is absent, `vandv` uses built-in defaults (`agent: auto`, `intent.publish_intent: true`, `50%` physical RAM reserve for `vandv admit`, `30m` default timeout for `vandv admit` plus gate agent turns and repository commands, `draft_pull_requests: false`). When `heavy_work.default_timeout` is set (positive duration `<= 31,536,000,000` ms), `vandv` wires it into `vandv admit`, `repoCommandTimeoutMs` (unless overridden per step by `heavy_steps.<step>.timeout`), and `agentTimeoutMs`.

Next: see [Configuration Reference](../reference/config.md) for every field's exact constraints, or [Harnesses Guide](harnesses.md) to configure agent execution and neutralization.
