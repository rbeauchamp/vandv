# Agent Harnesses, Neutralization & Community Adapters

`vandv` is editor-neutral and harness-neutral. It ships with a built-in Antigravity (`agy`) harness adapter, a portable coding-agent workflow skill ([`skills/vandv/SKILL.md`](../../skills/vandv/SKILL.md)) usable by any agent harness driving `vandv`, and clean Lean 4 port records (`VandVShell.Agent.Harness` and `VandVShell.Host`) for community contributors implementing additional harnesses or code hosts.

## 1. Using `vandv` from Any Coding Agent

Any coding agent with shell access can operate `vandv` by reading [`skills/vandv/SKILL.md`](../../skills/vandv/SKILL.md) (continuously checked against the compiled binary by `make check-skill-drift`). `vandv` intentionally ships no root `plugin.json`.

- Coding agents can run `vandv run`, `vandv status --json`, `vandv logs --json`, `vandv stats --fv --json`, `vandv doctor --json`, `vandv admit`, and `vandv init`.
- When a run parks (`exit 10`) on a reserved Owner trigger, Fork 4 blocks coding-agent subprocesses from executing `vandv respond`, `vandv abort`, or `vandv eject-change` (interactive TTY + non-agent process-ancestry check). The agent must escalate to an interactive operator terminal rather than attempting to bypass TTY authentication.

## 2. Configuring the Built-In Antigravity (`agy`) Harness

Configure the inner gate checker/fixer harness globally in `$VANDV_HOME/config.yaml`:

```yaml
agent: antigravity # or "auto" (default)
agent_config:
  antigravity:
    model: gemini-2.5-pro
    effort: high
agent_path_override:
  antigravity: /opt/bin/agy
agent_args_override:
  antigravity:
    - --disable-slash-commands=true
    - --sandbox=true
```

### Model & Effort Pinning (Zero Silent Swaps)

- When `agent_config.antigravity.model` is set, `vandv` passes `--model <model>` and verifies that neither `agent_args_override` nor any `stream-json` wire event (`init`, `step_update`, `result`) reports a different model or omits the model field. Any mismatch fails closed with `modelSwapDetected`.
- When `agent_config.antigravity.effort` is set, `vandv` passes `--effort <effort>` and rejects any conflicting `--effort` flag in `agent_args_override` (`effortConflict`).

### Neutralized CLI Flag Allowlist

To prevent workspace-mounting or session-resumption escapes, `VandVShell/Agent.lean` validates every extra argument against a closed flag allowlist before calling `VandVCore.decodeAgentNeutralizationProbe`:

- **Value flags** (must take a non-empty value not starting with `-`): `--model`, `--effort`, `--print-timeout`, `-t`, `--log-file`, `--mode`.
- **Boolean flags** (standalone or `=true|false|1|0`): `--disable-slash-commands`, `--sandbox`.
- Any other flag (such as `--add-dir`, `--resume`, or positional arguments) causes neutralization to fail closed before spawning the subprocess.

`vandv` itself appends `--dangerously-skip-permissions`, `--print-timeout <sec>s` (unless already provided), optional `--json-schema <path>`, `--output-format stream-json`, and `--print <prompt>`. Structured JSON output is decoded strictly by `VandVCore` decoders with at most **one** schema-correction retry turn (including read-only `document` checking, SM1-grounded `rca` prompts powered by `projectSM1Standing`, and pre-publish PR narrative synthesis).

## 3. Hostile-Repository Neutralization (`disable_project_settings: true`)

Setting `disable_project_settings: true` on the trusted default branch `.vandv.yaml` guarantees that read-only checking agents (`review`, `document` — strictly read-only with `auto_edit_kind: null` and `modified_paths: []` — `verify`, `lint`, `rca`, and pre-publish PR narrative synthesis) never adopt instructions or hooks from the untrusted branch under check:

1. **Isolated `0700` empty temp `cwd`:** `vandv` allocates a unique `0700` empty directory under `TMPDIR` (or `/tmp`) strictly outside the target worktree.
2. **Ancestor-marker audit:** Before launch, `vandv` walks every strict ancestor directory using `O_NOFOLLOW` + `(dev, ino)` identity checks and refuses launch fail-closed if any of the `7` case-insensitive markers exist: `.git`, `AGENTS.md`, `GEMINI.md`, `.agents`, `.agent`, `_agents`, `_agent`. (Make sure `TMPDIR` does not sit inside a Git repository or workspace directory containing those files.)
3. **Explicit read-only prompt framing:** Target files are referenced by absolute path and `git -C <worktree>` commands; `vandv` never mounts the target repo as a workspace root and never mutates or shadows files inside the checkout.
4. **Post-turn immutability check:** `vandv` snapshots `HEAD`, symbolic ref, `git status --porcelain=v1 -uall --ignored=no`, staged/unstaged binary diffs, and confined untracked file digests before and after every read-only turn, failing closed on any modification.
5. **External fixer workflow:** Under `disable_project_settings: true`, in-gate mutating fixer turns are refused by core (`O10`) and park cleanly with `ParkingReason.externalFixRequired`. Apply and commit the fix inside the parked run's active gate worktree (`worktree_dir` reported by `vandv run --json`, under `$VANDV_HOME/worktrees/<repo-key>/`), leave that worktree clean with an advanced `HEAD`, and resume via:

```sh
vandv respond --branch current --action fix --external --reason "Applied requested boundary fix" --json
```

## 4. Implementing a Community `Harness` Adapter

To contribute a new coding-agent harness (for example Claude Code, Codex CLI, or OpenCode) while preserving `VandVCore` soundness:

1. **Read the normative contract:** Review [SPEC.md Section 9](../../SPEC.md#9-pluggable-harness-adapter-contract-vandvshellagentlean) and `VandVShell/Agent.lean`.
2. **Register configuration cleanly in `VandVCore/Decoders.lean`:**
   - Add the new constructor to `HarnessKind` and its nested config fields to `GlobalConfig` / `decodeGlobalConfigEntries`, keeping unknown keys fail-closed and preserving `VandVCore` purity (`Init`/`Std` only, `0` Lean comments).
3. **Implement `VandVShell.Agent.Harness` in `VandVShell/`:**
   - Implement `invokeReadOnly : ReadOnlyTurnRequest → IO (Except AgentError HarnessTurnResult)` and `invokeFixer : FixerTurnRequest → IO (Except AgentError HarnessTurnResult)`.
   - Validate extra CLI flags against a closed allowlist specific to your harness (rejecting workspace-mount and session-resume flags).
   - Call `VandVCore.decodeAgentNeutralizationProbe` with OS-verified ancestor probe facts before every spawn.
   - Use `Auth.scrubCurrentAgentEnv` (never pass ambient `GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`, `LD_*`, `DYLD_*`, or `GIT_*` overrides), `Posix.runPgid` with bounded timeouts/grace periods, and `WorktreeSnapshotProbe` before/after read-only turns.
   - Enforce pinned model/effort verification against your harness's wire output so silent model swaps fail closed.
4. **Wire selection in `VandVCLI/Context.lean` (`buildDriverConfig`)** and `VandVCLI/Doctor.lean` executable lookup.
5. **Add real multi-process integration tests in `tests/agent/`** covering positive execution, neutralization ancestor-marker refusal, `disable_project_settings` fixer refusal, model-swap detection, read-only tree mutation detection, credential env scrubbing, timeout PGID reaping, and schema-correction retry exhaustion.
6. **Run `make check`** (including `vandv-audit`, `regula`, `check-specification`, `check-comments`, `check-shell-boundaries`, and `test-agent`).

## 5. Implementing a Community `Host` Forge Adapter

`vandv` keeps forge logic behind the `VandVShell.Host` port (`VandVShell/Host.lean`, with GitHub implemented in `VandVShell/GitHub.lean`). To add another forge (such as GitLab, Forgejo, or Gitea):

1. **Read the normative contract:** Review [SPEC.md Section 10](../../SPEC.md#10-pluggable-host-forge-adapter-contract-vandvshellhostlean), `VandVShell/Host.lean`, and `VandVShell/GitHub.lean`.
2. **Reuse shared `Host` helpers:** Use `stampPrePushAttestationBody`, `writePrePushAttestation`, `verifyPrePushAttestation`, `reconcilePullRequest`, `awaitChecksPassed`, and `VandVCore.decodeForgeCIStatus` rather than re-implementing appendix parsing or CI semantics.
3. **Enforce outbound leak hygiene and env allowlisting:** Run outbound leak checks before `createPullRequest` / `updatePullRequest`, run forge CLI subprocesses with a closed environment allowlist and `Posix.runPgid` timeouts, and map errors accurately to `HostError.{unavailable, transient, permanent, timedOut}`.
4. **Wire host selection in `VandVCLI/Context.lean`** and add real integration tests in `tests/forge/` verifying pre-push attestation ordering, outbound leak refusal, empty-CI fail-closed vs `no_ci: true`, review-bot parking, and `headChanged` aborting.
