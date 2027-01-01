# Step 4 Owner Confirmation & Attribution Record

## Honest Attribution Policy

A formal proof establishes that an implementation satisfies its formal specification; it never proves that the formal specification matches what the human owner meant. This repository operates under `rbeauchamp/lean-intent` `v0.9.0` opt-in confirmation mode (Git + ADR workflow, zero in-Lean `OwnersLog` declarations):

- `VandVSpecification.Explanations` records `restatement := .unconfirmed` and `settled := .unsettled` rather than synthesizing in-Lean owner-confirmation tokens.
- `specification/tools/check.lean` (`lake exe spec-check`) fails closed if any `LeanIntent.OwnersLog` declaration is ever introduced into `VandVSpecification`.
- Only genuine, dated human owner decisions recorded in [INTENT.md](../INTENT.md) and the accepted Phase 5 greenfield ADR (`#417`, `2026-12-22`) are attributed to the human owner below. Engineering choices below `INTENT.md` are labeled explicitly as *agent-decided* or *peer-converged*. No human quotes are fabricated, paraphrased as verbatim quotes, or re-dated.

## 1. Genuine Recorded Human Owner Decisions

### 2026-12-20 — Language, Verification Bar & Same-Branch Concurrency

Source: [INTENT.md](../INTENT.md) (*Sources* section) and Phase 1 CbC Core Architecture Audit.

1. **Sole production language (`100%` pure Lean 4):** Build production binaries (`VandVCore`, `VandVShell`, `VandVCLI`, `vandv`) strictly in pinned Lean 4 (`Init`/`Std`-only, never importing `Lean` or `Lake` into production targets), retiring non-Lean runtime stacks and cross-language conformance bridges.
2. **Non-Functional Requirements bar:** Enforce compact production binary footprint (`<= 10 MiB`), low CLI latency, strict zero-`sorry` / standard-three-axioms soundness (`[propext, Classical.choice, Quot.sound]`), zero Lean comments, durable local custody (`0o700`/`0o600`), bounded timeouts, and macOS `arm64` / Linux `x86_64` parity.
3. **Sole same-branch concurrency policy (`FailFast`):** Reject contending runs on the same active branch fail-closed (`DomainRejection.branchHasNonTerminalRun`); delete supersede/cancel concurrency modes.

### 2026-12-22 — Phase 5 Go/No-Go Architecture Decisions (`#417`, Forks 1–5a)

Source: [INTENT.md](../INTENT.md) (*Sources* section) and accepted ADR `#417` (*Greenfield Lean 4 Repository `rbeauchamp/vandv` vs. In-Place Migration*, accepted `2026-12-22`).

1. **Fork 1 — Greenfield pure Lean 4 repository & compositional decomposition:** Create a greenfield `100%` pure Lean 4 repository rather than migrating in place; keep the existing Go v1 gate frozen to gate v2 until self-hosting; decompose pure transition logic into smaller compositional functions before closing production `O1`–`O16` proofs.
2. **Fork 2 — Repository identity, license & visibility gate:** Name the repository `rbeauchamp/vandv` under the `MIT` license, starting `PRIVATE`; require a separate explicit human owner Go/No-Go sign-off before flipping visibility from `PRIVATE` to `PUBLIC`, publishing `v0.1.0`, or retiring/archiving the legacy v1 repository.
3. **Fork 3 — Zero resident daemon, exit-on-`checks-passed` & stage-and-prompt raw `git push`:** Delete any resident daemon and Unix IPC server outright; exit cleanly once foreground checks pass (`checks-passed`, zero multi-day PR babysitting); handle raw `git push` via stage-and-prompt with zero detached background processes.
4. **Fork 4 (`RT-06`) — Portable same-UID Owner-auth floor & documented residual TCB:** Enforce interactive TTY verification, non-agent process-ancestry checks, strict credential environment scrubbing (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`), and `allow_repo_commands: false` by default while documenting the residual same-UID Trusted Computing Base in [SECURITY.md](../SECURITY.md) (deferring OS sandboxing such as `sandbox-exec`/Landlock until untrusted-repository need is empirically demonstrated).
5. **Fork 5a (`RT-14`) — Strict non-self-certification of `Eliminated upstream`:** No role — not even a solo authoring `humanOwner` — may self-certify `Eliminated upstream` on code they authored or fixed (the human owner retains `Owner-accepted risk` and `Scoped shipped exception`).

### 2026-12-29 — Public Visibility Flip & Initial `v0.1.0` Launch Pre-Approval

Source: [INTENT.md](../INTENT.md) (*Sources* section).

1. **Public launch pre-approval:** Authorized flipping `rbeauchamp/vandv` from `PRIVATE` to `PUBLIC` and cutting the initial public `v0.1.0` release after dual independent `#27` pre-public audit sign-off (referencing the `#27` pre-public audit report in [docs/verification/pre-public-audit.md](../docs/verification/pre-public-audit.md)).

### 2026-12-31 — Non-Destructive Archive-Before-Reap Orphan Cleanup in `vandv gc` (`rbeauchamp/vandv#90`)

Source: [INTENT.md](../INTENT.md) (*Sources* section) and issue `rbeauchamp/vandv#90`, adopted and confirmed by the human owner on `2026-12-31`.

Provenance disclosure: Issue `rbeauchamp/vandv#90` was drafted with AI assistance after inspecting `INTENT.md`, `VandVCore/Step/Owner.lean`, `VandVShell/Auth.lean`, and `VandVShell/GC.lean`, and was adopted and confirmed by the human owner on `2026-12-31`. Because the issue wording originated after reading existing implementation files, the Step 1 / Step 3 code-blindness premise is explicitly weakened to that extent for `#90` and recorded honestly here and in [comparison-notes.md](comparison-notes.md).

1. **Preserve Fork 4 human-TTY strictly for real Owner judgments:** Waivers (`owner-accepted-risk`, `scoped-shipped-exception`), CI overrides, protected-path approvals, reopened risks, elimination certifications, and aborting any active-branch, live-locked, or dirty/unpreserved run (`curHead != submittedHead`) remain strictly Fork 4 interactive TTY.
2. **Single authoritative mechanism (`vandv gc`, zero new commands or parallel abort modes):** Extend `vandv gc` (with optional `--repo <path>` / `--remote <name>` or current-repository detection when checking branch existence, keeping bare `vandv gc` offline-safe and fast when outside a repository) to reap non-terminal runs only when every safety predicate holds: (1) `lock_state != held`, (2) custody is strictly `clean` with `curHead == submittedHead`, and (3) either (a) the run's source branch is verified absent both locally and on the configured remote (fail closed if offline, unreachable, or outside a repository) or (b) the run is crashed `dead` and older than `vandv gc`'s existing `--retention-ms` window.
3. **Archive-first and audit-preserving (`Never lose work` + `Anti-Goodhart`):** Before removing any internal pipeline worktree, archive `submittedHead` under `refs/vandv/archive/...`, append a journaled `.aborted("<reason>")` transition that leaves `s.ledger` (`SM1`, defects, watermarks, FV telemetry) `100%` unchanged, and report reaped orphan runs and skipped unverifiable/dirty/active-branch runs explicitly in `GCReceipt` JSON/TOON output.
4. **Uniform across `human_only_governance: true`:** Apply the exact same non-destructive orphan reaping to repositories configured with `human_only_governance: true`, because archiving commits and closing provably orphaned runs exercises zero Owner waiver or coordinator authority.

## 2. Choices Explicitly Recorded Below `INTENT.md` (Not Owner-Attributed)

The following engineering choices live below the Owner Contract in [INTENT.md](../INTENT.md) and are recorded honestly as *agent-decided* or *peer-converged* rather than human owner confirmations:

- **Blind-reading Case 80 (`OwnerAcceptedRisk` under chronic churn):** Active `OwnerAcceptedRisk` remains standing without auto-reopening on chronic-churn occurrence count alone until an explicit interactive owner invokes `OwnerDecision.reopenAcceptedRisk` (mechanized in `VandVSpecification.BlindComparison.blind_case80_owner_accepted_risk_stands_under_chronic_churn`).
- **Blind-reading Case 108 (Ejecting one partner of a 2-Change interaction defect):** Externally ejecting one Change of a multi-Change interaction defect splits the defect into a kept half for the remaining Change(s) and a fresh `-split` ejected record for the ejected Change so neither half drops closure duty (mechanized in `VandVSpecification.BlindComparison.blind_case108_ejection_splits_interaction_defect`).
- **Standalone CLI & storage engineering choices (`2026-12-25` peer-converged):** Standalone multi-harness CLI layout, `.vandv.yaml` and `VANDV_HOME`, zero-daemon `flock` heavy-step admission (`heavy_steps`), vendored SQLite WAL + minimal POSIX C shim + zero-anchor pure-Lean YAML subset parser, dropping legacy `test.*` aliases and `buildseed` from v2 core, and pluggable `Harness`/`Host` ports.
- **Isolated specification layout (`VandVSpecification`):** Defining cone-independent `kernelStepRecord` and `replaySnapshotRecord` deliverables over `VandVCore.{Types,Domain,Events}`, linking `O1`–`O18` closures (`impl_o1_*`..`impl_o18_*`) directly to `VandVCore.Proofs`, and targeting compiled IR execution reachability against both shipped `vandv` and `vandv-core-smoke` while exempting dev-only `vandv-audit` and integration test executables (see [README.md](README.md)).
- **`#90` orphan-GC Step 3/4 boundary resolutions (`2026-12-31`, *agent-decided*):** Strengthened `O18` to reject `WorktreeCustodyState.pushInProgress` fail-closed after the independent `75`-case blind reading (`Cases 28–29`) caught mid-push uncertainty; kept `strandedRecoverable`, `custodyReturned`, `none`, and `no_remote_configured` (under branch-deletion reaping) fail-closed; retained `>=` for `--retention-ms` eligibility (`nowMs >= lastActivityAtMs && nowMs - lastActivityAtMs >= retentionMs`, failing closed on negative clock skew) to match `vandv gc`'s existing terminal-lock retention semantics; required valid `refs/vandv/archive/...` whenever a worktree exists on disk or custody is `pipelineOwned` while permitting offline-safe reaping of `userOwned` runs with absent worktrees; zero `for the owner` open forks remain (see [comparison-notes.md](comparison-notes.md)).

## 3. Open Human Owner Gates

Per [INTENT.md](../INTENT.md) (*Open*):

- Whether additional first-party agent harnesses beyond the initial pluggable `Harness` adapter will be added in future releases.
