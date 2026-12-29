# Introduction to `vandv`

`vandv` is a local **Verification** and **Validation** gate that sits between private feature-branch work and shared repositories. It is designed for an individual software **owner** — a human developer or an explicitly authorized owner-coordinator — directing one or many coding agents.

## The Core Problem: Catching vs. Eliminating Mistakes

Most review tools and agent loops treat PR-time defects as isolated chores: find a bug, apply a patch, merge, and repeat the same fix next week. That turns the gate into a permanent crutch.

`vandv` enforces two disciplines from commit one:

1. **Verification (*built correctly*):** Independent checking against trusted repository policy, formal proofs or live verification evidence, documentation accuracy, and linting.
2. **Validation (*the right software is built*):** Every change enters with an explicit, non-vacuous owner intent, and the gate evaluates whether the diff actually satisfies that intent with primary evidence and zero untraceable cruft.

Whenever a confirmed defect appears — even on the first occurrence (`N = 1`), and including factual documentation or lint defects repaired automatically on pass 1 — `vandv` requires **Two-Part Closure** before landing:

- **Instance Closure:** Fix this defect in the branch (`fixed-before-landing`), or obtain explicit Owner approval for a `scoped-shipped-exception`.
- **Systemic Closure (bound to the defect's scoped Defect Source):**
  - **`eliminated-upstream`:** Land a permanent structural fix (deleted surface, unrepresentable type, intent/spec contract, formal proof, deterministic check, owned versioned contract, or fail-closed edge) — prose reminders and one-off patches never qualify.
  - **`deferred-within-bounds`:** Defer upstream elimination temporarily under a named Net-Benefit Bound (`guard-bloat`, `external-reality-limit`, `proportionality`, or `pending-cross-repo-landing` with a tracking reference).
  - **`owner-accepted-risk`:** Record an explicit, non-automated Owner decision with rationale to handle that scoped defect source manually.

Over time, eliminating defect sources upstream drives confirmed defects and rework per Change steadily toward zero.

## Clean-Set Immunity (Zero Ceremony Tax)

Strictness must never punish clean work. Under **Clean-Set Immunity**, a ChangeSet with zero confirmed defects (deterministic mechanical formatting normalization emits none) passes directly through the gate without essays, extra LLM loops, or blocks from unrelated historical repository debt or chronic churn.

## Key Concepts at a Glance

- **ChangeSet, Change & Owner Intent:** A **ChangeSet** is one gated batch targeting one repository (publishing zero or one pull request). An ordinary feature branch wraps implicitly as a single-Change ChangeSet; multi-Change batches (such as a merge train) carry caller-declared stable Change IDs (`--change <id>=<intent>`). Missing or vacuous intent is refused immediately at entry.
- **Six Reserved Owner Pauses (`exit 10`):** Unattended automation can certify clean `N = 1` fixes, but six triggers always park fail-closed for explicit interactive Owner resolution (`vandv respond`): `scoped-shipped-exception`, `owner-accepted-risk`, expired deferral, falsified elimination, reopened accepted risk, and chronic-churn breach.
- **Irreversible Escalation:** Once a deferral expires or an upstream elimination is falsified by recurrence on another Change, it cannot downgrade back to an active deferral. Cross-repo fixes hard-block landing until merged and pinned upstream unless an authorized Owner accepts the risk.
- **Zero Daemon, Foreground Execution & `FailFast`:** `vandv` runs zero background daemon or IPC server. `vandv run` executes in the foreground and exits `0` immediately at `checks-passed`. Independent branches run concurrently in isolated worktrees; overlapping runs on the **same** branch fail immediately with exit `11` (`FailFast`).
- **Hostile-Repo Isolation & Local Custody:** Policy (`.vandv.yaml`) loads strictly from trusted regular blobs on the default branch, never from the feature branch under check. Operational state and defect history live strictly locally under `VANDV_HOME` (`0700`/`0600` SQLite `3.55.0` WAL), never leaking as a public scoreboard.

## What `vandv` Is Not

`vandv` is not a hosted CI platform, a multi-agent orchestrator, a code host, or a team-governance bureaucracy. CI remains the shared outer gate, merge policy belongs to your forge, and branch splitting or multi-repo scheduling belongs to external workflows or supervisors.

## Where to Go Next

- **Install and verify the binary:** [Installation](installation.md)
- **Run your first gated branch in 5 minutes:** [Quick Start](quick-start.md)
- **Read the full Owner Contract & Core Invariants:** [INTENT.md](../../INTENT.md)
- **Inspect the formal Halpin ORM 2 schema and SM1/SM2 state machines:** [Conceptual Domain Model](../concepts/domain-model.md)
- **Audit the Lean 4 proofs, shell contracts, and Trusted Computing Base:** [SPEC.md](../../SPEC.md)
