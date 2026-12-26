# Step 3 Independent Blind Formalization Comparison Notes

This document records how the independent 136-case blind reading over verbatim `INTENT.md` and `docs/concepts/domain-model.md` is mechanized inside `VandVSpecification.BlindComparison` and checked by `lake exe spec-check` under `LeanIntent.BlindComparison.cases`.

## 1. Provenance & Three-Path Isolation Summary

The independent blind formalization was conducted prior to `rbeauchamp/vandv` creation (Phase 4 of the formal-core program, documented in the companion blind-formalization report):

- **Source input:** Verbatim `INTENT.md` and `docs/concepts/domain-model.md` (`460` lines, `56,596` bytes) staged into a clean temporary directory outside all repositories. Zero Lean core files, proof files, design records, `AGENTS.md`, or runtime code were supplied.
- **Output:** `136` self-contained concrete domain cases (`120` definitive verdicts, `16` `"the words do not settle this"` cases across `15` topics) plus inferred requirement inventory.
- **Three-path isolation status (honestly labelled):**
  1. **Files on machine (Path 1):** Closed via OS read-restriction profile (`sandbox-exec`) + workspace `PreToolUse` guard with positive and negative canaries; external audit log recorded strictly `2` calls total, both `read_file` on the staged verbatim source document.
  2. **Published copies (Path 2):** Partially reachable caveat honestly noted: the source repository was `PRIVATE`, with earlier unproved core signatures pushed prior to the reading while local proof modules remained unpublished; zero MCP servers, connected apps, or external account stores were exposed.
  3. **Provider-side tools (Path 3):** `0` MCP servers, `0` user rules, shell execution denied, and built-in web search explicitly denied and audited by the `PreToolUse` guard hook (never invoked), under the standard trusted assumption that the provider performs no unreported cross-session retrieval.
- **Contradictions found:** `0` `"against the intent"` contradictions between the `136` blind cases and the pure Lean 4 core (`VandVCore`).

## 2. Mechanized Case-Verdict Theorems (`VandVSpecification/BlindComparison.lean`)

Rather than fabricating a synthetic second blind `IntentRecord`, `VandVSpecification` uses `LeanIntent.BlindComparison.cases` honestly to register `21` kernel-checked Lean 4 theorems mechanizing the key concrete and universal verdicts from the 136-case reading (`18` on `kernelStepRecord` and `3` on `replaySnapshotRecord`), all audited by `spec-check` to depend strictly on `[propext, Classical.choice, Quot.sound]`:

| Blind Case(s) / Reference | Mechanized Theorem (`VandVSpecification.BlindComparison`) | Disposition / Attribution |
| :--- | :--- | :--- |
| Cases 1–8 (Default-branch guard) | `blind_case01_default_branch_rejected` | Aligned with `INTENT.md` (`BranchRef.notDefault`) |
| Cases 9–14 (Non-vacuous intent) | `blind_case09_vacuous_intent_rejected` | Aligned with `INTENT.md` (`NonVacuousIntent.valid`) |
| Cases 25–26 (`allow_repo_commands`, Fork 4) | `blind_case25_allow_repo_commands_false_strips_commands` | **Owner-confirmed (`2026-12-22`, `RT-06`)** |
| Case 30 (`#420`, `O8` no-surface clear) | `blind_case30_420_no_surface_approval_clears_verify` | Agent-decided (`verify.no_surface` defaults to `park`) |
| Case 32 (`#409`, `O7` verify no-go isolation) | `blind_case32_409_verify_nogo_zero_findings_isolates_sm1` | Aligned with `INTENT.md` |
| Cases 43–56 (`O15` no premature SM1 mutation) | `blind_case43_no_premature_sm1_mutation` | Aligned with `INTENT.md` |
| Cases 57–74 (`#408`, `O6` same-Change sibling vs expiry) | `blind_case57_408_same_change_sibling_vs_distinct_expiry` | Aligned with `INTENT.md` |
| Cases 58–60 (`O16` multi-Change batch recurrence) | `blind_case60_multi_change_batch_recurrence` | Aligned with `INTENT.md` |
| Case 64 (Non-owner `DeferredActive -> EliminatedUpstream`) | `blind_case64_non_owner_deferred_to_eliminated` | Aligned with `INTENT.md` (inferred blind match) |
| Case 76 (`O4`/`O5`, irreversible expiry/falsified/reopened) | `blind_case76_irreversible_expiry_falsified_and_reopened` | Aligned with `INTENT.md` (inferred blind match) |
| **Case 80** (`OwnerAcceptedRisk` under chronic churn) | `blind_case80_owner_accepted_risk_stands_under_chronic_churn` | *Agent-decided* (remains standing until explicit `reopenAcceptedRisk`) |
| Cases 83–94 (`O2` no unattended owner authority) | `blind_case83_unattended_owner_rejected` | Aligned with `INTENT.md` |
| **Case 95** (Fork 5a / `RT-14`, solo `humanOwner` non-self-cert) | `blind_case95_fork5a_solo_human_owner_cannot_self_certify_elimination` | **Owner-confirmed (`2026-12-22`, strict)** |
| Case 100 (`O11` Clean-Set Immunity) | `blind_case100_clean_set_immunity` | Aligned with `INTENT.md` |
| **Case 108** (`RT-13`, 2-Change interaction defect split) | `blind_case108_ejection_splits_interaction_defect` | *Agent-decided* (fail-closed split into kept + `-split` ejected halves) |
| Cases 113 & 118 (`O14` archive ref & pre-push attestation) | `blind_case113_118_custody_and_prepush_attestation_safety` | Aligned with `INTENT.md` |
| Case 120 (`FailFast` same-branch contention) | `blind_case120_failfast_same_branch_contention` | **Owner-confirmed (`2026-12-20`)** |
| Case 126 (`O9` idempotent effect settlement) | `blind_case126_idempotent_effect_settlement` | Agent-decided (safe crash replay) |
| Case 130 (`O1` bounded per-repo snapshot replay) | `blind_case130_bounded_replay_equivalence` | Agent-decided (unbounded history via prefix checkpointing) |
| ADR `#417` Finding A (Cross-branch coordinator risk conflict) | `blind_case_adr417_findingA_cross_branch_coordinator_conflict` | Proof-oracle regression lock |
| ADR `#417` Finding B (Cross-branch watermark conflict) | `blind_case_adr417_findingB_cross_branch_watermark_conflict` | Proof-oracle regression lock |

## 3. Known Comparison Scope Limits & Case-108 Subset-Coverage Alignment

- The `136` blind cases were written as concrete cases-and-verdicts rather than a standalone Lean `IntentRecord`, so `Required.Read.check` honestly reports `2` `BlindComparison.cases` entries (`kernelStepRequired`, `replaySnapshotRequired`) rather than `BlindComparison.records`.
- All `16` unsettled blind cases (`15` topics) are resolved either by recorded human owner confirmations (`Cases 25–26` Fork 4, `Case 120` `FailFast`, plus `Case 95` Fork 5a) or by explicitly labeled *agent-decided* defaults (`Case 80`, `Case 108`, `Case 15`, `Case 27`, `Case 30`, `Case 39`, `Case 75`, `Case 82`, `Case 99`, `Case 113`, `Case 118`, `Case 126`, `Case 130`).
- **Agent-derived `O6`/`O16` subset-coverage alignment (`Case 108`):** Landed `VandVCore/Step/SM1.lean` (`6867f705`, `rbeauchamp/vandv#8`) upgrades `sm1ObserveOccurrence` (and `sm1ApplyEliminatedUpstream`) from exact `r.seenOccurrences.contains occ` to subset-coverage `sm1CoversOccurrence r occ` (`r.seenOccurrences.any fun seen => occurrenceCoveredBy seen occ`) and `sm1ApplyDeferredWithinBounds` to subset-coverage `occurrenceCoveredBy` (`r.seenOccurrences.head` / `originOcc`) so that splitting a 2-Change interaction defect `{c1, c2}` on ejection (`Case 108`, `docs/concepts/domain-model.md`: retries and ejections never fabricate recurrence) does not spuriously expire an active deferral or double-count `{c1}` / `{c2}` as distinct recurrences. Relative to the earlier pre-Case-108 Phase 4 oracle statements, `O6` Parts 2–3 and `O16` Part 2 (plus `BlindComparison.blind_case80_owner_accepted_risk_stands_under_chronic_churn`) replace exact `seenOccurrences.contains ... = false` with `sm1CoversOccurrence ... = false`, and `O16` Parts 1 & 3 add the exact non-pre-covered guard `∀ r0, findSM1? ... src = some r0 → r0.totalDistinctOccurrences ≥ 2 ∨ !(sm1CoversOccurrence r0 occ1 && sm1CoversOccurrence r0 occ2)` (leaving `O6` Part 1 verbatim, keeping `O16` Part 3's `.deferredActive` expiry clause unchanged, and keeping `O1`–`O5`, `O7`–`O15` 100% verbatim). This alignment is explicitly agent-derived from settled `Case 108` and `docs/concepts/domain-model.md`, not a human confirmation quote.
