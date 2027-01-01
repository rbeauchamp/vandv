module

public import LeanIntent.Explain
public import VandVSpecification.Records

@[expose] public section

namespace VandVSpecification.Explanations

open LeanIntent
open VandVCore
open VandVSpecification.Records

theorem kernelStep_rejects_unattended_minting :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ ownership actor principal authors,
        AuthorityProof.mintOwner ownership actor principal .unattendedAutomation authors =
          .error .unattendedOwnerForbidden := by
  intro f hf
  exact (hf.2 _ List.mem_cons_self).1

theorem kernelStep_verify_nogo_isolates_sm1 :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ s s' nowMs runId cmds report claims,
        report.verdict = .noGo claims →
        (report.findings.any GateFinding.isConfirmedDefect) = false →
        f s nowMs (.verifyStepReported runId report) = .ok (.appended s' cmds) →
        s'.ledger.sm1 = s.ledger.sm1 := by
  intro f hf s s' nowMs runId cmds report claims hv hnf hst
  have hc := hf.2 ⟨"o7_verify_nogo_zero_finding_sm1_isolation", SpecVerifyNoGoZeroFindingSM1Isolation⟩
    (by simp [kernelStepRecord])
  exact (hc.1 s s' nowMs runId cmds report claims hv hnf hst).1

theorem kernelStep_expired_deferral_never_reactivates :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ ownership s s' nowMs ev cmds r priorBounds trig,
        StepReachable f ownership s →
        s.ledger.sm1.contains r = true →
        r.state = .deferredExpired priorBounds trig →
        f s nowMs ev = .ok (.appended s' cmds) →
        ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
          r'.state ≠ .deferredActive b c o := by
  intro f hf
  have hc := hf.2 ⟨"o4_irreversible_deferral_expiry", SpecIrreversibleDeferralExpiry⟩
    (by simp [kernelStepRecord])
  exact hc.1

theorem kernelStep_idempotent_effect_noop :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ s nowMs br key outcome observed,
        specFindBranchRunByRunId? s key.runId = some br →
        br.settledEffects.contains key = true →
        f s nowMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
        f s nowMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s) := by
  intro f hf
  have hc := hf.2 ⟨"o9_idempotent_effect_settlement", SpecIdempotentEffectSettlement⟩
    (by simp [kernelStepRecord])
  exact hc.1

theorem kernelStep_clean_set_bypasses_reserved_debt :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ ownership s br pol headSha nowMs,
        StepReachable f ownership s →
        s.branchRuns.contains br = true →
        br.policy = some pol →
        br.defects = [] →
        br.stagedClosures = [] →
        br.phase = .sweeping .lint [.lint] headSha →
        s.lastTimestampMs ≤ nowMs →
        ∃ s' cmds br' pend,
          f s nowMs (.cleanStepCompleted br.runId .lint headSha) = .ok (.appended s' cmds) ∧
          specFindBranchRunByRunId? s' br.runId = some br' ∧
          br'.phase = .awaitingEffect pend (.afterPublishFacts headSha) := by
  intro f hf
  have hc := hf.2 ⟨"o11_clean_set_immunity", SpecCleanSetImmunity⟩
    (by simp [kernelStepRecord])
  exact hc.1

theorem kernelStep_author_resweep_rejects_non_resweepable :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ s nowMs runId br reasons parkedHead newHead rem actors,
        specFindBranchRunByRunId? s runId = some br →
        br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
        (∃ r ∈ reasons.toList, r.isAuthorResweepable = false) →
        ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej := by
  intro f hf
  have hc := hf.2 ⟨"o17_author_resweep_fail_closed", SpecAuthorResweepFailClosed⟩
    (by simp [kernelStepRecord])
  exact hc.1

theorem kernelStep_orphan_reap_rejects_held_lock :
    ∀ f : KernelStepFn, kernelStepRecord.Meets f →
      ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest),
        req.lockState = .held →
        ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej := by
  intro f hf
  have hc := hf.2 ⟨"o18_orphan_reap_fail_closed", SpecOrphanReapFailClosed⟩
    (by simp [kernelStepRecord])
  exact hc.1

def kernelStepExplained : Explanation kernelStepRecord where
  shape :=
    { requires := "kernelStep is a total pure transition function KernelState -> Nat -> InputEvent -> Except DomainRejection StepJournalDisposition."
      rulesOut := "Imperative side effects, partiality, ambient clock or filesystem reads, or non-total transitions."
      allows := "Any total pure transition function over KernelState, monotonic timestamp Nat, and typed InputEvent."
      freedom := "Fixes only the pure small-step kernel signature." }
  dom := []
  props :=
    [ { requires := "O2: Unattended automation can never mint owner authority, and explicit interactive owner decisions remain reachable."
        rulesOut := "Unattended owner risk acceptance or vacuous rejection of all owner decisions."
        allows := "Explicit interactive human or authorized-coordinator owner decisions within repo governance."
        freedom := "Diagnostic error codes and internal state layout outside authority invariants." }
    , { requires := "O3: Every reachable landed repair commit records the fixer in Change.authorsAndFixers and RepoLedger.changeAuthors, with a reachable witness."
        rulesOut := "Repair commits that omit fixer attribution or allow silent self-certification."
        allows := "Independent fixer actors distinct from existing certifiers."
        freedom := "Internal bookkeeping outside monotonic fixer attribution." }
    , { requires := "O4: Once an SM1 record reaches deferredExpired, no reachable step returns that DefectSource to deferredActive, with a reachable witness."
        rulesOut := "Resetting expired deferrals back to active deferrals."
        allows := "Advancing expired deferrals only to eliminatedUpstream or ownerAcceptedRisk."
        freedom := "Choice of non-deferring resolution paths." }
    , { requires := "O5: Once an SM1 record reaches eliminationFalsified, no reachable step transitions that DefectSource to deferredActive, with a reachable witness."
        rulesOut := "Treating a falsified upstream elimination as a fresh innocent deferral."
        allows := "Closing falsified eliminations only via re-verified elimination or ownerAcceptedRisk."
        freedom := "Choice of non-deferring resolution paths." }
    , { requires := "O6: Same-Change N=1 review siblings leave active deferrals intact while distinct-Change recurrences expire deferredActive to deferredExpired, with a reachable witness."
        rulesOut := "Self-deadlocking same-Change siblings or failing to expire deferrals on distinct-Change recurrence."
        allows := "Sibling attachment within the originating Change occurrence and expiry on new Changes."
        freedom := "Choice of expiry trigger when chronic churn also breaches." }
    , { requires := "O7: Zero-finding verify no-go leaves SM1 unchanged and parks fail-closed for owner resolution, with a reachable witness."
        rulesOut := "Synthesizing phantom SM1 defects or silently passing zero-finding verify no-go."
        allows := "Parking with checkerProtocolViolation while keeping SM1 untouched."
        freedom := "Human-readable parking detail text." }
    , { requires := "O8: Owner approveCleanNoSurface clears verify from pendingRecheck and never re-parks on verify, with a reachable witness."
        rulesOut := "Re-queuing verify after explicit owner clean no-surface approval."
        allows := "Advancing directly to remaining checks or publish facts."
        freedom := "Order of remaining non-verify metadata updates." }
    , { requires := "O9: Re-delivering any already-settled effectCompleted or reconcilePendingEffect returns idempotentNoOp without mutating state, with a reachable witness."
        rulesOut := "Duplicate journal appends or double state transitions on crash replay."
        allows := "Idempotent replay across all effect tags."
        freedom := "Internal ordering of settledEffects history." }
    , { requires := "O10: Under disableProjectSettings=true, no fixerRepair agent invocation is emitted, with a reachable non-fixer witness."
        rulesOut := "Launching un-neutralized fixer agents inside untrusted target worktrees."
        allows := "Read-only neutralized review/verify invocations outside target workspace roots."
        freedom := "Harness flags within validated allowlist." }
    , { requires := "O11: Clean lint completion with empty defects and stagedClosures advances directly to afterPublishFacts even under reserved SM1 debt, with a reachable witness."
        rulesOut := "Taxing or pausing clean ChangeSets for prior unrelated repository debt."
        allows := "Unimpeded landing of zero-defect ChangeSets."
        freedom := "Auxiliary telemetry counters." }
    , { requires := "O12: A non-owner reachable trace reaches cleanPass without owner intervention."
        rulesOut := "Vacuous safety specifications that block every clean non-owner run."
        allows := "Zero-ceremony clean sweeps."
        freedom := "Specific witness trace and branch names." }
    , { requires := "O13: Every landing phase and publish command enforces stagedClosures=[] and closed defects backed by standing non-chronic SM1 records, with a non-empty defect witness."
        rulesOut := "Landing unresolved defects, uncommitted staged closures, or chronic/reserved SM1 debt."
        allows := "Landing once every defect holds valid Two-Part Closure."
        freedom := "Internal ordering of defects list." }
    , { requires := "O14: Every pushWithSafety enforces pushInProgress custody, non-empty archiveRef, clean gitStatus, and settled prePushAttest for existing PRs, with a reachable witness."
        rulesOut := "Blind pushes, missing archive refs, dirty worktrees, or unattested existing-PR pushes."
        allows := "Safe attested push or clean skip when PR already matches."
        freedom := "Archive ref naming within valid refs/vandv/archive/ namespace." }
    , { requires := "O15: Non-owner submitClosureProposals never transitions defectDetected directly to eliminatedUpstream or deferredActive before re-verification, with a reachable witness."
        rulesOut := "Premature SM1 mutation prior to independent clean re-sweep."
        allows := "Staging non-owner proposals in stagedClosures until re-sweep commit."
        freedom := "Staging evaluation ordering within deterministic canonical sort." }
    , { requires := "O16: A two-Change review batch hitting one DefectSource records two distinct defects, totalDistinctOccurrences >= 2, and expires active deferrals on the second Change, with a reachable witness."
        rulesOut := "Deduplicating distinct Changes inside a batch to hide recurrence."
        allows := "Honest per-Change occurrence tracking across batched ChangeSets."
        freedom := "Fresh defect ID suffix format." }
    , { requires := "O17: Author re-sweep strictly rejects non-resweepable or reserved Owner reasons, unchanged headSha, reserved SM1 defects, waiving staged closures, unfixed staged heads, and unclean custody, emits write-ahead prepareResweepWorktree before disk checkout, parks cleanly without bumping rework on unsafe checkout, never emits cleanupWorktree on abortRun from resumeResweepPrepare, degrades custody cleanliness off clean on effectFailed for afterResweepWorktree, preserves observed head/cleanliness on resweepWorktreeObserved reconciliation, and on clean settlement preserves ChangeIds and SM1 while incrementing totalFixReworkRounds and forcing CheckStep.allCore re-sweep, with a 2-step non-owner reachable witness."
        rulesOut := "Bypassing reserved Owner pauses, pre-journal worktree mutation, re-sweeping unchanged HEAD, waiving closures or reserved SM1 without Owner authority, automatic force-cleanup over ambiguous or head-mismatched resweep worktrees, stale clean custody after failed or reconciled resweep preparation, or fabricating new Changes and SM1 recurrences on local author rework."
        allows := "Write-ahead durable local author rework on non-reserved autoFixBudgetExhausted or boundedEffortExhausted parks."
        freedom := "Diagnostic rejection constructors and auxiliary metadata." }
    , { requires := "O18: Non-owner reapOrphanRun rejects live-held locks, terminal runs, published-pass cleanup, dirty/moved/pushInProgress/strandedRecoverable/custodyReturned/missing persisted custody (curHead != submittedHead), unclean/moved/unreadable on-disk worktrees, invalid or missing valid refs/vandv/archive/... refs whenever a worktree exists on disk or persisted custody is pipelineOwned, active or unverifiable branches on parked runs regardless of age, and dead runs on active or unverifiable branches with negative clock skew (nowMs < lastActivityAtMs) or elapsed time below retentionMs; on valid transitions it appends zero commands, preserves s.ledger (SM1, defects, watermarks, FV telemetry) unchanged, transitions br'.phase to aborted at submittedHead with stagedClosures cleared, br'.defects preserved, and custodyReturned carrying the validated archive ref (if any), and applies uniformly across humanOnlyGovernance=true and false with dual non-owner reachability witnesses."
        rulesOut := "Reaping live-locked, active-branch parked, dirty, head-moved, pushInProgress, stranded, returned/missing-custody, unreadable, unarchived pipeline/present-worktree, or young/negative-clock-skew dead runs, mutating SM1/FV telemetry during GC, or refusing archive-before-reap orphan cleanup under human_only_governance."
        allows := "Non-destructive archive-first orphan cleanup for provably orphaned unlocked clean runs under vandv gc."
        freedom := "Diagnostic rejection constructors and valid archive ref path segment formatting within refs/vandv/archive/." } ]
  vocab :=
    [ { requires := "IsInitState relates RepoOwnership to its canonical empty initial KernelState."
        rulesOut := "Non-empty initial ledgers or non-zero initial seqNo."
        allows := "Any valid RepoOwnership."
        freedom := "Determined uniquely by RepoOwnership." }
    , { requires := "PhaseRequiresClosed characterizes SM2 phases at or past publish/landing boundaries."
        rulesOut := "Early sweep or RCA phases."
        allows := "Publish, CI, cleanup-pass, and passed terminal phases."
        freedom := "Exact inductive phase partition." }
    , { requires := "IsNonOwnerEvent characterizes events requiring zero interactive owner authority."
        rulesOut := "Owner decisions and owner-certified closure proposals."
        allows := "Gate entry, step reports, effect completions, and non-owner proposals."
        freedom := "Exact event predicate." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"rejects unattended owner authority minting", .entailment,
          fun _ => ∀ ownership actor principal authors,
            AuthorityProof.mintOwner ownership actor principal .unattendedAutomation authors =
              .error .unattendedOwnerForbidden⟩
        holds := kernelStep_rejects_unattended_minting
        gloss :=
          { requires := "AuthorityProof.mintOwner always rejects unattendedAutomation."
            rulesOut := "Unattended automation exercising owner risk-acceptance or reserved-pause authority."
            allows := "Explicit interactive owner proofs."
            freedom := "Fixes exact error constructor unattendedOwnerForbidden." }
        settled := .unsettled }
    , { consequence := ⟨"preserves SM1 ledger on zero-finding verify no-go", .entailment,
          fun f => ∀ (s s' : KernelState) (nowMs : Nat) (runId : RunId) (cmds : List EffectCommand)
              (report : VerifyStepReport) (claims : List VerifyClaimStatus),
            report.verdict = .noGo claims →
            (report.findings.any GateFinding.isConfirmedDefect) = false →
            f s nowMs (.verifyStepReported runId report) = .ok (.appended s' cmds) →
            s'.ledger.sm1 = s.ledger.sm1⟩
        holds := kernelStep_verify_nogo_isolates_sm1
        gloss :=
          { requires := "Zero-finding verify no-go reports never mutate RepoLedger.sm1."
            rulesOut := "Injecting synthetic SM1 records when verify fails without confirmed findings."
            allows := "Fail-closed parking for checker protocol violation."
            freedom := "Fixes exact SM1 preservation." }
        settled := .unsettled }
    , { consequence := ⟨"never re-activates an expired deferral", .entailment,
          fun f => ∀ ownership s s' nowMs ev cmds r priorBounds trig,
            StepReachable f ownership s →
            s.ledger.sm1.contains r = true →
            r.state = .deferredExpired priorBounds trig →
            f s nowMs ev = .ok (.appended s' cmds) →
            ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
              r'.state ≠ .deferredActive b c o⟩
        holds := kernelStep_expired_deferral_never_reactivates
        gloss :=
          { requires := "No reachable step transitions a deferredExpired DefectSource back to deferredActive."
            rulesOut := "Silently resetting expired deferrals."
            allows := "Permanent elimination or explicit ownerAcceptedRisk."
            freedom := "Fixes irreversibility across all reachable transitions." }
        settled := .unsettled }
    , { consequence := ⟨"idempotent settlement returns idempotentNoOp", .entailment,
          fun f => ∀ (s : KernelState) (nowMs : Nat) (br : BranchRunState) (key : IdempotencyKey)
              (outcome : EffectOutcome) (observed : ObservedExternalFact),
            specFindBranchRunByRunId? s key.runId = some br →
            br.settledEffects.contains key = true →
            f s nowMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
            f s nowMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s)⟩
        holds := kernelStep_idempotent_effect_noop
        gloss :=
          { requires := "Duplicate settlement or reconciliation of an already-settled IdempotencyKey is a no-op."
            rulesOut := "Double-applying side effects during crash recovery."
            allows := "Safe at-least-once shell effect delivery."
            freedom := "Fixes exact idempotentNoOp return value." }
        settled := .unsettled }
    , { consequence := ⟨"clean changeset bypasses reserved SM1 debt to publish facts", .entailment,
          fun f => ∀ ownership s br pol headSha nowMs,
            StepReachable f ownership s →
            s.branchRuns.contains br = true →
            br.policy = some pol →
            br.defects = [] →
            br.stagedClosures = [] →
            br.phase = .sweeping .lint [.lint] headSha →
            s.lastTimestampMs ≤ nowMs →
            ∃ s' cmds br' pend,
              f s nowMs (.cleanStepCompleted br.runId .lint headSha) = .ok (.appended s' cmds) ∧
              specFindBranchRunByRunId? s' br.runId = some br' ∧
              br'.phase = .awaitingEffect pend (.afterPublishFacts headSha)⟩
        holds := kernelStep_clean_set_bypasses_reserved_debt
        gloss :=
          { requires := "Zero-defect ChangeSets advance from final lint completion straight to publish facts."
            rulesOut := "Blocking clean ChangeSets on prior repository SM1 debt."
            allows := "Zero-ceremony landing for clean branches."
            freedom := "Fixes transition to afterPublishFacts." }
        settled := .unsettled }
    , { consequence := ⟨"author re-sweep rejects non-resweepable and reserved Owner parking reasons", .entailment,
          fun f => ∀ s nowMs runId br reasons parkedHead newHead rem actors,
            specFindBranchRunByRunId? s runId = some br →
            br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
            (∃ r ∈ reasons.toList, r.isAuthorResweepable = false) →
            ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej⟩
        holds := kernelStep_author_resweep_rejects_non_resweepable
        gloss :=
          { requires := "authorResweep fails closed whenever any parking reason is outside the closed isAuthorResweepable allowlist."
            rulesOut := "Bypassing reserved Owner pauses or non-resweepable parks via authorResweep."
            allows := "Typed DomainRejection refusal."
            freedom := "Any DomainRejection constructor." }
        settled := .unsettled }
    , { consequence := ⟨"orphan GC reap fails closed when lockState is held", .entailment,
          fun f => ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest),
            req.lockState = .held →
            ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej⟩
        holds := kernelStep_orphan_reap_rejects_held_lock
        gloss :=
          { requires := "reapOrphanRun always fails closed whenever a live writer process holds the lock lease."
            rulesOut := "Preempting or aborting a live-locked run via orphan GC."
            allows := "Typed DomainRejection refusal."
            freedom := "Any DomainRejection constructor." }
        settled := .unsettled } ]

theorem replaySnapshot_init_roundtrip :
    ∀ f : ReplaySnapshotFn, replaySnapshotRecord.Meets f →
      ∀ ownership, f ownership (specTakeSnapshot (specInit ownership)) [] = .ok (specInit ownership) := by
  intro f hf
  exact hf.2 _ List.mem_cons_self

theorem replaySnapshot_rejects_corrupt_header :
    ∀ f : ReplaySnapshotFn, replaySnapshotRecord.Meets f →
      ∀ ownership snap tail,
        (snap.schemaVersion ≠ currentSchemaVersion ∨
          snap.repo ≠ ownership.repo ∨
          snap.state.ledger.repo ≠ ownership.repo ∨
          snap.state.ledger.ownership ≠ ownership ∨
          snap.state.seqNo ≠ snap.snapshotSeq) →
        ∃ err, f ownership snap tail = .error err := by
  intro f hf
  exact hf.2 ⟨"o1_rejects_corrupt_snapshot_header", SpecRejectsCorruptSnapshotHeader⟩
    (by simp [replaySnapshotRecord])

theorem replaySnapshot_tail_advances_seq :
    ∀ f : ReplaySnapshotFn, replaySnapshotRecord.Meets f →
      ∀ ownership tail s',
        f ownership (specTakeSnapshot (specInit ownership)) tail = .ok s' →
        s'.seqNo = tail.length ∧ s'.ledger.repo = ownership.repo := by
  intro f hf
  exact hf.2 ⟨"o1_tail_replay_advances_seq", SpecTailReplayAdvancesSeq⟩
    (by simp [replaySnapshotRecord])

def replaySnapshotExplained : Explanation replaySnapshotRecord where
  shape :=
    { requires := "replaySnapshot is a total pure rehydration function RepoOwnership -> Snapshot -> List JournalEntry -> Except RehydrationError KernelState."
      rulesOut := "Imperative database reads, partiality, or unvalidated snapshot trust."
      allows := "Any total pure snapshot validator and journal tail replayer."
      freedom := "Fixes only the pure rehydration signature." }
  dom := []
  props :=
    [ { requires := "A valid initial snapshot with empty tail rehydrates to specInit ownership."
        rulesOut := "Rejecting valid fresh snapshots."
        allows := "Exact state preservation on empty tail."
        freedom := "Fixes exact output on empty initial snapshot." }
    , { requires := "Snapshots with mismatched schemaVersion, repo, ownership, or snapshotSeq are refused fail-closed."
        rulesOut := "Silently accepting tampered, cross-repo, or stale-schema snapshots."
        allows := "Returning any typed RehydrationError."
        freedom := "Choice of RehydrationError when multiple header fields are corrupt." }
    , { requires := "Tail entries with cross-repo id or non-monotonic seqNo are refused fail-closed."
        rulesOut := "Applying out-of-order or cross-repository journal entries."
        allows := "Returning any typed RehydrationError."
        freedom := "Choice of RehydrationError constructor." }
    , { requires := "Successful tail replay from an initial snapshot advances seqNo by tail.length and preserves repo identity."
        rulesOut := "Skipping sequence numbers or drifting repository identity."
        allows := "Monotonic per-event replay."
        freedom := "Internal state details outside seqNo and repo." }
    , { requires := "A non-vacuous multi-step replay witness exists where snapshot+tail equals full replay."
        rulesOut := "Vacuous replayers that reject every non-empty journal."
        allows := "Incremental checkpointing at arbitrary prefix boundaries."
        freedom := "Choice of concrete witness trace." } ]
  vocab :=
    [ { requires := "ValidInitSnapshot relates RepoOwnership to its canonical seqNo=0 Snapshot."
        rulesOut := "Snapshots with wrong schemaVersion or non-zero seqNo."
        allows := "Fresh initial repository snapshots."
        freedom := "Determined uniquely by RepoOwnership." }
    , { requires := "CorruptSnapshotSchema holds when snap.schemaVersion != currentSchemaVersion."
        rulesOut := "Current schemaVersion snapshots."
        allows := "Any mismatched schema version number."
        freedom := "Exact inequality predicate." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"round-trips valid initial snapshot with empty tail", .entailment,
          fun f => ∀ ownership,
            f ownership (specTakeSnapshot (specInit ownership)) [] = .ok (specInit ownership)⟩
        holds := replaySnapshot_init_roundtrip
        gloss :=
          { requires := "Replaying an empty tail over specInit returns specInit unchanged."
            rulesOut := "Mutating state or failing on empty journal tails."
            allows := "Exact identity on valid empty replay."
            freedom := "Fixes exact return value." }
        settled := .unsettled }
    , { consequence := ⟨"refuses corrupted snapshot headers fail-closed", .entailment,
          fun f => ∀ (ownership : RepoOwnership) (snap : Snapshot) (tail : List JournalEntry),
            (snap.schemaVersion ≠ currentSchemaVersion ∨
              snap.repo ≠ ownership.repo ∨
              snap.state.ledger.repo ≠ ownership.repo ∨
              snap.state.ledger.ownership ≠ ownership ∨
              snap.state.seqNo ≠ snap.snapshotSeq) →
            ∃ err, f ownership snap tail = .error err⟩
        holds := replaySnapshot_rejects_corrupt_header
        gloss :=
          { requires := "Any mismatch in schemaVersion, repo, ownership, or snapshotSeq yields Except.error."
            rulesOut := "Silent acceptance of corrupted persisted snapshots."
            allows := "Typed RehydrationError refusal."
            freedom := "Any RehydrationError constructor." }
        settled := .unsettled }
    , { consequence := ⟨"advances seqNo monotonically by tail length", .entailment,
          fun f => ∀ ownership tail s',
            f ownership (specTakeSnapshot (specInit ownership)) tail = .ok s' →
            s'.seqNo = tail.length ∧ s'.ledger.repo = ownership.repo⟩
        holds := replaySnapshot_tail_advances_seq
        gloss :=
          { requires := "Valid tail replay advances seqNo by exactly tail.length while preserving repo."
            rulesOut := "Dropped, duplicated, or cross-repo journal entries."
            allows := "Exact 1-per-entry monotonic sequence progression."
            freedom := "Fixes exact seqNo and repo." }
        settled := .unsettled } ]

end VandVSpecification.Explanations
