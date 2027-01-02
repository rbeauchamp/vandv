module

public import VandVCore.Proofs.CoreInvStep

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

def reviewRecheckWF (p : SM2Phase) : Prop :=
  ((phasePendingRecheck p).contains .review = true → (phasePendingRecheck p).contains .lint = true) ∧
  (∀ rem h, p = .sweeping .review rem h → rem.contains .review = true) ∧
  (∀ rem h, p = .sweeping .verify rem h → rem.contains .review = false) ∧
  (∀ rem h, p = .sweeping .lint rem h → rem.contains .review = false)

def ExtraBranchInv (br : BranchRunState) : Prop :=
  reviewRecheckWF br.phase ∧
  (∀ p tgt rid, br.phase = .awaitingEffect p tgt → isPublishCmdFor rid p.command = true →
    br.runId = rid ∧ br.stagedClosures = [])

def ExtraInv (s : KernelState) : Prop :=
  ∀ br ∈ s.branchRuns, ExtraBranchInv br

def publishStagedEmpty (s' : KernelState) (cmds : List EffectCommand) : Prop :=
  ∀ rid, cmds.any (isPublishCmdFor rid) = true →
    ∃ br' ∈ s'.branchRuns, br'.runId = rid ∧ br'.stagedClosures = []

theorem publishStagedEmpty_nil (s' : KernelState) : publishStagedEmpty s' [] := by
  intro _ h; cases h

theorem extraInv_of_upsert {s : KernelState} {br' : BranchRunState}
    (hE : ExtraInv s) (hBr : ExtraBranchInv br') :
    ∀ b ∈ upsertBranchRun s.branchRuns br', ExtraBranchInv b := by
  intro b hb
  unfold upsertBranchRun at hb
  split at hb
  · obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hb
    split at hEq
    · subst hEq; exact hBr
    · subst hEq; exact hE x hx
  · rcases List.mem_append.mp hb with hbOld | hS
    · exact hE b hbOld
    · rw [List.mem_singleton.mp hS]; exact hBr

theorem extraBranchInv_with_lastActivity {br : BranchRunState} {nowMs : Nat}
    (h : ExtraBranchInv br) : ExtraBranchInv { br with lastActivityAtMs := nowMs } := h

theorem extraBranchInv_resetRoundIfWorking {br : BranchRunState} {nowMs : Nat}
    (h : ExtraBranchInv br) : ExtraBranchInv (resetRoundIfWorking nowMs br) := by
  unfold resetRoundIfWorking; split <;> exact h

theorem finalize_extra_resetRound {s s' : KernelState} {led' : RepoLedger} {br' : BranchRunState}
    {nowMs : Nat} {cmds cmds' : List EffectCommand}
    (h : (Except.ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds) :
      Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds'))
    (hE : ExtraInv s) (hBr : ExtraBranchInv br')
    (hPub : ∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds' := by
  injection h with hEq; unfold finalizeTransition at hEq
  injection hEq with hS hC; subst hS; subst hC
  refine ⟨extraInv_of_upsert hE (extraBranchInv_with_lastActivity (extraBranchInv_resetRoundIfWorking hBr)),
    fun rid hm => ?_⟩
  obtain ⟨hrid, hstg⟩ := hPub rid hm
  refine ⟨{ resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs }, self_mem_upsertBranchRun _ _, ?_, ?_⟩
  · unfold resetRoundIfWorking; split <;> exact hrid
  · unfold resetRoundIfWorking; split <;> exact hstg

theorem reviewRecheckWF_allCore_rem (p : SM2Phase)
    (h1 : phasePendingRecheck p = CheckStep.allCore)
    (h2 : ∀ st rem h, p ≠ .sweeping st rem h) :
    reviewRecheckWF p :=
  ⟨fun _ => by rw [h1]; decide,
   fun rem h hp => absurd hp (h2 .review rem h),
   fun rem h hp => absurd hp (h2 .verify rem h),
   fun rem h hp => absurd hp (h2 .lint rem h)⟩

theorem reviewRecheckWF_nil_rem (p : SM2Phase)
    (h1 : phasePendingRecheck p = [])
    (h2 : ∀ st rem h, p ≠ .sweeping st rem h) :
    reviewRecheckWF p :=
  ⟨(fun hr => by rw [h1] at hr; cases hr),
   fun rem h hp => absurd hp (h2 .review rem h),
   fun rem h hp => absurd hp (h2 .verify rem h),
   fun rem h hp => absurd hp (h2 .lint rem h)⟩

theorem reviewRecheckWF_nonSweep (p : SM2Phase)
    (h1 : (phasePendingRecheck p).contains .review = true → (phasePendingRecheck p).contains .lint = true)
    (h2 : ∀ st rem h, p ≠ .sweeping st rem h) :
    reviewRecheckWF p :=
  ⟨h1, fun rem h hp => absurd hp (h2 .review rem h),
   fun rem h hp => absurd hp (h2 .verify rem h),
   fun rem h hp => absurd hp (h2 .lint rem h)⟩

theorem normalizeCheckSteps_contains_review_lint (xs : List CheckStep)
    (h : xs.contains .review = true → xs.contains .lint = true) :
    (normalizeCheckSteps xs).contains .review = true → (normalizeCheckSteps xs).contains .lint = true := by
  simpa only [normalizeCheckSteps_contains_iff] using h

theorem ite_allCore_review_lint (c : Bool) {xs : List CheckStep}
    (h : xs.contains .review = true → xs.contains .lint = true) :
    (if c = true then CheckStep.allCore else xs).contains .review = true →
    (if c = true then CheckStep.allCore else xs).contains .lint = true := by
  cases c
  · simpa using h
  · intro _; simp only [↓reduceIte]; decide

theorem normalizeCheckSteps_idem (xs : List CheckStep) :
    normalizeCheckSteps (normalizeCheckSteps xs) = normalizeCheckSteps xs := by
  unfold normalizeCheckSteps
  simp only [CheckStep.allCore, List.filter_cons, List.filter_nil]
  cases h1 : xs.contains .rebase <;> cases h2 : xs.contains .review <;>
    cases h3 : xs.contains .document <;> cases h4 : xs.contains .verify <;>
    cases h5 : xs.contains .lint <;> rfl

theorem nextSweepStep?_eq_some_review_mem (xs : List CheckStep)
    (h : nextSweepStep? (normalizeCheckSteps xs) = some .review) :
    (normalizeCheckSteps xs).contains .review = true := by
  unfold nextSweepStep? at h
  rw [normalizeCheckSteps_idem] at h
  rw [normalizeCheckSteps_contains_iff, List.contains_iff_mem]
  unfold normalizeCheckSteps at h
  simp only [CheckStep.allCore, List.filter_cons, List.filter_nil, List.contains_iff_mem] at h
  by_cases h1 : CheckStep.rebase ∈ xs <;> by_cases h2 : CheckStep.review ∈ xs
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · exact h2
  · by_cases h3 : CheckStep.document ∈ xs <;> by_cases h4 : CheckStep.verify ∈ xs <;>
      by_cases h5 : CheckStep.lint ∈ xs <;> simp [h1, h2, h3, h4, h5] at h

theorem nextSweepStep?_eq_some_verify_no_review (xs : List CheckStep)
    (h : nextSweepStep? (normalizeCheckSteps xs) = some .verify) :
    (normalizeCheckSteps xs).contains .review = false := by
  unfold nextSweepStep? at h
  rw [normalizeCheckSteps_idem] at h
  unfold normalizeCheckSteps at h
  simp only [CheckStep.allCore, List.filter_cons, List.filter_nil, List.contains_iff_mem] at h
  apply Bool.eq_false_iff.mpr
  intro h2
  rw [normalizeCheckSteps_contains_iff] at h2
  have h2m : CheckStep.review ∈ xs := List.contains_iff_mem.mp h2
  by_cases h1 : CheckStep.rebase ∈ xs <;> simp [h1, h2m] at h

theorem nextSweepStep?_eq_some_lint_no_review (xs : List CheckStep)
    (h : nextSweepStep? (normalizeCheckSteps xs) = some .lint) :
    (normalizeCheckSteps xs).contains .review = false := by
  unfold nextSweepStep? at h
  rw [normalizeCheckSteps_idem] at h
  unfold normalizeCheckSteps at h
  simp only [CheckStep.allCore, List.filter_cons, List.filter_nil, List.contains_iff_mem] at h
  apply Bool.eq_false_iff.mpr
  intro h2
  rw [normalizeCheckSteps_contains_iff] at h2
  have h2m : CheckStep.review ∈ xs := List.contains_iff_mem.mp h2
  by_cases h1 : CheckStep.rebase ∈ xs <;> simp [h1, h2m] at h

theorem checkStepCommands_noPublish {br : BranchRunState} {st : CheckStep} {hSha : CommitSha}
    {cmds : List EffectCommand} (h : checkStepCommands br st hSha = .ok cmds) :
    ∀ rid, cmds.any (isPublishCmdFor rid) = false := by
  intro rid
  unfold checkStepCommands at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp only at h
    cases st with
    | rebase => cases h; simp [isPublishCmdFor]
    | review =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hr : resolveStepNeutralization pol .readOnlyReview wtId with
        | error _ => rw [hr] at h; cases h
        | ok _ => rw [hr] at h; cases h; simp [isPublishCmdFor]
    | document =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hr : resolveStepNeutralization pol .readOnlyDocument wtId with
        | error _ => rw [hr] at h; cases h
        | ok _ => rw [hr] at h; cases h; simp [isPublishCmdFor]
    | verify =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hr : resolveStepNeutralization pol .readOnlyVerify wtId with
        | error _ => rw [hr] at h; cases h
        | ok _ =>
          rw [hr] at h; dsimp only at h; cases h
          cases pol.testsAsEvidence with
          | allow =>
            cases pol.commands.verify <;> simp [isPublishCmdFor]
          | forbid lst _ =>
            cases lst <;> cases pol.commands.verify <;> simp [isPublishCmdFor]
    | lint =>
      cases hlint : pol.commands.lint with
      | some _ => rw [hlint] at h; cases h; simp [isPublishCmdFor]
      | none =>
        rw [hlint] at h
        cases hfmt : pol.commands.format with
        | some _ => rw [hfmt] at h; cases h; simp [isPublishCmdFor]
        | none =>
          rw [hfmt] at h
          cases hw : requireActiveWorktreeId br with
          | error _ => rw [hw] at h; cases h
          | ok wtId =>
            rw [hw] at h; dsimp only at h
            cases hr : resolveStepNeutralization pol .readOnlyLint wtId with
            | error _ => rw [hr] at h; cases h
            | ok _ => rw [hr] at h; cases h; simp [isPublishCmdFor]

theorem commitStagedClosures_stagedEmpty
    {runs : List BranchRunState} {led ledC : RepoLedger} {br brC : BranchRunState}
    {hSha : CommitSha} {prs : List ParkingReason}
    (h : commitStagedClosures runs led br hSha = .ok (.committed ledC brC prs)) :
    brC.stagedClosures = [] ∧ brC.runId = br.runId := by
  unfold commitStagedClosures at h
  cases hEmp : br.stagedClosures.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte, Except.ok.injEq, StagedCommitOutcome.committed.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    exact ⟨List.isEmpty_iff.mp hEmp, rfl⟩
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h; exact ⟨rfl, rfl⟩
            · cases h; exact ⟨rfl, rfl⟩

theorem enterSweepStep_extra
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {rem : List CheckStep} {hSha : CommitSha} {cmds : List EffectCommand}
    (hRem : rem.contains .review = true → rem.contains .lint = true)
    (h : enterSweepStep runs led nextSeq br rem hSha nowMs = .ok (led', br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold enterSweepStep at h
  dsimp only at h
  cases hN : nextSweepStep? (normalizeCheckSteps rem) with
  | some st =>
    rw [hN] at h
    cases st with
    | rebase =>
      dsimp only at h
      cases hpol : br.policy with
      | none => rw [hpol] at h; cases h
      | some pol =>
        rw [hpol] at h; cases h
        refine ⟨⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
          (fun _ _ _ hp => (by cases hp)), fun p tgt rid hp hm => ?_⟩, fun rid hm => ?_⟩
        · injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
        · simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
    | review =>
      dsimp only at h
      cases hc : checkStepCommands br .review hSha with
      | error _ => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h; cases h
        refine ⟨⟨⟨normalizeCheckSteps_contains_review_lint rem hRem,
          fun _ _ hp => by injection hp with _ h1 _; subst h1; exact nextSweepStep?_eq_some_review_mem rem hN,
          fun _ _ hp => (by cases hp),
          fun _ _ hp => (by cases hp)⟩, fun _ _ _ hp => (by cases hp)⟩,
          fun rid hm => by rw [checkStepCommands_noPublish hc rid] at hm; cases hm⟩
    | document =>
      dsimp only at h
      cases hc : checkStepCommands br .document hSha with
      | error _ => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h; cases h
        refine ⟨⟨⟨normalizeCheckSteps_contains_review_lint rem hRem,
          fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩,
          fun _ _ _ hp => (by cases hp)⟩,
          fun rid hm => by rw [checkStepCommands_noPublish hc rid] at hm; cases hm⟩
    | verify =>
      dsimp only at h
      cases hc : checkStepCommands br .verify hSha with
      | error _ => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h; cases h
        refine ⟨⟨⟨normalizeCheckSteps_contains_review_lint rem hRem,
          fun _ _ hp => (by cases hp),
          fun _ _ hp => by injection hp with _ h1 _; subst h1; exact nextSweepStep?_eq_some_verify_no_review rem hN,
          fun _ _ hp => (by cases hp)⟩, fun _ _ _ hp => (by cases hp)⟩,
          fun rid hm => by rw [checkStepCommands_noPublish hc rid] at hm; cases hm⟩
    | lint =>
      dsimp only at h
      cases hc : checkStepCommands br .lint hSha with
      | error _ => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h; cases h
        refine ⟨⟨⟨normalizeCheckSteps_contains_review_lint rem hRem,
          fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp),
          fun _ _ hp => by injection hp with _ h1 _; subst h1; exact nextSweepStep?_eq_some_lint_no_review rem hN⟩,
          fun _ _ _ hp => (by cases hp)⟩,
          fun rid hm => by rw [checkStepCommands_noPublish hc rid] at hm; cases hm⟩
  | none =>
    rw [hN] at h; dsimp only at h
    cases hCom : commitStagedClosures runs led br hSha with
    | error _ => rw [hCom] at h; cases h
    | ok out =>
      rw [hCom] at h
      cases out with
      | needsRepair rs =>
        cases h
        exact ⟨⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
          fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
      | needsVerifyUpstream src forms ls cert ca =>
        cases h
        refine ⟨⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
          fun p tgt rid hp hm => ?_⟩, fun _ hm => ?_⟩
        · injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
        · simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
      | committed ledC brC prs =>
        obtain ⟨hStg, _⟩ := commitStagedClosures_stagedEmpty hCom
        dsimp only at h
        split at h
        · cases h
          exact ⟨⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
            fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
        · cases h
          refine ⟨⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
            fun p tgt rid hp hm => ?_⟩, fun rid hm => ?_⟩
          · injection hp with hp' _; subst hp'
            simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            exact ⟨hm, hStg⟩
          · simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            exact ⟨hm, hStg⟩

theorem advanceAfterCleanStep_extra
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {cleared : CheckStep} {rem : List CheckStep}
    {hSha : CommitSha} {lintCov : Bool} {cmds : List EffectCommand}
    (hRem : rem.contains .review = true → rem.contains .lint = true)
    (hNotLint : cleared = .lint → rem.contains .review = false)
    (hLintCov : lintCov = true → rem.contains .review = false)
    (h : advanceAfterCleanStep runs led nextSeq br cleared rem hSha nowMs lintCov = .ok (led', br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold advanceAfterCleanStep at h
  dsimp only at h
  apply enterSweepStep_extra _ h
  intro hr
  cases hlc : lintCov with
  | true =>
    have hnr := hLintCov hlc
    simp only [hlc, ↓reduceIte, removeCheckStep_contains, Bool.and_eq_true] at hr
    rw [hnr] at hr; simp at hr
  | false =>
    simp only [hlc, Bool.false_eq_true, ↓reduceIte, removeCheckStep_contains, Bool.and_eq_true] at hr ⊢
    refine ⟨hRem hr.1, ?_⟩
    cases cleared <;> first | decide | (have := hNotLint rfl; rw [this] at hr; simp at hr)

theorem emitRepairCommitEffect_extra
    {led led' : RepoLedger} {nextSeq nowMs : Nat} {br br' : BranchRunState}
    {step : CheckStep} {fixer : ActorId} {baseHead : CommitSha}
    {nextRecheck : List CheckStep} {cmds : List EffectCommand}
    (hRem : nextRecheck.contains .review = true → nextRecheck.contains .lint = true)
    (h : emitRepairCommitEffect led nextSeq br step fixer baseHead nextRecheck nowMs = .ok (led', br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold emitRepairCommitEffect at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp +zetaHave only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        refine ⟨⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint nextRecheck hRem)
          (fun _ _ _ hp => (by cases hp)), fun p tgt rid hp hm => ?_⟩, fun rid hm => ?_⟩
        · injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
        · simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm

theorem dispatchResumeRepair_extra
    {s : KernelState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {hSha : CommitSha} {normRem : List CheckStep}
    {enf : Bool} {acc : StagedFoldAcc} {cmds : List EffectCommand}
    (hRem : normRem.contains .review = true → normRem.contains .lint = true)
    (h : dispatchResumeRepair s led nextSeq br hSha normRem nowMs enf acc = .ok (led', br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold dispatchResumeRepair at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp +zetaHave only at h
    split at h
    · cases h
      exact ⟨⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
        fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
    · split at h
      · cases h
        exact ⟨⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
          fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
      · split at h <;>
        (split at h
         · cases h
           exact ⟨⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
             fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
         · cases hfx : acc.firstFixer? with
           | none =>
             rw [hfx] at h; dsimp only at h; cases h
             exact ⟨⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
               fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
           | some fixer =>
             rw [hfx] at h; dsimp only at h
             cases hv : validateActorsCompatibleWithExistingCertifiers
                 { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
                 (br.changes.map (·.changeId)) [fixer] (some (br, br.stagedClosures)) with
             | error e =>
               rw [hv] at h
               cases e with
               | authorityRejected ae =>
                 cases ae with
                 | authorFixerConflict a =>
                   cases h
                   exact ⟨⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                     fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
                 | _ => cases h
               | _ => cases h
             | ok u =>
               rw [hv] at h; dsimp only at h
               exact emitRepairCommitEffect_extra (fun _ => by decide) h)

theorem resumeAfterTwoPartUpdate_extra
    {s : KernelState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {hSha : CommitSha} {rem : List CheckStep}
    {priorEff : List ParkingReason} {enf swept : Bool} {cmds : List EffectCommand}
    (hRem : rem.contains .review = true → rem.contains .lint = true)
    (h : resumeAfterTwoPartUpdate s led nextSeq br hSha rem nowMs priorEff enf swept = .ok (led', br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold resumeAfterTwoPartUpdate at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
        (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
    · exact enterSweepStep_extra hRem h
  · dsimp only at h
    cases hf : foldStagedProposals s.branchRuns led br hSha true [] (initStagedFoldAcc led br) (orderProposalsForEval br.stagedClosures) with
    | error _ => rw [hf] at h; cases h
    | ok acc =>
      rw [hf] at h; dsimp only at h
      split at h
      · cases h
        exact ⟨⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
          (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, fun _ hm => (by cases hm)⟩
      · cases hu : acc.firstUnverified? with
        | some tup =>
          rw [hu] at h; dsimp only at h; cases h
          refine ⟨⟨reviewRecheckWF_nonSweep _
            (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRem))
            (fun _ _ _ hp => (by cases hp)),
            fun p tgt rid hp hm => ?_⟩, fun rid hm => ?_⟩
          · injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
          · simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
        | none =>
          rw [hu] at h; dsimp only at h
          split at h
          · exact dispatchResumeRepair_extra (normalizeCheckSteps_contains_review_lint rem hRem) h
          · exact enterSweepStep_extra (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRem)) h

theorem enterFirstPrinciplesRCA_extra
    {br br' : BranchRunState} {openIds : NonEmptyList DefectId}
    {rem : List CheckStep} {hSha : CommitSha} {nowMs : Nat} {cmds : List EffectCommand}
    (hRem : rem.contains .review = true → rem.contains .lint = true)
    (h : enterFirstPrinciplesRCA br openIds rem hSha nowMs = .ok (br', cmds)) :
    ExtraBranchInv br' ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) := by
  unfold enterFirstPrinciplesRCA at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp only at h
    cases hw : requireActiveWorktreeId br with
    | error _ => rw [hw] at h; cases h
    | ok wtId =>
      rw [hw] at h; dsimp only at h
      cases hr : resolveStepNeutralization pol .readOnlyRca wtId with
      | error _ => rw [hr] at h; cases h
      | ok _ =>
        rw [hr] at h; cases h
        exact ⟨⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
          (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩,
          fun _ hm => by simp [isPublishCmdFor] at hm⟩

theorem pruneConflictingSiblingElimStaged_extra
    {runs : List BranchRunState} {curRunId : RunId} {src : DefectSource} {fAuthors : List ActorId}
    (hE : ∀ b ∈ runs, ExtraBranchInv b) :
    ∀ b ∈ pruneConflictingSiblingElimStaged runs curRunId src fAuthors, ExtraBranchInv b := by
  intro b hb
  unfold pruneConflictingSiblingElimStaged at hb
  obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hb
  have ho := hE orig hOrig
  dsimp only
  split
  · split
    · exact ho
    · refine ⟨ho.1, fun p tgt rid hp hm => ?_⟩
      obtain ⟨hrid, hstg⟩ := ho.2 p tgt rid hp hm
      exact ⟨hrid, by simp [hstg]⟩
  · exact ho

theorem ingestConfirmedDefectsLoop_extra
    {s : KernelState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {thresh : Nat} {hThresh : thresh ≥ 2} {acc acc' : IngestAcc} {fs : List ConfirmedDefectFinding}
    (hE : ∀ b ∈ acc.sibRuns, ExtraBranchInv b)
    (h : ingestConfirmedDefectsLoop s led br hSha thresh hThresh acc fs = .ok acc') :
    ∀ b ∈ acc'.sibRuns, ExtraBranchInv b := by
  induction fs generalizing acc with
  | nil => cases h; exact hE
  | cons f rest ih =>
    unfold ingestConfirmedDefectsLoop at h
    cases h1 : ingestSingleConfirmedDefect s led br hSha thresh hThresh acc f with
    | error _ => rw [h1] at h; cases h
    | ok a1 =>
      rw [h1] at h
      apply ih _ h
      unfold ingestSingleConfirmedDefect at h1
      dsimp +zetaHave only at h1
      split at h1
      · cases h1
      · split at h1
        · cases h1
        · split at h1
          · cases h1
          · split at h1
            · cases h1
            · split at h1
              · split at h1
                · cases h1; exact pruneConflictingSiblingElimStaged_extra hE
                · cases h1; exact pruneConflictingSiblingElimStaged_extra hE
              · split at h1
                · cases h1
                · cases h1; exact pruneConflictingSiblingElimStaged_extra hE

theorem ingestConfirmedDefects_extra
    {s sIng : KernelState} {led : RepoLedger} {br br1 : BranchRunState}
    {hSha : CommitSha} {fs : List ConfirmedDefectFinding} {openIds : List DefectId}
    (hE : ExtraInv s)
    (h : ingestConfirmedDefects s led br hSha fs = .ok (sIng, br1, openIds)) :
    ExtraInv sIng := by
  unfold ingestConfirmedDefects at h
  rcases hEff : effectiveChurnThreshold br with ⟨thresh, hThresh⟩
  rw [hEff] at h; dsimp only at h
  let initAcc : IngestAcc :=
    { defects := br.defects, sm1s := led.sm1, staged := br.stagedClosures,
      sibRuns := s.branchRuns, totalObs := led.totalConfirmedDefectsObserved, openIds := [] }
  cases hLoop : ingestConfirmedDefectsLoop s led br hSha thresh hThresh initAcc fs with
  | error _ => rw [hLoop] at h; cases h
  | ok res =>
    rw [hLoop] at h; cases h
    exact ingestConfirmedDefectsLoop_extra (acc := initAcc) hE hLoop

theorem finalize_extra {s s' : KernelState} {led' : RepoLedger} {br' : BranchRunState}
    {nowMs : Nat} {cmds cmds' : List EffectCommand}
    (h : (Except.ok (finalizeTransition s led' br' nowMs cmds) : Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds'))
    (hE : ExtraInv s) (hBr : ExtraBranchInv br')
    (hPub : ∀ rid, cmds.any (isPublishCmdFor rid) = true → br'.runId = rid ∧ br'.stagedClosures = []) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds' := by
  injection h with hEq; unfold finalizeTransition at hEq
  injection hEq with hS hC; subst hS; subst hC
  refine ⟨extraInv_of_upsert hE (extraBranchInv_with_lastActivity hBr), fun rid hm => ?_⟩
  obtain ⟨hrid, hstg⟩ := hPub rid hm
  exact ⟨{ br' with lastActivityAtMs := nowMs }, self_mem_upsertBranchRun _ _, hrid, hstg⟩

theorem parkOnReconcileLimit_extra
    {br : BranchRunState} {key : IdempotencyKey} {pend : PendingEffect}
    {tgt : EffectResumeTarget} {nowMs : Nat}
    (hBr : ExtraBranchInv br) (hPh : br.phase = .awaitingEffect pend tgt) :
    ExtraBranchInv (parkOnReconcileLimit br key tgt nowMs) := by
  have hRem : (phasePendingRecheck br.phase).contains .review = true →
      (phasePendingRecheck br.phase).contains .lint = true := hBr.1.1
  rw [hPh] at hRem
  unfold parkOnReconcileLimit
  cases tgt with
  | afterPolicyLoad | afterWorktreePrepare | afterPublishFacts _ | afterPrePushAttestation _ _ _
  | afterPush _ _ _ | afterPublishPR _ | afterCleanup _ =>
    exact ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩
  | afterResweepWorktree _ _ rem _ | afterRebase _ rem | afterRepairCommit _ rem _ | afterVerifyUpstreamCommit _ _ _ _ _ _ rem =>
    exact ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩

theorem extraInv_stepPersisted_aux_retryOrPark
    {s s' : KernelState} {br : BranchRunState} {key : IdempotencyKey}
    {pend : PendingEffect} {tgt : EffectResumeTarget} {nowMs : Nat} {cmds : List EffectCommand}
    (hE : ExtraInv s) (hBr : ExtraBranchInv br)
    (hPh : br.phase = .awaitingEffect pend tgt)
    (h : retryOrParkPendingEffect s br key pend tgt nowMs = .appended s' cmds) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold retryOrParkPendingEffect at h
  dsimp +zetaHave only at h
  split at h
  · cases h
    exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
      fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
  · split at h
    · cases h
      exact ⟨extraInv_of_upsert hE (extraBranchInv_with_lastActivity (parkOnReconcileLimit_extra hBr hPh)),
        publishStagedEmpty_nil _⟩
    · cases h
      refine ⟨extraInv_of_upsert hE ⟨hBr.1, fun p t rid hp hm => hBr.2 p t rid hp hm⟩, fun rid hm => ?_⟩
      simp only [List.any_cons, List.any_nil, Bool.or_false] at hm
      obtain ⟨hrid, hstg⟩ := hBr.2 pend tgt rid hPh hm
      exact ⟨_, self_mem_upsertBranchRun _ _, hrid, hstg⟩

theorem scheduleCleanupOrParkForSafety_extra
    {s s' : KernelState} {nowMs nextSeq : Nat} {br : BranchRunState}
    {headSha : CommitSha} {termOutcome : TerminalOutcomeKind} {resetRound : Bool}
    {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : scheduleCleanupOrParkForSafety s nowMs nextSeq br headSha termOutcome resetRound = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold scheduleCleanupOrParkForSafety at h
  cases hcust : br.custody with
  | none => rw [hcust] at h; cases h
  | some c =>
    rw [hcust] at h
    cases c with
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
        · refine finalize_extra h hE ?_ ?_
          · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
            injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
          · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
        · refine finalize_extra h hE ?_ ?_
          · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
            injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
          · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
    | userOwned _ | custodyReturned _ _ => cases h

theorem extraInv_stepPersisted_effectCompleted
    {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {out : EffectOutcome} {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : applyEffectCompleted s nowMs key out = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold applyEffectCompleted at h
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
    have hBrE : ExtraBranchInv br := hE br hBrIn
    rw [hReq] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hPh : br.phase with
        | awaitingEffect pend tgt =>
          rw [hPh] at h; dsimp only at h
          split at h
          · cases h
          · have hRemBr : (phasePendingRecheck br.phase).contains .review = true →
                (phasePendingRecheck br.phase).contains .lint = true := hBrE.1.1
            rw [hPh] at hRemBr
            cases tgt with
            | afterPolicyLoad =>
              cases out with
              | policyLoaded pol =>
                unfold applyPolicyLoaded at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · refine finalize_extra h hE ?_ ?_
                    · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                      injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterWorktreePrepare =>
              cases out with
              | worktreePrepared wtId headSha cln =>
                unfold applyWorktreePrepared at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                        fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                    · split at h
                      · cases h
                      · rename_i l' b' cs he
                        obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (fun _ => by decide) he
                        exact finalize_extra h hE hEb hPub
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterResweepWorktree parkedHead targetHead rem repairStep =>
              cases out with
              | resweepWorktreePrepared obsHead cln prepOk mods =>
                unfold applyResweepWorktreePrepared at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp +zetaHave only at h
                  split at h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _
                      (normalizeCheckSteps_contains_review_lint rem hRemBr)
                      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · split at h
                    · cases h
                    · cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | some _ =>
                        rw [hMP] at h
                        exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl
                          (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                      | none =>
                        rw [hMP] at h; dsimp +zetaHave only at h
                        cases repairStep <;> dsimp +zetaHave only at h <;>
                        (split at h
                         · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl
                             (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                         · split at h
                           · cases h
                           · rename_i l' b' cs he
                             obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (fun _ => by decide) he
                             exact finalize_extra_resetRound h hE hEb hPub)
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterRebase baseHead rem =>
              cases out with
              | rebaseCompleted newHead cln tba cp mods =>
                unfold applyRebaseCompleted at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp +zetaHave only at h
                  split at h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _
                      (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRemBr))
                      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · split at h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl
                        (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                    · split at h
                      · cases h
                      · rename_i l' b' cs ha
                        obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra
                          (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRemBr))
                          (fun hc => by cases hc) (fun hc => by cases hc) ha
                        exact finalize_extra h hE hEb hPub
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterRepairCommit baseHead rem fx =>
              cases out with
              | repairCommitLanded newHead cln actFx mods =>
                unfold applyRepairCommitLanded at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp +zetaHave only at h
                  split at h
                  · cases h
                  · split at h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _
                        (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRemBr))
                        (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                    · split at h
                      · cases h
                      · split at h
                        · split at h
                          · cases h
                          · rename_i l' b' cs he
                            obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (normalizeCheckSteps_contains_review_lint rem hRemBr) he
                            exact finalize_extra h hE hEb hPub
                        · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterVerifyUpstreamCommit src forms ls cert ca hSha rem =>
              cases out with
              | upstreamCommitVerified vSha cEx isAnc =>
                unfold applyUpstreamCommitVerified at h; dsimp +zetaHave only at h
                split at h
                · cases h
                · split at h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · split at h
                    · cases h
                    · split at h
                      · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                          (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                      · split at h
                        · cases h
                        · rename_i l' b' cs hr
                          obtain ⟨hEb, hPub⟩ := resumeAfterTwoPartUpdate_extra hRemBr hr
                          exact finalize_extra h hE hEb hPub
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterPublishFacts hSha =>
              cases out with
              | publishFactsReady plan pr? =>
                unfold applyPublishFactsReady at h
                cases pr? with
                | none =>
                  dsimp only at h
                  split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · rename_i hStgEmp
                        have hStgNil : br.stagedClosures = [] := by
                          cases hs : br.stagedClosures with
                          | nil => rfl
                          | cons _ _ => simp [hs] at hStgEmp
                        split at h
                        · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · cases hpol : br.policy with
                          | none => rw [hpol] at h; cases h
                          | some pol =>
                            rw [hpol] at h; dsimp only at h
                            split at h
                            · cases h
                            · refine finalize_extra h hE ?_ ?_
                              · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                                injection hp with hp' _; subst hp'
                                simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                                exact ⟨hm, hStgNil⟩
                              · intro rid hm
                                simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                                exact ⟨hm, hStgNil⟩
                | some pr =>
                  dsimp only at h
                  split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · rename_i hStgEmp
                          have hStgNil : br.stagedClosures = [] := by
                            cases hs : br.stagedClosures with
                            | nil => rfl
                            | cons _ _ => simp [hs] at hStgEmp
                          split at h
                          · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                              fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                          · cases hpol : br.policy with
                            | none => rw [hpol] at h; cases h
                            | some pol =>
                              rw [hpol] at h; dsimp only at h
                              refine finalize_extra h hE ?_ ?_
                              · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                                injection hp with hp' _; subst hp'
                                simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                                exact ⟨hm, hStgNil⟩
                              · intro rid hm
                                simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                                exact ⟨hm, hStgNil⟩
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterPrePushAttestation plan expPr base =>
              cases out with
              | prePushAttestationWritten attPr attHead =>
                unfold applyPrePushAttestationWritten at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · rename_i hStgEmp
                        have hStgNil : br.stagedClosures = [] := by
                          cases hs : br.stagedClosures with
                          | nil => rfl
                          | cons _ _ => simp [hs] at hStgEmp
                        split at h
                        · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · split at h
                          · cases h
                          · refine finalize_extra h hE ?_ ?_
                            · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                              injection hp with hp' _; subst hp'
                              simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                              exact ⟨hm, hStgNil⟩
                            · intro rid hm
                              simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                              exact ⟨hm, hStgNil⟩
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterPush propHead base pr? =>
              cases out with
              | pushSucceeded pushedHead =>
                unfold applyPushSucceeded at h; dsimp only at h
                split at h
                · cases h
                · refine finalize_extra h hE ?_ ?_
                  · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                    injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                  · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              | pushCasConflict _ =>
                unfold applyPushCasConflict at h; dsimp only at h
                split at h
                · cases h
                · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | effectFailed detail =>
                unfold applyEffectFailed at h; dsimp only at h
                split at h
                · cases h
                · rename_i brNext hbn
                  split at hbn
                  · cases hbn
                  · cases hbn
                    exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                      fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | _ => cases h
            | afterPublishPR hSha =>
              cases out with
              | pullRequestPublished prRef _ pubHead attOk clOk =>
                unfold applyPullRequestPublished at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · cases hpol : br.policy with
                      | none => rw [hpol] at h; cases h
                      | some pol =>
                        rw [hpol] at h; dsimp only at h
                        split at h
                        · exact scheduleCleanupOrParkForSafety_extra hE h
                        · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => by simp [isPublishCmdFor] at hm)
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
            | afterCleanup termOut =>
              cases out with
              | worktreeCleaned =>
                unfold applyWorktreeCleaned at h
                cases termOut <;> cases h <;>
                  exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | effectFailed detail =>
                cases h
                exact ⟨extraInv_of_upsert hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩, publishStagedEmpty_nil _⟩
              | _ => cases h
        | _ => rw [hPh] at h; dsimp only at h; cases h

theorem extraInv_stepPersisted_reconcile
    {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {obs : ObservedExternalFact} {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : handleReconcilePendingEffect s nowMs key obs = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold handleReconcilePendingEffect at h
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    have hBrE := hE br (requireBranchRun_mem hReq)
    rw [hReq] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hPh : br.phase with
        | awaitingEffect pend tgt =>
          rw [hPh] at h; dsimp only at h
          split at h
          · cases h
          · have hRemBr : (phasePendingRecheck br.phase).contains .review = true →
                (phasePendingRecheck br.phase).contains .lint = true := hBrE.1.1
            rw [hPh] at hRemBr
            cases tgt with
            | afterPolicyLoad =>
              cases obs with
              | policyObserved pol => exact extraInv_stepPersisted_effectCompleted hE h
              | _ => cases h
            | afterWorktreePrepare =>
              cases obs with
              | worktreeObserved wtId hSha cln =>
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                      fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · exact extraInv_stepPersisted_effectCompleted hE h
              | worktreeMissing => exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | _ => cases h
            | afterResweepWorktree parkedHead targetHead rem _ =>
              cases obs with
              | resweepWorktreeObserved obsHead cln mods =>
                unfold reconcileResweepObserved at h; dsimp +zetaHave only at h
                split at h
                · exact extraInv_stepPersisted_effectCompleted hE h
                · split at h
                  · split at h
                    · exact extraInv_stepPersisted_effectCompleted hE h
                    · exact extraInv_stepPersisted_aux_retryOrPark
                        (br := { br with custody := updateCustodyHead br.custody br.submittedHead obsHead cln, verifiedUpstreamCommits := [] })
                        hE hBrE hPh (Except.ok.inj h)
                  · split at h
                    · exact extraInv_stepPersisted_aux_retryOrPark
                        (br := { br with custody := updateCustodyHead br.custody br.submittedHead obsHead cln })
                        hE hBrE hPh (Except.ok.inj h)
                    · exact extraInv_stepPersisted_effectCompleted hE h
              | worktreeMissing =>
                exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | _ => cases h
            | afterRebase baseHead rem =>
              cases obs with
              | rebaseObserved obsHead cln tba cp mods =>
                unfold reconcileRebaseObserved at h; dsimp +zetaHave only at h
                split at h
                · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _
                    (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRemBr))
                    (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                · split at h
                  · split at h
                    · exact extraInv_stepPersisted_effectCompleted hE h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                        fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | worktreeMissing =>
                exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | _ => cases h
            | afterRepairCommit baseHead rem fx =>
              cases obs with
              | repairCommitObserved obsHead cln actFx? mods =>
                dsimp only at h
                split at h
                · exact extraInv_stepPersisted_effectCompleted hE h
                · split at h
                  · cases actFx? with
                    | none => cases h
                    | some actFx => exact extraInv_stepPersisted_effectCompleted hE h
                  · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | worktreeMissing =>
                exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRemBr)
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | _ => cases h
            | afterVerifyUpstreamCommit _ _ _ _ _ _ _ =>
              cases obs with
              | upstreamCommitObserved _ _ _ => exact extraInv_stepPersisted_effectCompleted hE h
              | _ => cases h
            | afterPublishFacts _ =>
              cases obs with
              | publishFactsObserved _ _ => exact extraInv_stepPersisted_effectCompleted hE h
              | _ => cases h
            | afterPrePushAttestation plan expPr _ =>
              cases obs with
              | prePushAttestationObserved prRef sha =>
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · exact extraInv_stepPersisted_effectCompleted hE h
                  · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | prePushAttestationMissing =>
                exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | _ => cases h
            | afterPush propHead _ _ =>
              cases obs with
              | remoteRefObserved rem? =>
                unfold reconcilePushObserved at h
                cases rem? with
                | some remSha =>
                  dsimp only at h
                  split at h
                  · exact extraInv_stepPersisted_effectCompleted hE h
                  · cases hcmd : pend.command with
                    | pushWithSafety _ w =>
                      rw [hcmd] at h; dsimp only at h
                      split at h
                      · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
                      · exact extraInv_stepPersisted_effectCompleted hE h
                    | _ => rw [hcmd] at h; cases h
                | none =>
                  dsimp only at h
                  cases hcmd : pend.command with
                  | pushWithSafety _ w =>
                    rw [hcmd] at h; dsimp only at h
                    split at h
                    · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
                    · split at h
                      · cases h
                      · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                          fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  | _ => rw [hcmd] at h; cases h
              | _ => cases h
            | afterPublishPR hSha =>
              cases obs with
              | pullRequestObserved _ _ _ _ _ =>
                dsimp only at h
                split at h
                · exact extraInv_stepPersisted_effectCompleted hE h
                · exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | pullRequestMissing =>
                exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | _ => cases h
            | afterCleanup _ =>
              cases obs with
              | worktreeMissing => exact extraInv_stepPersisted_effectCompleted hE h
              | worktreeObserved _ _ _ => exact extraInv_stepPersisted_aux_retryOrPark hE hBrE hPh (Except.ok.inj h)
              | _ => cases h
        | _ => rw [hPh] at h; dsimp only at h; cases h

theorem extraInv_stepPersisted_owner
    {s s' : KernelState} {nowMs : Nat} {rid? : Option RunId}
    {dec : PersistedOwnerDecision} {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : handleOwnerDecided s nowMs (s.seqNo + 1) rid? dec = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold handleOwnerDecided at h
  cases dec with
  | reopenAcceptedRisk ownerRec src rat =>
    unfold handleReopenAcceptedRisk at h; dsimp +zetaHave only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            refine ⟨fun b hb => ?_, publishStagedEmpty_nil _⟩
            obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hb
            have ho := hE orig hOrig
            split
            · refine ⟨ho.1, fun p t rid hp hm => ?_⟩
              obtain ⟨hrid, hstg⟩ := ho.2 p t rid hp hm
              exact ⟨hrid, by simp [pruneStagedForSource, hstg]⟩
            · exact ho
  | approveCleanNoSurface ownerRec =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h; unfold handleApproveCleanNoSurface at h
        split at h
        · cases h
        · cases hPh : br.phase with
          | parkedForOwner rs tgt =>
            rw [hPh] at h
            cases tgt with
            | clearVerifyNoSurface hSha rem =>
              dsimp only at h
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              split at h
              · cases h
              · rename_i l' b' cs ha
                obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun hc => by cases hc) (fun hc => by cases hc) ha
                exact finalize_extra_resetRound h hE hEb hPub
            | _ => cases h
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | approveScopedShippedException ownerRec did rat =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h; unfold handleApproveScopedShippedException at h
        cases hPh : br.phase with
        | parkedForOwner rs tgt =>
          rw [hPh] at h
          cases tgt with
          | resumeTwoPartClosure hSha rem =>
            dsimp only at h
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · rename_i l' b' cs hr
                  obtain ⟨hEb, hPub⟩ := resumeAfterTwoPartUpdate_extra hRem hr
                  exact finalize_extra_resetRound h hE hEb hPub
          | _ => cases h
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | acceptSystemicRisk ownerRec src rat =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h; unfold handleAcceptSystemicRisk at h
        cases hPh : br.phase with
        | parkedForOwner rs tgt =>
          rw [hPh] at h
          cases tgt with
          | resumeTwoPartClosure hSha rem =>
            dsimp only at h
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · rename_i l' b' cs hr
                        obtain ⟨hEb, hPub⟩ := resumeAfterTwoPartUpdate_extra hRem hr
                        exact finalize_extra_resetRound h hE hEb hPub
          | _ => cases h
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | certifyOwnerElimination ownerRec src forms ls ca =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleCertifyOwnerElimination at h
        cases hPh : br.phase with
        | parkedForOwner rs tgt =>
          rw [hPh] at h
          cases tgt with
          | resumeTwoPartClosure hSha rem =>
            dsimp +zetaHave only at h
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · refine finalize_extra h hE ?_ ?_
                    · refine ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                      injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
          | _ => cases h
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | directRepair ownerRec st fx ca =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleDirectRepair at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases hPh : br.phase with
            | parkedForOwner rs tgt =>
              rw [hPh] at h; dsimp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · rename_i l' b' cs hem
                        obtain ⟨hEb, hPub⟩ := emitRepairCommitEffect_extra (fun _ => by decide) hem
                        exact finalize_extra h hE hEb hPub
            | _ => rw [hPh] at h; dsimp only at h; cases h
  | resumeAfterExternalFix ownerRec newHead cln fx mods ca =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleResumeAfterExternalFix at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases hpol : br.policy with
            | none => rw [hpol] at h; cases h
            | some pol =>
              rw [hpol] at h; dsimp only at h
              cases hPh : br.phase with
              | parkedForOwner rs tgt =>
                rw [hPh] at h; dsimp +zetaHave only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                          · split at h
                            · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                            · split at h
                              · cases h
                              · rename_i l' b' cs he
                                obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (fun _ => by decide) he
                                exact finalize_extra_resetRound h hE hEb hPub
              | _ => rw [hPh] at h; dsimp only at h; cases h
  | retryParkedStep ownerRec =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h; unfold handleRetryParkedStep at h
        split at h
        · cases h
        · dsimp +zetaHave only at h
          cases hPh : br.phase with
          | parkedForOwner rs tgt =>
            rw [hPh] at h
            cases tgt with
            | resumeWorktreePrepare subHead =>
              refine finalize_extra h hE ?_ ?_
              · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            | resumeResweepPrepare _ _ rem _ =>
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              refine finalize_extra h hE ?_ ?_
              · refine ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                  (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            | resumeSweepStep st hSha rem =>
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              dsimp only at h
              split at h
              · cases h
              · have hEff := ite_allCore_review_lint rem.isEmpty hRem
                generalize (if rem.isEmpty = true then CheckStep.allCore else rem) = effRem at h hEff
                split at h <;>
                (split at h
                 · cases h
                 · split at h
                   · cases h
                   · rename_i l' b' cs he
                     obtain ⟨hEb, hPub⟩ := enterSweepStep_extra hEff he
                     exact finalize_extra_resetRound h hE hEb hPub)
            | clearVerifyNoSurface hSha rem =>
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              dsimp only at h
              split at h <;>
              (split at h
               · cases h
               · split at h
                 · cases h
                 · rename_i l' b' cs he
                   obtain ⟨hEb, hPub⟩ := enterSweepStep_extra hRem he
                   exact finalize_extra_resetRound h hE hEb hPub)
            | resumePublish hSha =>
              dsimp only at h
              split at h
              · cases h
              · rename_i hStgEmp
                have hStgNil : br.stagedClosures = [] := by
                  cases hs : br.stagedClosures with
                  | nil => rfl
                  | cons _ _ => simp [hs] at hStgEmp
                split at h
                · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                · refine finalize_extra h hE ?_ ?_
                  · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                    injection hp with hp' _; subst hp'
                    simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    exact ⟨hm, hStgNil⟩
                  · intro rid hm
                    simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    exact ⟨hm, hStgNil⟩
            | resumeCI hSha prRef =>
              exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => by simp [isPublishCmdFor] at hm)
            | resumeTwoPartClosure _ _ | resumeCleanup _ => cases h
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | retryCleanup ownerRec =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleRetryCleanup at h
        split at h
        · cases h
        · cases hPh : br.phase with
          | parkedForOwner rs tgt =>
            rw [hPh] at h
            cases tgt with
            | resumeCleanup termOut =>
              dsimp only at h
              split at h
              · cases h
              · refine finalize_extra h hE ?_ ?_
                · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                  injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            | _ => cases h
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | overrideBlockingCI ownerRec rat =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleOverrideBlockingCI at h
        split at h
        · cases h
        · cases hPh : br.phase with
          | parkedForOwner rs tgt =>
            rw [hPh] at h
            cases tgt with
            | resumeCI hSha prRef =>
              dsimp only at h
              split at h
              · cases h
              · exact scheduleCleanupOrParkForSafety_extra hE h
            | _ => cases h
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | approveProtectedPathModification ownerRec rat =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h; unfold handleApproveProtectedPathModification at h
        split at h
        · cases h
        · cases hPh : br.phase with
          | parkedForOwner rs tgt =>
            rw [hPh] at h
            cases tgt with
            | resumeSweepStep st hSha rem =>
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              dsimp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i l' b' cs he
                  obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (ite_allCore_review_lint rem.isEmpty hRem) he
                  exact finalize_extra_resetRound h hE hEb hPub
            | _ => cases h
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | abortRun ownerRec reason =>
    dsimp only at h
    cases rid? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleAbortRun at h
        cases hPh : br.phase with
        | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ | awaitingEffect _ _ =>
          rw [hPh] at h; cases h
        | parkedForOwner rs tgt =>
          rw [hPh] at h
          cases tgt with
          | resumeCleanup out =>
            dsimp only at h
            split at h
            · cases h
            · split at h
              · cases h
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
          | resumeResweepPrepare _ _ _ _ =>
            dsimp only at h
            split at h
            · cases h
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
          | _ =>
            dsimp only at h
            split at h
            · cases h
            · split at h
              · split at h
                · split at h
                  · cases h
                  · refine finalize_extra h hE ?_ ?_
                    · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                      injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · split at h
                · split at h
                  · cases h
                  · refine finalize_extra h hE ?_ ?_
                    · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                      injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · split at h
                · split at h
                  · cases h
                  · refine finalize_extra h hE ?_ ?_
                    · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                      injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
        | sweeping _ _ _ | firstPrinciplesRCA _ _ _ | awaitingCI _ _ =>
          rw [hPh] at h; dsimp only at h
          split at h
          · cases h
          · split at h
            · split at h
              · split at h
                · cases h
                · refine finalize_extra h hE ?_ ?_
                  · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                    injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                  · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · split at h
              · split at h
                · cases h
                · refine finalize_extra h hE ?_ ?_
                  · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                    injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                  · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · split at h
              · split at h
                · cases h
                · refine finalize_extra h hE ?_ ?_
                  · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                    injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                  · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))

theorem extraInv_stepPersisted
    {s s' : KernelState} {nowMs : Nat} {ev : PersistedEvent} {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : stepPersisted s nowMs ev = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold stepPersisted at h
  cases ev with
  | effectCompleted key out =>
    exact extraInv_stepPersisted_effectCompleted hE h
  | reconcilePendingEffect key obs =>
    exact extraInv_stepPersisted_reconcile hE h
  | enterChangeSet req =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleEnterChangeSet at h; dsimp +zetaHave only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · refine finalize_extra h hE ?_ ?_
            · refine ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
              injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
  | resumeInterruptedStep rid obsHead cln =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleResumeInterruptedStep at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hPh : br.phase with
        | sweeping st rem hSha =>
          rw [hPh] at h; dsimp +zetaHave only at h
          have hRem : rem.contains .review = true → rem.contains .lint = true := by
            have := hBrE.1.1; rw [hPh] at this; exact this
          split at h
          · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _
              (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRem))
              (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
          · split at h
            · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · split at h
              · cases h
              · rename_i cs hc
                have hRwf : reviewRecheckWF (.sweeping st rem hSha) := by
                  have h1 := hBrE.1; rw [hPh] at h1; exact h1
                exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                  (fun rid hm => by rw [checkStepCommands_noPublish hc rid] at hm; cases hm)
        | firstPrinciplesRCA ids rem hSha =>
          rw [hPh] at h; dsimp +zetaHave only at h
          have hRem : rem.contains .review = true → rem.contains .lint = true := by
            have := hBrE.1.1; rw [hPh] at this; exact this
          split at h
          · exact finalize_extra h hE ⟨reviewRecheckWF_allCore_rem _ rfl (fun _ _ _ hp => (by cases hp)),
              fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
          · split at h
            · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · cases hpol : br.policy with
              | none => rw [hpol] at h; cases h
              | some pol =>
                rw [hpol] at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · have hRwf : reviewRecheckWF (.firstPrinciplesRCA ids rem hSha) := by
                      have h1 := hBrE.1; rw [hPh] at h1; exact h1
                    exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                      (fun _ hm => by simp [isPublishCmdFor] at hm)
        | awaitingCI hSha prRef =>
          rw [hPh] at h; dsimp only at h
          split at h
          · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
              fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
          · split at h
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => by simp [isPublishCmdFor] at hm)
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | authorResweep rid newHead actors =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleAuthorResweep at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hpol : br.policy with
        | none => rw [hpol] at h; cases h
        | some pol =>
          rw [hpol] at h; dsimp only at h
          cases hPh : br.phase with
          | parkedForOwner reasons tgt =>
            rw [hPh] at h
            cases tgt with
            | resumeTwoPartClosure parkedHead rem =>
              dsimp only at h
              have hRem : rem.contains .review = true → rem.contains .lint = true := by
                have := hBrE.1.1; rw [hPh] at this; exact this
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                          · refine finalize_extra h hE ?_ ?_
                            · refine ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                                (fun _ _ _ hp => (by cases hp)), fun p t rid' hp hm => ?_⟩
                              injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                            · intro rid' hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
            | _ => cases h
          | _ => rw [hPh] at h; cases h
  | cleanStepCompleted rid st hSha =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleCleanStepCompleted at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases st with
        | rebase | review | verify => cases h
        | document =>
          cases hPh : br.phase with
          | sweeping active rem swept =>
            rw [hPh] at h; dsimp only at h
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · rename_i l' b' cs ha
                  obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun hc => by cases hc) (fun hc => by cases hc) ha
                  exact finalize_extra h hE hEb hPub
          | _ => rw [hPh] at h; dsimp only at h; cases h
        | lint =>
          cases hPh : br.phase with
          | sweeping active rem swept =>
            rw [hPh] at h; dsimp only at h
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            split at h
            · cases h
            · rename_i hActNe
              have hAct : active = .lint := beq_iff_eq.mp (by simpa [bne] using hActNe)
              subst hAct
              have hNoRev : rem.contains .review = false := hBrE.1.2.2.2 rem swept hPh
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i l' b' cs ha
                  obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun _ => hNoRev) (fun hc => by cases hc) ha
                  exact finalize_extra h hE hEb hPub
          | _ => rw [hPh] at h; dsimp only at h; cases h
  | pass1AutoEditReported rid st kind hSha mods ed? defs nonDefs =>
    dsimp only at h
    split at h
    · cases h
    · unfold handlePass1AutoEditReported at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hpol : br.policy with
        | none => rw [hpol] at h; cases h
        | some pol =>
          rw [hpol] at h; dsimp only at h
          have hPass1Body : ∀ (rem : List CheckStep) (swept : CommitSha),
              br.phase = .sweeping st rem swept →
              (st = .document ∧ kind = .documentFactualDefect ∨
               st = .lint ∧ kind = .lintFactualDefect ∨
               st = .lint ∧ kind = .deterministicMechanicalFormat) →
              ExtraInv s' ∧ publishStagedEmpty s' cmds := by
            intro rem swept hPh hsk
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            have hNotLint : st = .lint → rem.contains .review = false := by
              intro hL; subst hL; exact hBrE.1.2.2.2 rem swept hPh
            have hFinish : ∀ {st0 : CheckStep} {emits : Bool}
                {sIng : KernelState} {br1 : BranchRunState} {openIds : List DefectId},
                ((match NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                  | some protNel =>
                    let parkRecheck := if hSha != swept then CheckStep.allCore else normalizeCheckSteps rem
                    .ok (finalizeTransition sIng sIng.ledger
                      { br1 with
                        stagedClosures := []
                        phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                          (.resumeSweepStep st0 hSha parkRecheck)
                        stepStartedAtMs := nowMs } nowMs [])
                  | none =>
                    let effectiveRecheck := if hSha != swept then CheckStep.allCore else rem
                    match NonEmptyList.ofList? openIds with
                    | some nel =>
                      match enterFirstPrinciplesRCA br1 nel effectiveRecheck hSha nowMs with
                      | .error err => .error err
                      | .ok (brRca, cs) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cs)
                    | none =>
                      match (nonDefs.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? with
                      | some fsrc =>
                        let flakeRecheck := if hSha != swept then CheckStep.allCore else normalizeCheckSteps rem
                        .ok (finalizeTransition sIng sIng.ledger
                          { br1 with
                            phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st0 fsrc))
                              (.resumeSweepStep st0 hSha flakeRecheck)
                            stepStartedAtMs := nowMs } nowMs [])
                      | none =>
                        if hSha != swept then
                          let brNext := if emits then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                          match enterSweepStep sIng.branchRuns sIng.ledger (s.seqNo + 1) brNext CheckStep.allCore hSha nowMs with
                          | .error err => .error err
                          | .ok (led', br', cs) => .ok (finalizeTransition sIng led' br' nowMs cs)
                        else
                          match advanceAfterCleanStep sIng.branchRuns sIng.ledger (s.seqNo + 1) br1 st0 rem hSha nowMs with
                          | .error err => .error err
                          | .ok (led', br', cs) => .ok (finalizeTransition sIng led' br' nowMs cs)) :
                  Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
                (st0 = .lint → rem.contains .review = false) →
                ExtraInv sIng →
                ExtraInv s' ∧ publishStagedEmpty s' cmds := by
              intro st0 emits sIng br1 openIds ht hNL hEIng
              cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
              | some protNel =>
                rw [hProt] at ht; dsimp only at ht
                exact finalize_extra ht hEIng ⟨reviewRecheckWF_nonSweep _
                  (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRem))
                  (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              | none =>
                rw [hProt] at ht; dsimp only at ht
                cases hOpen : NonEmptyList.ofList? openIds with
                | some nel =>
                  rw [hOpen] at ht; dsimp only at ht
                  split at ht
                  · cases ht
                  · rename_i brRca cs hRca
                    obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra (ite_allCore_review_lint _ hRem) hRca
                    exact finalize_extra ht hEIng hEb hPub
                | none =>
                  rw [hOpen] at ht; dsimp only at ht
                  split at ht
                  · exact finalize_extra ht hEIng ⟨reviewRecheckWF_nonSweep _
                      (ite_allCore_review_lint _ (normalizeCheckSteps_contains_review_lint rem hRem))
                      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · split at ht
                    · split at ht
                      · cases ht
                      · rename_i l' b' cs he
                        obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (fun _ => by decide) he
                        exact finalize_extra ht hEIng hEb hPub
                    · split at ht
                      · cases ht
                      · rename_i l' b' cs ha
                        obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem hNL (fun hc => by cases hc) ha
                        exact finalize_extra ht hEIng hEb hPub
            rcases hsk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rw [hPh] at h; dsimp only at h
              replace h := ite_error_eq_ok h
              replace h := ite_error_eq_ok h
              replace h := ite_error_eq_ok h
              cases hed : ed? with
              | none =>
                rw [hed] at h; dsimp only [Pass1AutoEditKind.emitsConfirmedDefect] at h
                split at h
                · cases h
                · rename_i sIng br1 openIds hIng
                  first
                  | (simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                     replace hIng := ite_error_eq_ok hIng
                     have hEIng := ingestConfirmedDefects_extra (s := { s with ledger := recordNonDefectFindings s.ledger nonDefs }) hE hIng
                     exact hFinish (st0 := _) (emits := true) h hNotLint hEIng)
                  | (simp only [Bool.not_false, ite_true] at hIng
                     replace hIng := ite_error_eq_ok hIng
                     injection hIng with hp; injection hp with h1 _; subst h1
                     exact hFinish (st0 := _) (emits := false) h hNotLint hE)
              | some ed =>
                rw [hed] at h; dsimp only at h
                cases hv : validateActorsCompatibleWithExistingCertifiers
                    { s with ledger := recordNonDefectFindings s.ledger nonDefs } (br.changes.map (·.changeId)) [ed] with
                | error _ => rw [hv] at h; cases h
                | ok _ =>
                  rw [hv] at h; dsimp only [Pass1AutoEditKind.emitsConfirmedDefect] at h
                  split at h
                  · cases h
                  · rename_i sIng br1 openIds hIng
                    first
                    | (simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                       replace hIng := ite_error_eq_ok hIng
                       have hEIng := ingestConfirmedDefects_extra (s := { s with ledger := recordNonDefectFindings s.ledger nonDefs }) hE hIng
                       exact hFinish (st0 := _) (emits := true) h hNotLint hEIng)
                    | (simp only [Bool.not_false, ite_true] at hIng
                       replace hIng := ite_error_eq_ok hIng
                       injection hIng with hp; injection hp with h1 _; subst h1
                       exact hFinish (st0 := _) (emits := false) h hNotLint hE)
          cases st with
          | rebase | review | verify => cases h
          | document =>
            cases kind with
            | lintFactualDefect | deterministicMechanicalFormat => cases h
            | documentFactualDefect =>
              cases hPh : br.phase with
              | sweeping active rem swept =>
                cases active with
                | document => exact hPass1Body rem swept hPh (.inl ⟨rfl, rfl⟩)
                | rebase | review | verify | lint => rw [hPh] at h; cases h
              | _ => rw [hPh] at h; cases h
          | lint =>
            cases kind with
            | documentFactualDefect => cases h
            | lintFactualDefect =>
              cases hPh : br.phase with
              | sweeping active rem swept =>
                cases active with
                | lint => exact hPass1Body rem swept hPh (.inr (.inl ⟨rfl, rfl⟩))
                | rebase | review | document | verify => rw [hPh] at h; cases h
              | _ => rw [hPh] at h; cases h
            | deterministicMechanicalFormat =>
              cases hPh : br.phase with
              | sweeping active rem swept =>
                cases active with
                | lint => exact hPass1Body rem swept hPh (.inr (.inr ⟨rfl, rfl⟩))
                | rebase | review | document | verify => rw [hPh] at h; cases h
              | _ => rw [hPh] at h; cases h
  | reviewStepReported rid report =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleReviewStepReported at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hPh : br.phase with
        | sweeping active rem swept =>
          rw [hPh] at h
          cases active with
          | rebase | document | verify | lint => cases h
          | review =>
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            dsimp only at h
            split at h
            · cases h
            · cases hpol : br.policy with
              | none => rw [hpol] at h; cases h
              | some pol =>
                rw [hpol] at h; dsimp +zetaHave only at h
                split at h
                · cases h
                · rename_i sIng br1 openIds hIng
                  have hEIng : ExtraInv sIng := by
                    split at hIng
                    · exact ingestConfirmedDefects_extra hE hIng
                    · cases hIng; exact hE
                  split at h
                  · split at h
                    · cases h
                    · rename_i brRca cs hRca
                      obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra hRem hRca
                      exact finalize_extra h hEIng hEb hPub
                  · split at h
                    · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                        fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · rename_i l' b' cs ha
                          obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun hc => by cases hc) (fun hc => by cases hc) ha
                          exact finalize_extra h hEIng hEb hPub
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | verifyStepReported rid report =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleVerifyStepReported at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hPh : br.phase with
        | sweeping active rem swept =>
          rw [hPh] at h
          cases active with
          | rebase | review | document | lint => cases h
          | verify =>
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            have hNoRev : rem.contains .review = false := hBrE.1.2.2.1 rem swept hPh
            dsimp only at h
            split at h
            · cases h
            · cases hpol : br.policy with
              | none => rw [hpol] at h; cases h
              | some pol =>
                rw [hpol] at h; dsimp only at h
                cases hvd : report.verdict with
                | noGo claims =>
                  rw [hvd] at h; dsimp only at h; unfold handleVerifyNoGo at h; dsimp +zetaHave only at h
                  split at h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                      fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · split at h
                    · cases h
                    · rename_i sIng br1 openIds hIng
                      have hEIng := ingestConfirmedDefects_extra hE hIng
                      split at h
                      · split at h
                        · cases h
                        · rename_i brRca cs hRca
                          obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra hRem hRca
                          exact finalize_extra h hEIng hEb hPub
                      · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                          fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                | inconclusive reason =>
                  rw [hvd] at h; dsimp only at h; unfold handleVerifyInconclusive at h; dsimp only at h
                  split at h
                  · cases h
                  · rename_i sIng br1 openIds hIng
                    have hEIng : ExtraInv sIng := by
                      split at hIng
                      · exact ingestConfirmedDefects_extra hE hIng
                      · cases hIng; exact hE
                    split at h
                    · split at h
                      · cases h
                      · rename_i brRca cs hRca
                        obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra hRem hRca
                        exact finalize_extra h hEIng hEb hPub
                    · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                        fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                | noSurface claims =>
                  rw [hvd] at h; dsimp only at h; unfold handleVerifyNoSurface at h; dsimp only at h
                  replace h := ite_error_eq_ok h
                  replace h := ite_error_eq_ok h
                  split at h
                  · cases h
                  · rename_i sIng br1 openIds hIng
                    have hEIng : ExtraInv sIng := by
                      split at hIng
                      · exact ingestConfirmedDefects_extra hE hIng
                      · cases hIng; exact hE
                    split at h
                    · split at h
                      · cases h
                      · rename_i brRca cs hRca
                        obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra hRem hRca
                        exact finalize_extra h hEIng hEb hPub
                    · split at h
                      · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                          fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                      · split at h
                        · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · split at h
                          · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                              fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                          · split at h
                            · split at h
                              · cases h
                              · rename_i l' b' cs ha
                                obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun hc => by cases hc) (fun hc => by cases hc) ha
                                exact finalize_extra h hEIng hEb hPub
                            · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                | go claims _ =>
                  rw [hvd] at h; dsimp only at h; unfold handleVerifyGo at h; dsimp only at h
                  replace h := ite_error_eq_ok h
                  replace h := ite_error_eq_ok h
                  replace h := ite_error_eq_ok h
                  split at h
                  · cases h
                  · rename_i sIng br1 openIds hIng
                    have hEIng : ExtraInv sIng := by
                      split at hIng
                      · exact ingestConfirmedDefects_extra hE hIng
                      · cases hIng; exact hE
                    split at h
                    · split at h
                      · cases h
                      · rename_i brRca cs hRca
                        obtain ⟨hEb, hPub⟩ := enterFirstPrinciplesRCA_extra hRem hRca
                        exact finalize_extra h hEIng hEb hPub
                    · split at h
                      · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                          fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                      · split at h
                        · exact finalize_extra h hEIng ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                            fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                        · split at h
                          · cases h
                          · rename_i l' b' cs ha
                            obtain ⟨hEb, hPub⟩ := advanceAfterCleanStep_extra hRem (fun hc => by cases hc) (fun _ => hNoRev) ha
                            exact finalize_extra h hEIng hEb hPub
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | submitClosureProposals rid props =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleSubmitClosureProposals at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        have hPhase : ∀ priorReasons rem hSha,
            (match br.phase with
              | .firstPrinciplesRCA _ r hd => (Except.ok ([], r, hd) : Except DomainRejection _)
              | .parkedForOwner rs (.resumeTwoPartClosure hd r) => Except.ok (rs.toList, r, hd)
              | other => Except.error (.invalidPhase "firstPrinciplesRCA or parkedForOwner(resumeTwoPartClosure)" (reprStr other))) =
            .ok (priorReasons, rem, hSha) →
            rem.contains .review = true → rem.contains .lint = true := by
          intro pr rem hSha hp
          have h1 := hBrE.1.1
          cases hBph : br.phase with
          | firstPrinciplesRCA _ r hd =>
            rw [hBph] at hp h1; cases hp; exact h1
          | parkedForOwner rs tgt =>
            rw [hBph] at hp h1
            cases tgt with
            | resumeTwoPartClosure hd r => cases hp; exact h1
            | _ => cases hp
          | _ => rw [hBph] at hp; cases hp
        split at h
        · cases h
        · rename_i priorReasons rem hSha hpInfo
          have hRem := hPhase priorReasons rem hSha hpInfo
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i acc _
                split at h
                · split at h
                  · cases h
                  · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                      (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                · split at h
                  · unfold parkSubmitProposals at h; dsimp +zetaHave only at h
                    split at h
                    · cases h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                        (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                  · cases hu : acc.firstUnverified? with
                    | some tup =>
                      rw [hu] at h; dsimp only at h
                      split at h
                      · cases h
                      · split at h
                        · cases h
                        · refine finalize_extra h hE ?_ ?_
                          · have hVr : (if (!acc.repairDefectIds.isEmpty && !rem.isEmpty) = true then rem else CheckStep.allCore).contains .review = true →
                                (if (!acc.repairDefectIds.isEmpty && !rem.isEmpty) = true then rem else CheckStep.allCore).contains .lint = true := by
                              cases (!acc.repairDefectIds.isEmpty && !rem.isEmpty)
                              · intro _; simp only [Bool.false_eq_true, ↓reduceIte]; decide
                              · simpa using hRem
                            refine ⟨reviewRecheckWF_nonSweep _ hVr (fun _ _ _ hp => (by cases hp)), fun p t rid hp hm => ?_⟩
                            injection hp with hp' _; subst hp'; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                          · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
                    | none =>
                      rw [hu] at h; dsimp only at h
                      split at h
                      · unfold dispatchSubmitRepair at h
                        cases hpol : br.policy with
                        | none => rw [hpol] at h; cases h
                        | some pol =>
                          rw [hpol] at h; dsimp +zetaHave only at h
                          split at h
                          · split at h
                            · cases h
                            · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ (normalizeCheckSteps_contains_review_lint rem hRem)
                                (fun _ _ _ hp => (by cases hp)), fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                          · cases hfx : acc.firstFixer? with
                            | none => rw [hfx] at h; cases h
                            | some fx =>
                              rw [hfx] at h; dsimp only at h
                              split at h
                              · cases h
                              · split at h
                                · cases h
                                · split at h
                                  · cases h
                                  · rename_i l' b' cs hem
                                    obtain ⟨hEb, hPub⟩ := emitRepairCommitEffect_extra (fun _ => by decide) hem
                                    exact finalize_extra h hE hEb hPub
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                          · rename_i l' b' cs he
                            obtain ⟨hEb, hPub⟩ := enterSweepStep_extra (ite_allCore_review_lint _ hRem) he
                            by_cases hPk : br.phase.isParked = true
                            · simp only [hPk, ↓reduceIte] at h
                              exact finalize_extra_resetRound h hE hEb hPub
                            · simp only [hPk, Bool.false_eq_true, ↓reduceIte] at h
                              exact finalize_extra h hE hEb hPub
  | forgeCIReported rid ci =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleForgeCIReported at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h
        cases hPh : br.phase with
        | awaitingCI aHead aPr =>
          rw [hPh] at h; dsimp only at h
          split at h
          · cases h
          · cases ci with
            | checksPassed _ | noCiConfigured _ =>
              exact scheduleCleanupOrParkForSafety_extra hE h
            | checksPending _ =>
              dsimp only at h
              split at h
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => by simp [isPublishCmdFor] at hm)
            | emptyChecksRefused _ =>
              dsimp only at h
              split at h
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => by simp [isPublishCmdFor] at hm)
              · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                  fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
            | reviewBotParked _ _ | checksFailed _ _ =>
              exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
        | _ => rw [hPh] at h; dsimp only at h; cases h
  | ejectChange rid cid _ =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleEjectChange at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        have hBrE := hE br (requireBranchRun_mem hReq)
        rw [hReq] at h; dsimp only at h
        cases hPh : br.phase with
        | sweeping st rem hSha =>
          rw [hPh] at h; dsimp +zetaHave only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · have hRwf : reviewRecheckWF (.sweeping st rem hSha) := by
                  have h1 := hBrE.1; rw [hPh] at h1; exact h1
                exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                  (fun _ hm => (by cases hm))
        | firstPrinciplesRCA ids rem hSha =>
          rw [hPh] at h; dsimp +zetaHave only at h
          have hRem : rem.contains .review = true → rem.contains .lint = true := by
            have := hBrE.1.1; rw [hPh] at this; exact this
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · exact finalize_extra h hE ⟨reviewRecheckWF_nonSweep _ hRem (fun _ _ _ hp => (by cases hp)),
                    fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))
                · split at h
                  · cases h
                  · rename_i l' b' cs hr
                    obtain ⟨hEb, hPub⟩ := resumeAfterTwoPartUpdate_extra hRem hr
                    exact finalize_extra h hE hEb hPub
        | parkedForOwner rs tgt =>
          rw [hPh] at h
          cases tgt with
          | resumeTwoPartClosure hSha rem =>
            dsimp +zetaHave only at h
            have hRem : rem.contains .review = true → rem.contains .lint = true := by
              have := hBrE.1.1; rw [hPh] at this; exact this
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · rename_i l' b' cs hr
                    obtain ⟨hEb, hPub⟩ := resumeAfterTwoPartUpdate_extra hRem hr
                    exact finalize_extra_resetRound h hE hEb hPub
          | clearVerifyNoSurface hSha rem =>
            dsimp +zetaHave only at h
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · have hRwf : reviewRecheckWF (.parkedForOwner rs (.clearVerifyNoSurface hSha rem)) := by
                    have h1 := hBrE.1; rw [hPh] at h1; exact h1
                  exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                    (fun _ hm => (by cases hm))
          | resumeWorktreePrepare hSha =>
            dsimp +zetaHave only at h
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · have hRwf : reviewRecheckWF (.parkedForOwner rs (.resumeWorktreePrepare hSha)) := by
                    have h1 := hBrE.1; rw [hPh] at h1; exact h1
                  exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                    (fun _ hm => (by cases hm))
          | resumeSweepStep st hSha rem =>
            dsimp +zetaHave only at h
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · have hRwf : reviewRecheckWF (.parkedForOwner rs (.resumeSweepStep st hSha rem)) := by
                    have h1 := hBrE.1; rw [hPh] at h1; exact h1
                  exact finalize_extra h hE ⟨hRwf, fun _ _ _ hp => (by cases hp)⟩
                    (fun _ hm => (by cases hm))
          | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ => cases h
        | _ => rw [hPh] at h; cases h
  | ownerDecided rid? dec =>
    dsimp only at h
    split at h
    · cases h
    · exact extraInv_stepPersisted_owner hE h
  | recordGateEscape esc =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleRecordGateEscape at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              exact ⟨hE, publishStagedEmpty_nil _⟩
  | reapOrphanRun req =>
    dsimp only at h
    split at h
    · cases h
    · unfold handleReapOrphanRun at h
      cases hReq : requireBranchRun s req.runId with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h
        cases hLock : req.lockState with
        | held => rw [hLock] at h; cases h
        | unlockedOrMissing =>
          rw [hLock] at h; dsimp only at h
          cases hKind : orphanRunKindOfPhase br.phase with
          | none => rw [hKind] at h; cases h
          | some kind =>
            rw [hKind] at h; dsimp only at h
            split at h
            · cases h
            · cases hWt : orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
              | error _ => rw [hWt] at h; cases h
              | ok _ =>
                rw [hWt] at h; dsimp only at h
                cases hTrig : orphanReapTrigger? kind req.branchState br.lastActivityAtMs nowMs req.retentionMs with
                | none => rw [hTrig] at h; cases h
                | some _ =>
                  rw [hTrig] at h; dsimp only at h
                  split at h
                  · cases h
                  · split at h
                    · cases h
                    · exact finalize_extra h hE ⟨reviewRecheckWF_nil_rem _ rfl (fun _ _ _ hp => (by cases hp)),
                        fun _ _ _ hp => (by cases hp)⟩ (fun _ hm => (by cases hm))

theorem extraInv_step
    {s s' : KernelState} {nowMs : Nat} {ev : InputEvent} {cmds : List EffectCommand}
    (hE : ExtraInv s)
    (h : step s nowMs ev = .ok (.appended s' cmds)) :
    ExtraInv s' ∧ publishStagedEmpty s' cmds := by
  unfold step at h; dsimp only at h
  split at h
  · cases h
  · exact extraInv_stepPersisted hE h

theorem extraInv_of_reachable {ownership : RepoOwnership} {s : KernelState}
    (hReach : Reachable ownership s) : ExtraInv s := by
  induction hReach with
  | init => intro _ hm; cases hm
  | step _ hStep ih => exact (extraInv_step ih hStep).1

end

end VandVCore.Proofs
