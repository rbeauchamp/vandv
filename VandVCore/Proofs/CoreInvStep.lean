module

public import VandVCore.Proofs.CoreInvOwner

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

def noPushCmd (cmds : List EffectCommand) : Prop :=
  ∀ rid w, .pushWithSafety rid w ∉ cmds

theorem noPushCmd_nil : noPushCmd [] := by
  intro _ _ h; cases h

theorem noPushCmd_append {xs ys : List EffectCommand} (hx : noPushCmd xs) (hy : noPushCmd ys) :
    noPushCmd (xs ++ ys) := by
  intro rid w hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact hx rid w h1
  · exact hy rid w h2

theorem findBranchRunByRunId?_of_mem_coreInv
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    (hInv : CoreInv ownership s) (hmem : br ∈ s.branchRuns) :
    findBranchRunByRunId? s br.runId = some br := by
  unfold findBranchRunByRunId?
  cases hf : s.branchRuns.find? (fun x => x.runId == br.runId) with
  | none =>
    have hbad := List.find?_eq_none.mp hf br hmem
    simp at hbad
  | some b =>
    have hbIn := List.mem_of_find?_eq_some hf
    have hEq : b.runId = br.runId := beq_iff_eq.mp (by simpa using List.find?_some hf)
    exact congrArg some (mem_eq_of_map_nodup hInv.runIdsNodup hbIn hmem hEq)

theorem requireBranchRun_eq_find {s : KernelState} {rid : RunId} {br : BranchRunState}
    (h : requireBranchRun s rid = .ok br) :
    findBranchRunByRunId? s rid = some br := by
  unfold requireBranchRun at h
  cases hf : findBranchRunByRunId? s rid with
  | none => rw [hf] at h; cases h
  | some b => rw [hf] at h; cases h; rfl

theorem isValidArchiveRef_not_isEmpty {a : String} (h : isValidArchiveRef a = true) :
    (!a.isEmpty) = true := by
  cases he : a.isEmpty with
  | false => rfl
  | true =>
    have ha : a = "" := String.isEmpty_iff.mp he
    subst ha
    have hfalse : isValidArchiveRef "" = false := by decide
    rw [hfalse] at h
    cases h

theorem ok_finalize_disp_spec
    {s : KernelState} {led : RepoLedger} {br : BranchRunState} {nowMs : Nat}
    {cmds : List EffectCommand} {disp : StepJournalDisposition}
    (h : (Except.ok (finalizeTransition s led br nowMs cmds) : Except DomainRejection StepJournalDisposition) = .ok disp)
    (hNo : noPushCmd cmds) :
    ∃ s' cmds', disp = .appended s' cmds' ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds' := by
  cases h
  exact ⟨_, _, rfl, rfl, hNo⟩

theorem ok_finalize_disp_spec_seq
    {s s0 : KernelState} {led : RepoLedger} {br : BranchRunState} {nowMs : Nat}
    {cmds : List EffectCommand} {disp : StepJournalDisposition}
    (hSeq : s.seqNo = s0.seqNo)
    (h : (Except.ok (finalizeTransition s led br nowMs cmds) : Except DomainRejection StepJournalDisposition) = .ok disp)
    (hNo : noPushCmd cmds) :
    ∃ s' cmds', disp = .appended s' cmds' ∧ s'.seqNo = s0.seqNo + 1 ∧ noPushCmd cmds' := by
  cases h
  exact ⟨_, _, rfl, by simp [hSeq], hNo⟩

theorem checkStepCommands_noPush
    {br : BranchRunState} {st : CheckStep} {headSha : CommitSha} {cmds : List EffectCommand}
    (h : checkStepCommands br st headSha = .ok cmds) :
    noPushCmd cmds := by
  unfold checkStepCommands at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp only at h
    cases st with
    | rebase =>
      cases h
      intro _ _ hm; simp at hm
    | document =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hn : resolveStepNeutralization pol .readOnlyDocument wtId with
        | error _ => rw [hn] at h; cases h
        | ok neut => rw [hn] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm
    | review =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hn : resolveStepNeutralization pol .readOnlyReview wtId with
        | error _ => rw [hn] at h; cases h
        | ok neut => rw [hn] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm
    | verify =>
      cases hw : requireActiveWorktreeId br with
      | error _ => rw [hw] at h; cases h
      | ok wtId =>
        rw [hw] at h; dsimp only at h
        cases hn : resolveStepNeutralization pol .readOnlyVerify wtId with
        | error _ => rw [hn] at h; cases h
        | ok neut =>
          rw [hn] at h; dsimp only at h; cases h
          refine noPushCmd_append (noPushCmd_append ?_ ?_) (fun _ _ hm => by simp at hm)
          · cases pol.testsAsEvidence with
            | allow => exact noPushCmd_nil
            | forbid listCmd? _ =>
              cases listCmd? with
              | none => exact noPushCmd_nil
              | some _ => intro _ _ hm; simp at hm
          · cases pol.commands.verify with
            | none => exact noPushCmd_nil
            | some _ => intro _ _ hm; simp at hm
    | lint =>
      cases hl : pol.commands.lint with
      | some _ => rw [hl] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm
      | none =>
        rw [hl] at h; dsimp only at h
        cases hf : pol.commands.format with
        | some _ => rw [hf] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm
        | none =>
          rw [hf] at h; dsimp only at h
          cases hw : requireActiveWorktreeId br with
          | error _ => rw [hw] at h; cases h
          | ok wtId =>
            rw [hw] at h; dsimp only at h
            cases hn : resolveStepNeutralization pol .readOnlyLint wtId with
            | error _ => rw [hn] at h; cases h
            | ok neut => rw [hn] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm

theorem enterFirstPrinciplesRCA_noPush
    {br br' : BranchRunState} {ids : NonEmptyList DefectId} {rem : List CheckStep}
    {headSha : CommitSha} {nowMs : Nat} {cmds : List EffectCommand}
    (h : enterFirstPrinciplesRCA br ids rem headSha nowMs = .ok (br', cmds)) :
    noPushCmd cmds := by
  unfold enterFirstPrinciplesRCA at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp only at h
    cases hw : requireActiveWorktreeId br with
    | error _ => rw [hw] at h; cases h
    | ok wtId =>
      rw [hw] at h; dsimp only at h
      cases hn : resolveStepNeutralization pol .readOnlyRca wtId with
      | error _ => rw [hn] at h; cases h
      | ok neut => rw [hn] at h; dsimp only at h; cases h; intro _ _ hm; simp at hm

theorem emitRepairCommitEffect_noPush
    {led led' : RepoLedger} {nextSeq nowMs : Nat} {br br' : BranchRunState}
    {step : CheckStep} {fixer : ActorId} {headSha : CommitSha} {nextRecheck : List CheckStep}
    {cmds : List EffectCommand}
    (h : emitRepairCommitEffect led nextSeq br step fixer headSha nextRecheck nowMs = .ok (led', br', cmds)) :
    noPushCmd cmds := by
  unfold emitRepairCommitEffect at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp only at h
    cases hw : requireCleanPipelineCustody br with
    | error _ => rw [hw] at h; cases h
    | ok wtId =>
      rw [hw] at h; dsimp only at h
      cases hn : resolveStepNeutralization pol (.fixerRepair step fixer) wtId with
      | error _ => rw [hn] at h; cases h
      | ok neut => rw [hn] at h; dsimp only at h; cases h; intro _ _ hm; simp [mkPendingEffectAtSeq] at hm

theorem scheduleCleanupOrParkForSafety_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {br : BranchRunState}
    {headSha : CommitSha} {termOutcome : TerminalOutcomeKind} {resetRound : Bool}
    {disp : StepJournalDisposition}
    (h : scheduleCleanupOrParkForSafety s nowMs nextSeq br headSha termOutcome resetRound = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold scheduleCleanupOrParkForSafety at h
  cases hcust : br.custody with
  | none => rw [hcust] at h; cases h
  | some c =>
    rw [hcust] at h
    cases c with
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at h
      cases hw : validateWorktreeId wtId with
      | error _ => rw [hw] at h; cases h
      | ok cleanWtId =>
        rw [hw] at h; dsimp only at h
        split at h
        · exact ok_finalize_disp_spec h noPushCmd_nil
        · exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at h
      cases hw : validateWorktreeId wtId with
      | error _ => rw [hw] at h; cases h
      | ok cleanWtId =>
        rw [hw] at h; dsimp only at h
        split at h
        · exact ok_finalize_disp_spec h noPushCmd_nil
        · exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
    | userOwned _ | custodyReturned _ _ => cases h

theorem enterSweepStep_noPush
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {rem : List CheckStep} {headSha : CommitSha}
    {cmds : List EffectCommand}
    (h : enterSweepStep runs led nextSeq br rem headSha nowMs = .ok (led', br', cmds)) :
    noPushCmd cmds := by
  unfold enterSweepStep at h
  dsimp only at h
  cases hnx : nextSweepStep? (normalizeCheckSteps rem) with
  | some st =>
    rw [hnx] at h
    cases st with
    | rebase =>
      dsimp only at h
      cases hpol : br.policy with
      | none => rw [hpol] at h; cases h
      | some pol => rw [hpol] at h; dsimp only at h; cases h; intro _ _ hm; simp [mkPendingEffectAtSeq] at hm
    | document | review | verify | lint =>
      dsimp only at h
      cases hc : checkStepCommands br _ headSha with
      | error _ => rw [hc] at h; cases h
      | ok cs => rw [hc] at h; dsimp only at h; cases h; exact checkStepCommands_noPush hc
  | none =>
    rw [hnx] at h
    cases hcom : commitStagedClosures runs led br headSha with
    | error _ => rw [hcom] at h; cases h
    | ok res =>
      rw [hcom] at h; dsimp only at h
      cases res with
      | needsRepair rs => cases h; exact noPushCmd_nil
      | needsVerifyUpstream _ _ _ _ _ => cases h; intro _ _ hm; simp [mkPendingEffectAtSeq] at hm
      | committed lC bC stagedPrs =>
        dsimp +zetaHave only at h
        cases hNel : NonEmptyList.ofList? (stagedPrs ++ collectUnresolvedParkingReasons lC.sm1 bC.defects).eraseDups with
        | some rs => rw [hNel] at h; cases h; exact noPushCmd_nil
        | none => rw [hNel] at h; cases h; intro _ _ hm; simp [mkPendingEffectAtSeq] at hm

theorem advanceAfterCleanStep_noPush
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {step : CheckStep} {rem : List CheckStep}
    {headSha : CommitSha} {lintCov : Bool} {cmds : List EffectCommand}
    (h : advanceAfterCleanStep runs led nextSeq br step rem headSha nowMs lintCov = .ok (led', br', cmds)) :
    noPushCmd cmds :=
  enterSweepStep_noPush h

theorem dispatchResumeRepair_noPush
    {s : KernelState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {headSha : CommitSha} {normRem : List CheckStep}
    {enforceAuto : Bool} {acc : StagedFoldAcc} {cmds : List EffectCommand}
    (h : dispatchResumeRepair s led nextSeq br headSha normRem nowMs enforceAuto acc = .ok (led', br', cmds)) :
    noPushCmd cmds := by
  unfold dispatchResumeRepair at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp +zetaHave only at h
    split at h
    · cases h; exact noPushCmd_nil
    · split at h
      · cases h; exact noPushCmd_nil
      · split at h <;>
        (split at h
         · cases h; exact noPushCmd_nil
         · cases hfx : acc.firstFixer? with
           | none => rw [hfx] at h; dsimp only at h; cases h; exact noPushCmd_nil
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
                 | authorFixerConflict a => cases h; exact noPushCmd_nil
                 | _ => cases h
               | _ => cases h
             | ok u =>
               rw [hv] at h; dsimp only at h
               exact emitRepairCommitEffect_noPush h)

theorem resumeAfterTwoPartUpdate_noPush
    {s : KernelState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {headSha : CommitSha} {rem : List CheckStep}
    {priorEff : List ParkingReason} {allowAuto postUn : Bool} {cmds : List EffectCommand}
    (h : resumeAfterTwoPartUpdate s led nextSeq br headSha rem nowMs priorEff allowAuto postUn = .ok (led', br', cmds)) :
    noPushCmd cmds := by
  unfold resumeAfterTwoPartUpdate at h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact noPushCmd_nil
    · exact enterSweepStep_noPush h
  · dsimp only at h
    cases hf : foldStagedProposals s.branchRuns led br headSha true [] (initStagedFoldAcc led br) (orderProposalsForEval br.stagedClosures) with
    | error _ => rw [hf] at h; cases h
    | ok acc =>
      rw [hf] at h; dsimp only at h
      split at h
      · cases h; exact noPushCmd_nil
      · cases hunv : acc.firstUnverified? with
        | some u =>
          rw [hunv] at h; dsimp only at h
          rcases u with ⟨src, forms, landedSha, certRec, churnAck⟩
          cases h; intro _ _ hm; simp [mkPendingEffectAtSeq] at hm
        | none =>
          rw [hunv] at h; dsimp only at h
          split at h
          · exact dispatchResumeRepair_noPush h
          · exact enterSweepStep_noPush h

theorem ingestConfirmedDefects_seqNo
    {s sIng : KernelState} {led : RepoLedger} {br br1 : BranchRunState}
    {headSha : CommitSha} {findings : List ConfirmedDefectFinding} {openIds : List DefectId}
    (h : ingestConfirmedDefects s led br headSha findings = .ok (sIng, br1, openIds)) :
    sIng.seqNo = s.seqNo := by
  unfold ingestConfirmedDefects at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

theorem handleEnterChangeSet_disp_spec
    {s : KernelState} {nowMs : Nat} {req : GateEntryRequest} {disp : StepJournalDisposition}
    (h : handleEnterChangeSet s nowMs (s.seqNo + 1) req = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleEnterChangeSet at h
  cases hpre : checkEntryPreconditions s req with
  | error _ => rw [hpre] at h; cases h
  | ok u =>
    rw [hpre] at h; dsimp only at h
    cases hm : mergeEntryChanges s s.ledger req.changes.toList with
    | error _ => rw [hm] at h; cases h
    | ok res1 =>
      rw [hm] at h; dsimp only at h; rcases res1 with ⟨led1, mergedChanges⟩
      cases hs : splitTransferEjectedDefects s (req.changes.toList.map (·.changeId)) [] [] led1.ejectedDefects with
      | error _ => rw [hs] at h; cases h
      | ok res2 =>
        rw [hs] at h; dsimp only at h; rcases res2 with ⟨transferred, remainingEjected⟩
        exact ok_finalize_disp_spec h (fun _ _ hmem => by simp [mkPendingEffectAtSeq] at hmem)

theorem handleResumeInterruptedStep_disp_spec
    {s : KernelState} {nowMs : Nat} {runId : RunId} {obs : CommitSha}
    {cl : WorktreeCleanliness} {disp : StepJournalDisposition}
    (h : handleResumeInterruptedStep s nowMs runId obs cl = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleResumeInterruptedStep at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hph : br.phase with
    | sweeping activeStep pendingRecheck sweptHead =>
      rw [hph] at h; dsimp only at h
      split at h
      · exact ok_finalize_disp_spec h noPushCmd_nil
      · split at h
        · exact ok_finalize_disp_spec h noPushCmd_nil
        · cases hc : checkStepCommands br activeStep sweptHead with
          | error _ => rw [hc] at h; cases h
          | ok cs => rw [hc] at h; dsimp only at h; exact ok_finalize_disp_spec h (checkStepCommands_noPush hc)
    | firstPrinciplesRCA _ pendingRecheck sweptHead =>
      rw [hph] at h; dsimp only at h
      split at h
      · exact ok_finalize_disp_spec h noPushCmd_nil
      · split at h
        · exact ok_finalize_disp_spec h noPushCmd_nil
        · cases hpol : br.policy with
          | none => rw [hpol] at h; cases h
          | some pol =>
            rw [hpol] at h; dsimp only at h
            cases hw : requireActiveWorktreeId br with
            | error _ => rw [hw] at h; cases h
            | ok wtId =>
              rw [hw] at h; dsimp only at h
              cases hn : resolveStepNeutralization pol .readOnlyRca wtId with
              | error _ => rw [hn] at h; cases h
              | ok neut => rw [hn] at h; dsimp only at h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp at hm)
    | awaitingCI headSha prRef =>
      rw [hph] at h; dsimp only at h
      split at h
      · exact ok_finalize_disp_spec h noPushCmd_nil
      · split at h
        · exact ok_finalize_disp_spec h noPushCmd_nil
        · exact ok_finalize_disp_spec h (fun _ _ hm => by simp at hm)
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem handleCleanStepCompleted_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId} {step : CheckStep}
    {headSha : CommitSha} {disp : StepJournalDisposition}
    (h : handleCleanStepCompleted s nowMs nextSeq runId step headSha = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleCleanStepCompleted at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases step with
    | rebase | review | verify => cases h
    | document | lint =>
      cases hph : br.phase with
      | sweeping activeStep pendingRecheck sweptHead =>
        rw [hph] at h; dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases ha : advanceAfterCleanStep s.branchRuns s.ledger nextSeq br _ pendingRecheck headSha nowMs with
            | error _ => rw [ha] at h; cases h
            | ok res =>
              rw [ha] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩
              exact ok_finalize_disp_spec h (advanceAfterCleanStep_noPush ha)
      | _ => rw [hph] at h; dsimp only at h; cases h

theorem handlePass1AutoEditReported_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId} {step : CheckStep}
    {kind : Pass1AutoEditKind} {headSha : CommitSha} {mods : List String}
    {ed? : Option ActorId} {defs : List ConfirmedDefectFinding}
    {nonDefs : List GateFinding} {disp : StepJournalDisposition}
    (h : handlePass1AutoEditReported s nowMs nextSeq runId step kind headSha mods ed? defs nonDefs = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handlePass1AutoEditReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hpol : br.policy with
    | none => rw [hpol] at h; cases h
    | some pol =>
      rw [hpol] at h; dsimp only at h
      have hSweepBody : ∀ (pendingRecheck : List CheckStep) (sweptHead : CommitSha),
          br.phase = .sweeping step pendingRecheck sweptHead →
          (step = .document ∧ kind = .documentFactualDefect ∨
           step = .lint ∧ kind = .lintFactualDefect ∨
           step = .lint ∧ kind = .deterministicMechanicalFormat) →
          ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
        intro pendingRecheck sweptHead hph hsk
        have hFinish : ∀ {st : CheckStep} {emits : Bool}
            {sIng : KernelState} {br1 : BranchRunState} {openIds : List DefectId},
            ((match NonEmptyList.ofList? (matchProtectedPaths pol mods) with
              | some protNel =>
                let parkRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                .ok (finalizeTransition sIng sIng.ledger
                  { br1 with
                    stagedClosures := []
                    phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                      (.resumeSweepStep st headSha parkRecheck)
                    stepStartedAtMs := nowMs } nowMs [])
              | none =>
                let effectiveRecheck := if headSha != sweptHead then CheckStep.allCore else pendingRecheck
                match NonEmptyList.ofList? openIds with
                | some nel =>
                  match enterFirstPrinciplesRCA br1 nel effectiveRecheck headSha nowMs with
                  | .error err => .error err
                  | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
                | none =>
                  match (nonDefs.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? with
                  | some fsrc =>
                    let flakeRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                    .ok (finalizeTransition sIng sIng.ledger
                      { br1 with
                        phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st fsrc))
                          (.resumeSweepStep st headSha flakeRecheck)
                        stepStartedAtMs := nowMs } nowMs [])
                  | none =>
                    if headSha != sweptHead then
                      let brNext := if emits then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                      match enterSweepStep sIng.branchRuns sIng.ledger nextSeq brNext CheckStep.allCore headSha nowMs with
                      | .error err => .error err
                      | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)
                    else
                      match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 st pendingRecheck headSha nowMs with
                      | .error err => .error err
                      | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)) :
              Except DomainRejection StepJournalDisposition) = .ok disp →
            sIng.seqNo = s.seqNo →
            ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
          intro st emits sIng br1 openIds ht hSeq
          cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
          | some protNel =>
            rw [hProt] at ht; dsimp only at ht
            exact ok_finalize_disp_spec_seq hSeq ht noPushCmd_nil
          | none =>
            rw [hProt] at ht; dsimp only at ht
            cases hOpen : NonEmptyList.ofList? openIds with
            | some nel =>
              rw [hOpen] at ht; dsimp only at ht
              split at ht
              · cases ht
              · rename_i brRca cs hRca
                exact ok_finalize_disp_spec_seq hSeq ht (enterFirstPrinciplesRCA_noPush hRca)
            | none =>
              rw [hOpen] at ht; dsimp only at ht
              split at ht
              · exact ok_finalize_disp_spec_seq hSeq ht noPushCmd_nil
              · split at ht
                · split at ht
                  · cases ht
                  · rename_i l' b' cs he
                    exact ok_finalize_disp_spec_seq hSeq ht (enterSweepStep_noPush he)
                · split at ht
                  · cases ht
                  · rename_i l' b' cs ha
                    exact ok_finalize_disp_spec_seq hSeq ht (advanceAfterCleanStep_noPush ha)
        rcases hsk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hph] at h; dsimp only at h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          cases hed : ed? with
          | none =>
            rw [hed] at h; dsimp only [Pass1AutoEditKind.emitsConfirmedDefect] at h
            split at h
            · cases h
            · rename_i sIng br1 openIds hIng
              simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
              replace hIng := ite_error_eq_ok hIng
              have hSeq := ingestConfirmedDefects_seqNo hIng
              exact hFinish (st := .document) (emits := true) h hSeq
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
                simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                replace hIng := ite_error_eq_ok hIng
                have hSeq := ingestConfirmedDefects_seqNo hIng
                exact hFinish (st := .document) (emits := true) h hSeq
        · rw [hph] at h; dsimp only at h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          cases hed : ed? with
          | none =>
            rw [hed] at h; dsimp only [Pass1AutoEditKind.emitsConfirmedDefect] at h
            split at h
            · cases h
            · rename_i sIng br1 openIds hIng
              simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
              replace hIng := ite_error_eq_ok hIng
              have hSeq := ingestConfirmedDefects_seqNo hIng
              exact hFinish (st := .lint) (emits := true) h hSeq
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
                simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                replace hIng := ite_error_eq_ok hIng
                have hSeq := ingestConfirmedDefects_seqNo hIng
                exact hFinish (st := .lint) (emits := true) h hSeq
        · rw [hph] at h; dsimp only at h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          cases hed : ed? with
          | none =>
            rw [hed] at h; dsimp only [Pass1AutoEditKind.emitsConfirmedDefect] at h
            split at h
            · cases h
            · rename_i sIng br1 openIds hIng
              simp only [Bool.not_false, ite_true] at hIng
              replace hIng := ite_error_eq_ok hIng
              injection hIng with hp; injection hp with h1 _; subst h1
              exact hFinish (st := .lint) (emits := false) h rfl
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
                simp only [Bool.not_false, ite_true] at hIng
                replace hIng := ite_error_eq_ok hIng
                injection hIng with hp; injection hp with h1 _; subst h1
                exact hFinish (st := .lint) (emits := false) h rfl
      cases step with
      | rebase | review | verify => cases h
      | document =>
        cases kind with
        | lintFactualDefect | deterministicMechanicalFormat => cases h
        | documentFactualDefect =>
          cases hph : br.phase with
          | sweeping activeStep pendingRecheck sweptHead =>
            cases activeStep with
            | document => exact hSweepBody pendingRecheck sweptHead hph (.inl ⟨rfl, rfl⟩)
            | rebase | review | verify | lint => rw [hph] at h; cases h
          | _ => rw [hph] at h; cases h
      | lint =>
        cases kind with
        | documentFactualDefect => cases h
        | lintFactualDefect =>
          cases hph : br.phase with
          | sweeping activeStep pendingRecheck sweptHead =>
            cases activeStep with
            | lint => exact hSweepBody pendingRecheck sweptHead hph (.inr (.inl ⟨rfl, rfl⟩))
            | rebase | review | document | verify => rw [hph] at h; cases h
          | _ => rw [hph] at h; cases h
        | deterministicMechanicalFormat =>
          cases hph : br.phase with
          | sweeping activeStep pendingRecheck sweptHead =>
            cases activeStep with
            | lint => exact hSweepBody pendingRecheck sweptHead hph (.inr (.inr ⟨rfl, rfl⟩))
            | rebase | review | document | verify => rw [hph] at h; cases h
          | _ => rw [hph] at h; cases h

theorem handleReviewStepReported_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId}
    {report : ReviewStepReport} {disp : StepJournalDisposition}
    (h : handleReviewStepReported s nowMs nextSeq runId report = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleReviewStepReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hph : br.phase with
    | sweeping activeStep pendingRecheck sweptHead =>
      rw [hph] at h
      cases activeStep with
      | rebase | document | verify | lint => cases h
      | review =>
        dsimp only at h
        replace h := ite_error_eq_ok h
        cases hpol : br.policy with
        | none => rw [hpol] at h; cases h
        | some pol =>
          rw [hpol] at h; dsimp only at h
          split at h
          · cases h
          · rename_i sIng br1 openIds hIng
            have hSeq : sIng.seqNo = s.seqNo := by
              split at hIng
              · exact ingestConfirmedDefects_seqNo hIng
              · injection hIng with hp; injection hp with h1 _; rw [← h1]
            cases hOpen : NonEmptyList.ofList? openIds with
            | some nel =>
              rw [hOpen] at h; dsimp only at h
              split at h
              · cases h
              · rename_i brRca cs hRca
                exact ok_finalize_disp_spec_seq hSeq h (enterFirstPrinciplesRCA_noPush hRca)
            | none =>
              rw [hOpen] at h; dsimp only at h
              split at h
              · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
              · split at h
                · cases h
                · split at h
                  · cases h
                  · rename_i l' b' cs ha
                    exact ok_finalize_disp_spec_seq hSeq h (advanceAfterCleanStep_noPush ha)
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem handleVerifyNoSurface_disp_spec
    {s : KernelState} {ledObs : RepoLedger} {pol : TrustedPolicySnapshot}
    {br : BranchRunState} {report : VerifyStepReport} {claims : List VerifyClaimStatus}
    {confirmed : List ConfirmedDefectFinding} {flakes : List String}
    {pendingRecheck : List CheckStep} {nextSeq nowMs : Nat} {disp : StepJournalDisposition}
    (h : handleVerifyNoSurface s ledObs pol br report claims confirmed flakes pendingRecheck nextSeq nowMs = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleVerifyNoSurface at h; dsimp only at h
  replace h := ite_error_eq_ok h
  replace h := ite_error_eq_ok h
  generalize hIng : (if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
    else .ok ({ s with ledger := ledObs }, br, [])) = ingRes at h
  cases ingRes with
  | error _ => cases h
  | ok res =>
    rcases res with ⟨sIng, br1, openIds⟩
    have hSeq : sIng.seqNo = s.seqNo := by
      split at hIng
      · exact ingestConfirmedDefects_seqNo hIng
      · injection hIng with hp; injection hp with h1 _; rw [← h1]
    dsimp only at h
    cases hOpen : NonEmptyList.ofList? openIds with
    | some nel =>
      rw [hOpen] at h; dsimp only at h
      split at h
      · cases h
      · rename_i brRca cs hRca
        exact ok_finalize_disp_spec_seq hSeq h (enterFirstPrinciplesRCA_noPush hRca)
    | none =>
      rw [hOpen] at h; dsimp only at h
      split at h
      · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
      · split at h
        · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
        · split at h
          · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
          · split at h
            · split at h
              · cases h
              · rename_i l' b' cs ha
                exact ok_finalize_disp_spec_seq hSeq h (advanceAfterCleanStep_noPush ha)
            · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil

theorem handleVerifyGo_disp_spec
    {s : KernelState} {ledObs : RepoLedger} {pol : TrustedPolicySnapshot}
    {br : BranchRunState} {report : VerifyStepReport} {claims : NonEmptyList VerifyClaimStatus}
    {confirmed : List ConfirmedDefectFinding} {flakes : List String}
    {pendingRecheck : List CheckStep} {nextSeq nowMs : Nat} {disp : StepJournalDisposition}
    (h : handleVerifyGo s ledObs pol br report claims confirmed flakes pendingRecheck nextSeq nowMs = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleVerifyGo at h; dsimp only at h
  replace h := ite_error_eq_ok h
  replace h := ite_error_eq_ok h
  replace h := ite_error_eq_ok h
  generalize hIng : (if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
    else .ok ({ s with ledger := ledObs }, br, [])) = ingRes at h
  cases ingRes with
  | error _ => cases h
  | ok res =>
    rcases res with ⟨sIng, br1, openIds⟩
    have hSeq : sIng.seqNo = s.seqNo := by
      split at hIng
      · exact ingestConfirmedDefects_seqNo hIng
      · injection hIng with hp; injection hp with h1 _; rw [← h1]
    dsimp only at h
    cases hOpen : NonEmptyList.ofList? openIds with
    | some nel =>
      rw [hOpen] at h; dsimp only at h
      split at h
      · cases h
      · rename_i brRca cs hRca
        exact ok_finalize_disp_spec_seq hSeq h (enterFirstPrinciplesRCA_noPush hRca)
    | none =>
      rw [hOpen] at h; dsimp only at h
      split at h
      · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
      · split at h
        · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
        · split at h
          · cases h
          · rename_i l' b' cs ha
            exact ok_finalize_disp_spec_seq hSeq h (advanceAfterCleanStep_noPush ha)

theorem handleVerifyInconclusive_disp_spec
    {s : KernelState} {ledObs : RepoLedger} {br : BranchRunState} {report : VerifyStepReport}
    {reason : String} {confirmed : List ConfirmedDefectFinding} {pendingRecheck : List CheckStep}
    {nowMs : Nat} {disp : StepJournalDisposition}
    (h : handleVerifyInconclusive s ledObs br report reason confirmed pendingRecheck nowMs = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleVerifyInconclusive at h; dsimp only at h
  generalize hIng : (if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
    else .ok ({ s with ledger := ledObs }, br, [])) = ingRes at h
  cases ingRes with
  | error _ => cases h
  | ok res =>
    rcases res with ⟨sIng, br1, openIds⟩
    have hSeq : sIng.seqNo = s.seqNo := by
      split at hIng
      · exact ingestConfirmedDefects_seqNo hIng
      · injection hIng with hp; injection hp with h1 _; rw [← h1]
    dsimp only at h
    cases hOpen : NonEmptyList.ofList? openIds with
    | some nel =>
      rw [hOpen] at h; dsimp only at h
      split at h
      · cases h
      · rename_i brRca cs hRca
        exact ok_finalize_disp_spec_seq hSeq h (enterFirstPrinciplesRCA_noPush hRca)
    | none =>
      rw [hOpen] at h; dsimp only at h
      exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil

theorem handleVerifyStepReported_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId}
    {report : VerifyStepReport} {disp : StepJournalDisposition}
    (h : handleVerifyStepReported s nowMs nextSeq runId report = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleVerifyStepReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hph : br.phase with
    | sweeping activeStep pendingRecheck sweptHead =>
      rw [hph] at h
      cases activeStep with
      | rebase | document | review | lint => cases h
      | verify =>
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
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · split at h
                · cases h
                · rename_i sIng br1 openIds hIng
                  have hSeq := ingestConfirmedDefects_seqNo hIng
                  split at h
                  · rename_i nel _
                    cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                    | error _ => rw [hRca] at h; cases h
                    | ok res =>
                      rw [hRca] at h; dsimp only at h; rcases res with ⟨brRca, cs⟩
                      exact ok_finalize_disp_spec_seq hSeq h (enterFirstPrinciplesRCA_noPush hRca)
                  · exact ok_finalize_disp_spec_seq hSeq h noPushCmd_nil
            | inconclusive reason =>
              rw [hvd] at h; dsimp only at h
              exact handleVerifyInconclusive_disp_spec h
            | noSurface claims =>
              rw [hvd] at h; dsimp only at h
              exact handleVerifyNoSurface_disp_spec h
            | go claims lintCovered =>
              rw [hvd] at h; dsimp only at h
              exact handleVerifyGo_disp_spec h
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem dispatchSubmitRepair_disp_spec
    {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {pendingRecheck : List CheckStep} {nextSeq nowMs : Nat}
    {acc : StagedFoldAcc} {nextStaged : List PersistedClosureProposal}
    {disp : StepJournalDisposition}
    (h : dispatchSubmitRepair s br sweptHead pendingRecheck nextSeq nowMs acc nextStaged = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold dispatchSubmitRepair at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h; dsimp +zetaHave only at h
    split at h
    · split at h
      · cases h
      · rename_i curLed curBr _
        exact ok_finalize_disp_spec h noPushCmd_nil
    · cases hfx : acc.firstFixer? with
      | none => rw [hfx] at h; cases h
      | some fixer =>
        rw [hfx] at h; dsimp only at h
        split at h
        · cases h
        · rename_i curLed curBr _
          split at h
          · cases h
          · rename_i u _
            split at h
            · cases h
            · rename_i lf bw cs hem
              exact ok_finalize_disp_spec h (emitRepairCommitEffect_noPush hem)

theorem parkSubmitProposals_disp_spec
    {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {pendingRecheck : List CheckStep} {nowMs : Nat} {expSm1s : List SM1Record}
    {parkReasons : List ParkingReason} {specRs : NonEmptyList ParkingReason}
    {disp : StepJournalDisposition}
    (h : parkSubmitProposals s br sweptHead pendingRecheck nowMs expSm1s parkReasons specRs = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold parkSubmitProposals at h
  dsimp only at h
  generalize hu : (if pendingRecheck.isEmpty = true then
      Except.ok (collectUnresolvedParkingReasons { s.ledger with sm1 := expSm1s }.sm1 br.defects)
    else collectUnresolvedWithStaged s.branchRuns { s.ledger with sm1 := expSm1s } br sweptHead br.stagedClosures) = unRes at h
  cases unRes with
  | error _ => cases h
  | ok un => exact ok_finalize_disp_spec h noPushCmd_nil

theorem handleSubmitClosureProposals_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId}
    {props : NonEmptyList PersistedClosureProposal} {disp : StepJournalDisposition}
    (h : handleSubmitClosureProposals s nowMs nextSeq runId props = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleSubmitClosureProposals at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    have hSubBody : ∀ (wasParked : Bool) (priorReasons : List ParkingReason) (pendingRecheck : List CheckStep) (sweptHead : CommitSha),
        (let propIds := props.toList.map (·.defectId)
        (if propIds.eraseDups.length != propIds.length then
          .error (.duplicateDefectProposal "duplicate defectId within submitClosureProposals batch")
        else
          let priorEffortReasons := priorReasons.filter fun
            | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
            | _ => false
          let priorStaged := br.stagedClosures.filter fun p => !propIds.contains p.defectId
          let combined := orderProposalsForEval (priorStaged ++ props.toList)
          let fixersCheck :=
            allExcept
              (fun prop =>
                match prop.fixerActor with
                | some fx => validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fx] (some (br, combined))
                | none => .ok ())
              combined
          match fixersCheck with
          | .error err => .error err
          | .ok () =>
            match foldStagedProposals s.branchRuns s.ledger br sweptHead false propIds (initStagedFoldAcc s.ledger br) combined with
            | .error err => .error err
            | .ok acc =>
              if !priorEffortReasons.isEmpty && acc.anyNewNonOwner then
                let unresolvedRes :=
                  if pendingRecheck.isEmpty then .ok (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
                  else collectUnresolvedWithStaged s.branchRuns s.ledger br sweptHead br.stagedClosures
                match unresolvedRes with
                | .error err => .error err
                | .ok unresolved =>
                  let keptReasons := (priorEffortReasons ++ unresolved).eraseDups
                  let rs := (NonEmptyList.ofList? keptReasons).getD (NonEmptyList.singleton (.boundedEffortExhausted .review))
                  .ok (finalizeTransition s s.ledger
                    { br with
                      phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                      stepStartedAtMs := nowMs } nowMs [])
              else
                let allReasons := (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups
                match NonEmptyList.ofList? allReasons with
                | some specRs =>
                  parkSubmitProposals s br sweptHead pendingRecheck nowMs acc.expSm1s acc.parkReasons specRs
                | none =>
                  let nextStaged := orderProposalsForEval acc.stagedProps
                  match acc.firstUnverified? with
                  | some (src, forms, landedSha, certRec, churnAck) =>
                    match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                    | .error err => .error err
                    | .ok (curLed, curBr) =>
                      let stagedFixers := (nextStaged.filterMap (·.fixerActor)).eraseDups
                      let postFixCheck :=
                        if stagedFixers.isEmpty then .ok ()
                        else
                          let sPost : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
                          validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) stagedFixers (some (curBr, nextStaged))
                      match postFixCheck with
                      | .error err => .error err
                      | .ok () =>
                        let cmd := EffectCommand.verifyUpstreamCommit curBr.runId curLed.repo src landedSha sweptHead
                        let pend := mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .verifyUpstreamCommit cmd
                        let verifyRem := if !acc.repairDefectIds.isEmpty && !pendingRecheck.isEmpty then pendingRecheck else CheckStep.allCore
                        let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead verifyRem
                        .ok (finalizeTransition s curLed
                          { curBr with
                            stagedClosures := nextStaged
                            phase := .awaitingEffect pend tgt
                            reconcileAttempts := 0
                            stepStartedAtMs := nowMs
                            roundStartedAtMs := if wasParked then nowMs else curBr.roundStartedAtMs } nowMs [pend.command])
                  | none =>
                    if !acc.repairDefectIds.isEmpty then
                      dispatchSubmitRepair s br sweptHead pendingRecheck nextSeq nowMs acc nextStaged
                    else
                      match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                      | .error err => .error err
                      | .ok (curLed, curBr) =>
                        let brWithStaged := { curBr with stagedClosures := nextStaged }
                        let needsFullRecheck :=
                          pendingRecheck.isEmpty &&
                          nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                        let nextRecheck := if needsFullRecheck then CheckStep.allCore else pendingRecheck
                        match enterSweepStep s.branchRuns curLed nextSeq brWithStaged nextRecheck sweptHead nowMs with
                        | .error err => .error err
                        | .ok (led', br', cmds) =>
                          let brFinal := if wasParked then resetRoundIfWorking nowMs br' else br'
                          .ok (finalizeTransition s led' brFinal nowMs cmds))
          : Except DomainRejection StepJournalDisposition) = .ok disp →
        ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
      intro wasParked priorReasons pendingRecheck sweptHead hb
      dsimp only at hb
      split at hb
      · cases hb
      · cases hfc : allExcept
            (fun prop =>
              match prop.fixerActor with
              | some fx => validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fx]
                  (some (br, orderProposalsForEval ((br.stagedClosures.filter fun p => !(props.toList.map (·.defectId)).contains p.defectId) ++ props.toList)))
              | none => .ok ())
            (orderProposalsForEval ((br.stagedClosures.filter fun p => !(props.toList.map (·.defectId)).contains p.defectId) ++ props.toList)) with
        | error _ => rw [hfc] at hb; cases hb
        | ok u =>
          rw [hfc] at hb; dsimp only at hb
          cases hf : foldStagedProposals s.branchRuns s.ledger br sweptHead false (props.toList.map (·.defectId))
              (initStagedFoldAcc s.ledger br) (orderProposalsForEval _) with
          | error _ => rw [hf] at hb; cases hb
          | ok acc =>
            rw [hf] at hb; dsimp only at hb
            split at hb
            · cases hpe : pendingRecheck.isEmpty with
              | true =>
                simp only [hpe, ↓reduceIte] at hb
                exact ok_finalize_disp_spec hb noPushCmd_nil
              | false =>
                simp only [hpe, Bool.false_eq_true, ↓reduceIte] at hb
                cases hu : collectUnresolvedWithStaged s.branchRuns s.ledger br sweptHead br.stagedClosures with
                | error _ => rw [hu] at hb; cases hb
                | ok un => rw [hu] at hb; exact ok_finalize_disp_spec hb noPushCmd_nil
            · cases hNel : NonEmptyList.ofList? (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
              | some specRs => rw [hNel] at hb; exact parkSubmitProposals_disp_spec hb
              | none =>
                rw [hNel] at hb; dsimp only at hb
                cases hunv : acc.firstUnverified? with
                | some unv =>
                  rw [hunv] at hb; dsimp only at hb
                  rcases unv with ⟨src, forms, landedSha, certRec, churnAck⟩
                  cases himm : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                  | error _ => rw [himm] at hb; cases hb
                  | ok res =>
                    rw [himm] at hb; dsimp only at hb; rcases res with ⟨curLed, curBr⟩
                    cases hse : ((orderProposalsForEval acc.stagedProps).filterMap (·.fixerActor)).eraseDups.isEmpty with
                    | true =>
                      simp only [hse, ↓reduceIte] at hb
                      exact ok_finalize_disp_spec hb (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
                    | false =>
                      simp only [hse, Bool.false_eq_true, ↓reduceIte] at hb
                      cases hpf : validateActorsCompatibleWithExistingCertifiers
                          { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
                          (curBr.changes.map (·.changeId))
                          ((orderProposalsForEval acc.stagedProps).filterMap (·.fixerActor)).eraseDups
                          (some (curBr, orderProposalsForEval acc.stagedProps)) with
                      | error _ => rw [hpf] at hb; cases hb
                      | ok u2 => rw [hpf] at hb; exact ok_finalize_disp_spec hb (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
                | none =>
                  rw [hunv] at hb; dsimp only at hb
                  split at hb
                  · exact dispatchSubmitRepair_disp_spec hb
                  · cases himm : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                    | error _ => rw [himm] at hb; cases hb
                    | ok res =>
                      rw [himm] at hb; dsimp only at hb; rcases res with ⟨curLed, curBr⟩
                      cases he : enterSweepStep s.branchRuns curLed nextSeq _ _ sweptHead nowMs with
                      | error _ => rw [he] at hb; cases hb
                      | ok res2 =>
                        rw [he] at hb; dsimp only at hb; rcases res2 with ⟨l', b', cs⟩
                        exact ok_finalize_disp_spec hb (enterSweepStep_noPush he)
    cases hph : br.phase with
    | firstPrinciplesRCA _ rem sh => rw [hph] at h; dsimp only at h; exact hSubBody false [] rem sh h
    | parkedForOwner rs tgt =>
      rw [hph] at h
      cases tgt with
      | resumeTwoPartClosure sh rem => dsimp only at h; exact hSubBody true rs.toList rem sh h
      | _ => dsimp only at h; cases h
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem handleOwnerDecided_disp_spec
    {s : KernelState} {nowMs : Nat} {runId? : Option RunId}
    {dec : PersistedOwnerDecision} {disp : StepJournalDisposition}
    (h : handleOwnerDecided s nowMs (s.seqNo + 1) runId? dec = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleOwnerDecided at h
  cases dec with
  | reopenAcceptedRisk ownerRec src rat =>
    unfold handleReopenAcceptedRisk at h; dsimp only at h
    generalize hif : allExcept _ (s.branchRuns.filter _) = ifRes at h
    cases ifRes with
    | error _ => cases h
    | ok u =>
      dsimp only at h
      cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (reopenScopedAuthors s src) false with
      | error _ => rw [hv] at h; cases h
      | ok u2 =>
        rw [hv] at h; dsimp only at h
        cases hsm : findSM1? s.ledger.sm1 src with
        | none => rw [hsm] at h; cases h
        | some sm =>
          rw [hsm] at h; dsimp only at h
          cases hr : sm1ReopenByOwner sm ownerRec rat with
          | error _ => rw [hr] at h; cases h
          | ok sm' => rw [hr] at h; dsimp only at h; cases h; exact ⟨_, _, rfl, rfl, noPushCmd_nil⟩
  | approveCleanNoSurface ownerRec =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleApproveCleanNoSurface at h
        cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
        | error _ => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h; dsimp only at h
          cases hph : br.phase with
          | parkedForOwner _ tgt =>
            rw [hph] at h
            cases tgt with
            | clearVerifyNoSurface headSha rem =>
              dsimp only at h
              cases ha : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) br .verify rem headSha nowMs with
              | error _ => rw [ha] at h; cases h
              | ok res => rw [ha] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (advanceAfterCleanStep_noPush ha)
            | _ => dsimp only at h; cases h
          | _ => rw [hph] at h; dsimp only at h; cases h
  | approveScopedShippedException ownerRec did rat =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleApproveScopedShippedException at h
        cases hph : br.phase with
        | parkedForOwner _ tgt =>
          rw [hph] at h; dsimp only at h
          cases tgt with
          | resumeTwoPartClosure headSha rem =>
            cases hfd : br.defects.find? (fun x => x.defectId == did) with
            | none => rw [hfd] at h; cases h
            | some d =>
              rw [hfd] at h; dsimp only at h
              cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (activeAuthorsForOccurrence s.ledger br d.attributedChanges) false with
              | error _ => rw [hv] at h; cases h
              | ok u =>
                rw [hv] at h; dsimp only at h
                cases hr : resumeAfterTwoPartUpdate s s.ledger (s.seqNo + 1) _ headSha rem nowMs [] true with
                | error _ => rw [hr] at h; cases h
                | ok res => rw [hr] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (resumeAfterTwoPartUpdate_noPush hr)
          | _ => cases h
        | _ => rw [hph] at h; dsimp only at h; cases h
  | acceptSystemicRisk ownerRec src rat =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleAcceptSystemicRisk at h
        cases hph : br.phase with
        | parkedForOwner _ tgt =>
          rw [hph] at h; dsimp only at h
          cases tgt with
          | resumeTwoPartClosure headSha rem =>
            cases hact : requireActiveAuthorsForSource s.ledger br src with
            | error _ => rw [hact] at h; cases h
            | ok authors =>
              rw [hact] at h; dsimp only at h
              cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true authors false with
              | error _ => rw [hv] at h; cases h
              | ok u =>
                rw [hv] at h; dsimp only at h
                cases hsm : findSM1? s.ledger.sm1 src with
                | none => rw [hsm] at h; cases h
                | some sm =>
                  rw [hsm] at h; dsimp only at h
                  cases hcb : validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger src authors ownerRec sm with
                  | error _ => rw [hcb] at h; cases h
                  | ok u2 =>
                    rw [hcb] at h; dsimp only at h
                    cases ha : sm1ApplyOwnerAcceptedRisk sm ownerRec rat with
                    | error _ => rw [ha] at h; cases h
                    | ok res1 =>
                      rw [ha] at h; dsimp only at h; rcases res1 with ⟨sm', sc⟩
                      cases hr : resumeAfterTwoPartUpdate s _ (s.seqNo + 1) _ headSha rem nowMs [] true with
                      | error _ => rw [hr] at h; cases h
                      | ok res2 => rw [hr] at h; dsimp only at h; rcases res2 with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (resumeAfterTwoPartUpdate_noPush hr)
          | _ => cases h
        | _ => rw [hph] at h; dsimp only at h; cases h
  | certifyOwnerElimination ownerRec src forms landedSha churnAck =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleCertifyOwnerElimination at h
        cases hph : br.phase with
        | parkedForOwner _ tgt =>
          rw [hph] at h; dsimp only at h
          cases tgt with
          | resumeTwoPartClosure headSha _ =>
            cases hact : requireActiveAuthorsForSource s.ledger br src with
            | error _ => rw [hact] at h; cases h
            | ok _ =>
              rw [hact] at h; dsimp only at h
              cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src) true with
              | error _ => rw [hv] at h; cases h
              | ok u =>
                rw [hv] at h; dsimp only at h
                cases hsm : findSM1? s.ledger.sm1 src with
                | none => rw [hsm] at h; cases h
                | some sm =>
                  rw [hsm] at h; dsimp only at h
                  split at h
                  · cases h
                  · exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
          | _ => cases h
        | _ => rw [hph] at h; dsimp only at h; cases h
  | directRepair ownerRec step fixerActor churnAck =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleDirectRepair at h
        cases hv1 : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br ++ [fixerActor]) false with
        | error _ => rw [hv1] at h; cases h
        | ok u1 =>
          rw [hv1] at h; dsimp only at h
          cases hv2 : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
          | error _ => rw [hv2] at h; cases h
          | ok u2 =>
            rw [hv2] at h; dsimp only at h
            cases hph : br.phase with
            | parkedForOwner reasons tgt =>
              rw [hph] at h; dsimp only at h
              split at h
              · cases h
              · cases hhd : prePublishParkedHead? tgt with
                | none => rw [hhd] at h; cases h
                | some head =>
                  rw [hhd] at h; dsimp only at h
                  cases hcu : requireCleanPipelineCustody br with
                  | error _ => rw [hcu] at h; cases h
                  | ok _ =>
                    rw [hcu] at h; dsimp only at h
                    cases hwm : advanceChronicWatermarks s br reasons ownerRec churnAck
                        "directing repair from chronic churn requires an explicit non-vacuous rationale" with
                    | error _ => rw [hwm] at h; cases h
                    | ok sm1u =>
                      rw [hwm] at h; dsimp only at h
                      cases hem : emitRepairCommitEffect { s.ledger with sm1 := sm1u } (s.seqNo + 1) br step fixerActor head CheckStep.allCore nowMs with
                      | error _ => rw [hem] at h; cases h
                      | ok res => rw [hem] at h; dsimp only at h; rcases res with ⟨l2, bw, cs⟩; exact ok_finalize_disp_spec h (emitRepairCommitEffect_noPush hem)
            | _ => rw [hph] at h; dsimp only at h; cases h
  | resumeAfterExternalFix ownerRec newHead cl fixerActor mods churnAck =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleResumeAfterExternalFix at h
        cases hv1 : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br ++ [fixerActor]) false with
        | error _ => rw [hv1] at h; cases h
        | ok u1 =>
          rw [hv1] at h; dsimp only at h
          cases hv2 : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
          | error _ => rw [hv2] at h; cases h
          | ok u2 =>
            rw [hv2] at h; dsimp only at h
            cases hpol : br.policy with
            | none => rw [hpol] at h; cases h
            | some pol =>
              rw [hpol] at h; dsimp only at h
              cases hph : br.phase with
              | parkedForOwner reasons tgt =>
                rw [hph] at h; dsimp only at h
                split at h
                · cases h
                · cases hhd : prePublishParkedHead? tgt with
                  | none => rw [hhd] at h; cases h
                  | some curHead =>
                    rw [hhd] at h; dsimp only at h
                    split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · cases hwm : advanceChronicWatermarks s br reasons ownerRec churnAck
                              "resuming from chronic churn requires an explicit non-vacuous rationale" with
                          | error _ => rw [hwm] at h; cases h
                          | ok sm1u =>
                            rw [hwm] at h; dsimp only at h
                            split at h
                            · exact ok_finalize_disp_spec h noPushCmd_nil
                            · split at h
                              · cases h
                              · rename_i l' b' cs he; exact ok_finalize_disp_spec h (enterSweepStep_noPush he)
              | _ => rw [hph] at h; dsimp only at h; cases h
  | retryParkedStep ownerRec =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleRetryParkedStep at h
        cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
        | error _ => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h; dsimp +zetaHave only at h
          cases hph : br.phase with
          | parkedForOwner reasons tgt =>
            rw [hph] at h
            cases tgt with
            | resumeWorktreePrepare subHead =>
              dsimp only at h
              exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
            | resumeResweepPrepare _ _ _ _ =>
              dsimp only at h
              exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
            | resumeSweepStep st headSha rem =>
              dsimp only at h
              split at h
              · cases h
              · generalize (if rem.isEmpty then CheckStep.allCore else rem) = effRem at h
                split at h <;>
                (split at h
                 · cases h
                 · split at h
                   · cases h
                   · rename_i l' b' cs he
                     exact ok_finalize_disp_spec h (enterSweepStep_noPush he))
            | clearVerifyNoSurface headSha rem =>
              dsimp only at h
              split at h <;>
              (split at h
               · cases h
               · split at h
                 · cases h
                 · rename_i l' b' cs he
                   exact ok_finalize_disp_spec h (enterSweepStep_noPush he))
            | resumePublish headSha =>
              dsimp only at h
              split at h
              · cases h
              · split at h
                · exact ok_finalize_disp_spec h noPushCmd_nil
                · exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
            | resumeCI headSha prRef =>
              dsimp only at h
              exact ok_finalize_disp_spec h (fun _ _ hm => by simp at hm)
            | resumeTwoPartClosure _ _ | resumeCleanup _ => dsimp only at h; cases h
          | _ => rw [hph] at h; dsimp only at h; cases h
  | retryCleanup ownerRec =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleRetryCleanup at h
        cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
        | error _ => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h; dsimp only at h
          cases hph : br.phase with
          | parkedForOwner _ tgt =>
            rw [hph] at h
            cases tgt with
            | resumeCleanup _ =>
              dsimp only at h
              cases hw : requireActiveWorktreeId br with
              | error _ => rw [hw] at h; cases h
              | ok wtId => rw [hw] at h; dsimp only at h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
            | _ => dsimp only at h; cases h
          | _ => rw [hph] at h; dsimp only at h; cases h
  | overrideBlockingCI ownerRec rat =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleOverrideBlockingCI at h
        cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
        | error _ => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h; dsimp only at h
          cases hph : br.phase with
          | parkedForOwner reasons tgt =>
            rw [hph] at h
            cases tgt with
            | resumeCI headSha prRef =>
              dsimp only at h
              split at h
              · cases h
              · exact scheduleCleanupOrParkForSafety_disp_spec h
            | _ => dsimp only at h; cases h
          | _ => rw [hph] at h; dsimp only at h; cases h
  | approveProtectedPathModification ownerRec _ =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleApproveProtectedPathModification at h
        cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
        | error _ => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h; dsimp only at h
          cases hph : br.phase with
          | parkedForOwner reasons tgt =>
            rw [hph] at h
            cases tgt with
            | resumeSweepStep _ headSha rem =>
              dsimp only at h
              split at h
              · cases h
              · cases he : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) br _ headSha nowMs with
                | error _ => rw [he] at h; cases h
                | ok res => rw [he] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (enterSweepStep_noPush he)
            | _ => dsimp only at h; cases h
          | _ => rw [hph] at h; dsimp only at h; cases h
  | abortRun ownerRec reason =>
    cases runId? with
    | none => cases h
    | some rid =>
      dsimp only at h
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at h; cases h
      | ok br =>
        rw [hReq] at h; dsimp only at h; unfold handleAbortRun at h
        cases hph : br.phase with
        | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ | awaitingEffect _ _ =>
          rw [hph] at h; dsimp only at h; cases h
        | parkedForOwner reasons tgt =>
          rw [hph] at h
          cases tgt with
          | resumeCleanup out =>
            dsimp only at h
            split at h
            · cases h
            · cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
              | error _ => rw [hv] at h; cases h
              | ok u => rw [hv] at h; dsimp only at h; exact ok_finalize_disp_spec h noPushCmd_nil
          | resumeResweepPrepare _ _ _ _ =>
            dsimp only at h
            cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
            | error _ => rw [hv] at h; cases h
            | ok u => rw [hv] at h; dsimp only at h; exact ok_finalize_disp_spec h noPushCmd_nil
          | _ =>
            dsimp only at h
            cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
            | error _ => rw [hv] at h; cases h
            | ok u =>
              rw [hv] at h; dsimp only at h
              split at h
              · split at h
                · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
                · exact ok_finalize_disp_spec h noPushCmd_nil
              · split at h
                · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
                · exact ok_finalize_disp_spec h noPushCmd_nil
              · split at h
                · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
                · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
              · exact ok_finalize_disp_spec h noPushCmd_nil
        | sweeping _ _ _ | firstPrinciplesRCA _ _ _ | awaitingCI _ _ =>
          rw [hph] at h; dsimp only at h
          cases hv : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allActiveAuthorsForRun s.ledger br) false with
          | error _ => rw [hv] at h; cases h
          | ok u =>
            rw [hv] at h; dsimp only at h
            split at h
            · split at h
              · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
              · exact ok_finalize_disp_spec h noPushCmd_nil
            · split at h
              · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
              · exact ok_finalize_disp_spec h noPushCmd_nil
            · split at h
              · split at h; cases h; exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
              · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil
            · exact ok_finalize_disp_spec h noPushCmd_nil

theorem handleEjectChange_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId} {cid : ChangeId}
    {disp : StepJournalDisposition}
    (h : handleEjectChange s nowMs nextSeq runId cid = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleEjectChange at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hph : br.phase with
    | sweeping _ _ _ =>
      rw [hph] at h; dsimp +zetaHave only at h
      cases hfc : br.changes.find? (fun c => c.changeId == cid) with
      | none => rw [hfc] at h; cases h
      | some ejectedRec =>
        rw [hfc] at h; dsimp only at h
        split at h
        · cases h
        · cases hsp : splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects with
          | error _ => rw [hsp] at h; cases h
          | ok res => rw [hsp] at h; dsimp only at h; rcases res with ⟨keptDefs, newEjected⟩; exact ok_finalize_disp_spec h noPushCmd_nil
    | firstPrinciplesRCA openIds rem sweptHead =>
      rw [hph] at h; dsimp +zetaHave only at h
      cases hfc : br.changes.find? (fun c => c.changeId == cid) with
      | none => rw [hfc] at h; cases h
      | some ejectedRec =>
        rw [hfc] at h; dsimp only at h
        split at h
        · cases h
        · cases hsp : splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects with
          | error _ => rw [hsp] at h; cases h
          | ok res =>
            rw [hsp] at h; dsimp +zetaHave only at h; rcases res with ⟨keptDefs, newEjected⟩
            cases hOp : NonEmptyList.ofList? (openIds.toList.filter (fun id => (keptDefs.map (·.defectId)).contains id)) with
            | some nel => rw [hOp] at h; exact ok_finalize_disp_spec h noPushCmd_nil
            | none =>
              rw [hOp] at h; dsimp only at h
              cases hr : resumeAfterTwoPartUpdate s _ nextSeq _ sweptHead rem nowMs [] true with
              | error _ => rw [hr] at h; cases h
              | ok res2 => rw [hr] at h; dsimp only at h; rcases res2 with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (resumeAfterTwoPartUpdate_noPush hr)
    | parkedForOwner rs tgt =>
      rw [hph] at h
      cases tgt with
      | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeSweepStep _ _ _ =>
        dsimp +zetaHave only at h
        cases hfc : br.changes.find? (fun c => c.changeId == cid) with
        | none => rw [hfc] at h; cases h
        | some ejectedRec =>
          rw [hfc] at h; dsimp only at h
          split at h
          · cases h
          · cases hsp : splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects with
            | error _ => rw [hsp] at h; cases h
            | ok res => rw [hsp] at h; dsimp only at h; rcases res with ⟨keptDefs, newEjected⟩; exact ok_finalize_disp_spec h noPushCmd_nil
      | resumeTwoPartClosure headSha rem =>
        dsimp +zetaHave only at h
        cases hfc : br.changes.find? (fun c => c.changeId == cid) with
        | none => rw [hfc] at h; cases h
        | some ejectedRec =>
          rw [hfc] at h; dsimp only at h
          split at h
          · cases h
          · cases hsp : splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects with
            | error _ => rw [hsp] at h; cases h
            | ok res =>
              rw [hsp] at h; dsimp +zetaHave only at h; rcases res with ⟨keptDefs, newEjected⟩
              cases hr : resumeAfterTwoPartUpdate s _ nextSeq _ headSha rem nowMs _ true with
              | error _ => rw [hr] at h; cases h
              | ok res2 => rw [hr] at h; dsimp only at h; rcases res2 with ⟨l', b', cs⟩; exact ok_finalize_disp_spec h (resumeAfterTwoPartUpdate_noPush hr)
      | _ => dsimp only at h; cases h
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem handleForgeCIReported_disp_spec
    {s : KernelState} {nowMs nextSeq : Nat} {runId : RunId} {ci : ForgeCIOutcome}
    {disp : StepJournalDisposition}
    (h : handleForgeCIReported s nowMs nextSeq runId ci = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleForgeCIReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hph : br.phase with
    | awaitingCI headSha prRef =>
      rw [hph] at h; dsimp only at h
      split at h
      · cases h
      · cases ci with
        | checksPassed _ | noCiConfigured _ =>
          dsimp only at h
          exact scheduleCleanupOrParkForSafety_disp_spec h
        | checksPending _ =>
          dsimp only at h
          split at h
          · exact ok_finalize_disp_spec h noPushCmd_nil
          · exact ok_finalize_disp_spec h (fun _ _ hm => by simp at hm)
        | emptyChecksRefused _ =>
          dsimp only at h
          split at h
          · exact ok_finalize_disp_spec h (fun _ _ hm => by simp at hm)
          · exact ok_finalize_disp_spec h noPushCmd_nil
        | reviewBotParked _ _ | checksFailed _ _ =>
          dsimp only at h
          exact ok_finalize_disp_spec h noPushCmd_nil
    | _ => rw [hph] at h; dsimp only at h; cases h

theorem handleRecordGateEscape_disp_spec
    {s : KernelState} {nowMs : Nat} {esc : GateEscape} {disp : StepJournalDisposition}
    (h : handleRecordGateEscape s nowMs (s.seqNo + 1) esc = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleRecordGateEscape at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨_, _, rfl, rfl, noPushCmd_nil⟩

theorem handleAuthorResweep_disp_spec
    {s : KernelState} {nowMs : Nat} {runId : RunId} {newHead : CommitSha}
    {actors : NonEmptyList ActorId} {disp : StepJournalDisposition}
    (h : handleAuthorResweep s nowMs (s.seqNo + 1) runId newHead actors = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleAuthorResweep at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hPol : br.policy with
    | none => rw [hPol] at h; cases h
    | some pol =>
      rw [hPol] at h; dsimp only at h
      cases hPh : br.phase with
      | parkedForOwner reasons tgt =>
        rw [hPh] at h
        cases tgt with
        | resumeTwoPartClosure parkedHead rem =>
          dsimp only at h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          split at h
          · cases h
          · split at h
            · cases h
            · exact ok_finalize_disp_spec h (fun _ _ hm => by simp [mkPendingEffectAtSeq] at hm)
        | _ => cases h
      | _ => rw [hPh] at h; cases h

theorem handleReapOrphanRun_disp_spec
    {s : KernelState} {nowMs : Nat} {req : OrphanReapRequest}
    {disp : StepJournalDisposition}
    (h : handleReapOrphanRun s nowMs req = .ok disp) :
    ∃ s' cmds, disp = .appended s' cmds ∧ s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold handleReapOrphanRun at h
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
        replace h := ite_error_eq_ok h
        cases hWt : orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
        | error _ => rw [hWt] at h; cases h
        | ok archivedRef? =>
          rw [hWt] at h; dsimp only at h
          cases hTrig : orphanReapTrigger? kind req.branchState br.lastActivityAtMs nowMs req.retentionMs with
          | none => rw [hTrig] at h; cases h
          | some _ =>
            rw [hTrig] at h; dsimp only at h
            replace h := ite_error_eq_ok h
            replace h := ite_error_eq_ok h
            exact ok_finalize_disp_spec h noPushCmd_nil

theorem stepPersisted_preserves_disp
    {ownership : RepoOwnership} {s : KernelState} {nowMs : Nat}
    {ev : PersistedEvent} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s)
    (hStep : stepPersisted s nowMs ev = .ok disp) :
    StepDispPost ownership s disp := by
  unfold stepPersisted at hStep
  cases ev with
  | effectCompleted key outcome =>
    exact applyEffectCompleted_preserves hInv hStep
  | reconcilePendingEffect key observed =>
    exact handleReconcilePendingEffect_preserves hInv hStep
  | enterChangeSet req =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleEnterChangeSet_disp_spec hStep
      exact handleEnterChangeSet_preserves hInv hStep
  | resumeInterruptedStep runId observedHead cleanliness =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleResumeInterruptedStep_disp_spec hStep
      exact handleResumeInterruptedStep_preserves hInv hStep
  | authorResweep runId newHead authorActors =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleAuthorResweep_disp_spec hStep
      exact handleAuthorResweep_preserves hInv hStep
  | reapOrphanRun req =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleReapOrphanRun_disp_spec hStep
      exact handleReapOrphanRun_preserves hInv hStep
  | cleanStepCompleted runId step headSha =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleCleanStepCompleted_disp_spec hStep
      exact handleCleanStepCompleted_preserves hInv rfl hStep
  | pass1AutoEditReported runId step kind headSha modifiedPaths editorActor? defectsIfFactual nonDefectFindings =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handlePass1AutoEditReported_disp_spec hStep
      exact handlePass1AutoEditReported_preserves hInv rfl hStep
  | reviewStepReported runId report =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleReviewStepReported_disp_spec hStep
      exact handleReviewStepReported_preserves hInv rfl hStep
  | verifyStepReported runId report =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleVerifyStepReported_disp_spec hStep
      exact handleVerifyStepReported_preserves hInv rfl hStep
  | submitClosureProposals runId proposals =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleSubmitClosureProposals_disp_spec hStep
      exact handleSubmitClosureProposals_preserves hInv rfl hStep
  | ownerDecided runId? decision =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleOwnerDecided_disp_spec hStep
      exact handleOwnerDecided_preserves hInv hStep
  | ejectChange runId cid _ =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleEjectChange_disp_spec hStep
      exact handleEjectChange_preserves hInv hStep
  | forgeCIReported runId ci =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleForgeCIReported_disp_spec hStep
      exact handleForgeCIReported_preserves hInv hStep
  | recordGateEscape esc =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨s', cmds, rfl, _, _⟩ := handleRecordGateEscape_disp_spec hStep
      exact handleRecordGateEscape_preserves hInv hStep

theorem stepPersisted_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {ev : PersistedEvent} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : stepPersisted s nowMs ev = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds :=
  stepPersisted_preserves_disp hInv hStep

theorem step_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {ev : InputEvent} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : step s nowMs ev = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold step at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · exact stepPersisted_preserves hInv hStep

theorem coreInv_of_reachable
    {ownership : RepoOwnership} {s : KernelState}
    (hReach : Reachable ownership s) :
    CoreInv ownership s := by
  induction hReach with
  | init => exact coreInv_init ownership
  | step _ hStep ih => exact (step_preserves ih hStep).inv

theorem applyWorktreePrepared_seqNo_noPush
    {s s' : KernelState} {nowMs nextSeq : Nat} {brSettled : BranchRunState}
    {wtId : String} {headSha : CommitSha} {cl : WorktreeCleanliness}
    {cmds : List EffectCommand}
    (h : applyWorktreePrepared s nowMs nextSeq brSettled wtId headSha cl = .ok (.appended s' cmds)) :
    s'.seqNo = s.seqNo + 1 ∧ noPushCmd cmds := by
  unfold applyWorktreePrepared at h; dsimp only at h
  cases hw : validateWorktreeId wtId with
  | error _ => rw [hw] at h; cases h
  | ok cleanWtId =>
    rw [hw] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, noPushCmd_nil⟩
      · cases he : enterSweepStep s.branchRuns s.ledger nextSeq { brSettled with custody := some (.pipelineOwned cleanWtId brSettled.submittedHead headSha .clean) } CheckStep.allCore headSha nowMs with
        | error _ => rw [he] at h; cases h
        | ok res => rw [he] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; cases h; exact ⟨rfl, enterSweepStep_noPush he⟩

theorem applyEffectCompleted_seqNo
    {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {outcome : EffectOutcome} {cmds : List EffectCommand}
    (h : applyEffectCompleted s nowMs key outcome = .ok (.appended s' cmds)) :
    s'.seqNo = s.seqNo + 1 := by
  unfold applyEffectCompleted at h
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hph : br.phase with
        | awaitingEffect pending target =>
          rw [hph] at h; dsimp only at h
          split at h
          · cases h
          · cases target with
            | afterPolicyLoad =>
              cases outcome with
              | policyLoaded pol =>
                dsimp only at h; unfold applyPolicyLoaded at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterWorktreePrepare =>
              cases outcome with
              | worktreePrepared wtId headSha cl =>
                dsimp only at h
                exact (applyWorktreePrepared_seqNo_noPush h).1
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterResweepWorktree parkedHead targetHead rem repairStep =>
              cases outcome with
              | resweepWorktreePrepared obsHead cl prepOk mods =>
                dsimp only at h; unfold applyResweepWorktreePrepared at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp only at h
                  split at h
                  · cases h; rfl
                  · split at h
                    · cases h
                    · cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | some _ => rw [hMP] at h; cases h; rfl
                      | none =>
                        rw [hMP] at h; dsimp only at h
                        cases repairStep <;> dsimp only at h <;>
                        (split at h
                         · cases h; rfl
                         · split at h
                           · cases h
                           · cases h; rfl)
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterRebase baseHead rem =>
              cases outcome with
              | rebaseCompleted newHead cl anc cust mods =>
                dsimp only at h; unfold applyRebaseCompleted at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp only at h
                  split at h
                  · cases h; rfl
                  · split at h
                    · cases h; rfl
                    · cases ha : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) _ .rebase _ newHead nowMs with
                      | error _ => rw [ha] at h; cases h
                      | ok res => rw [ha] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterRepairCommit baseHead rem fx =>
              cases outcome with
              | repairCommitLanded newHead cl actFx mods =>
                dsimp only at h; unfold applyRepairCommitLanded at h; dsimp only at h
                cases hpol : br.policy with
                | none => rw [hpol] at h; cases h
                | some pol =>
                  rw [hpol] at h; dsimp only at h
                  cases hres : resolveRepairActorCompatibility s _ _ with
                  | error _ => rw [hres] at h; cases h
                  | ok res1 =>
                    rw [hres] at h; dsimp only at h; rcases res1 with ⟨brC, sc?⟩
                    split at h
                    · cases h; rfl
                    · split at h
                      · cases h
                      · cases sc? with
                        | none =>
                          cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                          | none =>
                            rw [hProt] at h; dsimp only at h
                            split at h
                            · cases h
                            · cases h; rfl
                          | some _ => rw [hProt] at h; dsimp only at h; cases h; rfl
                        | some _ =>
                          cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                          | none => rw [hProt] at h; dsimp only at h; cases h; rfl
                          | some _ => rw [hProt] at h; dsimp only at h; cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha rem =>
              cases outcome with
              | upstreamCommitVerified vSha exOk ancOk =>
                dsimp only at h; unfold applyUpstreamCommitVerified at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h; rfl
                  · split at h
                    · cases h
                    · cases hv : validatePersistedAuthorityRecord s.ledger.ownership certRec false _ true with
                      | error _ => rw [hv] at h; dsimp only at h; cases h; rfl
                      | ok u =>
                        rw [hv] at h; dsimp only at h
                        cases hr : resumeAfterTwoPartUpdate s s.ledger (s.seqNo + 1) _ headSha rem nowMs [] true _ with
                        | error _ => rw [hr] at h; cases h
                        | ok res => rw [hr] at h; dsimp only at h; rcases res with ⟨l', b', cs⟩; cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterPublishFacts headSha =>
              cases outcome with
              | publishFactsReady plan livePr =>
                dsimp only at h; unfold applyPublishFactsReady at h; dsimp +zetaHave only at h
                split at h
                · cases h
                · cases livePr with
                  | some pr =>
                    dsimp only at h
                    split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · split at h
                          · cases h; rfl
                          · cases hpol : br.policy with
                            | none => rw [hpol] at h; cases h
                            | some pol => rw [hpol] at h; cases h; rfl
                  | none =>
                    dsimp only at h
                    split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h; rfl
                        · cases hpol : br.policy with
                          | none => rw [hpol] at h; cases h
                          | some pol =>
                            rw [hpol] at h; dsimp only at h
                            split at h
                            · cases h
                            · cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterPrePushAttestation plan expPr base =>
              cases outcome with
              | prePushAttestationWritten attPr attHead =>
                dsimp only at h; unfold applyPrePushAttestationWritten at h; dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h; rfl
                        · split at h
                          · cases h
                          · cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterPush propHead base _ =>
              cases outcome with
              | pushSucceeded pushedHead =>
                dsimp only at h; unfold applyPushSucceeded at h; dsimp only at h
                split at h
                · cases h
                · cases h; rfl
              | pushCasConflict _ =>
                dsimp only at h; unfold applyPushCasConflict at h; dsimp only at h
                split at h
                · cases h
                · cases h; rfl
              | effectFailed _ =>
                dsimp only at h; unfold applyEffectFailed at h; dsimp only at h
                split at h
                · cases h
                · cases h; rfl
              | _ => dsimp only at h; cases h
            | afterPublishPR headSha =>
              cases outcome with
              | pullRequestPublished prRef _ pubHead attOk clOk =>
                dsimp only at h; unfold applyPullRequestPublished at h; dsimp only at h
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
                        · obtain ⟨_, _, hEq, hSeq, _⟩ := scheduleCleanupOrParkForSafety_disp_spec h; cases hEq; exact hSeq
                        · cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterCleanup termOut =>
              cases outcome with
              | worktreeCleaned => dsimp only at h; cases h; rfl
              | effectFailed _ => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
        | _ => rw [hph] at h; dsimp only at h; cases h

theorem retryOrParkPendingEffect_seqNo
    {s s' : KernelState} {br : BranchRunState} {key : IdempotencyKey}
    {pend : PendingEffect} {tgt : EffectResumeTarget} {nowMs : Nat}
    {cmds : List EffectCommand}
    (h : retryOrParkPendingEffect s br key pend tgt nowMs = .appended s' cmds) :
    s'.seqNo = s.seqNo + 1 := by
  unfold retryOrParkPendingEffect at h
  cases hpc : pend.command with
  | preparePublishFacts _ _ _ _ | writePrePushAttestation _ _ _ | pushWithSafety _ _ =>
    rw [hpc] at h; dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h; rfl
  | _ =>
    rw [hpc] at h; dsimp only at h
    split at h
    · cases h; rfl
    · cases h; rfl

theorem handleReconcilePendingEffect_seqNo
    {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {obs : ObservedExternalFact} {cmds : List EffectCommand}
    (h : handleReconcilePendingEffect s nowMs key obs = .ok (.appended s' cmds)) :
    s'.seqNo = s.seqNo + 1 := by
  unfold handleReconcilePendingEffect at h
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hph : br.phase with
        | awaitingEffect pending target =>
          rw [hph] at h; dsimp only at h
          split at h
          · cases h
          · cases target with
            | afterPolicyLoad =>
              cases obs with
              | policyObserved _ => dsimp only at h; exact applyEffectCompleted_seqNo h
              | _ => dsimp only at h; cases h
            | afterWorktreePrepare =>
              cases obs with
              | worktreeObserved _ _ _ =>
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h; rfl
                  · exact applyEffectCompleted_seqNo h
              | worktreeMissing => dsimp only at h; exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | _ => dsimp only at h; cases h
            | afterResweepWorktree parkedHead targetHead rem _ =>
              cases obs with
              | resweepWorktreeObserved obsHead cl mods =>
                dsimp only at h; unfold reconcileResweepObserved at h; dsimp only at h
                split at h
                · exact applyEffectCompleted_seqNo h
                · split at h
                  · split at h
                    · exact applyEffectCompleted_seqNo h
                    · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
                  · split at h
                    · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
                    · exact applyEffectCompleted_seqNo h
              | worktreeMissing => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterRebase baseHead rem =>
              cases obs with
              | rebaseObserved _ _ _ _ _ =>
                dsimp only at h; unfold reconcileRebaseObserved at h; dsimp only at h
                split at h
                · cases h; rfl
                · split at h
                  · split at h
                    · exact applyEffectCompleted_seqNo h
                    · cases h; rfl
                  · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | worktreeMissing => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterRepairCommit baseHead rem fx =>
              cases obs with
              | repairCommitObserved _ _ actFx? _ =>
                dsimp only at h
                split at h
                · exact applyEffectCompleted_seqNo h
                · split at h
                  · cases actFx? with
                    | none => dsimp only at h; cases h
                    | some _ => dsimp only at h; exact applyEffectCompleted_seqNo h
                  · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | worktreeMissing => dsimp only at h; cases h; rfl
              | _ => dsimp only at h; cases h
            | afterVerifyUpstreamCommit _ _ _ _ _ _ _ =>
              cases obs with
              | upstreamCommitObserved _ _ _ => dsimp only at h; exact applyEffectCompleted_seqNo h
              | _ => dsimp only at h; cases h
            | afterPublishFacts _ =>
              cases obs with
              | publishFactsObserved _ _ => dsimp only at h; exact applyEffectCompleted_seqNo h
              | _ => dsimp only at h; cases h
            | afterPrePushAttestation _ _ _ =>
              cases obs with
              | prePushAttestationObserved _ _ =>
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · exact applyEffectCompleted_seqNo h
                  · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | prePushAttestationMissing => dsimp only at h; exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | _ => dsimp only at h; cases h
            | afterPush propHead _ _ =>
              cases obs with
              | remoteRefObserved rem? =>
                dsimp only at h; unfold reconcilePushObserved at h
                cases rem? with
                | some remSha =>
                  dsimp only at h
                  split at h
                  · exact applyEffectCompleted_seqNo h
                  · cases hpc : pending.command with
                    | pushWithSafety _ _ =>
                      rw [hpc] at h; dsimp only at h
                      split at h
                      · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
                      · exact applyEffectCompleted_seqNo h
                    | _ => rw [hpc] at h; dsimp only at h; cases h
                | none =>
                  dsimp only at h
                  cases hpc : pending.command with
                  | pushWithSafety _ _ =>
                    rw [hpc] at h; dsimp only at h
                    split at h
                    · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
                    · split at h
                      · cases h
                      · cases h; rfl
                  | _ => rw [hpc] at h; dsimp only at h; cases h
              | _ => dsimp only at h; cases h
            | afterPublishPR headSha =>
              cases obs with
              | pullRequestObserved _ _ _ _ _ =>
                dsimp only at h
                split at h
                · exact applyEffectCompleted_seqNo h
                · exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | pullRequestMissing => dsimp only at h; exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | _ => dsimp only at h; cases h
            | afterCleanup _ =>
              cases obs with
              | worktreeMissing => dsimp only at h; exact applyEffectCompleted_seqNo h
              | worktreeObserved _ _ _ => dsimp only at h; exact retryOrParkPendingEffect_seqNo (Except.ok.inj h)
              | _ => dsimp only at h; cases h
        | _ => rw [hph] at h; dsimp only at h; cases h

theorem stepPersisted_seqNo
    {s s' : KernelState} {nowMs : Nat} {ev : PersistedEvent} {cmds : List EffectCommand}
    (h : stepPersisted s nowMs ev = .ok (.appended s' cmds)) :
    s'.seqNo = s.seqNo + 1 := by
  unfold stepPersisted at h
  cases ev with
  | effectCompleted key outcome => exact applyEffectCompleted_seqNo h
  | reconcilePendingEffect key obs => exact handleReconcilePendingEffect_seqNo h
  | enterChangeSet req =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleEnterChangeSet_disp_spec h; cases hEq; exact hSeq
  | resumeInterruptedStep runId obs cl =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleResumeInterruptedStep_disp_spec h; cases hEq; exact hSeq
  | authorResweep runId newHead actors =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleAuthorResweep_disp_spec h; cases hEq; exact hSeq
  | reapOrphanRun req =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleReapOrphanRun_disp_spec h; cases hEq; exact hSeq
  | cleanStepCompleted runId st head =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleCleanStepCompleted_disp_spec h; cases hEq; exact hSeq
  | pass1AutoEditReported runId st kind head mods ed? defs nonDefs =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handlePass1AutoEditReported_disp_spec h; cases hEq; exact hSeq
  | reviewStepReported runId report =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleReviewStepReported_disp_spec h; cases hEq; exact hSeq
  | verifyStepReported runId report =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleVerifyStepReported_disp_spec h; cases hEq; exact hSeq
  | submitClosureProposals runId props =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleSubmitClosureProposals_disp_spec h; cases hEq; exact hSeq
  | ownerDecided rid? dec =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleOwnerDecided_disp_spec h; cases hEq; exact hSeq
  | ejectChange runId cid _ =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleEjectChange_disp_spec h; cases hEq; exact hSeq
  | forgeCIReported runId ci =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleForgeCIReported_disp_spec h; cases hEq; exact hSeq
  | recordGateEscape esc =>
    dsimp only at h; split at h
    · cases h
    · obtain ⟨_, _, hEq, hSeq, _⟩ := handleRecordGateEscape_disp_spec h; cases hEq; exact hSeq

theorem applyJournalEntry_seqNo
    {s s' : KernelState} {entry : JournalEntry}
    (h : applyJournalEntry s entry = .ok s') :
    s'.seqNo = s.seqNo + 1 := by
  unfold applyJournalEntry at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hs : stepPersisted s entry.timestampMs entry.event with
      | error _ => rw [hs] at h; cases h
      | ok disp =>
        rw [hs] at h
        cases disp with
        | idempotentNoOp _ => cases h
        | appended s1 cmds =>
          cases h
          exact stepPersisted_seqNo hs

theorem applyJournalEntry_preserves_coreInv
    {ownership : RepoOwnership} {s s' : KernelState} {entry : JournalEntry}
    (hInv : CoreInv ownership s)
    (h : applyJournalEntry s entry = .ok s') :
    CoreInv ownership s' := by
  unfold applyJournalEntry at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hs : stepPersisted s entry.timestampMs entry.event with
      | error _ => rw [hs] at h; cases h
      | ok disp =>
        rw [hs] at h
        cases disp with
        | idempotentNoOp _ => cases h
        | appended s1 cmds =>
          cases h
          exact (stepPersisted_preserves hInv hs).inv

theorem replayEntries_preserves_coreInv
    {ownership : RepoOwnership} {s s' : KernelState} {entries : List JournalEntry}
    (hInv : CoreInv ownership s)
    (h : replayEntries s entries = .ok s') :
    CoreInv ownership s' := by
  induction entries generalizing s with
  | nil =>
    unfold replayEntries at h; cases h; exact hInv
  | cons entry rest ih =>
    unfold replayEntries at h
    cases ha : applyJournalEntry s entry with
    | error _ => rw [ha] at h; cases h
    | ok s1 => rw [ha] at h; exact ih (applyJournalEntry_preserves_coreInv hInv ha) h

theorem coreInv_of_replayFull
    {ownership : RepoOwnership} {entries : List JournalEntry} {s : KernelState}
    (h : replayFull ownership entries = .ok s) :
    CoreInv ownership s :=
  replayEntries_preserves_coreInv (coreInv_init ownership) h

theorem replayEntries_append
    (s : KernelState) (xs ys : List JournalEntry) (mid : KernelState)
    (h : replayEntries s xs = .ok mid) :
    replayEntries s (xs ++ ys) = replayEntries mid ys := by
  induction xs generalizing s with
  | nil =>
    unfold replayEntries at h; cases h; rfl
  | cons entry rest ih =>
    simp only [List.cons_append]
    unfold replayEntries at h
    cases ha : applyJournalEntry s entry with
    | error _ => rw [ha] at h; cases h
    | ok s1 =>
      rw [ha] at h; dsimp only at h
      simp only [replayEntries, ha]
      exact ih s1 h

theorem replayFull_snapshot_equiv
    (ownership : RepoOwnership) (prefixLog tailLog : List JournalEntry) (midState : KernelState)
    (hPre : replayFull ownership prefixLog = .ok midState) :
    replaySnapshot ownership (takeSnapshot midState) tailLog = replayFull ownership (prefixLog ++ tailLog) := by
  have hInv : CoreInv ownership midState := coreInv_of_replayFull hPre
  have hVal : validatePersistedSnapshot ownership (takeSnapshot midState) = .ok (takeSnapshot midState) :=
    validatePersistedSnapshot_of_coreInv hInv
  unfold replaySnapshot replayFull
  rw [hVal]
  dsimp only [takeSnapshot]
  exact (replayEntries_append (init ownership) prefixLog tailLog midState hPre).symm

def pushSafetyO14Post
    (s s' : KernelState) (rid : RunId) (w : PushSafetyWitness) : Prop :=
  ∃ br' pend base wtId,
    findBranchRunByRunId? s' rid = some br' ∧
    br'.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base w.existingPr) ∧
    pend.command = .pushWithSafety rid w ∧
    br'.custody = some (.pushInProgress wtId w.plan.proposedHead w.plan.archiveRef w.prePushAttested) ∧
    !w.plan.archiveRef.isEmpty ∧
    w.plan.cleanliness = .clean ∧
    (∀ prRef, w.existingPr = some prRef →
      w.prePushAttested = true ∧
      (∃ k, br'.settledEffects.contains k = true ∧
        k.repo = s'.ledger.repo ∧ k.runId = rid ∧ k.tag = .prePushAttest) ∧
      (∃ br, findBranchRunByRunId? s rid = some br ∧
        ((∃ prevPend, br.phase = .awaitingEffect prevPend (.afterPrePushAttestation w.plan prRef base) ∧
            prevPend.command = .writePrePushAttestation rid prRef w.plan.proposedHead ∧
            br'.settledEffects.contains prevPend.idempotencyKey = true) ∨
          br.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base (some prRef)))))

theorem applyEffectCompleted_pushWithSafety_O14
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {key : IdempotencyKey} {outcome : EffectOutcome} {cmds : List EffectCommand}
    {rid : RunId} {w : PushSafetyWitness}
    (hInv : CoreInv ownership s)
    (hStep : applyEffectCompleted s nowMs key outcome = .ok (.appended s' cmds))
    (hMem : .pushWithSafety rid w ∈ cmds) :
    pushSafetyO14Post s s' rid w := by
  have hPost : StepPost ownership s s' cmds := applyEffectCompleted_preserves hInv hStep
  obtain ⟨hClean, hArchVal, _⟩ := hPost.pushSafe rid w hMem
  have hArchNe : (!w.plan.archiveRef.isEmpty) = true := isValidArchiveRef_not_isEmpty hArchVal
  unfold applyEffectCompleted at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hBrFind : findBranchRunByRunId? s key.runId = some br := requireBranchRun_eq_find hReq
    have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
    have hBrRid : br.runId = key.runId := by
      unfold findBranchRunByRunId? at hBrFind
      exact beq_iff_eq.mp (by simpa using List.find?_some hBrFind)
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hph : br.phase with
        | awaitingEffect pending target =>
          rw [hph] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · rename_i hKeyEq
            have hKey : pending.idempotencyKey = key := by
              cases heq : (pending.idempotencyKey == key) with
              | true => exact beq_iff_eq.mp heq
              | false => simp [bne, heq] at hKeyEq
            let nextSeq := s.seqNo + 1
            let brSettled : BranchRunState :=
              { br with
                settledEffects := br.settledEffects ++ [key]
                reconcileAttempts := 0
                lastActivityAtMs := nowMs }
            cases target with
            | afterPolicyLoad =>
              cases outcome with
              | policyLoaded pol =>
                dsimp only at hStep; unfold applyPolicyLoaded at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · cases hStep; simp [mkPendingEffectAtSeq] at hMem
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterWorktreePrepare =>
              cases outcome with
              | worktreePrepared wtId headSha cl =>
                dsimp only at hStep
                exact absurd hMem ((applyWorktreePrepared_seqNo_noPush hStep).2 rid w)
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterResweepWorktree parkedHead targetHead rem repairStep =>
              cases outcome with
              | resweepWorktreePrepared obsHead cl prepOk mods =>
                dsimp only at hStep; unfold applyResweepWorktreePrepared at hStep; dsimp only at hStep
                cases hpol : br.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep; simp at hMem
                  · split at hStep
                    · cases hStep
                    · cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | some _ => rw [hMP] at hStep; cases hStep; simp at hMem
                      | none =>
                        rw [hMP] at hStep; dsimp only at hStep
                        cases repairStep <;> dsimp only at hStep <;>
                        (split at hStep
                         · cases hStep; simp at hMem
                         · split at hStep
                           · cases hStep
                           · rename_i led' br' cs he
                             cases hStep; exact absurd hMem (enterSweepStep_noPush he rid w))
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterRebase baseHead rem =>
              cases outcome with
              | rebaseCompleted newHead cl anc cust mods =>
                dsimp only at hStep; unfold applyRebaseCompleted at hStep; dsimp only at hStep
                cases hpol : br.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep; simp at hMem
                  · split at hStep
                    · cases hStep; simp at hMem
                    · cases ha : advanceAfterCleanStep s.branchRuns s.ledger nextSeq _ .rebase _ newHead nowMs with
                      | error _ => rw [ha] at hStep; cases hStep
                      | ok res => rw [ha] at hStep; dsimp only at hStep; rcases res with ⟨l', b', cs⟩; cases hStep; exact absurd hMem (advanceAfterCleanStep_noPush ha rid w)
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterRepairCommit baseHead rem fx =>
              cases outcome with
              | repairCommitLanded newHead cl actFx mods =>
                dsimp only at hStep; unfold applyRepairCommitLanded at hStep; dsimp only at hStep
                cases hpol : br.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp only at hStep
                  cases hres : resolveRepairActorCompatibility s _ _ with
                  | error _ => rw [hres] at hStep; cases hStep
                  | ok res1 =>
                    rw [hres] at hStep; dsimp only at hStep; rcases res1 with ⟨brC, sc?⟩
                    split at hStep
                    · cases hStep; simp at hMem
                    · split at hStep
                      · cases hStep
                      · cases sc? with
                        | none =>
                          cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                          | none =>
                            rw [hProt] at hStep; dsimp only at hStep
                            split at hStep
                            · cases hStep
                            · rename_i _ _ _ he; cases hStep; exact absurd hMem (enterSweepStep_noPush he rid w)
                          | some _ => rw [hProt] at hStep; dsimp only at hStep; cases hStep; simp at hMem
                        | some _ =>
                          cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                          | none => rw [hProt] at hStep; dsimp only at hStep; cases hStep; simp at hMem
                          | some _ => rw [hProt] at hStep; dsimp only at hStep; cases hStep; simp at hMem
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha rem =>
              cases outcome with
              | upstreamCommitVerified vSha exOk ancOk =>
                dsimp only at hStep; unfold applyUpstreamCommitVerified at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep; simp at hMem
                  · split at hStep
                    · cases hStep
                    · cases hv : validatePersistedAuthorityRecord s.ledger.ownership certRec false _ true with
                      | error _ => rw [hv] at hStep; dsimp only at hStep; cases hStep; simp at hMem
                      | ok u =>
                        rw [hv] at hStep; dsimp only at hStep
                        cases hr : resumeAfterTwoPartUpdate s s.ledger nextSeq _ headSha rem nowMs [] true _ with
                        | error _ => rw [hr] at hStep; cases hStep
                        | ok res => rw [hr] at hStep; dsimp only at hStep; rcases res with ⟨l', b', cs⟩; cases hStep; exact absurd hMem (resumeAfterTwoPartUpdate_noPush hr rid w)
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPublishFacts headSha =>
              cases outcome with
              | publishFactsReady plan livePr =>
                dsimp only at hStep; unfold applyPublishFactsReady at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · cases livePr with
                  | some pr =>
                    dsimp only at hStep
                    split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep
                        · split at hStep
                          · cases hStep; simp at hMem
                          · cases hpol : br.policy with
                            | none => rw [hpol] at hStep; cases hStep
                            | some pol => rw [hpol] at hStep; dsimp only at hStep; cases hStep; simp [mkPendingEffectAtSeq] at hMem
                  | none =>
                    dsimp only at hStep
                    split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep; simp at hMem
                        · cases hpol : br.policy with
                          | none => rw [hpol] at hStep; cases hStep
                          | some pol =>
                            rw [hpol] at hStep; dsimp only at hStep
                            split at hStep
                            · cases hStep
                            · rename_i wtId _
                              cases hStep
                              simp only [mkPendingEffectAtSeq, List.mem_singleton] at hMem
                              cases hMem
                              let wNew := PushSafetyWitness.forNewBranch plan
                              let effectiveBase := resolveEffectiveBaseBranch pol none
                              let cmd := EffectCommand.pushWithSafety brSettled.runId wNew
                              let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .pushSafety cmd
                              let brNew : BranchRunState :=
                                { brSettled with
                                  policy := some pol
                                  custody := some (.pushInProgress wtId wNew.proposedHead wNew.archiveRef false)
                                  phase := .awaitingEffect pend (.afterPush wNew.proposedHead effectiveBase none)
                                  stepStartedAtMs := nowMs
                                  lastActivityAtMs := nowMs }
                              have hMemNew : brNew ∈ (upsertBranchRun s.branchRuns brNew) :=
                                self_mem_upsertBranchRun s.branchRuns brNew
                              have hFindNew : findBranchRunByRunId?
                                  { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                                    branchRuns := upsertBranchRun s.branchRuns brNew } brNew.runId = some brNew :=
                                findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
                              refine ⟨brNew, pend, effectiveBase, wtId, hFindNew, ?_, rfl, ?_, hArchNe, hClean, ?_⟩
                              · simp [brNew, wNew, PushSafetyWitness.proposedHead, PushSafetyWitness.forNewBranch_existingPr]
                              · simp [brNew, wNew, PushSafetyWitness.proposedHead, PushSafetyWitness.archiveRef, PushSafetyWitness.forNewBranch_prePushAttested]
                              · intro prRef hPr
                                rw [PushSafetyWitness.forNewBranch_existingPr] at hPr
                                cases hPr
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPrePushAttestation plan expectedPr baseBranch =>
              cases outcome with
              | prePushAttestationWritten attestedPr attestedHead =>
                dsimp only at hStep; unfold applyPrePushAttestationWritten at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep; simp at hMem
                        · split at hStep
                          · cases hStep
                          · rename_i wtId _
                            cases hStep
                            simp only [mkPendingEffectAtSeq, List.mem_singleton] at hMem
                            cases hMem
                            let wAtt := PushSafetyWitness.afterVerifiedAttestation plan expectedPr
                            let cmd := EffectCommand.pushWithSafety brSettled.runId wAtt
                            let nextPend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .pushSafety cmd
                            let brNew : BranchRunState :=
                              { brSettled with
                                custody := some (.pushInProgress wtId wAtt.proposedHead wAtt.archiveRef true)
                                phase := .awaitingEffect nextPend (.afterPush wAtt.proposedHead baseBranch wAtt.existingPr)
                                stepStartedAtMs := nowMs
                                lastActivityAtMs := nowMs }
                            have hMemNew : brNew ∈ (upsertBranchRun s.branchRuns brNew) :=
                              self_mem_upsertBranchRun s.branchRuns brNew
                            have hFindNew : findBranchRunByRunId?
                                { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                                  branchRuns := upsertBranchRun s.branchRuns brNew } brNew.runId = some brNew :=
                              findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
                            obtain ⟨hPendCmd, hPendTag, hPendRepo, hPendRid⟩ :=
                              (hInv.prePushSafe br hBrIn).1 pending plan expectedPr baseBranch hph
                            refine ⟨brNew, nextPend, baseBranch, wtId, hFindNew, ?_, rfl, ?_, hArchNe, hClean, ?_⟩
                            · simp [brNew, wAtt, PushSafetyWitness.proposedHead]
                            · simp [brNew, wAtt, PushSafetyWitness.proposedHead, PushSafetyWitness.archiveRef, PushSafetyWitness.afterVerifiedAttestation_prePushAttested]
                            · intro prRef hPr
                              rw [PushSafetyWitness.afterVerifiedAttestation_existingPr] at hPr
                              cases hPr
                              have hKeyIn : key ∈ brNew.settledEffects := by
                                simp [brNew, brSettled]
                              refine ⟨PushSafetyWitness.afterVerifiedAttestation_prePushAttested plan expectedPr,
                                ⟨key, List.contains_iff_mem.mpr hKeyIn, ?_, ?_, ?_⟩,
                                ⟨br, by rw [← hBrRid] at hBrFind; exact hBrFind,
                                  .inl ⟨pending, by rw [PushSafetyWitness.afterVerifiedAttestation_plan]; exact hph,
                                    by rw [PushSafetyWitness.afterVerifiedAttestation_plan]; exact hPendCmd,
                                    List.contains_iff_mem.mpr (by rw [hKey]; exact hKeyIn)⟩⟩⟩
                              · rw [← hKey]; exact hPendRepo
                              · rw [← hKey]; exact hPendRid
                              · rw [← hKey]; exact hPendTag
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPush propHead base _ =>
              cases outcome with
              | pushSucceeded pushedHead =>
                dsimp only at hStep; unfold applyPushSucceeded at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · cases hStep; simp [mkPendingEffectAtSeq] at hMem
              | pushCasConflict _ =>
                dsimp only at hStep; unfold applyPushCasConflict at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · cases hStep; simp at hMem
              | effectFailed _ =>
                dsimp only at hStep; unfold applyEffectFailed at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPublishPR headSha =>
              cases outcome with
              | pullRequestPublished prRef _ pubHead attOk clOk =>
                dsimp only at hStep; unfold applyPullRequestPublished at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · cases hpol : br.policy with
                      | none => rw [hpol] at hStep; cases hStep
                      | some pol =>
                        rw [hpol] at hStep; dsimp only at hStep
                        split at hStep
                        · obtain ⟨_, _, hEq, _, hNo⟩ := scheduleCleanupOrParkForSafety_disp_spec hStep
                          cases hEq; exact absurd hMem (hNo rid w)
                        · cases hStep; simp at hMem
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterCleanup termOut =>
              cases outcome with
              | worktreeCleaned => dsimp only at hStep; cases hStep; simp at hMem
              | effectFailed _ => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
        | _ => rw [hph] at hStep; dsimp only at hStep; cases hStep

theorem retryOrParkPendingEffect_pushWithSafety_O14
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {key : IdempotencyKey} {pend : PendingEffect} {tgt : EffectResumeTarget}
    {nowMs : Nat} {cmds : List EffectCommand} {rid : RunId} {w : PushSafetyWitness}
    (hInv : CoreInv ownership s)
    (hInv' : CoreInv ownership s')
    (hPushSafe : cmdsPushSafe s' cmds)
    (hBrIn : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pend tgt)
    (hRetry : retryOrParkPendingEffect s br key pend tgt nowMs = .appended s' cmds)
    (hMem : .pushWithSafety rid w ∈ cmds) :
    pushSafetyO14Post s s' rid w := by
  obtain ⟨hClean, hArchVal, _⟩ := hPushSafe rid w hMem
  have hArchNe : (!w.plan.archiveRef.isEmpty) = true := isValidArchiveRef_not_isEmpty hArchVal
  have hTail : ∀ (cmd0 : EffectCommand),
      pend.command = cmd0 →
      ((if br.reconcileAttempts + 1 >= defaultMaxReconcileAttempts then
          finalizeTransition s s.ledger (parkOnReconcileLimit br key tgt nowMs) nowMs []
        else
          finalizeTransition s s.ledger
            { br with reconcileAttempts := br.reconcileAttempts + 1, lastActivityAtMs := nowMs }
            nowMs [cmd0]) = .appended s' cmds) →
      pushSafetyO14Post s s' rid w := by
    intro cmd0 hCmdEq hT
    split at hT
    · cases hT; simp at hMem
    · cases hT
      simp only [List.mem_singleton] at hMem
      have hPendCmd : pend.command = .pushWithSafety rid w := hCmdEq.trans hMem.symm
      obtain ⟨_, hPubRid, hPushTgt⟩ := hInv.pendingAgentSafe br hBrIn pend tgt hPh
      have hRidEq : rid = br.runId := hPubRid rid (by simp [hPendCmd, isPublishCmdFor])
      subst hRidEq
      obtain ⟨base, rfl⟩ := hPushTgt br.runId w hPendCmd
      obtain ⟨w0, wtId, hCmd0, _, _, hCust, hPrInv⟩ :=
        (hInv.prePushSafe br hBrIn).2 pend w.plan.proposedHead base w.existingPr hPh
      have hwEq : w0 = w := by
        have hEq : EffectCommand.pushWithSafety br.runId w0 = EffectCommand.pushWithSafety br.runId w :=
          hCmd0.symm.trans hPendCmd
        cases hEq; rfl
      subst hwEq
      let brNew : BranchRunState :=
        { br with reconcileAttempts := br.reconcileAttempts + 1, lastActivityAtMs := nowMs }
      have hMemNew : brNew ∈ upsertBranchRun s.branchRuns brNew :=
        self_mem_upsertBranchRun s.branchRuns brNew
      have hFindNew : findBranchRunByRunId?
          { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
            branchRuns := upsertBranchRun s.branchRuns brNew } br.runId = some brNew :=
        findBranchRunByRunId?_of_mem_coreInv hInv' hMemNew
      have hFindOld : findBranchRunByRunId? s br.runId = some br :=
        findBranchRunByRunId?_of_mem_coreInv hInv hBrIn
      refine ⟨brNew, pend, base, wtId, hFindNew, hPh, hPendCmd, hCust, hArchNe, hClean, ?_⟩
      intro prRef hPr
      obtain ⟨hAtt, k, hkIn, hkRepo, hkRid, hkTag⟩ := hPrInv prRef hPr
      refine ⟨hAtt, ⟨k, List.contains_iff_mem.mpr hkIn, hkRepo, hkRid, hkTag⟩,
        ⟨br, hFindOld, .inr (by rw [← hPr]; exact hPh)⟩⟩
  unfold retryOrParkPendingEffect at hRetry
  cases hpc : pend.command with
  | preparePublishFacts _ _ _ _ | writePrePushAttestation _ _ _ | pushWithSafety _ _ =>
    rw [hpc] at hRetry; dsimp only at hRetry
    split at hRetry
    · cases hRetry; simp at hMem
    · exact hTail _ hpc hRetry
  | _ =>
    rw [hpc] at hRetry; dsimp only at hRetry
    exact hTail _ hpc hRetry

theorem handleReconcilePendingEffect_pushWithSafety_O14
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {key : IdempotencyKey} {obs : ObservedExternalFact} {cmds : List EffectCommand}
    {rid : RunId} {w : PushSafetyWitness}
    (hInv : CoreInv ownership s)
    (hStep : handleReconcilePendingEffect s nowMs key obs = .ok (.appended s' cmds))
    (hMem : .pushWithSafety rid w ∈ cmds) :
    pushSafetyO14Post s s' rid w := by
  have hPost : StepPost ownership s s' cmds := handleReconcilePendingEffect_preserves hInv hStep
  unfold handleReconcilePendingEffect at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hph : br.phase with
        | awaitingEffect pending target =>
          rw [hph] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases target with
            | afterPolicyLoad =>
              cases obs with
              | policyObserved _ => dsimp only at hStep; exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | _ => dsimp only at hStep; cases hStep
            | afterWorktreePrepare =>
              cases obs with
              | worktreeObserved _ _ _ =>
                dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep; simp at hMem
                  · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | worktreeMissing =>
                dsimp only at hStep
                exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | _ => dsimp only at hStep; cases hStep
            | afterResweepWorktree parkedHead targetHead rem repairStep =>
              cases obs with
              | resweepWorktreeObserved obsHead cl mods =>
                have hNoPushResweep : ∀ {brObs : BranchRunState},
                    retryOrParkPendingEffect s brObs key pending (.afterResweepWorktree parkedHead targetHead rem repairStep) nowMs =
                      .appended s' cmds →
                    pushSafetyO14Post s s' rid w := by
                  intro brObs hR
                  obtain ⟨_, _, _, _, _, hCmd⟩ :=
                    pendingEffect_afterResweep_command_eq (hInv.pendingMetaValid br hBrIn pending _ hph).2.2.2.1
                  unfold retryOrParkPendingEffect at hR
                  rw [hCmd] at hR; dsimp only at hR
                  split at hR
                  · cases hR; simp at hMem
                  · cases hR; simp at hMem
                dsimp only at hStep; unfold reconcileResweepObserved at hStep; dsimp only at hStep
                split at hStep
                · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                · split at hStep
                  · split at hStep
                    · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                    · exact hNoPushResweep (Except.ok.inj hStep)
                  · split at hStep
                    · exact hNoPushResweep (Except.ok.inj hStep)
                    · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | worktreeMissing => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterRebase baseHead rem =>
              cases obs with
              | rebaseObserved _ _ _ _ _ =>
                dsimp only at hStep; unfold reconcileRebaseObserved at hStep; dsimp only at hStep
                split at hStep
                · cases hStep; simp at hMem
                · split at hStep
                  · split at hStep
                    · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                    · cases hStep; simp at hMem
                  · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | worktreeMissing => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterRepairCommit baseHead rem fx =>
              cases obs with
              | repairCommitObserved _ _ actFx? _ =>
                dsimp only at hStep
                split at hStep
                · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                · split at hStep
                  · cases actFx? with
                    | none => dsimp only at hStep; cases hStep
                    | some _ => dsimp only at hStep; exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                  · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | worktreeMissing => dsimp only at hStep; cases hStep; simp at hMem
              | _ => dsimp only at hStep; cases hStep
            | afterVerifyUpstreamCommit _ _ _ _ _ _ _ =>
              cases obs with
              | upstreamCommitObserved _ _ _ => dsimp only at hStep; exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPublishFacts _ =>
              cases obs with
              | publishFactsObserved _ _ => dsimp only at hStep; exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPrePushAttestation _ _ _ =>
              cases obs with
              | prePushAttestationObserved _ _ =>
                dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                  · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | prePushAttestationMissing =>
                dsimp only at hStep
                exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | _ => dsimp only at hStep; cases hStep
            | afterPush propHead _ _ =>
              cases obs with
              | remoteRefObserved rem? =>
                dsimp only at hStep; unfold reconcilePushObserved at hStep
                cases rem? with
                | some remSha =>
                  dsimp only at hStep
                  split at hStep
                  · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                  · cases hpc : pending.command with
                    | pushWithSafety _ _ =>
                      rw [hpc] at hStep; dsimp only at hStep
                      split at hStep
                      · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
                      · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                    | _ => rw [hpc] at hStep; dsimp only at hStep; cases hStep
                | none =>
                  dsimp only at hStep
                  cases hpc : pending.command with
                  | pushWithSafety _ _ =>
                    rw [hpc] at hStep; dsimp only at hStep
                    split at hStep
                    · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
                    · split at hStep
                      · cases hStep
                      · cases hStep; simp at hMem
                  | _ => rw [hpc] at hStep; dsimp only at hStep; cases hStep
              | _ => dsimp only at hStep; cases hStep
            | afterPublishPR headSha =>
              cases obs with
              | pullRequestObserved _ _ _ _ _ =>
                dsimp only at hStep
                split at hStep
                · exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
                · exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | pullRequestMissing =>
                dsimp only at hStep
                exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | _ => dsimp only at hStep; cases hStep
            | afterCleanup _ =>
              cases obs with
              | worktreeMissing => dsimp only at hStep; exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
              | worktreeObserved _ _ _ =>
                dsimp only at hStep
                exact retryOrParkPendingEffect_pushWithSafety_O14 hInv hPost.inv hPost.pushSafe hBrIn hph (Except.ok.inj hStep) hMem
              | _ => dsimp only at hStep; cases hStep
        | _ => rw [hph] at hStep; dsimp only at hStep; cases hStep

theorem stepPersisted_pushWithSafety_O14
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {ev : PersistedEvent} {cmds : List EffectCommand}
    {rid : RunId} {w : PushSafetyWitness}
    (hInv : CoreInv ownership s)
    (hStep : stepPersisted s nowMs ev = .ok (.appended s' cmds))
    (hMem : .pushWithSafety rid w ∈ cmds) :
    pushSafetyO14Post s s' rid w := by
  unfold stepPersisted at hStep
  cases ev with
  | effectCompleted key outcome =>
    exact applyEffectCompleted_pushWithSafety_O14 hInv hStep hMem
  | reconcilePendingEffect key obs =>
    exact handleReconcilePendingEffect_pushWithSafety_O14 hInv hStep hMem
  | enterChangeSet req =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleEnterChangeSet_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | resumeInterruptedStep runId obs cl =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleResumeInterruptedStep_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | authorResweep runId newHead actors =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleAuthorResweep_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | reapOrphanRun req =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleReapOrphanRun_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | cleanStepCompleted runId st head =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleCleanStepCompleted_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | pass1AutoEditReported runId st kind head mods ed? defs nonDefs =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handlePass1AutoEditReported_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | reviewStepReported runId report =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleReviewStepReported_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | verifyStepReported runId report =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleVerifyStepReported_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | submitClosureProposals runId props =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleSubmitClosureProposals_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | ownerDecided rid? dec =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleOwnerDecided_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | ejectChange runId cid _ =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleEjectChange_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | forgeCIReported runId ci =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleForgeCIReported_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)
  | recordGateEscape esc =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · obtain ⟨_, _, hEq, _, hNo⟩ := handleRecordGateEscape_disp_spec hStep; cases hEq; exact absurd hMem (hNo rid w)

theorem stepPersisted_publishFactsReady_some_O14
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {key : IdempotencyKey} {plan : PrePushSafetyPlan} {pr : ForgePRInfo}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : stepPersisted s nowMs (.effectCompleted key (.publishFactsReady plan (some pr))) = .ok (.appended s' cmds)) :
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      pr.branch = br'.branch.branch ∧
      (cmds ≠ [] →
        ∃ pend base,
          br'.phase = .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef base) ∧
          pend.command = .writePrePushAttestation key.runId pr.prRef plan.proposedHead ∧
          pend.idempotencyKey.tag = .prePushAttest) := by
  have hPost : StepPost ownership s s' cmds := stepPersisted_preserves hInv hStep
  unfold stepPersisted applyEffectCompleted at hStep
  dsimp only at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hBrFind : findBranchRunByRunId? s key.runId = some br := requireBranchRun_eq_find hReq
    have hBrRid : br.runId = key.runId := by
      unfold findBranchRunByRunId? at hBrFind
      exact beq_iff_eq.mp (by simpa using List.find?_some hBrFind)
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hph : br.phase with
        | awaitingEffect pending target =>
          rw [hph] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases target with
            | afterPublishFacts headSha =>
              unfold applyPublishFactsReady at hStep; dsimp only at hStep
              split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · rename_i hBrMatch
                  have hPrBr : pr.branch = br.branch.branch := by
                    by_cases hne : (pr.branch != br.branch.branch) = true
                    · simp [hne] at hBrMatch
                    · exact beq_iff_eq.mp (by simpa [bne] using hne)
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · rename_i rs _
                        cases hStep
                        let brSettled : BranchRunState :=
                          { br with
                            settledEffects := br.settledEffects ++ [key]
                            reconcileAttempts := 0
                            lastActivityAtMs := nowMs }
                        let brNew : BranchRunState :=
                          { brSettled with
                            custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead headSha
                            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
                            stepStartedAtMs := nowMs
                            lastActivityAtMs := nowMs }
                        have hMemNew : brNew ∈ upsertBranchRun s.branchRuns brNew :=
                          self_mem_upsertBranchRun s.branchRuns brNew
                        have hFindNew : findBranchRunByRunId?
                            { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                              branchRuns := upsertBranchRun s.branchRuns brNew } key.runId = some brNew := by
                          rw [← hBrRid]
                          exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
                        exact ⟨brNew, hFindNew, hPrBr, fun hne => absurd rfl hne⟩
                      · cases hpol : br.policy with
                        | none => rw [hpol] at hStep; cases hStep
                        | some pol =>
                          rw [hpol] at hStep; dsimp only at hStep; cases hStep
                          let brSettled : BranchRunState :=
                            { br with
                              policy := some pol
                              settledEffects := br.settledEffects ++ [key]
                              reconcileAttempts := 0
                              lastActivityAtMs := nowMs }
                          let effectiveBase := resolveEffectiveBaseBranch pol (some pr)
                          let cmd := EffectCommand.writePrePushAttestation brSettled.runId pr.prRef plan.proposedHead
                          let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId (s.seqNo + 1) .prePushAttest cmd
                          let brNew : BranchRunState :=
                            { brSettled with
                              phase := .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef effectiveBase)
                              stepStartedAtMs := nowMs
                              lastActivityAtMs := nowMs }
                          have hMemNew : brNew ∈ upsertBranchRun s.branchRuns brNew :=
                            self_mem_upsertBranchRun s.branchRuns brNew
                          have hFindNew : findBranchRunByRunId?
                              { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                                branchRuns := upsertBranchRun s.branchRuns brNew } key.runId = some brNew := by
                            rw [← hBrRid]
                            exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
                          refine ⟨brNew, hFindNew, hPrBr, fun _ => ⟨pend, effectiveBase, rfl, ?_, rfl⟩⟩
                          simp [pend, mkPendingEffectAtSeq, cmd, brSettled, hBrRid]
            | _ => cases hStep
        | _ => rw [hph] at hStep; dsimp only at hStep; cases hStep

theorem defaultMaxEmptyCIPollAttempts_bounds :
    0 < defaultMaxEmptyCIPollAttempts ∧
      defaultMaxEmptyCIPollAttempts < defaultMaxCIPollAttempts := by
  unfold defaultMaxEmptyCIPollAttempts defaultMaxCIPollAttempts
  omega

theorem step_emptyChecksRefused_grace_window
    {ownership : RepoOwnership} {s : KernelState} {nowMs : Nat}
    {runId : RunId} {br : BranchRunState} {headSha : CommitSha} {prRef : PullRequestRef}
    (hInv : CoreInv ownership s)
    (hTs : s.lastTimestampMs ≤ nowMs)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hPh : br.phase = .awaitingCI headSha prRef)
    (hGrace : br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts) :
    ∃ s' br',
      step s nowMs (.forgeCIReported runId (.emptyChecksRefused headSha)) =
        .ok (.appended s' [.pollForgeCI runId prRef headSha]) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase = .awaitingCI headSha prRef ∧
      br'.phase.isGatePassed = false ∧
      br'.phase.isTerminal = false ∧
      br'.ciPollAttempts = br.ciPollAttempts + 1 := by
  have hReq : requireBranchRun s runId = .ok br := by
    unfold requireBranchRun
    rw [hFind]
  have hBrRid : br.runId = runId := by
    unfold findBranchRunByRunId? at hFind
    exact beq_iff_eq.mp (by simpa using List.find?_some hFind)
  have hNotLt : ¬ (nowMs < s.lastTimestampMs) := Nat.not_lt.mpr hTs
  let brNext : BranchRunState := { br with ciPollAttempts := br.ciPollAttempts + 1 }
  let brNew : BranchRunState := { brNext with lastActivityAtMs := nowMs }
  let s' : KernelState :=
    { ledger := s.ledger
      seqNo := s.seqNo + 1
      lastTimestampMs := nowMs
      branchRuns := upsertBranchRun s.branchRuns brNew }
  have hStep : step s nowMs (.forgeCIReported runId (.emptyChecksRefused headSha)) =
      .ok (.appended s' [.pollForgeCI runId prRef headSha]) := by
    unfold step eraseToPersistedEvent stepPersisted
    simp only [hNotLt, ↓reduceIte]
    unfold handleForgeCIReported
    rw [hReq]
    dsimp only
    rw [hPh]
    simp only [ForgeCIOutcome.headSha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hGrace]
    simp [finalizeTransition, s', brNew, brNext, hPh, hBrRid]
  have hPost := step_preserves hInv hStep
  have hMemNew : brNew ∈ s'.branchRuns := self_mem_upsertBranchRun s.branchRuns brNew
  have hFindNew : findBranchRunByRunId? s' runId = some brNew := by
    rw [← hBrRid]
    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
  refine ⟨s', brNew, hStep, hFindNew, hPh, ?_, ?_, rfl⟩
  · simp [brNew, brNext, hPh, SM2Phase.isGatePassed]
  · simp [brNew, brNext, hPh, SM2Phase.isTerminal]

theorem step_emptyChecksRefused_exhausted_parks_fail_closed
    {ownership : RepoOwnership} {s : KernelState} {nowMs : Nat}
    {runId : RunId} {br : BranchRunState} {headSha : CommitSha} {prRef : PullRequestRef}
    (hInv : CoreInv ownership s)
    (hTs : s.lastTimestampMs ≤ nowMs)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hPh : br.phase = .awaitingCI headSha prRef)
    (hExhaust : br.ciPollAttempts + 1 ≥ defaultMaxEmptyCIPollAttempts) :
    ∃ s' br',
      step s nowMs (.forgeCIReported runId (.emptyChecksRefused headSha)) =
        .ok (.appended s' []) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase = .parkedForOwner
        (NonEmptyList.singleton (.forgeCIBlocking "forge reported zero CI checks while no_ci is false"))
        (.resumeCI headSha prRef) ∧
      br'.phase.isGatePassed = false ∧
      br'.phase.isTerminal = false ∧
      br'.ciPollAttempts = 0 := by
  have hReq : requireBranchRun s runId = .ok br := by
    unfold requireBranchRun
    rw [hFind]
  have hBrRid : br.runId = runId := by
    unfold findBranchRunByRunId? at hFind
    exact beq_iff_eq.mp (by simpa using List.find?_some hFind)
  have hNotLt : ¬ (nowMs < s.lastTimestampMs) := Nat.not_lt.mpr hTs
  have hNotGrace : ¬ (br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts) := Nat.not_lt.mpr hExhaust
  let prReason := ParkingReason.forgeCIBlocking "forge reported zero CI checks while no_ci is false"
  let brNext : BranchRunState :=
    { br with
      ciPollAttempts := 0
      phase := .parkedForOwner (NonEmptyList.singleton prReason) (.resumeCI headSha prRef)
      stepStartedAtMs := nowMs }
  let brNew : BranchRunState := { brNext with lastActivityAtMs := nowMs }
  let s' : KernelState :=
    { ledger := s.ledger
      seqNo := s.seqNo + 1
      lastTimestampMs := nowMs
      branchRuns := upsertBranchRun s.branchRuns brNew }
  have hStep : step s nowMs (.forgeCIReported runId (.emptyChecksRefused headSha)) =
      .ok (.appended s' []) := by
    unfold step eraseToPersistedEvent stepPersisted
    simp only [hNotLt, ↓reduceIte]
    unfold handleForgeCIReported
    rw [hReq]
    dsimp only
    rw [hPh]
    simp only [ForgeCIOutcome.headSha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNotGrace]
    simp [finalizeTransition, s', brNew, brNext, prReason]
  have hPost := step_preserves hInv hStep
  have hMemNew : brNew ∈ s'.branchRuns := self_mem_upsertBranchRun s.branchRuns brNew
  have hFindNew : findBranchRunByRunId? s' runId = some brNew := by
    rw [← hBrRid]
    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hMemNew
  exact ⟨s', brNew, hStep, hFindNew, rfl, rfl, rfl, rfl⟩

theorem step_emptyChecksRefused_never_terminal_pass
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {runId : RunId} {sha : CommitSha} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : step s nowMs (.forgeCIReported runId (.emptyChecksRefused sha)) = .ok (.appended s' cmds)) :
    ∃ br',
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isGatePassed = false ∧
      br'.phase.isTerminal = false := by
  have hOrig := hStep
  unfold step eraseToPersistedEvent stepPersisted at hStep
  by_cases hts : nowMs < s.lastTimestampMs
  · simp [hts] at hStep
  · have hTs : s.lastTimestampMs ≤ nowMs := Nat.le_of_not_lt hts
    simp only [hts, ↓reduceIte] at hStep
    unfold handleForgeCIReported at hStep
    cases hReq : requireBranchRun s runId with
    | error _ => rw [hReq] at hStep; cases hStep
    | ok br =>
      have hFind := requireBranchRun_eq_find hReq
      rw [hReq] at hStep; dsimp only at hStep
      cases hPh : br.phase with
      | awaitingCI headSha prRef =>
        rw [hPh] at hStep; dsimp only at hStep
        by_cases hNe : ((ForgeCIOutcome.emptyChecksRefused sha).headSha != headSha) = true
        · simp [hNe] at hStep
        · have hShaEq : sha = headSha := beq_iff_eq.mp (by simpa [ForgeCIOutcome.headSha, bne] using hNe)
          subst hShaEq
          by_cases hGrace : br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts
          · obtain ⟨s1, br1, hStep1, hFind1, _, hPass1, hTerm1, _⟩ :=
              step_emptyChecksRefused_grace_window hInv hTs hFind hPh hGrace
            rw [hStep1] at hOrig
            injection hOrig with hApp
            injection hApp with hSEq _
            subst hSEq
            exact ⟨br1, hFind1, hPass1, hTerm1⟩
          · have hExhaust : br.ciPollAttempts + 1 ≥ defaultMaxEmptyCIPollAttempts := Nat.le_of_not_lt hGrace
            obtain ⟨s1, br1, hStep1, hFind1, _, hPass1, hTerm1, _⟩ :=
              step_emptyChecksRefused_exhausted_parks_fail_closed hInv hTs hFind hPh hExhaust
            rw [hStep1] at hOrig
            injection hOrig with hApp
            injection hApp with hSEq _
            subst hSEq
            exact ⟨br1, hFind1, hPass1, hTerm1⟩
      | _ => rw [hPh] at hStep; cases hStep

end

end VandVCore.Proofs
