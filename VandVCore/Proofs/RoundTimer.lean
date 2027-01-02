module

public import VandVCore.Projections
public import VandVCore.Proofs.ObligationsClosed

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem projectFromBranchRun_liveness_working_iff (repo : RepoId) (br : BranchRunState) :
    (projectFromBranchRun repo (some br)).liveness = .working ↔ br.phase.isWorking = true := by
  unfold projectFromBranchRun SM2Phase.isWorking
  cases hph : br.phase with
  | awaitingEffect p tgt => cases tgt <;> simp [hph]
  | sweeping st rem h => simp [hph]
  | firstPrinciplesRCA ids rem h => simp [hph]
  | awaitingCI h pr => simp [hph]
  | parkedForOwner rs tgt => cases tgt <;> simp [hph]
  | cleanPass h pr => simp [hph]
  | passedWithClosure h pr ov => simp [hph]
  | aborted r h => simp [hph]

theorem projectFromBranchRun_liveness_parked_iff (repo : RepoId) (br : BranchRunState) :
    (projectFromBranchRun repo (some br)).liveness = .parked ↔ br.phase.isParked = true := by
  unfold projectFromBranchRun SM2Phase.isParked
  cases hph : br.phase with
  | awaitingEffect p tgt => cases tgt <;> simp [hph]
  | sweeping st rem h => simp [hph]
  | firstPrinciplesRCA ids rem h => simp [hph]
  | awaitingCI h pr => simp [hph]
  | parkedForOwner rs tgt => cases tgt <;> simp [hph]
  | cleanPass h pr => simp [hph]
  | passedWithClosure h pr ov => simp [hph]
  | aborted r h => simp [hph]

theorem projectRunStatus_roundActiveSeconds_eq
    {s : KernelState} {runId : RunId} {br : BranchRunState} {nowMs : Nat}
    (hFind : findBranchRunByRunId? s runId = some br) :
    (projectRunStatus s runId).roundActiveSeconds nowMs = (nowMs - br.roundStartedAtMs) / 1000 := by
  unfold projectRunStatus
  rw [hFind]
  unfold projectFromBranchRun RunStatusView.roundActiveSeconds
  rfl

theorem resetRoundIfWorking_phase (nowMs : Nat) (br : BranchRunState) :
    (resetRoundIfWorking nowMs br).phase = br.phase := by
  unfold resetRoundIfWorking
  split <;> rfl

theorem resetRoundIfWorking_working {nowMs : Nat} {br : BranchRunState}
    (hW : (resetRoundIfWorking nowMs br).phase.isWorking = true) :
    (resetRoundIfWorking nowMs br).roundStartedAtMs = nowMs := by
  rw [resetRoundIfWorking_phase] at hW
  unfold resetRoundIfWorking
  simp [hW]

private theorem isParked_and_isWorking_false {ph : SM2Phase}
    (hP : ph.isParked = true) (hW : ph.isWorking = true) : False := by
  cases ph <;> simp [SM2Phase.isParked, SM2Phase.isWorking] at hP hW

private theorem mem_of_findBranchRunByRunId?_some {s : KernelState} {runId : RunId}
    {br : BranchRunState} (h : findBranchRunByRunId? s runId = some br) :
    br ∈ s.branchRuns ∧ br.runId = runId := by
  unfold findBranchRunByRunId? at h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (by simpa using List.find?_some h)⟩

private theorem mem_upsertBranchRun_or {runs : List BranchRunState} {br' x : BranchRunState}
    (h : x ∈ upsertBranchRun runs br') : x = br' ∨ x ∈ runs := by
  unfold upsertBranchRun at h
  split at h
  · obtain ⟨y, hy, hEq⟩ := List.mem_map.mp h
    split at hEq
    · exact .inl hEq.symm
    · exact .inr (hEq ▸ hy)
  · rcases List.mem_append.mp h with h1 | h2
    · exact .inr h1
    · exact .inl (List.mem_singleton.mp h2)

private theorem branchRun_eq_or_unchanged_of_upsert
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {seq' ts' : Nat} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hFind' : findBranchRunByRunId?
      { ledger := led', seqNo := seq', lastTimestampMs := ts',
        branchRuns := upsertBranchRun s.branchRuns brFin } runId = some br') :
    br' = brFin ∨ br' = br := by
  obtain ⟨hMem, hRid⟩ := mem_of_findBranchRunByRunId?_some hFind
  obtain ⟨hMem', hRid'⟩ := mem_of_findBranchRunByRunId?_some hFind'
  dsimp only at hMem'
  rcases mem_upsertBranchRun_or hMem' with hEq | hOld
  · exact .inl hEq
  · exact .inr (mem_eq_of_map_nodup hInv.runIdsNodup hOld hMem (hRid'.trans hRid.symm))

private theorem parked_to_working_of_finalize
    {ownership : RepoOwnership} {s s' : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hFin : (Except.ok (finalizeTransition s led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true)
    (hRes : brFin.phase.isWorking = true → brFin.roundStartedAtMs = nowMs) :
    br'.roundStartedAtMs = nowMs := by
  injection hFin with hEq
  unfold finalizeTransition at hEq
  injection hEq with hS _
  subst hS
  rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
  · exact hRes hWorking
  · exact False.elim (isParked_and_isWorking_false hParked hWorking)

private theorem parked_to_working_of_finalize_notWorking
    {ownership : RepoOwnership} {s s' : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hFin : (Except.ok (finalizeTransition s led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true)
    (hNotW : brFin.phase.isWorking = false) :
    br'.roundStartedAtMs = nowMs :=
  parked_to_working_of_finalize hInv hFind hParked hFin hFind' hWorking (fun hW => by rw [hNotW] at hW; cases hW)

private theorem parked_to_working_of_finalize_resetRound
    {ownership : RepoOwnership} {s s' : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hFin : (Except.ok (finalizeTransition s led' (resetRoundIfWorking nowMs brFin) nowMs cmds) :
      Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true) :
    br'.roundStartedAtMs = nowMs :=
  parked_to_working_of_finalize hInv hFind hParked hFin hFind' hWorking resetRoundIfWorking_working

private theorem parked_to_working_of_finalize_other
    {ownership : RepoOwnership} {s s' : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hFin : (Except.ok (finalizeTransition s led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true)
    (hNe : brFin.runId ≠ runId) :
    br'.roundStartedAtMs = nowMs := by
  injection hFin with hEq
  unfold finalizeTransition at hEq
  injection hEq with hS _
  subst hS
  have hRid' : br'.runId = runId := (mem_of_findBranchRunByRunId?_some hFind').2
  rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
  · exact False.elim (hNe hRid')
  · exact False.elim (isParked_and_isWorking_false hParked hWorking)

private theorem preserve_of_finalize_eq
    {ownership : RepoOwnership} {s s' : KernelState} {led' : RepoLedger}
    {brFin br br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hFin : (Except.ok (finalizeTransition s led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hEq : brFin.runId = runId → brFin.roundStartedAtMs = br.roundStartedAtMs) :
    br'.roundStartedAtMs = br.roundStartedAtMs := by
  injection hFin with hF
  unfold finalizeTransition at hF
  injection hF with hS _
  subst hS
  have hRid' : br'.runId = runId := (mem_of_findBranchRunByRunId?_some hFind').2
  rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
  · exact hEq hRid'
  · rfl

theorem enterSweepStep_preserves_roundStartedAtMs
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {rem : List CheckStep} {hSha : CommitSha} {cmds : List EffectCommand}
    (h : enterSweepStep runs led nextSeq br rem hSha nowMs = .ok (led', br', cmds)) :
    br'.roundStartedAtMs = br.roundStartedAtMs ∧ br'.runId = br.runId := by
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
      | some _ => rw [hpol] at h; cases h; exact ⟨rfl, rfl⟩
    | review | document | verify | lint =>
      dsimp only at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
  | none =>
    rw [hN] at h; dsimp only at h
    cases hCom : commitStagedClosures runs led br hSha with
    | error _ => rw [hCom] at h; cases h
    | ok out =>
      rw [hCom] at h
      cases out with
      | needsRepair _ => cases h; exact ⟨rfl, rfl⟩
      | needsVerifyUpstream _ _ _ _ _ => cases h; exact ⟨rfl, rfl⟩
      | committed ledC brC prs =>
        have hEqC : brC.roundStartedAtMs = br.roundStartedAtMs ∧ brC.runId = br.runId := by
          unfold commitStagedClosures at hCom
          dsimp +zetaHave only at hCom
          split at hCom
          · cases hCom; exact ⟨rfl, rfl⟩
          · split at hCom
            · cases hCom
            · split at hCom
              · cases hCom; exact ⟨rfl, rfl⟩
              · split at hCom
                · cases hCom
                · split at hCom
                  · cases hCom
                  · split at hCom
                    · cases hCom; exact ⟨rfl, rfl⟩
                    · cases hCom; exact ⟨rfl, rfl⟩
        dsimp only at h
        split at h
        · cases h; exact hEqC
        · cases h; exact hEqC

theorem advanceAfterCleanStep_preserves_roundStartedAtMs
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {cleared : CheckStep} {rem : List CheckStep}
    {hSha : CommitSha} {lintCov : Bool} {cmds : List EffectCommand}
    (h : advanceAfterCleanStep runs led nextSeq br cleared rem hSha nowMs lintCov = .ok (led', br', cmds)) :
    br'.roundStartedAtMs = br.roundStartedAtMs ∧ br'.runId = br.runId := by
  unfold advanceAfterCleanStep at h
  dsimp only at h
  simpa using enterSweepStep_preserves_roundStartedAtMs h

theorem enterFirstPrinciplesRCA_preserves_roundStartedAtMs
    {br br' : BranchRunState} {openIds : NonEmptyList DefectId}
    {rem : List CheckStep} {hSha : CommitSha} {nowMs : Nat} {cmds : List EffectCommand}
    (h : enterFirstPrinciplesRCA br openIds rem hSha nowMs = .ok (br', cmds)) :
    br'.roundStartedAtMs = br.roundStartedAtMs ∧ br'.runId = br.runId := by
  unfold enterFirstPrinciplesRCA at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some _ =>
    rw [hpol] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩

theorem emitRepairCommitEffect_sets_roundStartedAtMs
    {led led' : RepoLedger} {nextSeq nowMs : Nat} {br br' : BranchRunState}
    {step : CheckStep} {fixer : ActorId} {baseHead : CommitSha}
    {nextRecheck : List CheckStep} {cmds : List EffectCommand}
    (h : emitRepairCommitEffect led nextSeq br step fixer baseHead nextRecheck nowMs = .ok (led', br', cmds)) :
    br'.roundStartedAtMs = nowMs ∧ br'.phase.isWorking = true := by
  unfold emitRepairCommitEffect at h
  cases hpol : br.policy with
  | none => rw [hpol] at h; cases h
  | some _ =>
    rw [hpol] at h; dsimp +zetaHave only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩

private theorem applyImmediateOwnerProposals_preserves_roundStartedAtMs
    {runs : List BranchRunState} {led led' : RepoLedger} {br br' : BranchRunState}
    {hSha : CommitSha} {ps : List PersistedClosureProposal}
    (h : applyImmediateOwnerProposals runs led br hSha ps = .ok (led', br')) :
    br'.roundStartedAtMs = br.roundStartedAtMs ∧ br'.runId = br.runId := by
  induction ps generalizing led br with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    unfold applyImmediateOwnerProposals at h
    split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        simpa using ih h

private theorem resumeAfterTwoPartUpdate_runId
    {s : KernelState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {hSha : CommitSha} {rem : List CheckStep}
    {extraReasons : List ParkingReason} {enforceBudget alreadySwept : Bool} {cmds : List EffectCommand}
    (hR : resumeAfterTwoPartUpdate s led nextSeq br hSha rem nowMs extraReasons enforceBudget alreadySwept = .ok (led', br', cmds)) :
    br'.runId = br.runId := by
  unfold resumeAfterTwoPartUpdate at hR
  dsimp +zetaHave only at hR
  split at hR
  · split at hR
    · cases hR; rfl
    · exact (enterSweepStep_preserves_roundStartedAtMs hR).2
  · split at hR
    · cases hR
    · split at hR
      · cases hR; rfl
      · split at hR
        · cases hR; rfl
        · split at hR
          · unfold dispatchResumeRepair at hR
            split at hR
            · cases hR
            · dsimp +zetaHave only at hR
              cases hInf : inferRepairStep (normalizeCheckSteps rem) <;> rw [hInf] at hR <;> dsimp +zetaHave only at hR <;>
              (split at hR
               · cases hR; rfl
               · split at hR
                 · cases hR; rfl
                 · split at hR
                   · cases hR; rfl
                   · split at hR
                     · split at hR
                       · cases hR; rfl
                       · cases hR
                       · unfold emitRepairCommitEffect at hR
                         split at hR
                         · cases hR
                         · dsimp +zetaHave only at hR
                           split at hR
                           · cases hR
                           · split at hR
                             · cases hR
                             · cases hR; dsimp only [recordFixerOnRun]; split <;> rfl
                     · cases hR; rfl)
          · exact (enterSweepStep_preserves_roundStartedAtMs hR).2

private theorem recordFixerOnRun_preserves_roundStartedAtMs (led : RepoLedger) (br : BranchRunState) (a : ActorId) :
    (recordFixerOnRun led br a).2.roundStartedAtMs = br.roundStartedAtMs ∧
    (recordFixerOnRun led br a).2.runId = br.runId := ⟨rfl, rfl⟩

private theorem fold_recordFixerOnRun_preserves_roundStartedAtMs
    (xs : List ActorId) (led : RepoLedger) (br : BranchRunState) :
    (xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)).2.roundStartedAtMs = br.roundStartedAtMs ∧
    (xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)).2.runId = br.runId := by
  induction xs generalizing led br with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    dsimp only [List.foldl]
    exact ih (recordFixerOnRun led br a).1 (recordFixerOnRun led br a).2

private theorem pruneConflictingSiblingElimStaged_preserves_phase_and_round
    {runs : List BranchRunState} {curRunId : RunId} {src : DefectSource} {fAuthors : List ActorId}
    {b' : BranchRunState} (hMem : b' ∈ pruneConflictingSiblingElimStaged runs curRunId src fAuthors) :
    ∃ b ∈ runs, b'.runId = b.runId ∧ b'.phase = b.phase ∧ b'.roundStartedAtMs = b.roundStartedAtMs := by
  unfold pruneConflictingSiblingElimStaged at hMem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hMem
  dsimp only
  split
  · split
    · exact ⟨b, hb, rfl, rfl, rfl⟩
    · exact ⟨b, hb, rfl, rfl, rfl⟩
  · exact ⟨b, hb, rfl, rfl, rfl⟩

private theorem ingestConfirmedDefectsLoop_preserves_phase_and_round
    {s : KernelState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {thresh : Nat} {hThresh : thresh ≥ 2} {acc acc' : IngestAcc} {fs : List ConfirmedDefectFinding}
    (h : ingestConfirmedDefectsLoop s led br hSha thresh hThresh acc fs = .ok acc') :
    ∀ b' ∈ acc'.sibRuns, ∃ b ∈ acc.sibRuns, b'.runId = b.runId ∧ b'.phase = b.phase ∧ b'.roundStartedAtMs = b.roundStartedAtMs := by
  induction fs generalizing acc with
  | nil =>
    cases h
    intro b hb
    exact ⟨b, hb, rfl, rfl, rfl⟩
  | cons f rest ih =>
    unfold ingestConfirmedDefectsLoop at h
    cases h1 : ingestSingleConfirmedDefect s led br hSha thresh hThresh acc f with
    | error _ => rw [h1] at h; cases h
    | ok a1 =>
      rw [h1] at h
      intro b' hb'
      obtain ⟨b1, hb1, hr1, hp1, hrt1⟩ := ih h b' hb'
      have hStep1 : ∀ x ∈ a1.sibRuns, ∃ b ∈ acc.sibRuns, x.runId = b.runId ∧ x.phase = b.phase ∧ x.roundStartedAtMs = b.roundStartedAtMs := by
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
                  · cases h1; exact fun x hx => pruneConflictingSiblingElimStaged_preserves_phase_and_round hx
                  · cases h1; exact fun x hx => pruneConflictingSiblingElimStaged_preserves_phase_and_round hx
                · split at h1
                  · cases h1
                  · cases h1; exact fun x hx => pruneConflictingSiblingElimStaged_preserves_phase_and_round hx
      obtain ⟨b0, hb0, hr0, hp0, hrt0⟩ := hStep1 b1 hb1
      exact ⟨b0, hb0, hr1.trans hr0, hp1.trans hp0, hrt1.trans hrt0⟩

private theorem ingestConfirmedDefects_preserves_phase_and_round
    {s sIng : KernelState} {led : RepoLedger} {br br1 : BranchRunState}
    {hSha : CommitSha} {fs : List ConfirmedDefectFinding} {openIds : List DefectId}
    (h : ingestConfirmedDefects s led br hSha fs = .ok (sIng, br1, openIds)) :
    br1.roundStartedAtMs = br.roundStartedAtMs ∧ br1.runId = br.runId ∧
    ∀ b' ∈ sIng.branchRuns, ∃ b ∈ s.branchRuns, b'.runId = b.runId ∧ b'.phase = b.phase ∧ b'.roundStartedAtMs = b.roundStartedAtMs := by
  unfold ingestConfirmedDefects at h
  rcases hEff : effectiveChurnThreshold br with ⟨thresh, hThresh⟩
  rw [hEff] at h; dsimp only at h
  cases hLoop : ingestConfirmedDefectsLoop s led br hSha thresh hThresh
      { defects := br.defects, sm1s := led.sm1, staged := br.stagedClosures,
        sibRuns := s.branchRuns, totalObs := led.totalConfirmedDefectsObserved, openIds := [] } fs with
  | error _ => rw [hLoop] at h; cases h
  | ok res =>
    rw [hLoop] at h; cases h
    exact ⟨rfl, rfl, ingestConfirmedDefectsLoop_preserves_phase_and_round hLoop⟩

private theorem parked_to_working_of_ingest_finalize
    {ownership : RepoOwnership} {s sIng s' : KernelState} {led' : RepoLedger}
    {br brFin br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hSib : ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs)
    (hFin : (Except.ok (finalizeTransition sIng led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true)
    (hNe : brFin.runId ≠ runId) :
    br'.roundStartedAtMs = nowMs := by
  injection hFin with hEq
  unfold finalizeTransition at hEq
  injection hEq with hS _
  subst hS
  obtain ⟨hMem, hRid⟩ := mem_of_findBranchRunByRunId?_some hFind
  obtain ⟨hMem', hRid'⟩ := mem_of_findBranchRunByRunId?_some hFind'
  dsimp only at hMem'
  rcases mem_upsertBranchRun_or hMem' with rfl | hOld
  · exact False.elim (hNe hRid')
  · obtain ⟨b0, hb0, hr0, hp0, _⟩ := hSib br' hOld
    have hbEq := mem_eq_of_map_nodup hInv.runIdsNodup hb0 hMem (hr0.symm.trans (hRid'.trans hRid.symm))
    subst hbEq
    rw [hp0] at hWorking
    exact False.elim (isParked_and_isWorking_false hParked hWorking)

private theorem preserve_of_ingest_finalize
    {ownership : RepoOwnership} {s sIng s' : KernelState} {led' : RepoLedger}
    {br brFin br' : BranchRunState} {nowMs : Nat} {cmds cmds' : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hSib : ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs)
    (hFin : (Except.ok (finalizeTransition sIng led' brFin nowMs cmds) : Except DomainRejection StepJournalDisposition) =
      .ok (.appended s' cmds'))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hEq : brFin.runId = runId → brFin.roundStartedAtMs = br.roundStartedAtMs) :
    br'.roundStartedAtMs = br.roundStartedAtMs := by
  injection hFin with hF
  unfold finalizeTransition at hF
  injection hF with hS _
  subst hS
  obtain ⟨hMem, hRid⟩ := mem_of_findBranchRunByRunId?_some hFind
  obtain ⟨hMem', hRid'⟩ := mem_of_findBranchRunByRunId?_some hFind'
  dsimp only at hMem'
  rcases mem_upsertBranchRun_or hMem' with rfl | hOld
  · exact hEq hRid'
  · obtain ⟨b0, hb0, hr0, _, hrt0⟩ := hSib br' hOld
    have hbEq := mem_eq_of_map_nodup hInv.runIdsNodup hb0 hMem (hr0.symm.trans (hRid'.trans hRid.symm))
    subst hbEq
    exact hrt0

private theorem requireBranchRun_eq_of_find
    {s : KernelState} {runId targetId : RunId} {br brT : BranchRunState}
    (hFind : findBranchRunByRunId? s runId = some br)
    (hReq : requireBranchRun s targetId = .ok brT) :
    brT.runId = targetId ∧ (targetId = runId → brT = br) := by
  unfold requireBranchRun at hReq
  cases hFt : findBranchRunByRunId? s targetId with
  | none => rw [hFt] at hReq; cases hReq
  | some b =>
    rw [hFt] at hReq; cases hReq
    refine ⟨(mem_of_findBranchRunByRunId?_some hFt).2, fun hEq => ?_⟩
    subst hEq
    rw [hFind] at hFt
    exact Option.some.inj hFt.symm

private theorem scheduleCleanupOrParkForSafety_parked_to_working
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {br br0 br' : BranchRunState} {headSha : CommitSha} {termOutcome : TerminalOutcomeKind}
    {cmds : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hStep : scheduleCleanupOrParkForSafety s nowMs nextSeq br0 headSha termOutcome true = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true) :
    br'.roundStartedAtMs = nowMs := by
  unfold scheduleCleanupOrParkForSafety at hStep
  cases hC : br0.custody with
  | none => rw [hC] at hStep; cases hStep
  | some c =>
    rw [hC] at hStep
    cases c with
    | userOwned _ | custodyReturned _ _ => cases hStep
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hStep hFind' hWorking rfl
        · exact parked_to_working_of_finalize hInv hFind hParked hStep hFind' hWorking (fun _ => rfl)
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hStep hFind' hWorking rfl
        · exact parked_to_working_of_finalize hInv hFind hParked hStep hFind' hWorking (fun _ => rfl)

private theorem scheduleCleanupOrParkForSafety_not_parked_other
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {br br0 br' : BranchRunState} {headSha : CommitSha} {termOutcome : TerminalOutcomeKind}
    {resetRound : Bool} {cmds : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hStep : scheduleCleanupOrParkForSafety s nowMs nextSeq br0 headSha termOutcome resetRound = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true)
    (hNe : br0.runId ≠ runId) :
    False := by
  unfold scheduleCleanupOrParkForSafety at hStep
  cases hC : br0.custody with
  | none => rw [hC] at hStep; cases hStep
  | some c =>
    rw [hC] at hStep
    cases c with
    | userOwned _ | custodyReturned _ _ => cases hStep
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · exact isParked_and_isWorking_false hParked
            (by
              have hEq := parked_to_working_of_finalize_other hInv hFind hParked hStep hFind' hWorking hNe
              injection hStep with hS0; unfold finalizeTransition at hS0; injection hS0 with hS _; subst hS
              have hRid' := (mem_of_findBranchRunByRunId?_some hFind').2
              rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
              · exact False.elim (hNe hRid')
              · exact hWorking)
        · injection hStep with hS0; unfold finalizeTransition at hS0; injection hS0 with hS _; subst hS
          have hRid' := (mem_of_findBranchRunByRunId?_some hFind').2
          rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
          · exact hNe hRid'
          · exact isParked_and_isWorking_false hParked hWorking
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep <;>
        (injection hStep with hS0; unfold finalizeTransition at hS0; injection hS0 with hS _; subst hS
         have hRid' := (mem_of_findBranchRunByRunId?_some hFind').2
         rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
         · exact hNe hRid'
         · exact isParked_and_isWorking_false hParked hWorking)

private theorem scheduleCleanupOrParkForSafety_preserves_round
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {br br0 br' : BranchRunState} {headSha : CommitSha} {termOutcome : TerminalOutcomeKind}
    {cmds : List EffectCommand} {runId : RunId}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hStep : scheduleCleanupOrParkForSafety s nowMs nextSeq br0 headSha termOutcome false = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hMatch : br0.runId = runId → br0.roundStartedAtMs = br.roundStartedAtMs) :
    br'.roundStartedAtMs = br.roundStartedAtMs := by
  unfold scheduleCleanupOrParkForSafety at hStep
  cases hC : br0.custody with
  | none => rw [hC] at hStep; cases hStep
  | some c =>
    rw [hC] at hStep
    cases c with
    | userOwned _ | custodyReturned _ _ => cases hStep
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · exact preserve_of_finalize_eq hInv hFind hStep hFind' hMatch
        · exact preserve_of_finalize_eq hInv hFind hStep hFind' hMatch
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · exact preserve_of_finalize_eq hInv hFind hStep hFind' hMatch
        · exact preserve_of_finalize_eq hInv hFind hStep hFind' hMatch

private theorem applyEffectCompleted_not_parked_target
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {outcome : EffectOutcome} {cmds : List EffectCommand} {runId : RunId} {br br' : BranchRunState}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hStep : applyEffectCompleted s nowMs key outcome = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true) :
    False := by
  unfold applyEffectCompleted at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok brT =>
    obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
    rw [hReq] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hPh : brT.phase with
        | awaitingEffect pend tgt =>
          have hNeRun : key.runId ≠ runId := by
            intro hEq
            have hT := hBrTEq hEq
            rw [hT] at hPh
            rw [hPh] at hParked
            cases hParked
          have hNeRid : brT.runId ≠ runId := by rw [hBrTRid]; exact hNeRun
          have hNoChange : ∀ {led' : RepoLedger} {brFin : BranchRunState} {cs : List EffectCommand},
              (Except.ok (finalizeTransition s led' brFin nowMs cs) : Except DomainRejection StepJournalDisposition) =
                .ok (.appended s' cmds) →
              brFin.runId = brT.runId → False := by
            intro led' brFin cs hF hRidEq
            injection hF with hEq; unfold finalizeTransition at hEq
            injection hEq with hS _; subst hS
            have hRid' := (mem_of_findBranchRunByRunId?_some hFind').2
            rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
            · exact hNeRid (hRidEq.symm.trans hRid')
            · exact isParked_and_isWorking_false hParked hWorking
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · have hAppFail : ∀ {brS : BranchRunState} (detail : String),
                applyEffectFailed s nowMs brS tgt detail = .ok (.appended s' cmds) →
                brS.runId = brT.runId → False := by
              intro brS detail hF hSRid
              unfold applyEffectFailed at hF
              cases tgt with
              | afterPush _ _ _ =>
                cases hWt : requireActiveWorktreeId brS with
                | error _ => rw [hWt] at hF; cases hF
                | ok wtId => rw [hWt] at hF; dsimp only at hF; exact hNoChange hF hSRid
              | afterPolicyLoad | afterWorktreePrepare | afterResweepWorktree _ _ _ _ | afterRebase _ _
              | afterRepairCommit _ _ _ | afterVerifyUpstreamCommit _ _ _ _ _ _ _
              | afterPublishFacts _ | afterPrePushAttestation _ _ _ | afterPublishPR _ | afterCleanup _ =>
                exact hNoChange hF hSRid
            cases tgt with
            | afterPolicyLoad =>
              cases outcome with
              | policyLoaded pol =>
                unfold applyPolicyLoaded at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterWorktreePrepare =>
              cases outcome with
              | worktreePrepared wtId headSha cl =>
                unfold applyWorktreePrepared at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · exact hNoChange hStep rfl
                    · split at hStep
                      · cases hStep
                      · rename_i l' b' cs he
                        exact hNoChange hStep (enterSweepStep_preserves_roundStartedAtMs he).2
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterResweepWorktree ph th rem rs =>
              cases outcome with
              | resweepWorktreePrepared obsHead cl prepOk mods =>
                unfold applyResweepWorktreePrepared at hStep; dsimp only at hStep
                cases hpol : brT.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp +zetaHave only at hStep
                  split at hStep
                  · exact hNoChange hStep rfl
                  · split at hStep
                    · cases hStep
                    · cases rs <;> dsimp +zetaHave only at hStep <;>
                      (split at hStep
                       · exact hNoChange hStep rfl
                       · split at hStep
                         · exact hNoChange hStep rfl
                         · split at hStep
                           · cases hStep
                           · rename_i l' b' cs he
                             exact hNoChange hStep (by
                               unfold resetRoundIfWorking
                               split <;> exact (enterSweepStep_preserves_roundStartedAtMs he).2))
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterRebase bh rem =>
              cases outcome with
              | rebaseCompleted nh cl tba cp mods =>
                unfold applyRebaseCompleted at hStep; dsimp only at hStep
                cases hpol : brT.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp +zetaHave only at hStep
                  split at hStep
                  · exact hNoChange hStep rfl
                  · split at hStep
                    · exact hNoChange hStep rfl
                    · split at hStep
                      · cases hStep
                      · rename_i l' b' cs ha
                        exact hNoChange hStep (advanceAfterCleanStep_preserves_roundStartedAtMs ha).2
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterRepairCommit bh rem dfx =>
              cases outcome with
              | repairCommitLanded nh cl afx mods =>
                unfold applyRepairCommitLanded at hStep; dsimp only at hStep
                cases hpol : brT.policy with
                | none => rw [hpol] at hStep; cases hStep
                | some pol =>
                  rw [hpol] at hStep; dsimp +zetaHave only at hStep
                  cases hC : resolveRepairActorCompatibility s _ _ with
                  | error _ => rw [hC] at hStep; cases hStep
                  | ok compat =>
                    rcases compat with ⟨brAC, stgConf⟩
                    have hACRid : brAC.runId = brT.runId := by
                      unfold resolveRepairActorCompatibility at hC
                      dsimp +zetaHave only at hC
                      split at hC
                      · cases hC; rfl
                      · split at hC
                        · cases hC; rfl
                        · split at hC
                          · cases hC
                          · split at hC
                            · cases hC
                            · cases hC; rfl
                        · cases hC
                    rw [hC] at hStep; dsimp +zetaHave only at hStep
                    have hFold := fold_recordFixerOnRun_preserves_roundStartedAtMs ([dfx, afx]).eraseDups s.ledger brAC
                    rcases hPair : ([dfx, afx]).eraseDups.foldl
                        (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brAC) with ⟨led2, br2⟩
                    rw [hPair] at hFold hStep; dsimp only at hFold hStep
                    have hBr2Rid : br2.runId = brT.runId := hFold.2.trans hACRid
                    split at hStep
                    · exact hNoChange hStep hBr2Rid
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · split at hStep
                          · cases hStep
                          · rename_i l' b' cs he
                            exact hNoChange hStep ((enterSweepStep_preserves_roundStartedAtMs he).2.trans hBr2Rid)
                        · exact hNoChange hStep hBr2Rid
                        · exact hNoChange hStep hBr2Rid
                        · exact hNoChange hStep hBr2Rid
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterVerifyUpstreamCommit src forms ls cert ca hSha rem =>
              cases outcome with
              | upstreamCommitVerified vSha cEx isAnc =>
                unfold applyUpstreamCommitVerified at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · exact hNoChange hStep rfl
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · exact hNoChange hStep rfl
                      · split at hStep
                        · cases hStep
                        · rename_i l' b' cs hR
                          exact hNoChange hStep (by simpa using resumeAfterTwoPartUpdate_runId hR)
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterPublishFacts hSha =>
              cases outcome with
              | publishFactsReady plan livePr =>
                unfold applyPublishFactsReady at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · exact hNoChange hStep rfl
                        · split at hStep
                          · cases hStep
                          · split at hStep
                            · exact hNoChange hStep rfl
                            · split at hStep
                              · cases hStep
                              · exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterPrePushAttestation plan expPr base =>
              cases outcome with
              | prePushAttestationWritten attPr attH =>
                unfold applyPrePushAttestationWritten at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · exact hNoChange hStep rfl
                        · split at hStep
                          · cases hStep
                          · exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterPush propH base exPr =>
              cases outcome with
              | pushSucceeded pushH =>
                unfold applyPushSucceeded at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · exact hNoChange hStep rfl
              | pushCasConflict _ =>
                unfold applyPushCasConflict at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterPublishPR hSha =>
              cases outcome with
              | pullRequestPublished prRef _ pubH attOk clOk =>
                unfold applyPullRequestPublished at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · exact scheduleCleanupOrParkForSafety_not_parked_other hInv hFind hParked hStep hFind' hWorking hNeRid
                        · exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
            | afterCleanup termOut =>
              cases outcome with
              | worktreeCleaned =>
                unfold applyWorktreeCleaned at hStep
                cases termOut <;> exact hNoChange hStep rfl
              | effectFailed detail => dsimp only at hStep; exact hAppFail detail hStep rfl
              | _ => cases hStep
        | _ => rw [hPh] at hStep; cases hStep

private theorem handleReconcilePendingEffect_not_parked_target
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {observed : ObservedExternalFact} {cmds : List EffectCommand} {runId : RunId} {br br' : BranchRunState}
    (hInv : CoreInv ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hStep : handleReconcilePendingEffect s nowMs key observed = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true) :
    False := by
  unfold handleReconcilePendingEffect at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok brT =>
    obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
    rw [hReq] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hPh : brT.phase with
        | awaitingEffect pend tgt =>
          have hNeRid : brT.runId ≠ runId := by
            intro hEq
            have hT := hBrTEq (hBrTRid.symm.trans hEq)
            rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          have hNoChange : ∀ {led' : RepoLedger} {brFin : BranchRunState} {cs : List EffectCommand},
              (Except.ok (finalizeTransition s led' brFin nowMs cs) : Except DomainRejection StepJournalDisposition) =
                .ok (.appended s' cmds) →
              brFin.runId = brT.runId → False := by
            intro led' brFin cs hF hRidEq
            injection hF with hEq; unfold finalizeTransition at hEq
            injection hEq with hS _; subst hS
            have hRid' := (mem_of_findBranchRunByRunId?_some hFind').2
            rcases branchRun_eq_or_unchanged_of_upsert hInv hFind hFind' with rfl | rfl
            · exact hNeRid (hRidEq.symm.trans hRid')
            · exact isParked_and_isWorking_false hParked hWorking
          have hRetryNoChange : ∀ {brX : BranchRunState},
              (Except.ok (retryOrParkPendingEffect s brX key pend tgt nowMs) : Except DomainRejection StepJournalDisposition) =
                .ok (.appended s' cmds) →
              brX.runId = brT.runId → False := by
            intro brX hR hXRid
            unfold retryOrParkPendingEffect at hR
            dsimp +zetaHave only at hR
            split at hR
            · exact hNoChange hR hXRid
            · split at hR
              · exact hNoChange hR (by unfold parkOnReconcileLimit; exact hXRid)
              · exact hNoChange hR hXRid
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases tgt with
            | afterPolicyLoad =>
              cases observed with
              | policyObserved _ => exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | _ => cases hStep
            | afterWorktreePrepare =>
              cases observed with
              | worktreeObserved _ _ _ =>
                dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · exact hNoChange hStep rfl
                  · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | worktreeMissing => exact hRetryNoChange hStep rfl
              | _ => cases hStep
            | afterResweepWorktree _ _ _ _ =>
              cases observed with
              | resweepWorktreeObserved _ _ _ =>
                dsimp only at hStep
                unfold reconcileResweepObserved at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                · split at hStep
                  · split at hStep
                    · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                    · exact hRetryNoChange hStep rfl
                  · split at hStep
                    · exact hRetryNoChange hStep rfl
                    · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | worktreeMissing => dsimp only at hStep; exact hNoChange hStep rfl
              | _ => cases hStep
            | afterRebase _ _ =>
              cases observed with
              | rebaseObserved _ _ _ _ _ =>
                dsimp only at hStep
                unfold reconcileRebaseObserved at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · exact hNoChange hStep rfl
                · split at hStep
                  · split at hStep
                    · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                    · exact hNoChange hStep rfl
                  · exact hRetryNoChange hStep rfl
              | worktreeMissing => dsimp only at hStep; exact hNoChange hStep rfl
              | _ => cases hStep
            | afterRepairCommit _ _ _ =>
              cases observed with
              | repairCommitObserved _ _ _ _ =>
                dsimp +zetaHave only at hStep
                split at hStep
                · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                · split at hStep
                  · split at hStep
                    · cases hStep
                    · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                  · exact hRetryNoChange hStep rfl
              | worktreeMissing => dsimp +zetaHave only at hStep; exact hNoChange hStep rfl
              | _ => cases hStep
            | afterVerifyUpstreamCommit _ _ _ _ _ _ _ =>
              cases observed with
              | upstreamCommitObserved _ _ _ => dsimp only at hStep; exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | _ => cases hStep
            | afterPublishFacts _ =>
              cases observed with
              | publishFactsObserved _ _ => dsimp only at hStep; exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | _ => cases hStep
            | afterPrePushAttestation _ _ _ =>
              cases observed with
              | prePushAttestationObserved _ _ =>
                dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                  · exact hRetryNoChange hStep rfl
              | prePushAttestationMissing => dsimp only at hStep; exact hRetryNoChange hStep rfl
              | _ => cases hStep
            | afterPush _ _ _ =>
              cases observed with
              | remoteRefObserved _ =>
                dsimp only at hStep
                unfold reconcilePushObserved at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · split at hStep
                  · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                  · split at hStep
                    · split at hStep
                      · exact hRetryNoChange hStep rfl
                      · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                    · cases hStep
                · split at hStep
                  · split at hStep
                    · exact hRetryNoChange hStep rfl
                    · split at hStep
                      · cases hStep
                      · exact hNoChange hStep rfl
                  · cases hStep
              | _ => cases hStep
            | afterPublishPR _ =>
              cases observed with
              | pullRequestObserved _ _ _ _ _ =>
                dsimp +zetaHave only at hStep
                split at hStep
                · exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
                · exact hRetryNoChange hStep rfl
              | pullRequestMissing => dsimp only at hStep; exact hRetryNoChange hStep rfl
              | _ => cases hStep
            | afterCleanup _ =>
              cases observed with
              | worktreeMissing => dsimp only at hStep; exact applyEffectCompleted_not_parked_target hInv hFind hParked hStep hFind' hWorking
              | worktreeObserved _ _ _ => dsimp only at hStep; exact hRetryNoChange hStep rfl
              | _ => cases hStep
        | _ => rw [hPh] at hStep; cases hStep

theorem parked_to_working_resets_roundStartedAtMs
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {ev : InputEvent}
    {cmds : List EffectCommand} {runId : RunId} {br br' : BranchRunState}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hParked : br.phase.isParked = true)
    (hStep : step s nowMs ev = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br')
    (hWorking : br'.phase.isWorking = true) :
    br'.roundStartedAtMs = nowMs := by
  have hInv := coreInv_of_reachable hReach
  unfold step at hStep
  have hPers : stepPersisted s nowMs (eraseToPersistedEvent ev) = .ok (.appended s' cmds) := by
    cases ev <;> dsimp only at hStep
    case submitClosureProposals =>
      split at hStep
      · cases hStep
      · exact hStep
    case ownerDecided =>
      split at hStep
      · cases hStep
      · exact hStep
    all_goals exact hStep
  cases hEv : eraseToPersistedEvent ev with
  | effectCompleted key outcome =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    exact False.elim (applyEffectCompleted_not_parked_target hInv hFind hParked hPers hFind' hWorking)
  | reconcilePendingEffect key observed =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    exact False.elim (handleReconcilePendingEffect_not_parked_target hInv hFind hParked hPers hFind' hWorking)
  | enterChangeSet req =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleEnterChangeSet at hPers
      split at hPers
      · cases hPers
      · dsimp +zetaHave only at hPers
        split at hPers
        · cases hPers
        · split at hPers
          · cases hPers
          · exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
  | resumeInterruptedStep targetId obsHead cl =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleResumeInterruptedStep at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hPh : brT.phase with
        | sweeping _ _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
          · split at hPers
            · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
            · split at hPers
              · cases hPers
              · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
        | firstPrinciplesRCA _ _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
          · split at hPers
            · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
        | awaitingCI _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
          · split at hPers
            · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
            · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
        | _ => rw [hPh] at hPers; cases hPers
  | authorResweep targetId newHead actors =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleAuthorResweep at hPers; dsimp +zetaHave only at hPers
      split at hPers
      · cases hPers
      · split at hPers
        · cases hPers
        · split at hPers
          · split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · split at hPers
                      · cases hPers
                      · split at hPers
                        · cases hPers
                        · exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
          · cases hPers
  | reapOrphanRun req =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleReapOrphanRun at hPers; dsimp +zetaHave only at hPers
      split at hPers
      · cases hPers
      · split at hPers
        · cases hPers
        · split at hPers
          · cases hPers
          · split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
  | cleanStepCompleted targetId st headSha =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleCleanStepCompleted at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases st with
        | document | lint =>
          dsimp only at hPers
          cases hPh : brT.phase with
          | sweeping _ _ _ =>
            have hNe : brT.runId ≠ runId := by
              intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
            rw [hPh] at hPers; dsimp only at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · rename_i l' b' cs ha
                  exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking
                    (by rw [(advanceAfterCleanStep_preserves_roundStartedAtMs ha).2]; exact hNe)
          | _ => rw [hPh] at hPers; cases hPers
        | rebase | review | verify => cases hPers
  | pass1AutoEditReported targetId st kind headSha mods ed? defs nonDefs =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handlePass1AutoEditReported at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hpol : brT.policy with
        | none => rw [hpol] at hPers; cases hPers
        | some pol =>
          rw [hpol] at hPers; dsimp only at hPers
          cases st <;> cases kind <;> dsimp only at hPers <;> try cases hPers
          all_goals
            cases hPh : brT.phase with
            | sweeping _ rem swept =>
              have hNe : brT.runId ≠ runId := by
                intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
              rw [hPh] at hPers; dsimp only at hPers
              split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · rename_i ledEd brEd hEd
                      have hEdRid : brEd.runId = brT.runId := by
                        cases ed? with
                        | none => cases hEd; rfl
                        | some ed =>
                          dsimp only at hEd
                          split at hEd
                          · cases hEd
                          · cases hEd; rfl
                      dsimp +zetaHave only [Pass1AutoEditKind.emitsConfirmedDefect] at hPers
                      split at hPers
                      · cases hPers
                      · rename_i sIng br1 openIds hIng
                        have hP : br1.runId = brT.runId ∧
                            ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                          first
                          | (simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                             replace hIng := ite_error_eq_ok hIng
                             have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                             exact ⟨hp.2.1.trans hEdRid, hp.2.2⟩)
                          | (simp only [Bool.not_false, ite_true] at hIng
                             replace hIng := ite_error_eq_ok hIng
                             injection hIng with hp; injection hp with h1 h2; injection h2 with h3 _
                             subst h1; subst h3
                             exact ⟨hEdRid, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩)
                        split at hPers
                        · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                            (by rw [hP.1]; exact hNe)
                        · split at hPers
                          · split at hPers
                            · cases hPers
                            · rename_i brRca cs hRca
                              exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.1]; exact hNe)
                          · split at hPers
                            · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                (by rw [hP.1]; exact hNe)
                            · split at hPers
                              · split at hPers
                                · cases hPers
                                · rename_i l' b' cs he
                                  exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                    (by
                                      have hEr := (enterSweepStep_preserves_roundStartedAtMs he).2
                                      simp only [Bool.false_eq_true, ↓reduceIte] at hEr
                                      rw [hEr, hP.1]; exact hNe)
                              · split at hPers
                                · cases hPers
                                · rename_i l' b' cs ha
                                  exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                    (by rw [(advanceAfterCleanStep_preserves_roundStartedAtMs ha).2, hP.1]; exact hNe)
            | _ => rw [hPh] at hPers; cases hPers
  | reviewStepReported targetId report =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleReviewStepReported at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hPh : brT.phase with
        | sweeping st rem swept =>
          cases st with
          | review =>
            have hNe : brT.runId ≠ runId := by
              intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
            rw [hPh] at hPers; dsimp only at hPers
            split at hPers
            · cases hPers
            · cases hpol : brT.policy with
              | none => rw [hpol] at hPers; cases hPers
              | some pol =>
                rw [hpol] at hPers; dsimp +zetaHave only at hPers
                split at hPers
                · cases hPers
                · rename_i sIng br1 openIds hIng
                  have hP : br1.runId = brT.runId ∧
                      ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                    split at hIng
                    · have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                      exact ⟨hp.2.1, hp.2.2⟩
                    · cases hIng; exact ⟨rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                  split at hPers
                  · split at hPers
                    · cases hPers
                    · rename_i brRca cs hRca
                      exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                        (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.1]; exact hNe)
                  · split at hPers
                    · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                        (by rw [hP.1]; exact hNe)
                    · split at hPers
                      · cases hPers
                      · split at hPers
                        · cases hPers
                        · rename_i l' b' cs ha
                          exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                            (by rw [(advanceAfterCleanStep_preserves_roundStartedAtMs ha).2, hP.1]; exact hNe)
          | _ => rw [hPh] at hPers; cases hPers
        | _ => rw [hPh] at hPers; cases hPers
  | verifyStepReported targetId report =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleVerifyStepReported at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hPh : brT.phase with
        | sweeping st rem swept =>
          cases st with
          | verify =>
            have hNe : brT.runId ≠ runId := by
              intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
            rw [hPh] at hPers; dsimp only at hPers
            split at hPers
            · cases hPers
            · cases hpol : brT.policy with
              | none => rw [hpol] at hPers; cases hPers
              | some pol =>
                rw [hpol] at hPers; dsimp +zetaHave only at hPers
                cases hV : report.verdict with
                | noGo _ =>
                  rw [hV] at hPers; dsimp only at hPers
                  unfold handleVerifyNoGo at hPers; dsimp +zetaHave only at hPers
                  split at hPers
                  · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
                  · split at hPers
                    · cases hPers
                    · rename_i sIng br1 openIds hIng
                      have hP := ingestConfirmedDefects_preserves_phase_and_round hIng
                      split at hPers
                      · split at hPers
                        · cases hPers
                        · rename_i brRca cs hRca
                          exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2.2 hPers hFind' hWorking
                            (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.2.1]; exact hNe)
                      · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2.2 hPers hFind' hWorking
                          (by rw [hP.2.1]; exact hNe)
                | inconclusive _ =>
                  rw [hV] at hPers; dsimp only at hPers
                  unfold handleVerifyInconclusive at hPers; dsimp +zetaHave only at hPers
                  split at hPers
                  · cases hPers
                  · rename_i sIng br1 openIds hIng
                    have hP : br1.runId = brT.runId ∧
                        ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                      split at hIng
                      · have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                        exact ⟨hp.2.1, hp.2.2⟩
                      · cases hIng; exact ⟨rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                    split at hPers
                    · split at hPers
                      · cases hPers
                      · rename_i brRca cs hRca
                        exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                          (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.1]; exact hNe)
                    · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                        (by rw [hP.1]; exact hNe)
                | noSurface claims =>
                  rw [hV] at hPers; dsimp only at hPers
                  unfold handleVerifyNoSurface at hPers
                  cases hTae : pol.testsAsEvidence <;> rw [hTae] at hPers <;> dsimp +zetaHave only at hPers <;>
                  (split at hPers
                   · cases hPers
                   · split at hPers
                     · cases hPers
                     · split at hPers
                       · cases hPers
                       · rename_i sIng br1 openIds hIng
                         have hP : br1.runId = brT.runId ∧
                             ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                           split at hIng
                           · have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                             exact ⟨hp.2.1, hp.2.2⟩
                           · cases hIng; exact ⟨rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                         split at hPers
                         · split at hPers
                           · cases hPers
                           · rename_i brRca cs hRca
                             exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                               (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.1]; exact hNe)
                         · split at hPers
                           · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                               (by rw [hP.1]; exact hNe)
                           · split at hPers
                             · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                 (by rw [hP.1]; exact hNe)
                             · split at hPers
                               · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                   (by rw [hP.1]; exact hNe)
                               · cases hNs : pol.noSurface with
                                 | proceed =>
                                   rw [hNs] at hPers; dsimp only at hPers
                                   split at hPers
                                   · cases hPers
                                   · rename_i l' b' cs ha
                                     exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                       (by rw [(advanceAfterCleanStep_preserves_roundStartedAtMs ha).2, hP.1]; exact hNe)
                                 | park =>
                                   rw [hNs] at hPers; dsimp only at hPers
                                   exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                     (by rw [hP.1]; exact hNe))
                | go claims _ =>
                  rw [hV] at hPers; dsimp only at hPers
                  unfold handleVerifyGo at hPers
                  cases hTae : pol.testsAsEvidence <;> rw [hTae] at hPers <;> dsimp +zetaHave only at hPers <;>
                  (split at hPers
                   · cases hPers
                   · split at hPers
                     · cases hPers
                     · split at hPers
                       · cases hPers
                       · split at hPers
                         · cases hPers
                         · rename_i sIng br1 openIds hIng
                           have hP : br1.runId = brT.runId ∧
                               ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                             split at hIng
                             · have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                               exact ⟨hp.2.1, hp.2.2⟩
                             · cases hIng; exact ⟨rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                           split at hPers
                           · split at hPers
                             · cases hPers
                             · rename_i brRca cs hRca
                               exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                 (by rw [(enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca).2, hP.1]; exact hNe)
                           · split at hPers
                             · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                 (by rw [hP.1]; exact hNe)
                             · split at hPers
                               · exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                   (by rw [hP.1]; exact hNe)
                               · split at hPers
                                 · cases hPers
                                 · rename_i l' b' cs ha
                                   exact parked_to_working_of_ingest_finalize hInv hFind hParked hP.2 hPers hFind' hWorking
                                     (by rw [(advanceAfterCleanStep_preserves_roundStartedAtMs ha).2, hP.1]; exact hNe))
          | _ => rw [hPh] at hPers; cases hPers
        | _ => rw [hPh] at hPers; cases hPers
  | submitClosureProposals targetId props =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleSubmitClosureProposals at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        have hSubCases : ∀ (wasParked : Bool) (priorReasons : List ParkingReason)
            (pendingRecheck : List CheckStep) (sweptHead : CommitSha),
            (brT.runId = runId → wasParked = true) →
            (let propIds := props.toList.map (·.defectId)
             if propIds.eraseDups.length != propIds.length then
               .error (.duplicateDefectProposal "duplicate defectId within submitClosureProposals batch")
             else
               let priorEffortReasons := priorReasons.filter fun
                 | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
                 | _ => false
               let priorStaged := brT.stagedClosures.filter fun p => !propIds.contains p.defectId
               let combined := orderProposalsForEval (priorStaged ++ props.toList)
               let fixersCheck :=
                 allExcept
                   (fun prop =>
                     match prop.fixerActor with
                     | some fx => validateActorsCompatibleWithExistingCertifiers s (brT.changes.map (·.changeId)) [fx] (some (brT, combined))
                     | none => .ok ())
                   combined
               match fixersCheck with
               | .error err => .error err
               | .ok () =>
                 match foldStagedProposals s.branchRuns s.ledger brT sweptHead false propIds (initStagedFoldAcc s.ledger brT) combined with
                 | .error err => .error err
                 | .ok acc =>
                   if !priorEffortReasons.isEmpty && acc.anyNewNonOwner then
                     let unresolvedRes :=
                       if pendingRecheck.isEmpty then .ok (collectUnresolvedParkingReasons s.ledger.sm1 brT.defects)
                       else collectUnresolvedWithStaged s.branchRuns s.ledger brT sweptHead brT.stagedClosures
                     match unresolvedRes with
                     | .error err => .error err
                     | .ok unresolved =>
                       let keptReasons := (priorEffortReasons ++ unresolved).eraseDups
                       let rs := (NonEmptyList.ofList? keptReasons).getD (NonEmptyList.singleton (.boundedEffortExhausted .review))
                       .ok (finalizeTransition s s.ledger
                         { brT with
                           phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                           stepStartedAtMs := nowMs } nowMs [])
                   else
                     let allReasons := (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups
                     match NonEmptyList.ofList? allReasons with
                     | some specRs =>
                       parkSubmitProposals s brT sweptHead pendingRecheck nowMs acc.expSm1s acc.parkReasons specRs
                     | none =>
                       let nextStaged := orderProposalsForEval acc.stagedProps
                       match acc.firstUnverified? with
                       | some (src, forms, landedSha, certRec, churnAck) =>
                         match applyImmediateOwnerProposals s.branchRuns s.ledger brT sweptHead acc.immediateOwnerProps with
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
                             let pend := mkPendingEffectAtSeq curLed.repo curBr.runId (s.seqNo + 1) .verifyUpstreamCommit cmd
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
                           dispatchSubmitRepair s brT sweptHead pendingRecheck (s.seqNo + 1) nowMs acc nextStaged
                         else
                           match applyImmediateOwnerProposals s.branchRuns s.ledger brT sweptHead acc.immediateOwnerProps with
                           | .error err => .error err
                           | .ok (curLed, curBr) =>
                             let brWithStaged := { curBr with stagedClosures := nextStaged }
                             let needsFullRecheck :=
                               pendingRecheck.isEmpty &&
                               nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                             let nextRecheck := if needsFullRecheck then CheckStep.allCore else pendingRecheck
                             match enterSweepStep s.branchRuns curLed (s.seqNo + 1) brWithStaged nextRecheck sweptHead nowMs with
                             | .error err => .error err
                             | .ok (led', br', cmds) =>
                               let brFinal := if wasParked then resetRoundIfWorking nowMs br' else br'
                               .ok (finalizeTransition s led' brFinal nowMs cmds) :
              Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
            br'.roundStartedAtMs = nowMs := by
          intro wasParked priorReasons pendingRecheck sweptHead hWp hB
          dsimp only at hB
          split at hB
          · cases hB
          · split at hB
            · cases hB
            · split at hB
              · cases hB
              · split at hB
                · split at hB
                  · cases hB
                  · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
                · split at hB
                  · unfold parkSubmitProposals at hB; dsimp only at hB
                    split at hB
                    · cases hB
                    · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
                  · split at hB
                    · cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger brT sweptHead _ with
                      | error _ => rw [hImm] at hB; cases hB
                      | ok immPair =>
                        rcases immPair with ⟨curLed, curBr⟩
                        have hCurRid := (applyImmediateOwnerProposals_preserves_roundStartedAtMs hImm).2
                        rw [hImm] at hB; dsimp only at hB
                        split at hB
                        · cases hB
                        · by_cases hEqRid : brT.runId = runId
                          · have hWpT := hWp hEqRid
                            simp only [hWpT, ↓reduceIte] at hB
                            exact parked_to_working_of_finalize hInv hFind hParked hB hFind' hWorking (fun _ => rfl)
                          · exact parked_to_working_of_finalize_other hInv hFind hParked hB hFind' hWorking
                              (by dsimp only; rw [hCurRid]; exact hEqRid)
                    · split at hB
                      · unfold dispatchSubmitRepair at hB
                        cases hpol : brT.policy with
                        | none => rw [hpol] at hB; cases hB
                        | some _ =>
                          rw [hpol] at hB; dsimp +zetaHave only at hB
                          split at hB
                          · split at hB
                            · cases hB
                            · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
                          · split at hB
                            · cases hB
                            · split at hB
                              · cases hB
                              · split at hB
                                · cases hB
                                · split at hB
                                  · cases hB
                                  · rename_i ledFix brWait cs hEm
                                    exact parked_to_working_of_finalize hInv hFind hParked hB hFind' hWorking
                                      (fun _ => (emitRepairCommitEffect_sets_roundStartedAtMs hEm).1)
                      · cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger brT sweptHead _ with
                        | error _ => rw [hImm] at hB; cases hB
                        | ok immPair =>
                          rcases immPair with ⟨curLed, curBr⟩
                          have hCurRid := (applyImmediateOwnerProposals_preserves_roundStartedAtMs hImm).2
                          rw [hImm] at hB; dsimp only at hB
                          cases hEnt : enterSweepStep s.branchRuns curLed (s.seqNo + 1) _ _ sweptHead nowMs with
                          | error _ => rw [hEnt] at hB; cases hB
                          | ok entRes =>
                            rcases entRes with ⟨led', brEnt, cs⟩
                            have hEntRid := (enterSweepStep_preserves_roundStartedAtMs hEnt).2
                            rw [hEnt] at hB; dsimp only at hB
                            by_cases hEqRid : brT.runId = runId
                            · have hWpT := hWp hEqRid
                              simp only [hWpT, ↓reduceIte] at hB
                              exact parked_to_working_of_finalize_resetRound hInv hFind hParked hB hFind' hWorking
                            · exact parked_to_working_of_finalize_other hInv hFind hParked hB hFind' hWorking
                                (by split
                                    · unfold resetRoundIfWorking; split <;> (rw [hEntRid]; exact hCurRid ▸ hEqRid)
                                    · rw [hEntRid]; exact hCurRid ▸ hEqRid)
        cases hPh : brT.phase with
        | firstPrinciplesRCA _ rem h =>
          rw [hPh] at hPers; dsimp only at hPers
          exact hSubCases false [] rem h
            (fun hEq => by
              have hT := hBrTEq (hBrTRid.symm.trans hEq)
              rw [hT] at hPh; rw [hPh] at hParked; cases hParked) hPers
        | parkedForOwner rs tgt =>
          rw [hPh] at hPers
          cases tgt with
          | resumeTwoPartClosure h rem =>
            dsimp only at hPers
            exact hSubCases true rs.toList rem h (fun _ => rfl) hPers
          | _ => dsimp only at hPers; cases hPers
        | _ => rw [hPh] at hPers; dsimp only at hPers; cases hPers
  | ownerDecided rid? dec =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleOwnerDecided at hPers
      cases dec with
      | reopenAcceptedRisk ownerRec src rat =>
        unfold handleReopenAcceptedRisk at hPers
        dsimp +zetaHave only at hPers
        split at hPers
        · cases hPers
        · split at hPers
          · cases hPers
          · split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · cases hPers
                obtain ⟨hMem, hRid⟩ := mem_of_findBranchRunByRunId?_some hFind
                obtain ⟨hMem', hRid'⟩ := mem_of_findBranchRunByRunId?_some hFind'
                dsimp only at hMem'
                obtain ⟨b0, hb0, hEqB⟩ := List.mem_map.mp hMem'
                have hb0Props : br'.runId = b0.runId ∧ br'.phase = b0.phase := by
                  split at hEqB <;> (subst hEqB; exact ⟨rfl, rfl⟩)
                have hB0Eq := mem_eq_of_map_nodup hInv.runIdsNodup hb0 hMem
                  (hb0Props.1.symm.trans (hRid'.trans hRid.symm))
                subst hB0Eq
                rw [hb0Props.2] at hWorking
                exact False.elim (isParked_and_isWorking_false hParked hWorking)
      | approveCleanNoSurface ownerRec =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleApproveCleanNoSurface at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · split at hPers
                · cases hPers
                · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
              · cases hPers
      | approveScopedShippedException ownerRec did rat =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleApproveScopedShippedException at hPers
            split at hPers
            · split at hPers
              · cases hPers
              · dsimp +zetaHave only at hPers
                split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
            · cases hPers
      | acceptSystemicRisk ownerRec src rat =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleAcceptSystemicRisk at hPers
            split at hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · split at hPers
                      · cases hPers
                      · dsimp +zetaHave only at hPers
                        split at hPers
                        · cases hPers
                        · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
            · cases hPers
      | certifyOwnerElimination ownerRec src forms landedSha churnAck =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleCertifyOwnerElimination at hPers
            split at hPers
            · split at hPers
              · cases hPers
              · dsimp +zetaHave only at hPers
                split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
            · cases hPers
      | directRepair ownerRec st fx churnAck =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleDirectRepair at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · split at hPers
                  · cases hPers
                  · split at hPers
                    · cases hPers
                    · split at hPers
                      · cases hPers
                      · split at hPers
                        · cases hPers
                        · dsimp +zetaHave only at hPers
                          split at hPers
                          · cases hPers
                          · rename_i l2 brWait cs hEm
                            exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking
                              (fun _ => (emitRepairCommitEffect_sets_roundStartedAtMs hEm).1)
                · cases hPers
      | resumeAfterExternalFix ownerRec newHead cl fx mods churnAck =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleResumeAfterExternalFix at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · split at hPers
                    · cases hPers
                    · split at hPers
                      · cases hPers
                      · split at hPers
                        · cases hPers
                        · dsimp +zetaHave only at hPers
                          split at hPers
                          · cases hPers
                          · split at hPers
                            · cases hPers
                            · split at hPers
                              · cases hPers
                              · split at hPers
                                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
                                · split at hPers
                                  · cases hPers
                                  · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
                  · cases hPers
      | retryParkedStep ownerRec =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleRetryParkedStep at hPers
            split at hPers
            · cases hPers
            · cases hPh : brT.phase with
              | parkedForOwner rs tgt =>
                rw [hPh] at hPers
                cases tgt with
                | resumeWorktreePrepare _ =>
                  dsimp only at hPers
                  exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
                | resumeResweepPrepare _ _ _ _ =>
                  dsimp only at hPers
                  exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
                | resumeSweepStep st hSha rem =>
                  dsimp only at hPers
                  split at hPers
                  · cases hPers
                  · have hSwCase : ∀ (effRem : List CheckStep) (isCl : Bool),
                        (let nextStep := nextSweepStep? (normalizeCheckSteps effRem)
                         if (st != .rebase || nextStep != some .rebase) && !isCl then
                           .error (.authorityRejected (.worktreeNotClean "cannot retry non-rebase sweep step on unclean worktree"))
                         else
                           match enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) brT effRem hSha nowMs with
                           | .error err => .error err
                           | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds) :
                          Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
                        br'.roundStartedAtMs = nowMs := by
                      intro effRem isCl hB
                      dsimp +zetaHave only at hB
                      split at hB
                      · cases hB
                      · split at hB
                        · cases hB
                        · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hB hFind' hWorking
                    exact hSwCase _ _ hPers
                | clearVerifyNoSurface hSha rem =>
                  dsimp +zetaHave only at hPers
                  have hNsCase : ∀ (isCl : Bool),
                      (if !isCl then
                         .error (.authorityRejected (.worktreeNotClean "cannot retry verify no-surface on unclean worktree"))
                       else
                         match enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) brT rem hSha nowMs with
                         | .error err => .error err
                         | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds) :
                        Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
                      br'.roundStartedAtMs = nowMs := by
                    intro isCl hB
                    split at hB
                    · cases hB
                    · split at hB
                      · cases hB
                      · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hB hFind' hWorking
                  exact hNsCase _ hPers
                | resumePublish _ =>
                  dsimp +zetaHave only at hPers
                  split at hPers
                  · cases hPers
                  · split at hPers
                    · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
                    · exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
                | resumeCI _ _ =>
                  dsimp only at hPers
                  exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
                | resumeTwoPartClosure _ _ | resumeCleanup _ => cases hPers
              | _ => rw [hPh] at hPers; cases hPers
      | retryCleanup ownerRec =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleRetryCleanup at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · split at hPers
                · cases hPers
                · exact parked_to_working_of_finalize hInv hFind hParked hPers hFind' hWorking (fun _ => rfl)
              · cases hPers
      | overrideBlockingCI ownerRec rat =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleOverrideBlockingCI at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · split at hPers
                · cases hPers
                · dsimp +zetaHave only at hPers
                  exact scheduleCleanupOrParkForSafety_parked_to_working hInv hFind hParked hPers hFind' hWorking
              · cases hPers
      | approveProtectedPathModification ownerRec _ =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            rw [hReq] at hPers; dsimp only at hPers; unfold handleApproveProtectedPathModification at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · split at hPers
                · cases hPers
                · dsimp +zetaHave only at hPers
                  split at hPers
                  · cases hPers
                  · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
              · cases hPers
      | abortRun ownerRec reason =>
        dsimp only at hPers
        cases rid? with
        | none => cases hPers
        | some targetId =>
          dsimp only at hPers
          cases hReq : requireBranchRun s targetId with
          | error _ => rw [hReq] at hPers; cases hPers
          | ok brT =>
            obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
            rw [hReq] at hPers; dsimp only at hPers; unfold handleAbortRun at hPers
            have hAbortCleanup : ∀ (nextRound : Nat),
                (brT.runId = runId → nextRound = nowMs) →
                (match brT.custody with
                 | some (.pipelineOwned wtId subHead curHead .clean) =>
                   if curHead == currentHeadOfRun brT && curHead == subHead && curHead == brT.submittedHead then
                     match validateWorktreeId wtId with
                     | .error err => .error err
                     | .ok cleanWtId =>
                       let pend := mkPendingEffectAtSeq s.ledger.repo brT.runId (s.seqNo + 1) .cleanupWorktree
                         (.cleanupWorktree brT.runId cleanWtId)
                       .ok (finalizeTransition s s.ledger
                         { brT with
                           stagedClosures := []
                           phase := .awaitingEffect pend (.afterCleanup (.aborted reason (currentHeadOfRun brT)))
                           reconcileAttempts := 0
                           stepStartedAtMs := nowMs
                           roundStartedAtMs := nextRound } nowMs [pend.command])
                   else
                     .ok (finalizeTransition s s.ledger
                       { brT with stagedClosures := [], phase := .aborted reason (currentHeadOfRun brT), stepStartedAtMs := nowMs } nowMs [])
                 | some (.pushInProgress wtId curHead _ _)
                 | some (.strandedRecoverable wtId curHead _ _) =>
                   if curHead == currentHeadOfRun brT then
                     match validateWorktreeId wtId with
                     | .error err => .error err
                     | .ok cleanWtId =>
                       let pend := mkPendingEffectAtSeq s.ledger.repo brT.runId (s.seqNo + 1) .cleanupWorktree
                         (.cleanupWorktree brT.runId cleanWtId)
                       .ok (finalizeTransition s s.ledger
                         { brT with
                           stagedClosures := []
                           phase := .awaitingEffect pend (.afterCleanup (.aborted reason (currentHeadOfRun brT)))
                           reconcileAttempts := 0
                           stepStartedAtMs := nowMs
                           roundStartedAtMs := nextRound } nowMs [pend.command])
                   else
                     .ok (finalizeTransition s s.ledger
                       { brT with stagedClosures := [], phase := .aborted reason (currentHeadOfRun brT), stepStartedAtMs := nowMs } nowMs [])
                 | some (.pipelineOwned _ _ _ .dirtyUncommitted)
                 | some (.pipelineOwned _ _ _ .untrackedFiles)
                 | some (.pipelineOwned _ _ _ .inProgressGitOp)
                 | some (.pipelineOwned _ _ _ .assumeUnchangedOrSkipWorktree)
                 | some (.pipelineOwned _ _ _ .dirtySubmodule)
                 | some (.pipelineOwned _ _ _ .unreadableStatus)
                 | some (.userOwned _)
                 | some (.custodyReturned _ _)
                 | none =>
                   .ok (finalizeTransition s s.ledger
                     { brT with stagedClosures := [], phase := .aborted reason (currentHeadOfRun brT), stepStartedAtMs := nowMs } nowMs []) :
                  Except DomainRejection StepJournalDisposition) =
                .ok (.appended s' cmds) → br'.roundStartedAtMs = nowMs := by
              intro nextRound hNr hB
              have hWithCl : ∀ (wtId : String),
                  (match validateWorktreeId wtId with
                   | .error err => .error err
                   | .ok cleanWtId =>
                     let pend := mkPendingEffectAtSeq s.ledger.repo brT.runId (s.seqNo + 1) .cleanupWorktree
                       (.cleanupWorktree brT.runId cleanWtId)
                     .ok (finalizeTransition s s.ledger
                       { brT with
                         stagedClosures := []
                         phase := .awaitingEffect pend (.afterCleanup (.aborted reason (currentHeadOfRun brT)))
                         reconcileAttempts := 0
                         stepStartedAtMs := nowMs
                         roundStartedAtMs := nextRound } nowMs [pend.command]) :
                    Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
                  br'.roundStartedAtMs = nowMs := by
                intro wtId hW
                split at hW
                · cases hW
                · by_cases hEq : brT.runId = runId
                  · exact parked_to_working_of_finalize hInv hFind hParked hW hFind' hWorking (fun _ => hNr hEq)
                  · exact parked_to_working_of_finalize_other hInv hFind hParked hW hFind' hWorking hEq
              split at hB
              · split at hB
                · exact hWithCl _ hB
                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · split at hB
                · exact hWithCl _ hB
                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · split at hB
                · exact hWithCl _ hB
                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
              · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hB hFind' hWorking rfl
            cases hPh : brT.phase with
            | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ | awaitingEffect _ _ =>
              rw [hPh] at hPers; cases hPers
            | parkedForOwner rs tgt =>
              cases tgt with
              | resumeCleanup _ =>
                rw [hPh] at hPers; dsimp only at hPers
                split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
              | resumeResweepPrepare _ _ _ _ =>
                rw [hPh] at hPers; dsimp only at hPers
                split at hPers
                · cases hPers
                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
              | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeTwoPartClosure _ _
              | resumeSweepStep _ _ _ | resumePublish _ | resumeCI _ _ =>
                rw [hPh] at hPers; dsimp only at hPers
                split at hPers
                · cases hPers
                · exact hAbortCleanup nowMs (fun _ => rfl) hPers
            | sweeping _ _ _ | firstPrinciplesRCA _ _ _ | awaitingCI _ _ =>
              rw [hPh] at hPers; dsimp only at hPers
              split at hPers
              · cases hPers
              · exact hAbortCleanup brT.roundStartedAtMs (fun hEq => by
                  have hT := hBrTEq (hBrTRid.symm.trans hEq)
                  rw [hT] at hPh; rw [hPh] at hParked; cases hParked) hPers
  | ejectChange targetId cid _ =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleEjectChange at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hPh : brT.phase with
        | sweeping _ _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · cases hPers
          · split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
        | firstPrinciplesRCA _ _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · cases hPers
          · split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
                · split at hPers
                  · cases hPers
                  · rename_i l' b' cs hR
                    exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking
                      (by rw [resumeAfterTwoPartUpdate_runId hR]; exact hNe)
        | parkedForOwner rs tgt =>
          rw [hPh] at hPers
          cases tgt with
          | resumeTwoPartClosure _ _ =>
            dsimp only at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · split at hPers
                  · cases hPers
                  · exact parked_to_working_of_finalize_resetRound hInv hFind hParked hPers hFind' hWorking
          | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeSweepStep _ _ _ =>
            dsimp only at hPers
            split at hPers
            · cases hPers
            · split at hPers
              · cases hPers
              · split at hPers
                · cases hPers
                · exact parked_to_working_of_finalize_notWorking hInv hFind hParked hPers hFind' hWorking rfl
          | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ =>
            cases hPers
        | _ => rw [hPh] at hPers; cases hPers
  | forgeCIReported targetId ci =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleForgeCIReported at hPers
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hPers; cases hPers
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        rw [hReq] at hPers; dsimp only at hPers
        cases hPh : brT.phase with
        | awaitingCI _ _ =>
          have hNe : brT.runId ≠ runId := by
            intro hEq; have hT := hBrTEq (hBrTRid.symm.trans hEq); rw [hT] at hPh; rw [hPh] at hParked; cases hParked
          rw [hPh] at hPers; dsimp only at hPers
          split at hPers
          · cases hPers
          · cases ci with
            | checksPassed _ | noCiConfigured _ =>
              dsimp only at hPers
              exact False.elim (scheduleCleanupOrParkForSafety_not_parked_other hInv hFind hParked hPers hFind' hWorking hNe)
            | checksPending _ | emptyChecksRefused _ =>
              dsimp only at hPers
              split at hPers <;> exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
            | reviewBotParked _ _ | checksFailed _ _ =>
              dsimp only at hPers
              exact parked_to_working_of_finalize_other hInv hFind hParked hPers hFind' hWorking hNe
        | _ => rw [hPh] at hPers; cases hPers
  | recordGateEscape esc =>
    rw [hEv] at hPers; unfold stepPersisted at hPers; dsimp only at hPers
    split at hPers
    · cases hPers
    · unfold handleRecordGateEscape at hPers
      split at hPers
      · cases hPers
      · split at hPers
        · cases hPers
        · split at hPers
          · cases hPers
          · split at hPers
            · cases hPers
            · cases hPers
              unfold findBranchRunByRunId? at hFind hFind'
              dsimp only at hFind'
              rw [hFind] at hFind'
              cases Option.some.inj hFind'
              exact False.elim (isParked_and_isWorking_false hParked hWorking)

theorem authorResweep_resets_roundStartedAtMs
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {runId : RunId}
    {newHead : CommitSha} {actors : NonEmptyList ActorId} {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hStep : step s nowMs (.authorResweep runId newHead actors) = .ok (.appended s' cmds)) :
    ∃ br', findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isWorking = true ∧
      br'.roundStartedAtMs = nowMs := by
  have hStep0 := hStep
  unfold step eraseToPersistedEvent stepPersisted at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · unfold handleAuthorResweep at hStep
    cases hReq : requireBranchRun s runId with
    | error _ => rw [hReq] at hStep; cases hStep
    | ok br =>
      have hFind : findBranchRunByRunId? s runId = some br := by
        unfold requireBranchRun at hReq
        cases hf : findBranchRunByRunId? s runId with
        | none => rw [hf] at hReq; cases hReq
        | some b => rw [hf] at hReq; cases hReq; rfl
      obtain ⟨_, _, hDisp, _, _, _, hPh, _, _, _, _, _, _, _, _, _, _, br', _, _, _, hFind', _, _, _, hPh', _, _⟩ :=
        o17_authorResweepFailClosed.2.2.2.2.2.2.1 ownership s nowMs runId br newHead actors (.appended s' cmds)
          hReach hFind hStep0
      cases hDisp
      have hPk : br.phase.isParked = true := by rw [hPh]; rfl
      have hW : br'.phase.isWorking = true := by rw [hPh']; rfl
      exact ⟨br', hFind', hW, parked_to_working_resets_roundStartedAtMs hReach hFind hPk hStep0 hFind' hW⟩

theorem resweepWorktreePrepared_resets_roundStartedAtMs
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {br : BranchRunState} {pend : PendingEffect} {parkedHead targetHead obsHead : CommitSha}
    {rem : List CheckStep} {repairStep : CheckStep}
    {cl : WorktreeCleanliness} {prepOk : Bool} {mods : List String}
    {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s key.runId = some br)
    (hPh : br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep))
    (hStep : step s nowMs (.effectCompleted key (.resweepWorktreePrepared obsHead cl prepOk mods)) =
      .ok (.appended s' cmds)) :
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      (br'.phase.isWorking = true → br'.roundStartedAtMs = nowMs) := by
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  unfold step eraseToPersistedEvent stepPersisted applyEffectCompleted at hStep
  have hReq : requireBranchRun s key.runId = .ok br := by unfold requireBranchRun; rw [hFind]
  have hBrRid : br.runId = key.runId := (mem_of_findBranchRunByRunId?_some hFind).2
  dsimp only at hStep
  rw [hReq] at hStep; dsimp only at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · rw [hPh] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · unfold applyResweepWorktreePrepared at hStep
        cases hpol : br.policy with
        | none => rw [hpol] at hStep; cases hStep
        | some pol =>
          rw [hpol] at hStep; dsimp +zetaHave only at hStep
          have hParkWit : ∀ {led' : RepoLedger} {brFin : BranchRunState} {cs : List EffectCommand},
              (Except.ok (finalizeTransition s led' brFin nowMs cs) : Except DomainRejection StepJournalDisposition) =
                .ok (.appended s' cmds) →
              brFin.runId = key.runId →
              brFin.phase.isWorking = false →
              ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
                (br'.phase.isWorking = true → br'.roundStartedAtMs = nowMs) := by
            intro led' brFin cs hF hRid hNotW
            injection hF with hEq; unfold finalizeTransition at hEq; injection hEq with hS _; subst hS
            refine ⟨{ brFin with lastActivityAtMs := nowMs }, ?_, fun hW => by rw [hNotW] at hW; cases hW⟩
            have hRid' : ({ brFin with lastActivityAtMs := nowMs } : BranchRunState).runId = key.runId := hRid
            rw [← hRid']
            exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
          split at hStep
          · exact hParkWit hStep hBrRid rfl
          · split at hStep
            · cases hStep
            · cases repairStep <;> dsimp +zetaHave only at hStep <;>
              (split at hStep
               · exact hParkWit hStep hBrRid rfl
               · split at hStep
                 · exact hParkWit hStep hBrRid rfl
                 · cases hEnt : enterSweepStep s.branchRuns _ (s.seqNo + 1) _ CheckStep.allCore targetHead nowMs with
                   | error _ => rw [hEnt] at hStep; cases hStep
                   | ok entRes =>
                     rcases entRes with ⟨led', br', cs⟩
                     rw [hEnt] at hStep; cases hStep
                     have hEntRid := (enterSweepStep_preserves_roundStartedAtMs hEnt).2
                     refine ⟨{ resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs }, ?_, fun hW => ?_⟩
                     · have hOutRid : ({ resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs } : BranchRunState).runId = key.runId := by
                         unfold resetRoundIfWorking; split <;> exact hEntRid.trans hBrRid
                       rw [← hOutRid]
                       exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                     · exact resetRoundIfWorking_working hW)

def isIntraRoundSequentialEvent : InputEvent → Prop
  | .effectCompleted _ (.policyLoaded _)
  | .effectCompleted _ (.worktreePrepared _ _ _)
  | .effectCompleted _ (.rebaseCompleted _ _ _ _ _)
  | .effectCompleted _ (.repairCommitLanded _ _ _ _)
  | .effectCompleted _ (.publishFactsReady _ _)
  | .effectCompleted _ (.prePushAttestationWritten _ _)
  | .effectCompleted _ (.pushSucceeded _)
  | .effectCompleted _ (.pushCasConflict _)
  | .effectCompleted _ (.pullRequestPublished _ _ _ _ _)
  | .effectCompleted _ .worktreeCleaned
  | .effectCompleted _ (.effectFailed _)
  | .reviewStepReported _ _
  | .cleanStepCompleted _ _ _
  | .pass1AutoEditReported _ _ _ _ _ _ _ _
  | .verifyStepReported _ _
  | .forgeCIReported _ _
  | .resumeInterruptedStep _ _ _ => True
  | _ => False

theorem intraRound_preserves_roundStartedAtMs
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {ev : InputEvent}
    {cmds : List EffectCommand} {runId : RunId} {br br' : BranchRunState}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hIntra : isIntraRoundSequentialEvent ev)
    (hStep : step s nowMs ev = .ok (.appended s' cmds))
    (hFind' : findBranchRunByRunId? s' runId = some br') :
    br'.roundStartedAtMs = br.roundStartedAtMs := by
  have hInv := coreInv_of_reachable hReach
  unfold step at hStep
  cases ev with
  | effectCompleted key outcome =>
    dsimp only [isIntraRoundSequentialEvent] at hIntra
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted applyEffectCompleted at hStep
    dsimp only at hStep
    cases hReq : requireBranchRun s key.runId with
    | error _ => rw [hReq] at hStep; cases hStep
    | ok brT =>
      obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
      have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
        rw [hBrTEq (hBrTRid.symm.trans hEq)]
      rw [hReq] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · cases hPh : brT.phase with
          | awaitingEffect pend tgt =>
            rw [hPh] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · cases outcome with
              | policyLoaded pol =>
                cases tgt with
                | afterPolicyLoad =>
                  unfold applyPolicyLoaded at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | worktreePrepared wtId headSha cl =>
                cases tgt with
                | afterWorktreePrepare =>
                  unfold applyWorktreePrepared at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                      · split at hStep
                        · cases hStep
                        · rename_i l' b' cs he
                          obtain ⟨hRt, hRid⟩ := enterSweepStep_preserves_roundStartedAtMs he
                          exact preserve_of_finalize_eq hInv hFind hStep hFind' (fun hEq => hRt.trans (hBrMatch (hRid.symm.trans hEq)))
                | _ => cases hStep
              | rebaseCompleted nh cl tba cp mods =>
                cases tgt with
                | afterRebase bh rem =>
                  unfold applyRebaseCompleted at hStep; dsimp only at hStep
                  cases hpol : brT.policy with
                  | none => rw [hpol] at hStep; cases hStep
                  | some pol =>
                    rw [hpol] at hStep; dsimp +zetaHave only at hStep
                    split at hStep
                    · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                    · split at hStep
                      · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                      · split at hStep
                        · cases hStep
                        · rename_i l' b' cs ha
                          obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                          exact preserve_of_finalize_eq hInv hFind hStep hFind' (fun hEq => hRt.trans (hBrMatch (hRid.symm.trans hEq)))
                | _ => cases hStep
              | repairCommitLanded nh cl afx mods =>
                cases tgt with
                | afterRepairCommit bh rem dfx =>
                  unfold applyRepairCommitLanded at hStep; dsimp only at hStep
                  cases hpol : brT.policy with
                  | none => rw [hpol] at hStep; cases hStep
                  | some pol =>
                    rw [hpol] at hStep; dsimp +zetaHave only at hStep
                    cases hC : resolveRepairActorCompatibility s _ _ with
                    | error _ => rw [hC] at hStep; cases hStep
                    | ok compat =>
                      rcases compat with ⟨brAC, stgConf⟩
                      have hACProps : brAC.roundStartedAtMs = brT.roundStartedAtMs ∧ brAC.runId = brT.runId := by
                        unfold resolveRepairActorCompatibility at hC
                        dsimp +zetaHave only at hC
                        split at hC
                        · cases hC; exact ⟨rfl, rfl⟩
                        · split at hC
                          · cases hC; exact ⟨rfl, rfl⟩
                          · split at hC
                            · cases hC
                            · split at hC
                              · cases hC
                              · cases hC; exact ⟨rfl, rfl⟩
                          · cases hC
                      rw [hC] at hStep; dsimp +zetaHave only at hStep
                      have hFold := fold_recordFixerOnRun_preserves_roundStartedAtMs ([dfx, afx]).eraseDups s.ledger brAC
                      rcases hPair : ([dfx, afx]).eraseDups.foldl
                          (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brAC) with ⟨led2, br2⟩
                      rw [hPair] at hFold hStep; dsimp only at hFold hStep
                      have hBr2Match : br2.runId = runId → br2.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                        hFold.1.trans (hACProps.1.trans (hBrMatch ((hFold.2.trans hACProps.2).symm.trans hEq)))
                      split at hStep
                      · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBr2Match
                      · split at hStep
                        · cases hStep
                        · split at hStep
                          · split at hStep
                            · cases hStep
                            · rename_i l' b' cs he
                              obtain ⟨hRt, hRid⟩ := enterSweepStep_preserves_roundStartedAtMs he
                              exact preserve_of_finalize_eq hInv hFind hStep hFind'
                                (fun hEq => hRt.trans (hBr2Match (hRid.symm.trans hEq)))
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBr2Match
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBr2Match
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBr2Match
                | _ => cases hStep
              | publishFactsReady plan livePr =>
                cases tgt with
                | afterPublishFacts hSha =>
                  unfold applyPublishFactsReady at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep
                        · split at hStep
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                          · split at hStep
                            · cases hStep
                            · split at hStep
                              · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                              · split at hStep
                                · cases hStep
                                · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | prePushAttestationWritten attPr attH =>
                cases tgt with
                | afterPrePushAttestation plan expPr base =>
                  unfold applyPrePushAttestationWritten at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep
                        · split at hStep
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                          · split at hStep
                            · cases hStep
                            · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | pushSucceeded pushH =>
                cases tgt with
                | afterPush propH base exPr =>
                  unfold applyPushSucceeded at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | pushCasConflict _ =>
                cases tgt with
                | afterPush propH base exPr =>
                  unfold applyPushCasConflict at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | pullRequestPublished prRef _ pubH attOk clOk =>
                cases tgt with
                | afterPublishPR hSha =>
                  unfold applyPullRequestPublished at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep
                        · split at hStep
                          · exact scheduleCleanupOrParkForSafety_preserves_round hInv hFind hStep hFind' hBrMatch
                          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | worktreeCleaned =>
                cases tgt with
                | afterCleanup termOut =>
                  unfold applyWorktreeCleaned at hStep
                  cases termOut <;> exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                | _ => cases hStep
              | effectFailed detail =>
                have hFailPres : ∀ {brS : BranchRunState},
                    applyEffectFailed s nowMs brS tgt detail = .ok (.appended s' cmds) →
                    (brS.runId = runId → brS.roundStartedAtMs = br.roundStartedAtMs) →
                    br'.roundStartedAtMs = br.roundStartedAtMs := by
                  intro brS hF hM
                  unfold applyEffectFailed at hF
                  cases tgt with
                  | afterPush _ _ _ =>
                    cases hWt : requireActiveWorktreeId brS with
                    | error _ => rw [hWt] at hF; cases hF
                    | ok wtId => rw [hWt] at hF; dsimp only at hF; exact preserve_of_finalize_eq hInv hFind hF hFind' hM
                  | afterPolicyLoad | afterWorktreePrepare | afterResweepWorktree _ _ _ _ | afterRebase _ _
                  | afterRepairCommit _ _ _ | afterVerifyUpstreamCommit _ _ _ _ _ _ _
                  | afterPublishFacts _ | afterPrePushAttestation _ _ _ | afterPublishPR _ | afterCleanup _ =>
                    exact preserve_of_finalize_eq hInv hFind hF hFind' hM
                cases tgt <;> dsimp only at hStep <;> exact hFailPres hStep hBrMatch
              | resweepWorktreePrepared _ _ _ _ | upstreamCommitVerified _ _ _ => cases hIntra
          | _ => rw [hPh] at hStep; cases hStep
  | reviewStepReported targetId report =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleReviewStepReported at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases hPh : brT.phase with
        | sweeping st rem swept =>
          cases st with
          | review =>
            rw [hPh] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · cases hpol : brT.policy with
              | none => rw [hpol] at hStep; cases hStep
              | some pol =>
                rw [hpol] at hStep; dsimp +zetaHave only at hStep
                split at hStep
                · cases hStep
                · rename_i sIng br1 openIds hIng
                  have hP : br1.roundStartedAtMs = brT.roundStartedAtMs ∧ br1.runId = brT.runId ∧
                      ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                    split at hIng
                    · simpa using ingestConfirmedDefects_preserves_phase_and_round hIng
                    · cases hIng; exact ⟨rfl, rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                  have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                    hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                  split at hStep
                  · split at hStep
                    · cases hStep
                    · rename_i brRca cs hRca
                      obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                      exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                        (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                  · split at hStep
                    · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                    · split at hStep
                      · cases hStep
                      · split at hStep
                        · cases hStep
                        · rename_i l' b' cs ha
                          obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                          exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                            (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
          | _ => rw [hPh] at hStep; cases hStep
        | _ => rw [hPh] at hStep; cases hStep
  | cleanStepCompleted targetId st headSha =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleCleanStepCompleted at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases st with
        | document | lint =>
          dsimp only at hStep
          cases hPh : brT.phase with
          | sweeping _ _ _ =>
            rw [hPh] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · rename_i l' b' cs ha
                  obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                  exact preserve_of_finalize_eq hInv hFind hStep hFind'
                    (fun hEq => hRt.trans (hBrMatch (hRid.symm.trans hEq)))
          | _ => rw [hPh] at hStep; cases hStep
        | rebase | review | verify => cases hStep
  | pass1AutoEditReported targetId st kind headSha mods ed? defs nonDefs =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handlePass1AutoEditReported at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases hpol : brT.policy with
        | none => rw [hpol] at hStep; cases hStep
        | some pol =>
          rw [hpol] at hStep; dsimp only at hStep
          cases st <;> cases kind <;> dsimp only at hStep <;> try cases hStep
          all_goals
            cases hPh : brT.phase with
            | sweeping _ rem swept =>
              rw [hPh] at hStep; dsimp only at hStep
              split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · rename_i ledEd brEd hEd
                      have hEdProps : brEd.roundStartedAtMs = brT.roundStartedAtMs ∧ brEd.runId = brT.runId := by
                        cases ed? with
                        | none => cases hEd; exact ⟨rfl, rfl⟩
                        | some ed =>
                          dsimp only at hEd
                          split at hEd
                          · cases hEd
                          · cases hEd; exact ⟨rfl, rfl⟩
                      dsimp +zetaHave only [Pass1AutoEditKind.emitsConfirmedDefect] at hStep
                      split at hStep
                      · cases hStep
                      · rename_i sIng br1 openIds hIng
                        have hP : br1.roundStartedAtMs = brT.roundStartedAtMs ∧ br1.runId = brT.runId ∧
                            ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                          first
                          | (simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                             replace hIng := ite_error_eq_ok hIng
                             have hp := ingestConfirmedDefects_preserves_phase_and_round hIng
                             exact ⟨hp.1.trans hEdProps.1, hp.2.1.trans hEdProps.2, hp.2.2⟩)
                          | (simp only [Bool.not_false, ite_true] at hIng
                             replace hIng := ite_error_eq_ok hIng
                             injection hIng with hp; injection hp with h1 h2; injection h2 with h3 _
                             subst h1; subst h3
                             exact ⟨hEdProps.1, hEdProps.2, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩)
                        have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                          hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                        split at hStep
                        · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                        · split at hStep
                          · split at hStep
                            · cases hStep
                            · rename_i brRca cs hRca
                              obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                              exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                          · split at hStep
                            · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                            · split at hStep
                              · split at hStep
                                · cases hStep
                                · rename_i l' b' cs he
                                  obtain ⟨hRt, hRid⟩ := enterSweepStep_preserves_roundStartedAtMs he
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hRt hRid
                                  exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                    (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                              · split at hStep
                                · cases hStep
                                · rename_i l' b' cs ha
                                  obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                                  exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                    (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
            | _ => rw [hPh] at hStep; cases hStep
  | verifyStepReported targetId report =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleVerifyStepReported at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases hPh : brT.phase with
        | sweeping st rem swept =>
          cases st with
          | verify =>
            rw [hPh] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · cases hpol : brT.policy with
              | none => rw [hpol] at hStep; cases hStep
              | some pol =>
                rw [hpol] at hStep; dsimp +zetaHave only at hStep
                cases hV : report.verdict with
                | noGo _ =>
                  rw [hV] at hStep; dsimp only at hStep
                  unfold handleVerifyNoGo at hStep; dsimp +zetaHave only at hStep
                  split at hStep
                  · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
                  · split at hStep
                    · cases hStep
                    · rename_i sIng br1 openIds hIng
                      have hP := ingestConfirmedDefects_preserves_phase_and_round hIng
                      have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                        hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                      split at hStep
                      · split at hStep
                        · cases hStep
                        · rename_i brRca cs hRca
                          obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                          exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                            (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                      · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                | inconclusive _ =>
                  rw [hV] at hStep; dsimp only at hStep
                  unfold handleVerifyInconclusive at hStep; dsimp +zetaHave only at hStep
                  split at hStep
                  · cases hStep
                  · rename_i sIng br1 openIds hIng
                    have hP : br1.roundStartedAtMs = brT.roundStartedAtMs ∧ br1.runId = brT.runId ∧
                        ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                      split at hIng
                      · exact ingestConfirmedDefects_preserves_phase_and_round hIng
                      · cases hIng; exact ⟨rfl, rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                    have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                      hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                    split at hStep
                    · split at hStep
                      · cases hStep
                      · rename_i brRca cs hRca
                        obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                        exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                          (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                    · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                | noSurface claims =>
                  rw [hV] at hStep; dsimp only at hStep
                  unfold handleVerifyNoSurface at hStep
                  cases hTae : pol.testsAsEvidence <;> rw [hTae] at hStep <;> dsimp +zetaHave only at hStep <;>
                  (split at hStep
                   · cases hStep
                   · split at hStep
                     · cases hStep
                     · split at hStep
                       · cases hStep
                       · rename_i sIng br1 openIds hIng
                         have hP : br1.roundStartedAtMs = brT.roundStartedAtMs ∧ br1.runId = brT.runId ∧
                             ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                           split at hIng
                           · simpa using ingestConfirmedDefects_preserves_phase_and_round hIng
                           · cases hIng; exact ⟨rfl, rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                         have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                           hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                         split at hStep
                         · split at hStep
                           · cases hStep
                           · rename_i brRca cs hRca
                             obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                             exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                               (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                         · split at hStep
                           · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                           · split at hStep
                             · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                             · split at hStep
                               · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                               · cases hNs : pol.noSurface with
                                 | proceed =>
                                   rw [hNs] at hStep; dsimp only at hStep
                                   split at hStep
                                   · cases hStep
                                   · rename_i l' b' cs ha
                                     obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                                     exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                       (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                                 | park =>
                                   rw [hNs] at hStep; dsimp only at hStep
                                   exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match)
                | go claims _ =>
                  rw [hV] at hStep; dsimp only at hStep
                  unfold handleVerifyGo at hStep
                  cases hTae : pol.testsAsEvidence <;> rw [hTae] at hStep <;> dsimp +zetaHave only at hStep <;>
                  (split at hStep
                   · cases hStep
                   · split at hStep
                     · cases hStep
                     · split at hStep
                       · cases hStep
                       · split at hStep
                         · cases hStep
                         · rename_i sIng br1 openIds hIng
                           have hP : br1.roundStartedAtMs = brT.roundStartedAtMs ∧ br1.runId = brT.runId ∧
                               ∀ b1 ∈ sIng.branchRuns, ∃ b0 ∈ s.branchRuns, b1.runId = b0.runId ∧ b1.phase = b0.phase ∧ b1.roundStartedAtMs = b0.roundStartedAtMs := by
                             split at hIng
                             · simpa using ingestConfirmedDefects_preserves_phase_and_round hIng
                             · cases hIng; exact ⟨rfl, rfl, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
                           have hBr1Match : br1.runId = runId → br1.roundStartedAtMs = br.roundStartedAtMs := fun hEq =>
                             hP.1.trans (hBrMatch (hP.2.1.symm.trans hEq))
                           split at hStep
                           · split at hStep
                             · cases hStep
                             · rename_i brRca cs hRca
                               obtain ⟨hRt, hRid⟩ := enterFirstPrinciplesRCA_preserves_roundStartedAtMs hRca
                               exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                 (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq)))
                           · split at hStep
                             · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                             · split at hStep
                               · exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind' hBr1Match
                               · split at hStep
                                 · cases hStep
                                 · rename_i l' b' cs ha
                                   obtain ⟨hRt, hRid⟩ := advanceAfterCleanStep_preserves_roundStartedAtMs ha
                                   exact preserve_of_ingest_finalize hInv hFind hP.2.2 hStep hFind'
                                     (fun hEq => hRt.trans (hBr1Match (hRid.symm.trans hEq))))
          | _ => rw [hPh] at hStep; cases hStep
        | _ => rw [hPh] at hStep; cases hStep
  | forgeCIReported targetId ci =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleForgeCIReported at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases hPh : brT.phase with
        | awaitingCI _ _ =>
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases ci with
            | checksPassed _ | noCiConfigured _ =>
              dsimp only at hStep
              exact scheduleCleanupOrParkForSafety_preserves_round hInv hFind hStep hFind' hBrMatch
            | checksPending _ | emptyChecksRefused _ =>
              dsimp only at hStep
              split at hStep <;> exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
            | reviewBotParked _ _ | checksFailed _ _ =>
              dsimp only at hStep
              exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
        | _ => rw [hPh] at hStep; cases hStep
  | resumeInterruptedStep targetId obsHead cl =>
    dsimp only [eraseToPersistedEvent] at hStep
    unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleResumeInterruptedStep at hStep
      cases hReq : requireBranchRun s targetId with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok brT =>
        obtain ⟨hBrTRid, hBrTEq⟩ := requireBranchRun_eq_of_find hFind hReq
        have hBrMatch : brT.runId = runId → brT.roundStartedAtMs = br.roundStartedAtMs := fun hEq => by
          rw [hBrTEq (hBrTRid.symm.trans hEq)]
        rw [hReq] at hStep; dsimp only at hStep
        cases hPh : brT.phase with
        | sweeping _ _ _ =>
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
          · split at hStep
            · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
            · split at hStep
              · cases hStep
              · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
        | firstPrinciplesRCA _ _ _ =>
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
          · split at hStep
            · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
            · split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
        | awaitingCI _ _ =>
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
          · split at hStep
            · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
            · exact preserve_of_finalize_eq hInv hFind hStep hFind' hBrMatch
        | _ => rw [hPh] at hStep; cases hStep
  | enterChangeSet _ | reconcilePendingEffect _ _ | authorResweep _ _ _ | reapOrphanRun _
  | submitClosureProposals _ _ | ownerDecided _ _ | ejectChange _ _ _ | recordGateEscape _ =>
    cases hIntra

theorem witness_roundStartedAtMs_resweep_and_owner_resume :
    (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat) (runId : RunId)
      (br br1 br2 : BranchRunState) (newHead : CommitSha)
      (actors : NonEmptyList ActorId) (pend : PendingEffect)
      (cmds1 cmds2 : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase.isParked = true ∧
      br.roundStartedAtMs < t1 ∧
      t1 < t2 ∧
      step s t1 (.authorResweep runId newHead actors) = .ok (.appended s1 cmds1) ∧
      findBranchRunByRunId? s1 runId = some br1 ∧
      br1.phase.isWorking = true ∧
      br1.roundStartedAtMs = t1 ∧
      step s1 t2 (.effectCompleted pend.idempotencyKey (.resweepWorktreePrepared newHead .clean true [])) =
        .ok (.appended s2 cmds2) ∧
      findBranchRunByRunId? s2 runId = some br2 ∧
      br2.phase.isWorking = true ∧
      br2.roundStartedAtMs = t2) ∧
    (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (owner : OwnerAuthorityProof) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase.isParked = true ∧
      br.roundStartedAtMs < nowMs ∧
      step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isWorking = true ∧
      br'.roundStartedAtMs = nowMs) ∧
    (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (headSha : CommitSha) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .sweeping .lint [.lint] headSha ∧
      br.roundStartedAtMs < nowMs ∧
      step s nowMs (.cleanStepCompleted runId .lint headSha) = .ok (.appended s' cmds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isWorking = true ∧
      br'.roundStartedAtMs = br.roundStartedAtMs) :=
  witness_roundTimer

end

end VandVCore.Proofs
