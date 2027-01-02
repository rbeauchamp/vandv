module

public import VandVCore.Proofs.CoreInvSweep

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

def StepDispPost (ownership : RepoOwnership) (s : KernelState) (disp : StepJournalDisposition) : Prop :=
  match disp with
  | .idempotentNoOp s' => s' = s
  | .appended s' cmds => StepPost ownership s s' cmds

theorem requireBranchRun_mem {s : KernelState} {rid : RunId} {br : BranchRunState}
    (h : requireBranchRun s rid = .ok br) : br ∈ s.branchRuns := by
  unfold requireBranchRun findBranchRunByRunId? at h
  cases hf : s.branchRuns.find? (fun b => b.runId == rid) with
  | none => rw [hf] at h; cases h
  | some b => rw [hf] at h; injection h with hb; subst hb; exact List.mem_of_find?_eq_some hf

theorem validateSnapshotCustody_pipelineOwned_of_valid
    {wtId : String} {sub cur : CommitSha} {cl : WorktreeCleanliness}
    (h : (trimStr wtId).isEmpty = false ∧ hasForbiddenControl wtId false = false) :
    validateSnapshotCustody (some (.pipelineOwned wtId sub cur cl)) = .ok () := by
  unfold validateSnapshotCustody; dsimp only; rw [h.1, h.2]; rfl

theorem validateSnapshotCustody_pushInProgress_of_valid
    {wtId : String} {cur : CommitSha} {arch : String} {att : Bool}
    (h : (trimStr wtId).isEmpty = false ∧ hasForbiddenControl wtId false = false) :
    validateSnapshotCustody (some (.pushInProgress wtId cur arch att)) = .ok () := by
  unfold validateSnapshotCustody; dsimp only; rw [h.1, h.2]; rfl

theorem validateSnapshotCustody_strandedRecoverable_of_valid
    {wtId : String} {cur : CommitSha} {arch : String} {st : BranchRelation}
    (h : (trimStr wtId).isEmpty = false ∧ hasForbiddenControl wtId false = false) :
    validateSnapshotCustody (some (.strandedRecoverable wtId cur arch st)) = .ok () := by
  unfold validateSnapshotCustody; dsimp only; rw [h.1, h.2]; rfl

theorem requireActiveWorktreeId_valid {br : BranchRunState} {wtId : String}
    (h : requireActiveWorktreeId br = .ok wtId) :
    (trimStr wtId).isEmpty = false ∧ hasForbiddenControl wtId false = false := by
  unfold requireActiveWorktreeId at h
  cases ha : activeWorktreeId? br with
  | none => rw [ha] at h; cases h
  | some w => rw [ha] at h; exact validateWorktreeId_valid h

theorem nodup_map_filter_of_nodup {α β : Type} {f : α → β} {p : α → Bool} {xs : List α}
    (hnd : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup :=
  List.Pairwise.sublist (List.Sublist.map f List.filter_sublist) hnd

theorem ite_prop_error_eq_ok {α β : Type} {p : Prop} [Decidable p] {e : α} {y : Except α β} {v : β}
    (h : (if p then .error e else y) = .ok v) : y = .ok v := by
  by_cases hp : p <;> simp_all

theorem allClosed_of_collectUnresolved_nil {sm1s : List SM1Record} {defects : List ChangeDefect}
    (h : collectUnresolvedParkingReasons sm1s defects = []) :
    ∀ d ∈ defects, d.isClosed = true ∧
      ∃ r ∈ sm1s, r.source = d.source ∧ r.state.isStandingValidForLanding = true ∧ r.isChronicChurnActive = false := by
  intro d hd
  obtain ⟨hcl, r, hf, hv, hch⟩ := (collectUnresolvedParkingReasons_eq_nil_iff sm1s defects).mp h d hd
  exact ⟨hcl, r, List.mem_of_find?_eq_some hf, beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == d.source) hf), hv, hch⟩

theorem not_idempotentNoOp_of_eq_finalize {α : Type} {P : Prop} {s s0 : KernelState} {led : RepoLedger} {br : BranchRunState}
    {t : Nat} {cs : List EffectCommand}
    (h : (Except.ok (finalizeTransition s led br t cs) : Except α StepJournalDisposition) = .ok (.idempotentNoOp s0)) : P := by
  injection h with h1; cases h1

theorem vsa_of_vpar {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {req : Bool} {authors : List ActorId} {fe : Bool} {ctx : String}
    (h : validatePersistedAuthorityRecord ownership rec req authors fe = .ok ()) :
    validateSnapshotAuthority ownership rec req authors fe ctx = .ok () := by
  unfold validatePersistedAuthorityRecord at h
  unfold validateSnapshotAuthority
  cases hrep : (rec.repo != ownership.repo) with
  | true => simp only [hrep, ↓reduceIte] at h; cases h
  | false =>
    simp only [hrep, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hp : rec.principal <;> cases ho : rec.origin <;> cases hw : rec.wasOwnerAuthority <;>
      simp only [hp, ho, hw] at h ⊢ <;>
      repeat (split at h <;> try cases h) <;> simp_all

theorem vsa_reqOwner_true_wasOwner
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {authors : List ActorId} {forElim : Bool} {ctx : String}
    (h : validateSnapshotAuthority ownership rec true authors forElim ctx = .ok ()) :
    rec.wasOwnerAuthority = true := by
  obtain ⟨_, hdisj⟩ := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp h
  rcases hdisj with ⟨_, _, hw, _⟩ | ⟨_, _, hw, _⟩ | ⟨_, _, hreq, _⟩
  · exact hw
  · exact hw
  · cases hreq

theorem validateActorsCompat_replace_br_same_staged
    {s : KernelState} {br br' : BranchRunState} {cids : List ChangeId} {actors : List ActorId}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hdef : br'.defects = br.defects)
    (hTerm : br'.phase.isTerminal = br.phase.isTerminal)
    (hPhase : br'.phase = br.phase)
    (hStg : br'.stagedClosures = br.stagedClosures)
    (hok : validateActorsCompatibleWithExistingCertifiers s cids actors none = .ok ()) :
    validateActorsCompatibleWithExistingCertifiers { s with branchRuns := upsertBranchRun s.branchRuns br' } cids actors none = .ok () := by
  apply validateActorsCompat_replace_br_staged hbr hNd hbb hdef hTerm hPhase
  rw [hStg]
  unfold validateActorsCompatibleWithExistingCertifiers at hok ⊢
  dsimp only at hok ⊢
  cases h1 : allExcept (checkDefectCertifiersCompatibility _ actors) _ with
  | error e => rw [h1] at hok; cases hok
  | ok u1 =>
    rw [h1] at hok; dsimp only at hok ⊢
    cases h2 : allExcept (checkBranchRunCertifiersCompatibility _ _ _ actors) s.branchRuns with
    | error e => rw [h2] at hok; cases hok
    | ok u2 =>
      rw [h2] at hok; dsimp only at hok ⊢
      have hBrOk := (allExcept_ok_iff _ _).mp h2 br hbr
      unfold checkBranchRunCertifiersCompatibility at hBrOk
      cases h3 : checkProposalListCertifiersCompatibility _ _ _ actors br br.stagedClosures with
      | error e => rw [h3] at hBrOk; cases hBrOk
      | ok u3 => cases u3; exact hok

theorem validateActorsCompat_replace_br_sweeping
    {s : KernelState} {br br' : BranchRunState} {cids : List ChangeId} {actors : List ActorId}
    {extra? extra'? : Option (BranchRunState × List PersistedClosureProposal)} {hSha : CommitSha}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hdef : br'.defects = br.defects)
    (hStg : br'.stagedClosures = br.stagedClosures)
    (hnt : br.phase.isTerminal = false)
    (hPh' : br'.phase = .sweeping .review [] hSha)
    (hEx : match extra?, extra'? with
      | none, none => True
      | some (b1, ps1), some (b2, ps2) => b2.defects = b1.defects ∧ ps2 = ps1
      | _, _ => False)
    (hok : validateActorsCompatibleWithExistingCertifiers s cids actors extra? = .ok ()) :
    validateActorsCompatibleWithExistingCertifiers { s with branchRuns := upsertBranchRun s.branchRuns br' } cids actors extra'? = .ok () := by
  have hTerm : br'.phase.isTerminal = br.phase.isTerminal := by rw [hPh', hnt]; rfl
  have hDefsEq : (upsertBranchRun s.branchRuns br').flatMap (·.defects) = s.branchRuns.flatMap (·.defects) := by
    rw [upsertBranchRun_replace_map hbr hbb, List.flatMap_map]
    apply list_flatMap_congr; intro b hb
    by_cases h : (b.branch.branch == br.branch.branch) = true
    · have heq := mem_eq_of_map_nodup hNd hb hbr (beq_iff_eq.mp h); subst heq; simp [hdef]
    · simp [h]
  have hActDefsEq : ((upsertBranchRun s.branchRuns br').filter fun b => !b.phase.isTerminal).flatMap (·.defects) =
      (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (·.defects) := by
    rw [upsertBranchRun_replace_map hbr hbb, List.filter_map, List.flatMap_map]
    have hF : s.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br.branch.branch then br' else b) =
        s.branchRuns.filter fun b => !b.phase.isTerminal := by
      apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
      by_cases h : (b.branch.branch == br.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd hb hbr (beq_iff_eq.mp h); subst heq; simp [hTerm]
      · simp [h]
    rw [hF]
    apply list_flatMap_congr; intro b hb
    by_cases h : (b.branch.branch == br.branch.branch) = true
    · have heq := mem_eq_of_map_nodup hNd (List.mem_filter.mp hb).1 hbr (beq_iff_eq.mp h); subst heq; simp [hdef]
    · simp [h]
  unfold validateActorsCompatibleWithExistingCertifiers at hok ⊢
  dsimp only at hok ⊢
  rw [hDefsEq, hActDefsEq]
  cases h1 : allExcept (checkDefectCertifiersCompatibility _ actors) _ with
  | error e => rw [h1] at hok; cases hok
  | ok u1 =>
    rw [h1] at hok; dsimp only at hok ⊢
    cases h2 : allExcept (checkBranchRunCertifiersCompatibility _ _ _ actors) s.branchRuns with
    | error e => rw [h2] at hok; cases hok
    | ok u2 =>
      rw [h2] at hok; dsimp only at hok ⊢
      have h2' : allExcept (checkBranchRunCertifiersCompatibility
          (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
          (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
          (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
          actors) (upsertBranchRun s.branchRuns br') = .ok () := by
        apply (allExcept_ok_iff _ _).mpr
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hNd hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · have hBrOk := (allExcept_ok_iff _ _).mp h2 br hbr
          unfold checkBranchRunCertifiersCompatibility at hBrOk ⊢
          have hPropEq : checkProposalListCertifiersCompatibility (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              actors b b.stagedClosures =
              checkProposalListCertifiersCompatibility (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              actors br br.stagedClosures := by
            unfold checkProposalListCertifiersCompatibility; rw [hdef, hStg]
          rw [hPropEq]
          split at hBrOk
          · cases hBrOk
          · rw [hPh']
        · exact (allExcept_ok_iff _ _).mp h2 b hbOld
      rw [h2']; dsimp only
      cases extra? with
      | none =>
        cases extra'? with
        | none => exact hok
        | some _ => cases hEx
      | some p1 =>
        cases extra'? with
        | none => cases hEx
        | some p2 =>
          rcases p1 with ⟨b1, ps1⟩; rcases p2 with ⟨b2, ps2⟩
          obtain ⟨hbd, hps⟩ := hEx
          dsimp only at hok ⊢
          have hExEq : checkProposalListCertifiersCompatibility (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              actors b2 ps2 =
              checkProposalListCertifiersCompatibility (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              actors b1 ps1 := by
            unfold checkProposalListCertifiersCompatibility; rw [hbd, hps]
          rw [hExEq]; exact hok

theorem foldStagedProposals_phase_irrel
    (runs : List BranchRunState) (ledger : RepoLedger) (br : BranchRunState)
    (ph : SM2Phase) (headSha : CommitSha) (allowStale : Bool) (newPropIds : List DefectId)
    (acc : StagedFoldAcc) (ps : List PersistedClosureProposal) :
    foldStagedProposals runs ledger { br with phase := ph } headSha allowStale newPropIds acc ps =
    foldStagedProposals runs ledger br headSha allowStale newPropIds acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    unfold foldStagedProposals; dsimp only
    have hEval : evaluateSingleProposal runs ledger { br with phase := ph } headSha acc.defs acc.sm1s acc.expSm1s p =
        evaluateSingleProposal runs ledger br headSha acc.defs acc.sm1s acc.expSm1s p := by
      unfold evaluateSingleProposal; rfl
    rw [hEval]
    cases evaluateSingleProposal runs ledger br headSha acc.defs acc.sm1s acc.expSm1s p with
    | ok _ => exact ih _
    | error e =>
      dsimp only
      split
      · cases stagedEvalStaleReason? e with
        | none => rfl
        | some _ => exact ih _
      · rfl

theorem checkStepCommands_phase_irrel
    (br : BranchRunState) (ph : SM2Phase) (st : CheckStep) (headSha : CommitSha) :
    checkStepCommands { br with phase := ph } st headSha = checkStepCommands br st headSha := by
  unfold checkStepCommands; rfl

theorem enterSweepStep_phase_irrel
    (runs : List BranchRunState) (ledger : RepoLedger) (nextSeq : Nat)
    (br : BranchRunState) (ph : SM2Phase) (rem : List CheckStep) (headSha : CommitSha) (nowMs : Nat) :
    enterSweepStep runs ledger nextSeq { br with phase := ph } rem headSha nowMs =
    enterSweepStep runs ledger nextSeq br rem headSha nowMs := by
  unfold enterSweepStep; dsimp only
  cases hSt : nextSweepStep? (normalizeCheckSteps rem) with
  | some st =>
    cases st with
    | rebase =>
      cases br.policy <;> rfl
    | review =>
      dsimp only; rw [checkStepCommands_phase_irrel]
    | document =>
      dsimp only; rw [checkStepCommands_phase_irrel]
    | verify =>
      dsimp only; rw [checkStepCommands_phase_irrel]
    | lint =>
      dsimp only; rw [checkStepCommands_phase_irrel]
  | none =>
    dsimp only
    unfold commitStagedClosures; dsimp only
    cases br.stagedClosures.isEmpty with
    | true => rfl
    | false =>
      have hFold : foldStagedProposals runs ledger { br with phase := ph } headSha true []
          (initStagedFoldAcc ledger { br with phase := ph }) (orderProposalsForEval br.stagedClosures) =
          foldStagedProposals runs ledger br headSha true []
          (initStagedFoldAcc ledger br) (orderProposalsForEval br.stagedClosures) :=
        foldStagedProposals_phase_irrel runs ledger br ph headSha true [] (initStagedFoldAcc ledger br)
          (orderProposalsForEval br.stagedClosures)
      rw [hFold]
      cases foldStagedProposals runs ledger br headSha true []
          (initStagedFoldAcc ledger br) (orderProposalsForEval br.stagedClosures) with
      | error _ => rfl
      | ok acc =>
        dsimp only
        cases (!acc.parkReasons.isEmpty) with
        | true =>
          simp only [↓reduceIte]
          cases NonEmptyList.ofList? ((acc.repairDefectIds.map ParkingReason.missingTwoPartClosure ++ acc.parkReasons).eraseDups ++ collectUnresolvedParkingReasons acc.expSm1s br.defects).eraseDups <;> rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases NonEmptyList.ofList? (acc.repairDefectIds.map ParkingReason.missingTwoPartClosure).eraseDups with
          | some _ => rfl
          | none =>
            dsimp only
            cases acc.firstUnverified? with
            | some _ => rfl
            | none =>
              dsimp only
              cases (!(collectUnresolvedParkingReasons acc.sm1s acc.defs).isEmpty) with
              | true => simp only [↓reduceIte]
              | false => simp only [Bool.false_eq_true, ↓reduceIte]

theorem advanceAfterCleanStep_phase_irrel
    (runs : List BranchRunState) (ledger : RepoLedger) (nextSeq : Nat)
    (br : BranchRunState) (ph : SM2Phase) (cleared : CheckStep)
    (rem : List CheckStep) (headSha : CommitSha) (nowMs : Nat) (lintCov : Bool) :
    advanceAfterCleanStep runs ledger nextSeq { br with phase := ph } cleared rem headSha nowMs lintCov =
    advanceAfterCleanStep runs ledger nextSeq br cleared rem headSha nowMs lintCov := by
  unfold advanceAfterCleanStep; dsimp only
  exact enterSweepStep_phase_irrel runs ledger nextSeq
    { br with sweepsCompleted := br.sweepsCompleted + 1, stepResumeAttempts := 0 } ph _ headSha nowMs

theorem enterSweepStep_upsert_self_eq
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {rem : List CheckStep} {head : CommitSha}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEq : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    enterSweepStep runs ledger nextSeq br rem head nowMs =
    enterSweepStep (upsertBranchRun runs br) ledger nextSeq br rem head nowMs := by
  unfold enterSweepStep; dsimp only
  cases nextSweepStep? (normalizeCheckSteps rem) with
  | some st => cases st <;> rfl
  | none =>
    dsimp only
    rw [commitStagedClosures_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq]

theorem resumeAfterTwoPartUpdate_upsert_self_eq
    {s : KernelState} {ledger : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {headSha : CommitSha} {rem : List CheckStep}
    {pres : List ParkingReason} {enf swept : Bool}
    (hbr0 : br0 ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEq : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    resumeAfterTwoPartUpdate s ledger nextSeq br headSha rem nowMs pres enf swept =
    resumeAfterTwoPartUpdate { s with ledger := ledger, branchRuns := upsertBranchRun s.branchRuns br }
      ledger nextSeq br headSha rem nowMs pres enf swept := by
  unfold resumeAfterTwoPartUpdate
  cases br.stagedClosures.isEmpty with
  | true =>
    dsimp only
    cases NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons ledger.sm1 br.defects).eraseDups with
    | some _ => rfl
    | none => exact enterSweepStep_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq
  | false =>
    dsimp only
    rw [foldStagedProposals_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq]
    cases foldStagedProposals (upsertBranchRun s.branchRuns br) ledger br headSha true [] (initStagedFoldAcc ledger br) (orderProposalsForEval br.stagedClosures) with
    | error _ => rfl
    | ok acc =>
      dsimp only
      cases NonEmptyList.ofList? (pres ++ acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
      | some _ => rfl
      | none =>
        dsimp only
        cases acc.firstUnverified? with
        | some _ => rfl
        | none =>
          dsimp only
          cases (!acc.repairDefectIds.isEmpty) with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, dispatchResumeRepair, upsertBranchRun_idem s.branchRuns br br rfl]
          | false =>
            exact enterSweepStep_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq

theorem lookupLedgerAuthors_eq_empty_of_recorded
    {led : RepoLedger} {extra : List ChangeRecord}
    (hRec : ∀ c ∈ extra, ∃ rec,
      led.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
      ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true)
    (occ : OccurrenceKey) :
    lookupLedgerAuthors led occ extra = lookupLedgerAuthors led occ [] := by
  unfold lookupLedgerAuthors
  simp only [List.filter_nil, List.flatMap_nil, List.append_nil]
  have hSub : ∀ a ∈ (extra.filter fun c => occ.contains c.changeId).flatMap (fun c => c.authorsAndFixers.toList),
      a ∈ (led.changeAuthors.filter fun p => occ.contains p.1).flatMap (fun p => p.2.toList) := by
    intro a ha
    obtain ⟨c, hcF, haC⟩ := List.mem_flatMap.mp ha
    rw [List.mem_filter] at hcF
    obtain ⟨rec, hfind, hmem⟩ := hRec c hcF.1
    refine List.mem_flatMap.mpr ⟨(c.changeId, rec), List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hfind, hcF.2⟩,
      (nel_contains_iff_mem _ _).mp (hmem a haC)⟩
  have hDrop := eraseDups_drop_mid_of_sub
    ((led.changeAuthors.filter fun p => occ.contains p.1).flatMap (fun p => p.2.toList))
    ((extra.filter fun c => occ.contains c.changeId).flatMap (fun c => c.authorsAndFixers.toList))
    [] hSub
  simp only [List.append_nil] at hDrop
  exact hDrop

theorem validateActorsCompat_nil_ok (s : KernelState) (cids : List ChangeId) :
    validateActorsCompatibleWithExistingCertifiers s cids [] none = .ok () := by
  have hNoConf : ∀ (rec : PersistedAuthorityRecord) (fe : Bool),
      checkCertifierAgainstActors [] rec fe = .ok () := fun _ _ => rfl
  have hDefOne : ∀ (occHits : OccurrenceKey → Bool) (d : ChangeDefect),
      checkDefectCertifiersCompatibility occHits [] d = .ok () := by
    intro occHits d
    unfold checkDefectCertifiersCompatibility
    have hSys : (if (!occHits d.attributedChanges) = true then Except.ok () else
        match d.systemicClosure with
        | some (.eliminatedUpstream _ _ certifiedBy _) => checkCertifierAgainstActors [] certifiedBy true
        | some (.deferredWithinBounds _ _ certifiedBy) => checkCertifierAgainstActors [] certifiedBy false
        | some (.ownerAcceptedRisk _ acceptedBy _) => checkCertifierAgainstActors [] acceptedBy false
        | none => .ok ()) = .ok () := by
      split
      · rfl
      · cases d.systemicClosure with
        | none => rfl
        | some sc => cases sc <;> exact hNoConf _ _
    cases d.instanceClosure with
    | none => exact hSys
    | some ic =>
      cases ic with
      | fixedBeforeLanding => exact hSys
      | scopedShippedException _ approvedBy _ attrChanges =>
        dsimp only
        by_cases hHit : (occHits d.attributedChanges || occHits attrChanges) = true
        · simp only [hHit, ↓reduceIte, hNoConf approvedBy false]; exact hSys
        · simp only [hHit]; exact hSys
  have hDefOk : ∀ occHits ds, allExcept (checkDefectCertifiersCompatibility occHits []) ds = .ok () := by
    intro occHits ds
    exact (allExcept_ok_iff _ _).mpr (fun d _ => hDefOne occHits d)
  have hPropOk : ∀ occHits actDefs srcSeen br ps,
      checkProposalListCertifiersCompatibility occHits actDefs srcSeen [] br ps = .ok () := by
    intro occHits actDefs srcSeen br ps
    unfold checkProposalListCertifiersCompatibility
    apply (allExcept_ok_iff _ _).mpr
    intro p _
    cases br.defects.find? (fun d => d.defectId == p.defectId) with
    | none => rfl
    | some d =>
      cases p.systemicAction <;> dsimp only <;> split <;> rfl
  have hIfNil : ∀ (b : Bool) (rec : PersistedAuthorityRecord) (fe : Bool),
      (if b then checkCertifierAgainstActors [] rec fe else .ok ()) = .ok () := by
    intro b rec fe; cases b <;> rfl
  have hBrOk : ∀ occHits actDefs srcSeen runs,
      allExcept (checkBranchRunCertifiersCompatibility occHits actDefs srcSeen []) runs = .ok () := by
    intro occHits actDefs srcSeen runs
    apply (allExcept_ok_iff _ _).mpr
    intro b _
    unfold checkBranchRunCertifiersCompatibility
    rw [hPropOk]
    cases b.phase with
    | awaitingEffect _ tgt =>
      cases tgt with
      | afterVerifyUpstreamCommit _ _ _ _ _ _ _ => exact hIfNil _ _ _
      | _ => rfl
    | _ => rfl
  have hSm1Ok : ∀ occHits allDefs actDefs sm1s,
      allExcept (checkSM1CertifiersCompatibility occHits allDefs actDefs []) sm1s = .ok () := by
    intro occHits allDefs actDefs sm1s
    apply (allExcept_ok_iff _ _).mpr
    intro r _
    unfold checkSM1CertifiersCompatibility
    cases r.state with
    | defectDetected | eliminationFalsified _ _ | deferredExpired _ _ =>
      dsimp only; cases r.watermark with | none => rfl | some wm => exact hIfNil _ _ _
    | deferredActive _ _ _ | eliminatedUpstream _ _ _ | ownerAcceptedRisk _ _ =>
      dsimp only; rw [hIfNil]; cases r.watermark with | none => rfl | some wm => exact hIfNil _ _ _
    | reopenedByOwner _ _ _ =>
      dsimp only; rw [hIfNil]; dsimp only; rw [hIfNil]
      cases r.watermark with | none => rfl | some wm => exact hIfNil _ _ _
  unfold validateActorsCompatibleWithExistingCertifiers
  dsimp only
  rw [hDefOk, hBrOk, hSm1Ok]

theorem coreInv_of_recordFixerOnRun_alreadyRecorded
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {fixer : ActorId}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hRec : isActorRecordedOnAllChanges br fixer = true) :
    let (led', br') := recordFixerOnRun s.ledger br fixer
    CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } := by
  unfold recordFixerOnRun
  have hspec := recordFixerOnChanges_spec (ledger := s.ledger) (fixer := fixer) (cs := br.changes) hInv.changeAuthorKeysNodup
  obtain ⟨f1, f2, f3, f4, f5, f6, hnd', hlen', hids', hcs', _, hmono', hbound', hcb'⟩ := hspec
  have hbrOld := hInv.branchRunsValid br hbr
  have hAllRec : ∀ c ∈ br.changes, fixer ∈ c.authorsAndFixers.toList := by
    intro c hc
    unfold isActorRecordedOnAllChanges at hRec
    exact (nel_contains_iff_mem _ _).mp (List.all_eq_true.mp hRec c hc)
  refine coreInv_of_changeAuthors_extend_br (targetCids := br.changes.map (·.changeId)) (candActors := [])
    hInv hbr f1 f2 f3 f4 f5 f6 hnd' ?_ hids' ?_ hmono' ?_ ?_ (validateActorsCompat_nil_ok s (br.changes.map (·.changeId)))
  · intro hnil; apply hbrOld.1; rw [hnil] at hlen'; exact List.eq_nil_of_length_eq_zero hlen'.symm
  · intro c' hc'
    obtain ⟨hrep, rec, hf, hmem⟩ := hcs' c' hc'
    obtain ⟨c0, hc0, hc0r⟩ := List.mem_map.mp hrep
    exact ⟨hc0r ▸ (hbrOld.2.2.2.1 c0 (List.mem_append_left _ hc0)).1, rec, hf, hmem⟩
  · intro c0 r1 a0 hm1 ha1
    rcases hbound' c0 r1 a0 hm1 ha1 with hOld | ⟨hInCid, rfl | ⟨c, hc, hcEq, haC⟩⟩
    · exact .inl hOld
    · obtain ⟨c, hc, hcEq⟩ := List.mem_map.mp hInCid
      obtain ⟨_, rec0, hf0, hmem0⟩ := hbrOld.2.2.2.1 c (List.mem_append_left _ hc)
      rw [hcEq] at hf0
      exact .inl ⟨rec0, List.mem_of_find?_eq_some hf0, (nel_contains_iff_mem _ _).mp (hmem0 a0 (hAllRec c hc))⟩
    · obtain ⟨_, rec0, hf0, hmem0⟩ := hbrOld.2.2.2.1 c (List.mem_append_left _ hc)
      rw [hcEq] at hf0
      exact .inl ⟨rec0, List.mem_of_find?_eq_some hf0, (nel_contains_iff_mem _ _).mp (hmem0 a0 haC)⟩
  · intro c' hc' a0 ha0
    rcases hcb' c' hc' a0 ha0 with hOldL | ⟨c1, hc1, hc1Eq, ha1⟩ | ⟨hInCid, rfl⟩
    · exact .inr (.inl hOldL)
    · exact .inl ⟨c1, List.mem_append_left _ hc1, hc1Eq, ha1⟩
    · obtain ⟨c, hc, hcEq⟩ := List.mem_map.mp hInCid
      exact .inl ⟨c, List.mem_append_left _ hc, hcEq, hAllRec c hc⟩

theorem recordFixerOnChanges_preserves_all_recorded
    {led : RepoLedger} {a x : ActorId} {cs : List ChangeRecord}
    (hNd : (led.changeAuthors.map (·.1)).Nodup)
    (hAll : cs.all (fun c => c.authorsAndFixers.contains x) = true) :
    (recordFixerOnChanges led a cs).2.all (fun c => c.authorsAndFixers.contains x) = true := by
  induction cs generalizing led with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    unfold recordFixerOnChanges
    dsimp only
    rw [List.all_cons, Bool.and_eq_true]
    have hs := recordChangeAuthorsInLedger_spec (ledger := led) (cid := c.changeId)
      (actors := mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton a)) hNd
    refine ⟨?_, ih hs.1 hAll.2⟩
    have hxIn : x ∈ (mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton a)).toList :=
      (mem_mergeNonEmptyActors_iff _ _ x).mpr (.inl ((nel_contains_iff_mem _ _).mp hAll.1))
    exact (nel_contains_iff_mem _ _).mpr (hs.2.2.1 x hxIn)

theorem fold_recordFixerOnRun_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {led : RepoLedger} {xs : List ActorId}
    (hInv : CoreInv ownership { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br })
    (hCompat : ∀ a ∈ xs, isActorRecordedOnAllChanges br a = true ∨
      validateActorsCompatibleWithExistingCertifiers
        { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
        (br.changes.map (·.changeId)) [a] none = .ok ()) :
    let (led', br') := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)
    CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    led'.repo = led.repo ∧ led'.ownership = led.ownership ∧ led'.sm1 = led.sm1 ∧
    led'.ejectedDefects = led.ejectedDefects ∧
    br'.branch.branch = br.branch.branch ∧ br'.runId = br.runId ∧ br'.phase = br.phase ∧
    br'.defects = br.defects ∧ br'.policy = br.policy ∧ br'.stagedClosures = br.stagedClosures ∧
    br'.submittedHead = br.submittedHead ∧ br'.custody = br.custody ∧
    br'.verifiedUpstreamCommits = br.verifiedUpstreamCommits ∧
    br'.ejectedChanges = br.ejectedChanges ∧
    br'.changes.map (·.changeId) = br.changes.map (·.changeId) ∧
    (∀ c0 r0, led.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, led'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList) ∧
    (∀ a ∈ xs, ∀ c ∈ br'.changes,
      c.authorsAndFixers.contains a = true ∧
      ∃ rec, led'.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
        rec.contains a = true) ∧
    (∀ a, isActorRecordedOnAllChanges br a = true → isActorRecordedOnAllChanges br' a = true) := by
  induction xs generalizing led br with
  | nil =>
    dsimp only [List.foldl]
    exact ⟨hInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun _ r0 hf => ⟨r0, hf, fun _ h => h⟩), (fun _ h => by cases h), (fun _ h => h)⟩
  | cons a rest ih =>
    dsimp only [List.foldl]
    let sCur : KernelState := { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
    have hBrCur : br ∈ sCur.branchRuns := self_mem_upsertBranchRun s.branchRuns br
    have hSpec := recordFixerOnChanges_spec (ledger := led) (fixer := a) (cs := br.changes) hInv.changeAuthorKeysNodup
    obtain ⟨f1, f2, f3, f4, _, _, _, _, hids1, _, hHasA, hmono1, _, _⟩ := hSpec
    let stepPair := recordFixerOnRun led br a
    have hCore1Raw : CoreInv ownership { sCur with ledger := stepPair.1, branchRuns := upsertBranchRun sCur.branchRuns stepPair.2 } := by
      rcases hCompat a List.mem_cons_self with hRec | hVal
      · exact coreInv_of_recordFixerOnRun_alreadyRecorded hInv hBrCur hRec
      · exact coreInv_of_recordFixerOnRun hInv hBrCur hVal
    have hUp1 : upsertBranchRun sCur.branchRuns stepPair.2 = upsertBranchRun s.branchRuns stepPair.2 :=
      upsertBranchRun_idem s.branchRuns br stepPair.2 rfl
    have hCore1 : CoreInv ownership { s with ledger := stepPair.1, branchRuns := upsertBranchRun s.branchRuns stepPair.2 } := by
      dsimp only [sCur] at hCore1Raw
      rw [hUp1] at hCore1Raw
      exact hCore1Raw
    have hRecMono1 : ∀ x, isActorRecordedOnAllChanges br x = true → isActorRecordedOnAllChanges stepPair.2 x = true := by
      intro x hx
      exact recordFixerOnChanges_preserves_all_recorded hInv.changeAuthorKeysNodup hx
    have hRecA1 : isActorRecordedOnAllChanges stepPair.2 a = true := by
      unfold isActorRecordedOnAllChanges
      rw [List.all_eq_true]
      intro c' hc'
      exact hHasA c' hc'
    have hCompatRest : ∀ x ∈ rest, isActorRecordedOnAllChanges stepPair.2 x = true ∨
        validateActorsCompatibleWithExistingCertifiers
          { s with ledger := stepPair.1, branchRuns := upsertBranchRun s.branchRuns stepPair.2 }
          (stepPair.2.changes.map (·.changeId)) [x] none = .ok () := by
      intro x hx
      rcases hCompat x (List.mem_cons_of_mem _ hx) with hRec | hVal
      · exact .inl (hRecMono1 x hRec)
      · right
        have hValLed : validateActorsCompatibleWithExistingCertifiers
            { sCur with ledger := stepPair.1 } (br.changes.map (·.changeId)) [x] none = .ok () := by
          rw [validateActorsCompat_ledger_irrel f3 f4]; exact hVal
        have hValBr : validateActorsCompatibleWithExistingCertifiers
            { sCur with ledger := stepPair.1, branchRuns := upsertBranchRun sCur.branchRuns stepPair.2 }
            (br.changes.map (·.changeId)) [x] none = .ok () :=
          validateActorsCompat_replace_br_same_staged (s := { sCur with ledger := stepPair.1 })
            hBrCur hInv.branchNamesNodup rfl rfl rfl rfl rfl hValLed
        dsimp only [sCur] at hValBr
        rw [hUp1] at hValBr
        have hIdsStep : stepPair.2.changes.map (·.changeId) = br.changes.map (·.changeId) := hids1
        rw [hIdsStep]
        exact hValBr
    obtain ⟨hCoreF, g1, g2, g3, g4, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hmonoF, hxsF, hRecF⟩ :=
      ih hCore1 hCompatRest
    refine ⟨hCoreF, g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4,
      hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11.trans hids1, ?_, ?_, fun x hx => hRecF x (hRecMono1 x hx)⟩
    · intro c0 r0 hf0
      obtain ⟨r1, hf1, hm1⟩ := hmono1 c0 r0 hf0
      obtain ⟨r2, hf2, hm2⟩ := hmonoF c0 r1 hf1
      exact ⟨r2, hf2, fun y hy => hm2 y (hm1 y hy)⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxRest
      · intro c hc
        have hAllA : isActorRecordedOnAllChanges (rest.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) stepPair).2 x = true :=
          hRecF x hRecA1
        have hcHas : c.authorsAndFixers.contains x = true := List.all_eq_true.mp hAllA c hc
        have hBrFIn := self_mem_upsertBranchRun s.branchRuns (rest.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) stepPair).2
        obtain ⟨_, rec, hfind, hmem⟩ := (hCoreF.branchRunsValid _ hBrFIn).2.2.2.1 c (List.mem_append_left _ hc)
        exact ⟨hcHas, rec, hfind, hmem x ((nel_contains_iff_mem _ _).mp hcHas)⟩
      · exact hxsF x hxRest

theorem vsa_owner_reqOwner_irrel
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {req1 req2 : Bool} {authors : List ActorId} {forElim : Bool} {ctx : String}
    (hOwn : rec.wasOwnerAuthority = true)
    (hok : validateSnapshotAuthority ownership rec req1 authors forElim ctx = .ok ()) :
    validateSnapshotAuthority ownership rec req2 authors forElim ctx = .ok () := by
  unfold validateSnapshotAuthority at hok ⊢
  cases hrep : (rec.repo != ownership.repo) with
  | true => simp only [hrep, ↓reduceIte] at hok; cases hok
  | false =>
    simp only [hrep, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hp : rec.principal <;> cases ho : rec.origin <;>
      simp only [hp, ho, hOwn] at hok ⊢ <;> exact hok

theorem coreInv_of_ledger_passedChangeSets
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    (hInv : CoreInv ownership s)
    (f1 : led'.repo = s.ledger.repo) (f2 : led'.ownership = s.ledger.ownership)
    (f3 : led'.sm1 = s.ledger.sm1) (f4 : led'.changeAuthors = s.ledger.changeAuthors)
    (f5 : led'.ejectedDefects = s.ledger.ejectedDefects) (f6 : led'.gateEscapes = s.ledger.gateEscapes)
    (hSub : ∀ cs, s.ledger.passedChangeSets.contains cs = true → led'.passedChangeSets.contains cs = true) :
    CoreInv ownership { s with ledger := led' } := by
  have hLla : ∀ occ extra, lookupLedgerAuthors led' occ extra = lookupLedgerAuthors s.ledger occ extra := by
    intro occ extra; unfold lookupLedgerAuthors; rw [f4]
  have hAct : ∀ src, activeAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := led' }) led' src =
      activeAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src; unfold activeAuthorsForSourceInSnapshot takeSnapshot; dsimp only; rw [f5]
    congr 1; congr 1
    · congr 1; funext br; congr 1; funext d; exact hLla _ _
    · congr 1; funext d; exact hLla _ _
  have hElim : ∀ src sm1?, eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := led' }) led' src sm1? =
      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
    intro src sm1?; unfold eliminationAuthorsForSourceInSnapshot; rw [hAct]
    cases sm1? with
    | none => rfl
    | some r => dsimp only; congr 1; congr 1; congr 1; funext occ; exact hLla _ _
  have hElimDef : ∀ src, eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := led' }) led' src =
      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src
    have : led'.sm1.find? (fun r => r.source == src) = s.ledger.sm1.find? (fun r => r.source == src) := by rw [f3]
    unfold eliminationAuthorsForSourceInSnapshot; rw [this]; exact hElim src _
  have hDefA : ∀ src pred, defectsAuthorsForSource (takeSnapshot { s with ledger := led' }) led' src pred =
      defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
    intro src pred; unfold defectsAuthorsForSource takeSnapshot; dsimp only; rw [f5]
    congr 1; congr 1
    · congr 1; funext d; exact hLla _ _
    · congr 1; funext br; congr 1; funext d; exact hLla _ _
  have hDefV : ∀ extra d, defectValid s.ledger extra d → defectValid led' extra d := by
    intro extra d ⟨hd1, hd2, hd3, hd4, hd5⟩
    refine ⟨by rw [f1]; exact hd1, by rw [f3]; exact hd2, by unfold occInLedger; rw [f4]; exact hd3, ?_, ?_⟩
    · intro r app rat attr hic
      obtain ⟨ha, hb, hc, hd⟩ := hd4 r app rat attr hic
      exact ⟨by rw [f1]; exact ha, hb, by unfold occInLedger; rw [f4]; exact hc, by rw [f2, hLla, hLla]; exact hd⟩
    · intro sc hsc
      obtain ⟨ha, hb, hc⟩ := hd5 sc hsc
      refine ⟨ha, fun sm1Rec hfind => by rw [f3] at hfind; exact hb sm1Rec hfind, ?_⟩
      cases sc <;> rw [f2, hLla] <;> exact hc
  exact
    { repoEq := f1.trans hInv.repoEq
      ownershipEq := f2.trans hInv.ownershipEq
      branchNamesNodup := hInv.branchNamesNodup
      runIdsNodup := hInv.runIdsNodup
      nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
      changeAuthorKeysNodup := by rw [f4]; exact hInv.changeAuthorKeysNodup
      sm1SourcesNodup := by rw [f3]; exact hInv.sm1SourcesNodup
      defectIdsNodup := by rw [f5]; exact hInv.defectIdsNodup
      sm1Valid := by
        intro r hr; rw [f3] at hr
        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
        refine ⟨by rw [f1]; exact r1, fun occ hocc => by unfold occInLedger; rw [f4]; exact r2 occ hocc, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ trig =>
            rw [hst] at r3
            exact triggerOccInLedger_mono (fun cid hc => by rw [f4]; exact hc) r3
          | eliminationFalsified _ _ => rw [hst] at r3; unfold occInLedger; rw [f4]; exact r3
          | eliminatedUpstream _ _ _ => rw [hst] at r3; dsimp only; rw [f2, hElim]; exact r3
          | deferredActive _ _ _ =>
            rw [hst] at r3
            exact ⟨r3.1, r3.2.1, r3.2.2.1, by dsimp only; rw [f2, hElim]; exact r3.2.2.2⟩
          | ownerAcceptedRisk _ _ => rw [hst] at r3; dsimp only; rw [f2, hElim, hDefA]; exact r3
          | reopenedByOwner _ _ _ => rw [hst] at r3; dsimp only; rw [f2, hElim, hDefA, hDefA]; exact r3
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          exact ⟨w1, w2, by dsimp only; rw [f2, hElim, hDefA]; exact w3⟩
      ejectedDefectsValid := fun d hd => by rw [f5] at hd; exact hDefV [] d (hInv.ejectedDefectsValid d hd)
      branchRunsValid := by
        intro b hb
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hb
        refine ⟨b1, fun cid hc => by rw [f4]; exact b2 cid hc,
          fun pol hp => by rw [f1]; exact b3 pol hp,
          fun c hc => by rw [f1, f4]; exact b4 c hc,
          fun d hd => ⟨(b5 d hd).1, hDefV _ d (b5 d hd).2⟩,
          fun k hk => by rw [f1]; exact b6 k hk, ?_, ?_, b9, ?_, b11⟩
        · intro p tgt hph
          obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
          exact ⟨by rw [f1]; exact p1, p2, fun src forms ls cert ca hs rem ht => by
            dsimp only; rw [f2, hElimDef]; exact p3 src forms ls cert ca hs rem ht⟩
        · intro hne
          obtain ⟨s1, s2, s3⟩ := b8 hne
          refine ⟨s1, s2, fun p hp => ?_⟩
          obtain ⟨d, hfd, hauth⟩ := s3 p hp
          refine ⟨d, hfd, ?_⟩
          have hStgEq : stagedProposalAuthors { s with ledger := led' } b d p =
              stagedProposalAuthors s b d p := by
            unfold stagedProposalAuthors; simp only [hElimDef, hLla]
          rw [f2, hStgEq]; exact hauth
        · intro hreq
          obtain ⟨sn, ha⟩ := b10 hreq
          exact ⟨sn, fun d hd => ⟨(ha d hd).1, by rw [f3]; exact (ha d hd).2⟩⟩
      escapesValid := fun esc hesc => by
        rw [f6] at hesc
        obtain ⟨e1, e2, e3⟩ := hInv.escapesValid esc hesc
        exact ⟨by rw [f1]; exact e1, by rw [f1]; exact e2, hSub _ e3⟩
      pendingAgentSafe := hInv.pendingAgentSafe
      prePushSafe := by rw [f1]; exact hInv.prePushSafe
      recheckWF := hInv.recheckWF
      defectChangesInSeen := by
        intro d hd; rw [f5] at hd
        obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
        exact ⟨r, by rw [f3]; exact hr, hsr, hcov⟩
      sm1SeenNodup := by intro r hr; rw [f3] at hr; exact hInv.sm1SeenNodup r hr
      branchChangesNodup := hInv.branchChangesNodup
      settledSeqLe := hInv.settledSeqLe
      pendingMetaValid := by
        intro b hb p tgt hph
        obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
        refine ⟨pm1, pm2, ?_, pm4, fun src forms ls cert ca hs rem ht =>
          ⟨by rw [f1]; exact (pm5 src forms ls cert ca hs rem ht).1,
           by rw [f3]; exact (pm5 src forms ls cert ca hs rem ht).2⟩⟩
        generalize p.command = cmd at pm3 ⊢
        cases cmd <;> simp only [validatePendingEffectCommand, f1] at pm3 ⊢ <;> exact pm3
      custodyValid := hInv.custodyValid
      escapesOccInLedger := by
        intro esc hesc; rw [f6] at hesc
        unfold occInLedger; intro cid hcid; rw [f4]
        exact hInv.escapesOccInLedger esc hesc cid hcid }

theorem settledEffects_append_valid
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {target : EffectResumeTarget} {key : IdempotencyKey}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending target)
    (hKeyEq : pending.idempotencyKey = key) :
    (∀ k ∈ br.settledEffects ++ [key], k.repo = s.ledger.repo ∧ k.runId = br.runId) ∧
    (∀ k ∈ br.settledEffects ++ [key], k.seqNo ≤ s.seqNo) := by
  have hBrVal := hInv.branchRunsValid br hbr
  have hp := hBrVal.2.2.2.2.2.2.1 pending target hPh
  have hpm := hInv.pendingMetaValid br hbr pending target hPh
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.mp hk with hOld | hNew
    · exact hBrVal.2.2.2.2.2.1 k hOld
    · rcases List.mem_cons.mp hNew with rfl | h
      · rw [← hKeyEq]; exact ⟨hp.1, hp.2.1⟩
      · cases h
  · rcases List.mem_append.mp hk with hOld | hNew
    · exact hInv.settledSeqLe br hbr k hOld
    · rcases List.mem_cons.mp hNew with rfl | h
      · rw [← hKeyEq]; exact hpm.1
      · cases h

theorem brClean_coreInv
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {target : EffectResumeTarget} {key : IdempotencyKey}
    {nowMs : Nat}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending target)
    (hKeyEq : pending.idempotencyKey = key) :
    let brClean : BranchRunState :=
      { br with
        settledEffects := br.settledEffects ++ [key]
        reconcileAttempts := 0
        lastActivityAtMs := nowMs
        phase := .sweeping .review [] br.submittedHead }
    CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brClean } := by
  intro brClean
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  exact coreInv_of_meta_update hInv hbr (br' := brClean) rfl rfl rfl rfl rfl rfl
    (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
    (fun _ _ h => by cases h)
    (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
    hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
    ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
    ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)

theorem scheduleCleanupOrParkForSafety_ne_idempotentNoOp
    {P : Prop} {s s0 : KernelState} {nowMs nextSeq : Nat}
    {br : BranchRunState} {headSha : CommitSha} {termOutcome : TerminalOutcomeKind}
    {resetRound : Bool}
    (h : scheduleCleanupOrParkForSafety s nowMs nextSeq br headSha termOutcome resetRound = .ok (.idempotentNoOp s0)) : P := by
  unfold scheduleCleanupOrParkForSafety at h
  cases hC : br.custody with
  | none => rw [hC] at h; cases h
  | some c =>
    rw [hC] at h
    cases c with
    | userOwned _ | custodyReturned _ _ => cases h
    | pipelineOwned wtId _ curHead cl =>
      dsimp only at h
      cases hW : validateWorktreeId wtId with
      | error _ => rw [hW] at h; cases h
      | ok cleanWtId =>
        rw [hW] at h; dsimp only at h
        split at h <;> exact not_idempotentNoOp_of_eq_finalize h
    | pushInProgress wtId curHead _ _ | strandedRecoverable wtId curHead _ _ =>
      dsimp only at h
      cases hW : validateWorktreeId wtId with
      | error _ => rw [hW] at h; cases h
      | ok cleanWtId =>
        rw [hW] at h; dsimp only at h
        split at h <;> exact not_idempotentNoOp_of_eq_finalize h

theorem scheduleCleanupOrParkForSafety_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br br0 : BranchRunState}
    {headSha : CommitSha} {termOutcome : TerminalOutcomeKind}
    {nowMs : Nat} {resetRound : Bool} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hbb : br0.branch.branch = br.branch.branch) (hrid : br0.runId = br.runId)
    (hch : br0.changes = br.changes) (hej : br0.ejectedChanges = br.ejectedChanges)
    (hsw : br0.sweptChanges = br.sweptChanges) (hdef : br0.defects = br.defects)
    (hnt : br.phase.isTerminal = false)
    (hpol : ∀ pol, br0.policy = some pol →
      pol.repo = s.ledger.repo ∧ pol.trustedDefaultBranch = br0.branch.defaultBranch)
    (hset : ∀ k ∈ br0.settledEffects, k.repo = s.ledger.repo ∧ k.runId = br0.runId)
    (hsetLe : ∀ k ∈ br0.settledEffects, k.seqNo ≤ s.seqNo)
    (hStgNil : br0.stagedClosures = [])
    (hov : br0.passedWithOverride = hasBranchRunOverride br0)
    (hClosed : ∀ d ∈ br0.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true)
    (hTermCons : match termOutcome with
      | .cleanPass _ _ => br0.defects = [] ∧ hasBranchRunOverride br0 = false
      | .passedWithClosure _ _ pOv => (br0.defects ≠ [] ∨ hasBranchRunOverride br0 = true) ∧ pOv = hasBranchRunOverride br0
      | .aborted _ _ => True)
    (hcust : validateSnapshotCustody br0.custody = .ok ())
    (hStep : scheduleCleanupOrParkForSafety s nowMs (s.seqNo + 1) br0 headSha termOutcome resetRound = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  have hParkCase : ∀ (reason : ParkingReason),
      let brNew : BranchRunState :=
        { br0 with
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeCleanup termOutcome)
          ciPollAttempts := 0
          reconcileAttempts := 0
          stepStartedAtMs := nowMs }
      StepPost ownership s
        { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
          branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [] := by
    intro reason brNew
    have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
        hbb hrid hch hej hsw hdef (fun _ => hnt) hpol hset
        (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne) hov
        (fun _ => ⟨hStgNil, hClosed⟩)
        ⟨(fun _ _ _ h => by cases h), by dsimp only [brNew]; cases termOutcome <;> exact hTermCons⟩
        (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (fun k hk => Nat.le_trans (hsetLe k hk) (Nat.le_succ s.seqNo))
        (fun _ _ h => by cases h) hcust
    exact stepPost_finalize_seq (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  have hCleanCase : ∀ (cleanWtId : String),
      let pend := mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree
        (.cleanupWorktree br0.runId cleanWtId)
      let brNew : BranchRunState :=
        { br0 with
          phase := .awaitingEffect pend (.afterCleanup termOutcome)
          ciPollAttempts := 0
          reconcileAttempts := 0
          stepStartedAtMs := nowMs
          roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs }
      StepPost ownership s
        { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
          branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [pend.command] := by
    intro cleanWtId pend brNew
    have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
        hbb hrid hch hej hsw hdef (fun _ => hnt) hpol hset
        (fun p tgt hph => by
          injection hph with hpEq htEq; subst hpEq; subst htEq
          exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
        (fun hne => absurd hStgNil hne) hov
        (fun _ => ⟨hStgNil, hClosed⟩)
        ⟨(fun _ _ _ h => by cases h), by dsimp only [brNew]; cases termOutcome <;> exact hTermCons⟩
        (fun p tgt hph => by
          injection hph with hpEq _; subst hpEq
          exact ⟨(fun _ hcmd => by dsimp only [pend, mkPendingEffectAtSeq] at hcmd; cases hcmd),
            (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
            (fun _ _ hcmd => by dsimp only [pend, mkPendingEffectAtSeq] at hcmd; cases hcmd)⟩)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (fun k hk => Nat.le_trans (hsetLe k hk) (Nat.le_succ s.seqNo))
        (fun p tgt hph => by
          injection hph with hpEq htEq; subst hpEq; subst htEq
          exact ⟨Nat.le_refl _, not_mem_settled_of_gt hsetLe (Nat.lt_succ_self s.seqNo),
            by simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brNew], rfl,
            fun _ _ _ _ _ _ _ h => by cases h⟩)
        hcust
    have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
      { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
      (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
    exact stepPost_finalize_seq (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
  unfold scheduleCleanupOrParkForSafety at hStep
  cases hC : br0.custody with
  | none => rw [hC] at hStep; cases hStep
  | some c =>
    rw [hC] at hStep
    cases c with
    | userOwned _ | custodyReturned _ _ => cases hStep
    | pipelineOwned wtId sub curHead cl =>
      dsimp only at hStep
      cases hW : validateWorktreeId wtId with
      | error _ => rw [hW] at hStep; cases hStep
      | ok cleanWtId =>
        rw [hW] at hStep; dsimp only at hStep
        cases hBad : (cl != .clean || curHead != headSha) with
        | true =>
          simp only [hBad, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          let rsn := ParkingReason.pushSafetyBlocked
            s!"refusing automatic worktree cleanup on unsafe worktree state (clean={cl == .clean}, headMatch={curHead == headSha})"
          have hFin := hParkCase rsn
          have hBrEq : ({ br0 with
                custody := some (.pipelineOwned wtId sub curHead cl)
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin
        | false =>
          simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          have hFin := hCleanCase cleanWtId
          have hBrEq : ({ br0 with
                custody := some (.pipelineOwned wtId sub curHead cl)
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin
    | pushInProgress wtId curHead a b =>
      dsimp only at hStep
      cases hW : validateWorktreeId wtId with
      | error _ => rw [hW] at hStep; cases hStep
      | ok cleanWtId =>
        rw [hW] at hStep; dsimp only at hStep
        cases hBad : (curHead != headSha) with
        | true =>
          simp only [hBad, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          let rsn := ParkingReason.pushSafetyBlocked
            s!"refusing automatic worktree cleanup on head-mismatched worktree state (expected={headSha.value}, observed={curHead.value})"
          have hFin := hParkCase rsn
          have hBrEq : ({ br0 with
                custody := some (.pushInProgress wtId curHead a b)
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin
        | false =>
          simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          have hFin := hCleanCase cleanWtId
          have hBrEq : ({ br0 with
                custody := some (.pushInProgress wtId curHead a b)
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin
    | strandedRecoverable wtId curHead a b =>
      dsimp only at hStep
      cases hW : validateWorktreeId wtId with
      | error _ => rw [hW] at hStep; cases hStep
      | ok cleanWtId =>
        rw [hW] at hStep; dsimp only at hStep
        cases hBad : (curHead != headSha) with
        | true =>
          simp only [hBad, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          let rsn := ParkingReason.pushSafetyBlocked
            s!"refusing automatic worktree cleanup on head-mismatched worktree state (expected={headSha.value}, observed={curHead.value})"
          have hFin := hParkCase rsn
          have hBrEq : ({ br0 with
                custody := some (.strandedRecoverable wtId curHead a b)
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .parkedForOwner (NonEmptyList.singleton rsn) (.resumeCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin
        | false =>
          simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC'; subst hS; subst hC'
          have hFin := hCleanCase cleanWtId
          have hBrEq : ({ br0 with
                custody := some (.strandedRecoverable wtId curHead a b)
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } : BranchRunState) =
              { br0 with
                phase := .awaitingEffect (mkPendingEffectAtSeq s.ledger.repo br0.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br0.runId cleanWtId)) (.afterCleanup termOutcome)
                ciPollAttempts := 0
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := if resetRound then nowMs else br0.roundStartedAtMs
                lastActivityAtMs := nowMs } := by
            cases br0; dsimp only at hC ⊢; rw [hC]
          rw [hBrEq]; exact hFin

theorem applyPolicyLoaded_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey} {pol : TrustedPolicySnapshot}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending .afterPolicyLoad)
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyPolicyLoaded s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      pol = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hStgNil : br.stagedClosures = [] := by
    cases hs : br.stagedClosures with
    | nil => rfl
    | cons _ _ =>
      have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1
      rw [hPh] at hAl; cases hAl
  unfold applyPolicyLoaded at hStep
  cases hR : (pol.repo != s.ledger.repo) with
  | true => simp only [hR, ↓reduceIte] at hStep; cases hStep
  | false =>
    simp only [hR, Bool.false_eq_true, ↓reduceIte] at hStep
    cases hB : (pol.trustedDefaultBranch != br.branch.defaultBranch) with
    | true => simp only [hB, ↓reduceIte] at hStep; cases hStep
    | false =>
      simp only [hB, Bool.false_eq_true, ↓reduceIte] at hStep
      injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      have hRepoEq : pol.repo = s.ledger.repo := by simpa [bne_iff_ne] using hR
      have hBrEq : pol.trustedDefaultBranch = brSettled.branch.defaultBranch := by simpa [bne_iff_ne] using hB
      let brPol := { brSettled with policy := some pol }
      let cmd := EffectCommand.prepareWorktree brPol.runId s.ledger.repo brPol.branch brPol.submittedHead
      let nextPend := mkPendingEffectAtSeq s.ledger.repo brPol.runId (s.seqNo + 1) .prepareWorktree cmd
      let brNew : BranchRunState :=
        { brPol with
          phase := .awaitingEffect nextPend .afterWorktreePrepare
          stepStartedAtMs := nowMs }
      have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
          rfl rfl rfl rfl rfl rfl
          (fun _ => by rw [hPh]; rfl)
          (fun p hp => by injection hp with hpEq; subst hpEq; exact ⟨hRepoEq, hBrEq⟩)
          hSetV
          (fun p tgt hph => by
            injection hph with hpEq htEq; subst hpEq; subst htEq
            exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
          (fun hne => absurd hStgNil hne)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩
          (fun p tgt hph => by
            injection hph with hpEq _; subst hpEq
            exact ⟨(fun _ hcmd => by dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd),
              (fun _ hm => by simp [nextPend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm),
              (fun _ _ hcmd => by dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd)⟩)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          (fun k hk => Nat.le_trans (hSetLe k hk) (Nat.le_succ s.seqNo))
          (fun p tgt hph => by
            injection hph with hpEq htEq; subst hpEq; subst htEq
            exact ⟨Nat.le_refl _, not_mem_settled_of_gt hSetLe (Nat.lt_succ_self s.seqNo),
              by simp [nextPend, mkPendingEffectAtSeq, cmd, validatePendingEffectCommand, brNew, brPol], rfl,
              fun _ _ _ _ _ _ _ h => by cases h⟩)
          (hInv.custodyValid br hbr)
      have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
        { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } nextPend.command
        (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
      exact stepPost_finalize_seq (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem applyWorktreePrepared_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {wtId : String} {headSha : CommitSha} {cleanliness : WorktreeCleanliness}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending .afterWorktreePrepare)
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyWorktreePrepared s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      wtId headSha cleanliness = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hStgNil : br.stagedClosures = [] := by
    cases hs : br.stagedClosures with
    | nil => rfl
    | cons _ _ =>
      have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1
      rw [hPh] at hAl; cases hAl
  unfold applyWorktreePrepared at hStep
  cases hW : validateWorktreeId wtId with
  | error _ => rw [hW] at hStep; cases hStep
  | ok cleanWtId =>
    rw [hW] at hStep; dsimp only at hStep
    have hWtV := validateWorktreeId_valid hW
    cases hH : (headSha != br.submittedHead) with
    | true => simp only [hH, ↓reduceIte] at hStep; cases hStep
    | false =>
      simp only [hH, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hCl : (cleanliness != .clean) with
      | true =>
        simp only [hCl, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let reason := ParkingReason.pushSafetyBlocked s!"prepared worktree not clean: {reprStr cleanliness}"
        let brNew : BranchRunState :=
          { brSettled with
            custody := some (.pipelineOwned cleanWtId brSettled.submittedHead headSha cleanliness)
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeWorktreePrepare brSettled.submittedHead)
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), hStgNil⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_pipelineOwned_of_valid hWtV)
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | false =>
        simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
        let brWt : BranchRunState :=
          { brSettled with custody := some (.pipelineOwned cleanWtId brSettled.submittedHead headSha .clean) }
        let brWtClean : BranchRunState :=
          { brWt with phase := .sweeping .review [] br.submittedHead }
        let sWtClean : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brWtClean }
        have hCoreWt : CoreInv ownership sWtClean :=
          coreInv_of_meta_update hInv hbr (br' := brWtClean) rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_pipelineOwned_of_valid hWtV)
        have hEntEq1 : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) brWt CheckStep.allCore headSha nowMs =
            enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) brWtClean CheckStep.allCore headSha nowMs :=
          (enterSweepStep_phase_irrel s.branchRuns s.ledger (s.seqNo + 1) brWt _ CheckStep.allCore headSha nowMs).symm
        have hEntEq2 : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) brWtClean CheckStep.allCore headSha nowMs =
            enterSweepStep sWtClean.branchRuns sWtClean.ledger (s.seqNo + 1) brWtClean CheckStep.allCore headSha nowMs :=
          enterSweepStep_upsert_self_eq hbr hInv.branchNamesNodup rfl rfl (by rw [hPh]; rfl) rfl (fun _ => rfl)
        rw [hEntEq1, hEntEq2] at hStep
        cases hEnt : enterSweepStep sWtClean.branchRuns sWtClean.ledger (s.seqNo + 1) brWtClean CheckStep.allCore headSha nowMs with
        | error _ => rw [hEnt] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hEnt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          have hBrWtIn : brWtClean ∈ sWtClean.branchRuns := self_mem_upsertBranchRun s.branchRuns brWtClean
          obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
            enterSweepStep_preserves_self hCoreWt hBrWtIn rfl (Nat.lt_succ_self s.seqNo) checkStep_allCore_wf hEnt
          have hUpF : upsertBranchRun sWtClean.branchRuns br' = upsertBranchRun s.branchRuns br' :=
            upsertBranchRun_idem s.branchRuns brWtClean br' hbb'.symm
          dsimp only [sWtClean] at hCore hAg hPub hPush
          rw [hUpF] at hCore hAg hPub hPush
          exact stepPost_finalize_seq (Nat.le_refl _) hCore hMono hAg hPub hPush

theorem fold_recordFixerOnRun_phase_irrel
    (led : RepoLedger) (br : BranchRunState) (ph : SM2Phase) (xs : List ActorId) :
    let p1 := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, { br with phase := ph })
    let p2 := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)
    p1.1 = p2.1 ∧ p1.2 = { p2.2 with phase := ph } := by
  induction xs generalizing led br with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    dsimp only [List.foldl]
    have hRec : recordFixerOnRun led { br with phase := ph } a =
        ((recordFixerOnRun led br a).1, { (recordFixerOnRun led br a).2 with phase := ph }) := by
      unfold recordFixerOnRun; rfl
    rw [hRec]
    exact ih (recordFixerOnRun led br a).1 (recordFixerOnRun led br a).2

theorem applyResweepWorktreePrepared_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {parkedHead targetHead observedHead : CommitSha}
    {pendingRecheck : List CheckStep} {repairStep : CheckStep}
    {cleanliness : WorktreeCleanliness} {prepareOk : Bool}
    {modifiedPaths : List String} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending
      (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyResweepWorktreePrepared s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      parkedHead targetHead pendingRecheck repairStep observedHead cleanliness prepareOk modifiedPaths =
      .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true := by
    have h := (hInv.recheckWF br hbr).1
    rw [hPh] at h; exact h
  have hNormRwf := normalizeCheckSteps_wf pendingRecheck hRwf0
  change applyResweepWorktreePrepared s nowMs (s.seqNo + 1) brSettled
    parkedHead targetHead pendingRecheck repairStep observedHead cleanliness prepareOk modifiedPaths =
    .ok (.appended s' cmds) at hStep
  unfold applyResweepWorktreePrepared at hStep
  split at hStep
  · cases hStep
  · rename_i pol _
    dsimp only at hStep
    cases hUnsafe : (cleanliness != .clean || !prepareOk) with
    | true =>
      simp only [hUnsafe, ↓reduceIte] at hStep
      cases hMov : (observedHead != parkedHead) with
      | true =>
        simp only [hMov, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { brSettled with
            stagedClosures := []
            verifiedUpstreamCommits := []
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead observedHead cleanliness
            phase := .parkedForOwner
              (NonEmptyList.singleton (.pushSafetyBlocked
                s!"author re-sweep worktree prepare unsafe (clean={cleanliness == .clean}, prepareOk={prepareOk})"))
              (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
            stepStartedAtMs := nowMs }
        have hCoreN : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨hNormRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        exact stepPost_finalize hCoreN (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | false =>
        simp only [hMov, Bool.false_eq_true, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { brSettled with
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead observedHead cleanliness
            phase := .parkedForOwner
              (NonEmptyList.singleton (.pushSafetyBlocked
                s!"author re-sweep worktree prepare unsafe (clean={cleanliness == .clean}, prepareOk={prepareOk})"))
              (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
            stepStartedAtMs := nowMs }
        have hCoreN : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetV (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨hNormRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        exact stepPost_finalize hCoreN (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    | false =>
      simp only [hUnsafe, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hHM : (observedHead != targetHead) with
      | true => simp only [hHM, ↓reduceIte] at hStep; cases hStep
      | false =>
        simp only [hHM, Bool.false_eq_true, ↓reduceIte] at hStep
        let led1 : RepoLedger := { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
        have hInv1 : CoreInv ownership { s with ledger := led1 } :=
          coreInv_of_ledger_passedChangeSets hInv rfl rfl rfl rfl rfl rfl (fun _ h => h)
        let s1 : KernelState := { s with ledger := led1 }
        let nextResweepHeads :=
          if brSettled.allSubmittedHeads.contains targetHead then
            brSettled.resweepSubmittedHeads
          else
            brSettled.resweepSubmittedHeads ++ [targetHead]
        have hWithCust : ∀ (brCust : BranchRunState),
            (brCust = { brSettled with
              verifyRepairRounds := min (brSettled.verifyRepairRounds + 1) pol.verifyMaxFixRounds
              resweepSubmittedHeads := nextResweepHeads
              custody := updateCustodyHead brSettled.custody brSettled.submittedHead targetHead .clean
              verifiedUpstreamCommits := []
              stepResumeAttempts := 0 } ∨
             brCust = { brSettled with
              reviewRepairRounds := min (brSettled.reviewRepairRounds + 1) pol.reviewMaxFixRounds
              resweepSubmittedHeads := nextResweepHeads
              custody := updateCustodyHead brSettled.custody brSettled.submittedHead targetHead .clean
              verifiedUpstreamCommits := []
              stepResumeAttempts := 0 }) →
            ((match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
              | some protNel =>
                Except.ok (finalizeTransition s led1
                  { brCust with
                    stagedClosures := []
                    phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                      (.resumeSweepStep .rebase targetHead CheckStep.allCore)
                    stepStartedAtMs := nowMs } nowMs [])
              | none =>
                if hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
                   !brCust.stagedClosures.all isNonWaivingStagedProposal ||
                   hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures targetHead then
                  let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
                  let rs := (NonEmptyList.ofList? unresolved).getD
                    (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
                  Except.ok (finalizeTransition s led1
                    { brCust with
                      stagedClosures := []
                      phase := .parkedForOwner rs (.resumeTwoPartClosure targetHead CheckStep.allCore)
                      stepStartedAtMs := nowMs } nowMs [])
                else
                  match enterSweepStep s.branchRuns led1 (s.seqNo + 1) brCust CheckStep.allCore targetHead nowMs with
                  | .error err => .error err
                  | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)) = .ok (.appended s' cmds)) →
            StepPost ownership s s' cmds := by
          intro brCust hCustEq hTail
          let brCustClean : BranchRunState := { brCust with phase := .sweeping .review [] br.submittedHead }
          have hCoreCust : CoreInv ownership { s1 with branchRuns := upsertBranchRun s1.branchRuns brCustClean } := by
            rcases hCustEq with rfl | rfl <;>
            exact coreInv_of_meta_update hInv1 hbr (br' := brCustClean) rfl rfl rfl rfl rfl rfl
              (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
              (fun _ _ h => by cases h)
              (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              hSetLe (fun _ _ h => by cases h)
              (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
          have hCustFields : brCust.branch.branch = br.branch.branch ∧ brCust.runId = br.runId ∧
              brCust.defects = br.defects ∧ brCust.changes = br.changes ∧ brCust.ejectedChanges = br.ejectedChanges := by
            rcases hCustEq with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hCBr, hCRid, hCDefs, hCCh, hCEj⟩ := hCustFields
          let sCust : KernelState := { s1 with branchRuns := upsertBranchRun s1.branchRuns brCustClean }
          have hCustIn : brCustClean ∈ sCust.branchRuns := self_mem_upsertBranchRun s1.branchRuns brCustClean
          have hCustVal := hCoreCust.branchRunsValid brCustClean hCustIn
          cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
          | some protNel =>
            rw [hMP] at hTail; injection hTail with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            let brPark : BranchRunState :=
              { brCust with
                stagedClosures := []
                phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                  (.resumeSweepStep .rebase targetHead CheckStep.allCore)
                stepStartedAtMs := nowMs }
            have hCorePark : CoreInv ownership { sCust with branchRuns := upsertBranchRun sCust.branchRuns brPark } :=
              coreInv_of_meta_update hCoreCust hCustIn (br' := brPark) rfl rfl rfl rfl rfl rfl
                (fun _ => rfl) hCustVal.2.2.1 hCustVal.2.2.2.2.2.1
                (fun _ _ h => by cases h) (fun hne => absurd rfl hne) hCustVal.2.2.2.2.2.2.2.2.1
                (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (hCoreCust.settledSeqLe brCustClean hCustIn) (fun _ _ h => by cases h)
                (hCoreCust.custodyValid brCustClean hCustIn)
            have hUpPark : upsertBranchRun sCust.branchRuns brPark = upsertBranchRun s.branchRuns brPark :=
              upsertBranchRun_idem s.branchRuns brCustClean brPark rfl
            dsimp only [sCust, s1] at hCorePark; rw [hUpPark] at hCorePark
            exact stepPost_finalize (s := s) (led' := led1) (br' := brPark) (nowMs := nowMs) (cmds := [])
              hCorePark (sm1StepMono_refl _ hInv.sm1SourcesNodup) (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
          | none =>
            rw [hMP] at hTail; dsimp only at hTail
            cases hCond : (hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
                !brCust.stagedClosures.all isNonWaivingStagedProposal ||
                hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures targetHead) with
            | true =>
              simp only [hCond, ↓reduceIte] at hTail
              injection hTail with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
              let rs := (NonEmptyList.ofList? unresolved).getD
                (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
              let brPark : BranchRunState :=
                { brCust with
                  stagedClosures := []
                  phase := .parkedForOwner rs (.resumeTwoPartClosure targetHead CheckStep.allCore)
                  stepStartedAtMs := nowMs }
              have hCorePark : CoreInv ownership { sCust with branchRuns := upsertBranchRun sCust.branchRuns brPark } :=
                coreInv_of_meta_update hCoreCust hCustIn (br' := brPark) rfl rfl rfl rfl rfl rfl
                  (fun _ => rfl) hCustVal.2.2.1 hCustVal.2.2.2.2.2.1
                  (fun _ _ h => by cases h) (fun hne => absurd rfl hne) hCustVal.2.2.2.2.2.2.2.2.1
                  (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                  ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                  ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (hCoreCust.settledSeqLe brCustClean hCustIn) (fun _ _ h => by cases h)
                  (hCoreCust.custodyValid brCustClean hCustIn)
              have hUpPark : upsertBranchRun sCust.branchRuns brPark = upsertBranchRun s.branchRuns brPark :=
                upsertBranchRun_idem s.branchRuns brCustClean brPark rfl
              dsimp only [sCust, s1] at hCorePark; rw [hUpPark] at hCorePark
              exact stepPost_finalize (s := s) (led' := led1) (br' := brPark) (nowMs := nowMs) (cmds := [])
                hCorePark (sm1StepMono_refl _ hInv.sm1SourcesNodup) (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
            | false =>
              simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hTail
              have hAuthEq : ∀ occ, lookupLedgerAuthors led1 occ (brCustClean.changes ++ brCustClean.ejectedChanges) =
                  lookupLedgerAuthors led1 occ (br.changes ++ br.ejectedChanges) := by
                intro occ; dsimp only [brCustClean]; rw [hCCh, hCEj]
              have hEnterPhaseEq :
                  enterSweepStep s.branchRuns led1 (s.seqNo + 1) brCust CheckStep.allCore targetHead nowMs =
                  enterSweepStep s.branchRuns led1 (s.seqNo + 1) brCustClean CheckStep.allCore targetHead nowMs := by
                have hNorm : normalizeCheckSteps CheckStep.allCore = CheckStep.allCore := by decide
                have hNext : nextSweepStep? CheckStep.allCore = some .rebase := by decide
                simp only [enterSweepStep, hNorm, hNext]
                rfl
              rw [hEnterPhaseEq] at hTail
              rw [enterSweepStep_upsert_self_eq hbr hInv.branchNamesNodup (br0 := br) (br := brCustClean)
                hCBr hCRid (by rw [hPh]; rfl)
                (congrArg (List.map (fun d => (d.source, d.attributedChanges, d.systemicClosure))) hCDefs) hAuthEq] at hTail
              cases hSw : enterSweepStep sCust.branchRuns led1 (s.seqNo + 1) brCustClean CheckStep.allCore targetHead nowMs with
              | error _ => rw [hSw] at hTail; cases hTail
              | ok res =>
                rcases res with ⟨led', br', cmds0⟩
                rw [hSw] at hTail; injection hTail with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                obtain ⟨hCore, hbb', hMono2, hAg, hPub, hPush⟩ :=
                  enterSweepStep_preserves_self hCoreCust hCustIn rfl
                    (Nat.lt_succ_self s.seqNo) checkStep_allCore_wf hSw
                have hUp : upsertBranchRun sCust.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                  upsertBranchRun_idem s.branchRuns brCustClean br' hbb'.symm
                dsimp only [sCust, s1] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
                exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono2 hAg hPub hPush
        cases repairStep with
        | verify => exact hWithCust _ (.inl rfl) hStep
        | rebase | review | document | lint => exact hWithCust _ (.inr rfl) hStep

theorem applyRebaseCompleted_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {baseHead newHead : CommitSha} {pendingRecheck : List CheckStep}
    {cleanliness : WorktreeCleanliness} {targetBaseAnc custodyPres : Bool} {modifiedPaths : List String}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterRebase baseHead pendingRecheck))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyRebaseCompleted s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      baseHead pendingRecheck newHead cleanliness targetBaseAnc custodyPres modifiedPaths = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true := by
    have h := (hInv.recheckWF br hbr).1
    rw [hPh] at h; exact h
  unfold applyRebaseCompleted at hStep
  cases hPol : brSettled.policy with
  | none => rw [hPol] at hStep; cases hStep
  | some pol =>
    rw [hPol] at hStep; dsimp only at hStep
    cases hBad : (cleanliness != .clean || !targetBaseAnc || !custodyPres) with
    | true =>
      simp only [hBad, ↓reduceIte] at hStep
      injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      let normRecheck := normalizeCheckSteps pendingRecheck
      let parkRecheck := if newHead != baseHead then CheckStep.allCore else normRecheck
      let reason := ParkingReason.pushSafetyBlocked
        s!"rebase unsafe (clean={cleanliness == .clean}, baseAncestor={targetBaseAnc}, custody={custodyPres})"
      let brNew : BranchRunState :=
        { brSettled with
          stagedClosures := []
          verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits
          custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead cleanliness
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase newHead parkRecheck)
          stepStartedAtMs := nowMs }
      have hPRwf : parkRecheck.contains .verify = true → parkRecheck.contains .lint = true := by
        dsimp only [parkRecheck, normRecheck]
        split
        · exact checkStep_allCore_wf
        · exact normalizeCheckSteps_wf pendingRecheck hRwf0
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
          (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
          (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨hPRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          hSetLe (fun _ _ h => by cases h)
          (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
      have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      have hBrEq : { brNew with lastActivityAtMs := nowMs } =
          { brSettled with
            policy := some pol, stagedClosures := [],
            verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits,
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead cleanliness,
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase newHead parkRecheck),
            stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
        dsimp only [brNew, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
      rw [hBrEq] at hFin; exact hFin
    | false =>
      simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
      | some protNel =>
        rw [hProt] at hStep; dsimp only at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { brSettled with
            stagedClosures := []
            verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean
            phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
              (.resumeSweepStep .rebase newHead CheckStep.allCore)
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        have hBrEq : { brNew with lastActivityAtMs := nowMs } =
            { brSettled with
              policy := some pol, stagedClosures := [],
              verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits,
              custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean,
              phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                (.resumeSweepStep .rebase newHead CheckStep.allCore),
              stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
          dsimp only [brNew, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
        rw [hBrEq] at hFin; exact hFin
      | none =>
        rw [hProt] at hStep; dsimp only at hStep
        let brReb : BranchRunState :=
          { brSettled with
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean
            verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits }
        let brRebClean : BranchRunState :=
          { brReb with phase := .sweeping .review [] br.submittedHead }
        let sRebClean : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brRebClean }
        have hCoreReb : CoreInv ownership sRebClean :=
          coreInv_of_meta_update hInv hbr (br' := brRebClean) rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        let effRecheck := if newHead != baseHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
        have hEffRwf : effRecheck.contains .verify = true → effRecheck.contains .lint = true := by
          dsimp only [effRecheck]
          split
          · exact checkStep_allCore_wf
          · exact normalizeCheckSteps_wf pendingRecheck hRwf0
        have hBrRebEq : { brSettled with
            policy := some pol,
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean,
            verifiedUpstreamCommits := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits } = brReb := by
          dsimp only [brReb, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
        rw [hBrRebEq] at hStep
        have hAdvEq1 : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) brReb .rebase effRecheck newHead nowMs =
            advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) brRebClean .rebase effRecheck newHead nowMs :=
          (advanceAfterCleanStep_phase_irrel s.branchRuns s.ledger (s.seqNo + 1) brReb _ .rebase effRecheck newHead nowMs false).symm
        have hAdvEq2 : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) brRebClean .rebase effRecheck newHead nowMs =
            advanceAfterCleanStep sRebClean.branchRuns sRebClean.ledger (s.seqNo + 1) brRebClean .rebase effRecheck newHead nowMs :=
          advanceAfterCleanStep_upsert_self_eq hInv.sm1SourcesNodup hbr hInv.branchNamesNodup rfl rfl
            (by rw [hPh]; rfl) rfl (fun _ => rfl)
        rw [hAdvEq1, hAdvEq2] at hStep
        cases hAdv : advanceAfterCleanStep sRebClean.branchRuns sRebClean.ledger (s.seqNo + 1) brRebClean .rebase effRecheck newHead nowMs with
        | error _ => rw [hAdv] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hAdv] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          have hBrRebIn : brRebClean ∈ sRebClean.branchRuns := self_mem_upsertBranchRun s.branchRuns brRebClean
          obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
            advanceAfterCleanStep_preserves_self hCoreReb hBrRebIn rfl (Nat.lt_succ_self s.seqNo) hEffRwf
              (fun h => by cases h) (fun h => by cases h) hAdv
          have hUpF : upsertBranchRun sRebClean.branchRuns br' = upsertBranchRun s.branchRuns br' :=
            upsertBranchRun_idem s.branchRuns brRebClean br' hbb'.symm
          dsimp only [sRebClean] at hCore hAg hPub hPush
          rw [hUpF] at hCore hAg hPub hPush
          exact stepPost_finalize_seq (Nat.le_refl _) hCore hMono hAg hPub hPush

theorem resolveRepairActorCompatibility_spec
    {ownership : RepoOwnership} {s : KernelState} {br brAfter : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {baseHead : CommitSha} {nextRecheck : List CheckStep}
    {dispatchedFixer : ActorId} {newActors : List ActorId} {conf? : Option String} {nowMs : Nat}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterRepairCommit baseHead nextRecheck dispatchedFixer))
    (hKeyEq : pending.idempotencyKey = key)
    (hRes : resolveRepairActorCompatibility s
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      newActors = .ok (brAfter, conf?)) :
    let brAfterClean : BranchRunState := { brAfter with phase := .sweeping .review [] br.submittedHead }
    CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brAfterClean } ∧
    brAfter.branch.branch = br.branch.branch ∧
    brAfter.runId = br.runId ∧ brAfter.phase = br.phase ∧
    brAfter.defects = br.defects ∧ brAfter.changes = br.changes ∧
    brAfter.ejectedChanges = br.ejectedChanges ∧ brAfter.policy = br.policy ∧
    brAfter.submittedHead = br.submittedHead ∧ brAfter.custody = br.custody ∧
    brAfter.verifiedUpstreamCommits = br.verifiedUpstreamCommits ∧
    brAfter.settledEffects = br.settledEffects ++ [key] ∧
    brAfter.reconcileAttempts = 0 ∧
    brAfter.lastActivityAtMs = nowMs ∧
    validateActorsCompatibleWithExistingCertifiers
      { s with branchRuns := upsertBranchRun s.branchRuns brAfterClean }
      (brAfterClean.changes.map (·.changeId)) newActors none = .ok () := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  let brClean : BranchRunState := { brSettled with phase := .sweeping .review [] br.submittedHead }
  have hCoreClean : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brClean } :=
    brClean_coreInv hInv hbr hPh hKeyEq
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  unfold resolveRepairActorCompatibility at hRes
  cases hEmp : newActors.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte] at hRes
    injection hRes with hp; injection hp with h1 _; subst h1
    have hNil : newActors = [] := by cases newActors with | nil => rfl | cons _ _ => cases hEmp
    rw [hNil]
    exact ⟨hCoreClean, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      validateActorsCompat_nil_ok _ _⟩
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRes
    cases hVal : validateActorsCompatibleWithExistingCertifiers s (brSettled.changes.map (·.changeId)) newActors none with
    | ok u =>
      rw [hVal] at hRes; injection hRes with hp; injection hp with h1 _; subst h1
      have hValClean : validateActorsCompatibleWithExistingCertifiers
          { s with branchRuns := upsertBranchRun s.branchRuns brClean }
          (brClean.changes.map (·.changeId)) newActors none = .ok () :=
        validateActorsCompat_replace_br_sweeping hbr hInv.branchNamesNodup rfl rfl rfl
          (by rw [hPh]; rfl) rfl trivial hVal
      exact ⟨hCoreClean, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hValClean⟩
    | error e =>
      rw [hVal] at hRes
      cases e with
      | authorityRejected ar =>
        cases ar with
        | authorFixerConflict a =>
          dsimp only at hRes
          cases hStEmp : br.stagedClosures.isEmpty with
          | true => simp only [hStEmp, ↓reduceIte] at hRes; cases hRes
          | false =>
            simp only [hStEmp, Bool.false_eq_true, ↓reduceIte] at hRes
            let brNoStaged : BranchRunState := { brSettled with stagedClosures := [] }
            let sNoStaged : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brNoStaged }
            cases hVal2 : validateActorsCompatibleWithExistingCertifiers sNoStaged (brNoStaged.changes.map (·.changeId)) newActors none with
            | error _ => rw [hVal2] at hRes; cases hRes
            | ok u =>
              rw [hVal2] at hRes; injection hRes with hp; injection hp with h1 _; subst h1
              let brNSClean : BranchRunState := { brNoStaged with phase := .sweeping .review [] br.submittedHead }
              have hCoreNS : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNSClean } :=
                coreInv_of_meta_update hInv hbr (br' := brNSClean) rfl rfl rfl rfl rfl rfl
                  (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
                  (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
                  hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                  ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                  ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                  ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
              have hValNSClean : validateActorsCompatibleWithExistingCertifiers
                  { s with branchRuns := upsertBranchRun s.branchRuns brNSClean }
                  (brNSClean.changes.map (·.changeId)) newActors none = .ok () := by
                have hNdNS : (sNoStaged.branchRuns.map (·.branch.branch)).Nodup := by
                  dsimp only [sNoStaged]
                  rw [upsertBranchRun_map_branch_replace hbr (br' := brNoStaged) rfl]
                  exact hInv.branchNamesNodup
                have h1 := validateActorsCompat_replace_br_sweeping
                  (s := sNoStaged) (br := brNoStaged) (br' := brNSClean)
                  (extra? := none) (extra'? := none)
                  (self_mem_upsertBranchRun s.branchRuns brNoStaged) hNdNS rfl rfl rfl
                  (by dsimp only [brNoStaged, brSettled]; rw [hPh]; rfl) rfl trivial hVal2
                dsimp only [sNoStaged] at h1
                rw [upsertBranchRun_idem s.branchRuns brNoStaged brNSClean rfl] at h1
                exact h1
              exact ⟨hCoreNS, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hValNSClean⟩
        | _ => cases hRes
      | _ => cases hRes

theorem applyRepairCommitLanded_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {baseHead newHead : CommitSha} {nextRecheck : List CheckStep}
    {dispatchedFixer actualFixer : ActorId} {cleanliness : WorktreeCleanliness}
    {modifiedPaths : List String} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterRepairCommit baseHead nextRecheck dispatchedFixer))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyRepairCommitLanded s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      baseHead nextRecheck dispatchedFixer newHead cleanliness actualFixer modifiedPaths = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hRwf0 : nextRecheck.contains .verify = true → nextRecheck.contains .lint = true := by
    have h := (hInv.recheckWF br hbr).1
    rw [hPh] at h; exact h
  unfold applyRepairCommitLanded at hStep
  cases hPol : brSettled.policy with
  | none => rw [hPol] at hStep; cases hStep
  | some pol =>
    rw [hPol] at hStep; dsimp only at hStep
    have hBrPolEq : { brSettled with policy := some pol } = brSettled := by
      dsimp only [brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
    rw [hBrPolEq] at hStep
    let actors := ([dispatchedFixer, actualFixer]).eraseDups
    let newActors := actors.filter (fun a => !isActorRecordedOnAllChanges brSettled a)
    cases hRes : resolveRepairActorCompatibility s brSettled newActors with
    | error _ => rw [hRes] at hStep; cases hStep
    | ok resPair =>
      rcases resPair with ⟨brAfterCompat, stagedConflictActor?⟩
      rw [hRes] at hStep; dsimp only at hStep
      obtain ⟨hCoreAC, hbbAC, hridAC, _, hdefAC, hchAC, _, _, _, _, _, _, _, _, hValAC⟩ :=
        resolveRepairActorCompatibility_spec hInv hbr hPh hKeyEq hRes
      let brACClean : BranchRunState := { brAfterCompat with phase := .sweeping .review [] br.submittedHead }
      have hCompatActors : ∀ a ∈ actors, isActorRecordedOnAllChanges brACClean a = true ∨
          validateActorsCompatibleWithExistingCertifiers
            { s with branchRuns := upsertBranchRun s.branchRuns brACClean }
            (brACClean.changes.map (·.changeId)) [a] none = .ok () := by
        intro a ha
        cases hRec : isActorRecordedOnAllChanges brSettled a with
        | true =>
          left; unfold isActorRecordedOnAllChanges at hRec ⊢; dsimp only [brACClean]; rw [hchAC]; exact hRec
        | false =>
          right
          have haNew : a ∈ newActors := List.mem_filter.mpr ⟨ha, by simp [hRec]⟩
          exact validateActorsCompat_subset_actors (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h; exact haNew; cases h) hValAC
      have hFoldClean := fold_recordFixerOnRun_preserves (s := s) (br := brACClean) (led := s.ledger) (xs := actors)
        hCoreAC hCompatActors
      have hFoldRel := fold_recordFixerOnRun_phase_irrel s.ledger brAfterCompat (.sweeping .review [] br.submittedHead) actors
      let pair2 := actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brAfterCompat)
      let led2 := pair2.1
      let br2 := pair2.2
      let br2Clean : BranchRunState := { br2 with phase := .sweeping .review [] br.submittedHead }
      obtain ⟨hCore2', _, _, hSm1_2', _, hbb2', hrid2', _, hdef2', _, _, _, _, _, _, _, hmono2', _, _⟩ := hFoldClean
      have hLed2Eq : (actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brACClean)).1 = led2 := hFoldRel.1
      have hBr2CleanEq : (actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brACClean)).2 = br2Clean := hFoldRel.2
      have hCore2 : CoreInv ownership { s with ledger := led2, branchRuns := upsertBranchRun s.branchRuns br2Clean } := by
        rw [← hLed2Eq, ← hBr2CleanEq]; exact hCore2'
      have hSm1_2 : led2.sm1 = s.ledger.sm1 := by rw [← hLed2Eq]; exact hSm1_2'
      have hbb2 : br2Clean.branch.branch = brACClean.branch.branch := by rw [← hBr2CleanEq]; exact hbb2'
      have hrid2 : br2Clean.runId = brACClean.runId := by rw [← hBr2CleanEq]; exact hrid2'
      have hdef2 : br2Clean.defects = brACClean.defects := by rw [← hBr2CleanEq]; exact hdef2'
      have hmono2 : ∀ c0 r0, s.ledger.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
          ∃ r1, led2.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
            ∀ a ∈ r0.toList, a ∈ r1.toList := by
        rw [← hLed2Eq]; exact hmono2'
      let s2 : KernelState := { s with ledger := led2, branchRuns := upsertBranchRun s.branchRuns br2Clean }
      have hBr2In : br2Clean ∈ s2.branchRuns := self_mem_upsertBranchRun s.branchRuns br2Clean
      have hBr2Val := hCore2.branchRunsValid br2Clean hBr2In
      have hNormRwf := normalizeCheckSteps_wf nextRecheck hRwf0
      cases hCl : (cleanliness != .clean) with
      | true =>
        simp only [hCl, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let parkRecheck := if newHead != baseHead then CheckStep.allCore else normalizeCheckSteps nextRecheck
        let firstStep := (nextSweepStep? parkRecheck).getD .rebase
        have hPRwf : parkRecheck.contains .verify = true → parkRecheck.contains .lint = true := by
          dsimp only [parkRecheck]; split; exact checkStep_allCore_wf; exact hNormRwf
        have hParkUnclean : ∀ (rs : NonEmptyList ParkingReason),
            let brNew : BranchRunState :=
              { br2 with
                stagedClosures := []
                verifiedUpstreamCommits := if newHead != baseHead then [] else br2.verifiedUpstreamCommits
                custody := updateCustodyHead br2.custody br2.submittedHead newHead cleanliness
                phase := .parkedForOwner rs (.resumeSweepStep firstStep newHead parkRecheck)
                stepStartedAtMs := nowMs }
            StepPost ownership s
              { ledger := led2, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [] := by
          intro rs brNew
          have hCoreN : CoreInv ownership { s2 with branchRuns := upsertBranchRun s2.branchRuns brNew } :=
            coreInv_of_meta_update hCore2 hBr2In (br' := brNew) rfl rfl rfl rfl rfl rfl
              (fun _ => rfl) hBr2Val.2.2.1 hBr2Val.2.2.2.2.2.1
              (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
              hBr2Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨hPRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (hCore2.settledSeqLe br2Clean hBr2In) (fun _ _ h => by cases h)
              (validateSnapshotCustody_updateCustodyHead (hCore2.custodyValid br2Clean hBr2In))
          have hUp : upsertBranchRun s2.branchRuns brNew = upsertBranchRun s.branchRuns brNew :=
            upsertBranchRun_idem s.branchRuns br2Clean brNew rfl
          dsimp only [s2] at hCoreN; rw [hUp] at hCoreN
          exact stepPost_finalize (s := s) (led' := led2) (br' := brNew) (nowMs := nowMs) (cmds := [])
            hCoreN (by rw [hSm1_2]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        cases stagedConflictActor? with
        | some _ => exact hParkUnclean _
        | none => exact hParkUnclean _
      | false =>
        simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hSame : (newHead == baseHead) with
        | true => simp only [hSame, ↓reduceIte] at hStep; cases hStep
        | false =>
          simp only [hSame, Bool.false_eq_true, ↓reduceIte] at hStep
          let ledRep : RepoLedger := { led2 with totalFixReworkRounds := led2.totalFixReworkRounds + 1 }
          have hCore2Rep : CoreInv ownership { s2 with ledger := ledRep } :=
            coreInv_of_ledger_passedChangeSets hCore2 rfl rfl rfl rfl rfl rfl (fun _ h => h)
          let s2Rep : KernelState := { s2 with ledger := ledRep }
          have hBr2RepIn : br2Clean ∈ s2Rep.branchRuns := hBr2In
          have hBr2RepVal := hCore2Rep.branchRunsValid br2Clean hBr2RepIn
          let brRepaired : BranchRunState :=
            { br2 with
              custody := updateCustodyHead br2.custody br2.submittedHead newHead .clean
              verifiedUpstreamCommits := [] }
          have hParkBranch : ∀ (rs : NonEmptyList ParkingReason),
              let brNew : BranchRunState :=
                { brRepaired with
                  stagedClosures := []
                  phase := .parkedForOwner rs (.resumeSweepStep .rebase newHead CheckStep.allCore)
                  stepStartedAtMs := nowMs }
              StepPost ownership s
                { ledger := ledRep, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                  branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [] := by
            intro rs brNew
            have hCoreN : CoreInv ownership { s2Rep with branchRuns := upsertBranchRun s2Rep.branchRuns brNew } :=
              coreInv_of_meta_update hCore2Rep hBr2RepIn (br' := brNew) rfl rfl rfl rfl rfl rfl
                (fun _ => rfl) hBr2RepVal.2.2.1 hBr2RepVal.2.2.2.2.2.1
                (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
                hBr2RepVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (hCore2Rep.settledSeqLe br2Clean hBr2RepIn) (fun _ _ h => by cases h)
                (validateSnapshotCustody_updateCustodyHead (hCore2Rep.custodyValid br2Clean hBr2RepIn))
            have hUp : upsertBranchRun s2Rep.branchRuns brNew = upsertBranchRun s.branchRuns brNew :=
              upsertBranchRun_idem s.branchRuns br2Clean brNew rfl
            dsimp only [s2Rep, s2] at hCoreN; rw [hUp] at hCoreN
            exact stepPost_finalize hCoreN (by dsimp only [ledRep]; rw [hSm1_2]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup)
              (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
          cases hConf : stagedConflictActor? with
          | some _ =>
            rw [hConf] at hStep
            cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
            | none =>
              rw [hProt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              exact hParkBranch _
            | some _ =>
              rw [hProt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              exact hParkBranch _
          | none =>
            rw [hConf] at hStep
            cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
            | some _ =>
              rw [hProt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              exact hParkBranch _
            | none =>
              rw [hProt] at hStep
              let brRepClean : BranchRunState := { brRepaired with phase := .sweeping .review [] br.submittedHead }
              let sRep : KernelState := { s with ledger := ledRep, branchRuns := upsertBranchRun s.branchRuns brRepClean }
              have hCoreRep : CoreInv ownership sRep := by
                have h1 : CoreInv ownership { s2Rep with branchRuns := upsertBranchRun s2Rep.branchRuns brRepClean } :=
                  coreInv_of_meta_update hCore2Rep hBr2RepIn (br' := brRepClean) rfl rfl rfl rfl rfl rfl
                    (fun _ => rfl) hBr2RepVal.2.2.1 hBr2RepVal.2.2.2.2.2.1
                    (fun _ _ h => by cases h)
                    (fun hne => ⟨rfl, (hBr2RepVal.2.2.2.2.2.2.2.1 hne).2⟩)
                    hBr2RepVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                    ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    (hCore2Rep.settledSeqLe br2Clean hBr2RepIn) (fun _ _ h => by cases h)
                    (validateSnapshotCustody_updateCustodyHead (hCore2Rep.custodyValid br2Clean hBr2RepIn))
                have hUp : upsertBranchRun s2Rep.branchRuns brRepClean = upsertBranchRun s.branchRuns brRepClean :=
                  upsertBranchRun_idem s.branchRuns br2Clean brRepClean rfl
                dsimp only [s2Rep, s2] at h1; rw [hUp] at h1; exact h1
              have hAuthEq : ∀ occ, lookupLedgerAuthors ledRep occ (brRepClean.changes ++ brRepClean.ejectedChanges) =
                  lookupLedgerAuthors ledRep occ (br.changes ++ br.ejectedChanges) := by
                intro occ
                have hL1 : lookupLedgerAuthors ledRep occ (brRepClean.changes ++ brRepClean.ejectedChanges) =
                    lookupLedgerAuthors ledRep occ [] :=
                  lookupLedgerAuthors_eq_empty_of_recorded (fun c hc => by
                    obtain ⟨_, rec, hf, hm⟩ := hBr2RepVal.2.2.2.1 c hc
                    exact ⟨rec, hf, hm⟩) occ
                have hL2 : lookupLedgerAuthors ledRep occ (br.changes ++ br.ejectedChanges) =
                    lookupLedgerAuthors ledRep occ [] :=
                  lookupLedgerAuthors_eq_empty_of_recorded (fun c hc => by
                    obtain ⟨_, rec0, hf0, hm0⟩ := (hInv.branchRunsValid br hbr).2.2.2.1 c hc
                    obtain ⟨rec1, hf1, hsub1⟩ := hmono2 c.changeId rec0 hf0
                    exact ⟨rec1, hf1, fun a ha => (nel_contains_iff_mem _ _).mpr (hsub1 a ((nel_contains_iff_mem _ _).mp (hm0 a ha)))⟩) occ
                exact hL1.trans hL2.symm
              have hEntEq1 : enterSweepStep s.branchRuns ledRep (s.seqNo + 1) brRepaired (normalizeCheckSteps nextRecheck) newHead nowMs =
                  enterSweepStep s.branchRuns ledRep (s.seqNo + 1) brRepClean (normalizeCheckSteps nextRecheck) newHead nowMs :=
                (enterSweepStep_phase_irrel s.branchRuns ledRep (s.seqNo + 1) brRepaired _ (normalizeCheckSteps nextRecheck) newHead nowMs).symm
              have hEntEq2 : enterSweepStep s.branchRuns ledRep (s.seqNo + 1) brRepClean (normalizeCheckSteps nextRecheck) newHead nowMs =
                  enterSweepStep sRep.branchRuns sRep.ledger (s.seqNo + 1) brRepClean (normalizeCheckSteps nextRecheck) newHead nowMs :=
                enterSweepStep_upsert_self_eq hbr hInv.branchNamesNodup (hbb2.trans hbbAC) (hrid2.trans hridAC)
                  (by rw [hPh]; rfl) (by dsimp only [brRepClean, brRepaired]; rw [show br2.defects = br2Clean.defects from rfl, hdef2]; exact hdefAC ▸ rfl) hAuthEq
              rw [hEntEq1, hEntEq2] at hStep
              cases hEnt : enterSweepStep sRep.branchRuns sRep.ledger (s.seqNo + 1) brRepClean (normalizeCheckSteps nextRecheck) newHead nowMs with
              | error _ => rw [hEnt] at hStep; cases hStep
              | ok res =>
                rcases res with ⟨led', br', cmds0⟩
                rw [hEnt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                have hBrRepIn : brRepClean ∈ sRep.branchRuns := self_mem_upsertBranchRun s.branchRuns brRepClean
                obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                  enterSweepStep_preserves_self hCoreRep hBrRepIn rfl (Nat.lt_succ_self s.seqNo) hNormRwf hEnt
                have hUpF : upsertBranchRun sRep.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                  upsertBranchRun_idem s.branchRuns brRepClean br' hbb'.symm
                dsimp only [sRep] at hCore hAg hPub hPush
                rw [hUpF] at hCore hAg hPub hPush
                exact stepPost_finalize_seq (Nat.le_refl _) hCore (by rw [hSm1_2] at hMono; exact hMono) hAg hPub hPush

theorem emitRepairCommitEffect_phase_irrel
    (ledger : RepoLedger) (nextSeq : Nat) (br : BranchRunState) (ph : SM2Phase)
    (repairStep : CheckStep) (fixerActor : ActorId) (baseHead : CommitSha)
    (nextRecheck : List CheckStep) (nowMs : Nat) :
    emitRepairCommitEffect ledger nextSeq { br with phase := ph } repairStep fixerActor baseHead nextRecheck nowMs =
    emitRepairCommitEffect ledger nextSeq br repairStep fixerActor baseHead nextRecheck nowMs := by
  unfold emitRepairCommitEffect
  cases hPol : br.policy with
  | none => rfl
  | some pol =>
    have hP' : ({ br with policy := some pol, phase := ph } : BranchRunState) = { br with phase := ph } := by
      cases br; dsimp only at hPol ⊢; rw [hPol]
    dsimp only
    rw [hP']
    have hCust : requireCleanPipelineCustody { br with phase := ph } = requireCleanPipelineCustody br := rfl
    rw [hCust]
    cases requireCleanPipelineCustody br with
    | error _ => rfl
    | ok wtId =>
      dsimp only
      have hRec : recordFixerOnRun ledger { br with phase := ph } fixerActor =
          ((recordFixerOnRun ledger br fixerActor).1, { (recordFixerOnRun ledger br fixerActor).2 with phase := ph }) := by
        unfold recordFixerOnRun; rfl
      rw [hRec]
      dsimp only
      cases resolveStepNeutralization pol (.fixerRepair repairStep fixerActor) wtId <;> rfl

theorem resumeAfterTwoPartUpdate_phase_clean_preserves
    {ownership : RepoOwnership} {s : KernelState} {br brX br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {headSha : CommitSha}
    {rem : List CheckStep} {pres : List ParkingReason} {enf swept : Bool}
    {cmds : List EffectCommand}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : brX.branch.branch = br.branch.branch) (hrid : brX.runId = br.runId)
    (hdef : brX.defects = br.defects) (hch : brX.changes = br.changes) (hej : brX.ejectedChanges = br.ejectedChanges)
    (hnt : br.phase.isTerminal = false) (hntX : brX.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : rem.contains .verify = true → rem.contains .lint = true)
    (hInvClean : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns { brX with phase := .sweeping .review [] br.submittedHead } })
    (hRes : resumeAfterTwoPartUpdate s s.ledger nextSeq brX headSha rem nowMs pres enf swept = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    br'.branch.branch = brX.branch.branch ∧
    sm1StepMono s.ledger.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  let brClean : BranchRunState := { brX with phase := .sweeping .review [] br.submittedHead }
  let sClean : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brClean }
  have hBrCleanIn : brClean ∈ sClean.branchRuns := self_mem_upsertBranchRun s.branchRuns brClean
  have hBrCleanVal := hInvClean.branchRunsValid brClean hBrCleanIn
  have hLiftClean :
      resumeAfterTwoPartUpdate sClean sClean.ledger nextSeq brClean headSha rem nowMs pres enf swept = .ok (led', br', cmds) →
      CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
      br'.branch.branch = brX.branch.branch ∧
      sm1StepMono s.ledger.sm1 led'.sm1 ∧
      cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
      cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
      cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
    intro hResClean
    obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
      resumeAfterTwoPartUpdate_preserves_self hInvClean hBrCleanIn rfl hNextSeq hRwf hResClean
    have hUp : upsertBranchRun sClean.branchRuns br' = upsertBranchRun s.branchRuns br' :=
      upsertBranchRun_idem s.branchRuns brClean br' hbb'.symm
    dsimp only [sClean] at hCore hAg hPub hPush
    rw [hUp] at hCore hAg hPub hPush
    exact ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩
  unfold resumeAfterTwoPartUpdate at hRes
  cases hEmp : brX.stagedClosures.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte] at hRes
    apply hLiftClean
    unfold resumeAfterTwoPartUpdate
    simp only [show brClean.stagedClosures.isEmpty = true from hEmp, ↓reduceIte]
    cases hUnr : NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons s.ledger.sm1 brX.defects).eraseDups with
    | some rs => rw [hUnr] at hRes; exact hRes
    | none =>
      rw [hUnr] at hRes
      have hE1 : enterSweepStep s.branchRuns s.ledger nextSeq brX rem headSha nowMs =
          enterSweepStep s.branchRuns s.ledger nextSeq brClean rem headSha nowMs :=
        (enterSweepStep_phase_irrel s.branchRuns s.ledger nextSeq brX _ rem headSha nowMs).symm
      have hE2 : enterSweepStep s.branchRuns s.ledger nextSeq brClean rem headSha nowMs =
          enterSweepStep sClean.branchRuns sClean.ledger nextSeq brClean rem headSha nowMs :=
        enterSweepStep_upsert_self_eq hbr hNd hbb hrid (by rw [hnt]; rfl) (by simp [brClean, hdef]) (fun _ => by simp [brClean, hch, hej])
      rw [hE1, hE2] at hRes; exact hRes
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRes
    have hFoldEq : foldStagedProposals s.branchRuns s.ledger brX headSha true []
        (initStagedFoldAcc s.ledger brX) (orderProposalsForEval brX.stagedClosures) =
        foldStagedProposals sClean.branchRuns sClean.ledger brClean headSha true []
        (initStagedFoldAcc sClean.ledger brClean) (orderProposalsForEval brClean.stagedClosures) := by
      have h1 := (foldStagedProposals_phase_irrel s.branchRuns s.ledger brX (.sweeping .review [] br.submittedHead)
        headSha true [] (initStagedFoldAcc s.ledger brX) (orderProposalsForEval brX.stagedClosures)).symm
      have h2 := foldStagedProposals_upsert_self_eq (ledger := s.ledger) hbr hNd (br := brClean) hbb hrid
        (by rw [hnt]; rfl) (by simp [brClean, hdef]) (fun _ => by simp [brClean, hch, hej])
        (sweptHead := headSha) (allowStale := true) (newPropIds := [])
        (acc := initStagedFoldAcc s.ledger brClean) (ps := orderProposalsForEval brClean.stagedClosures)
      exact h1.trans h2
    rw [hFoldEq] at hRes
    cases hFold : foldStagedProposals sClean.branchRuns sClean.ledger brClean headSha true []
        (initStagedFoldAcc sClean.ledger brClean) (orderProposalsForEval brClean.stagedClosures) with
    | error _ => rw [hFold] at hRes; cases hRes
    | ok acc =>
      rw [hFold] at hRes; dsimp only at hRes
      cases hUnr : NonEmptyList.ofList? (pres ++ acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
      | some rs =>
        rw [hUnr] at hRes
        apply hLiftClean
        unfold resumeAfterTwoPartUpdate
        simp only [show brClean.stagedClosures.isEmpty = false from hEmp, Bool.false_eq_true, ↓reduceIte]
        rw [hFold]; dsimp only; rw [hUnr]; exact hRes
      | none =>
        rw [hUnr] at hRes; dsimp only at hRes
        cases hUnv : acc.firstUnverified? with
        | some claim =>
          rw [hUnv] at hRes
          apply hLiftClean
          unfold resumeAfterTwoPartUpdate
          simp only [show brClean.stagedClosures.isEmpty = false from hEmp, Bool.false_eq_true, ↓reduceIte]
          rw [hFold]; dsimp only; rw [hUnr]; dsimp only; rw [hUnv]; exact hRes
        | none =>
          rw [hUnv] at hRes; dsimp only at hRes
          cases hRep : (!acc.repairDefectIds.isEmpty) with
          | false =>
            simp only [hRep, Bool.false_eq_true, ↓reduceIte] at hRes
            apply hLiftClean
            unfold resumeAfterTwoPartUpdate
            simp only [show brClean.stagedClosures.isEmpty = false from hEmp, Bool.false_eq_true, ↓reduceIte]
            rw [hFold]; dsimp only; rw [hUnr]; dsimp only; rw [hUnv]; dsimp only
            simp only [hRep, Bool.false_eq_true, ↓reduceIte]
            let nextRem := if ((normalizeCheckSteps rem).isEmpty && !swept && brX.stagedClosures.any (stagedProposalNeedsFullRecheck s.ledger.repo brX.defects)) = true then CheckStep.allCore else normalizeCheckSteps rem
            have hE1 := (enterSweepStep_phase_irrel s.branchRuns s.ledger nextSeq brX (.sweeping .review [] br.submittedHead)
              nextRem headSha nowMs).symm
            have hE2 := enterSweepStep_upsert_self_eq (runs := s.branchRuns) (ledger := s.ledger)
              (br0 := br) (br := brClean) (nextSeq := nextSeq) (nowMs := nowMs) (rem := nextRem) (head := headSha)
              hbr hNd hbb hrid (by rw [hnt]; rfl) (by simp [brClean, hdef]) (fun _ => by simp [brClean, hch, hej])
            rw [hE1, hE2] at hRes; exact hRes
          | true =>
            simp only [hRep, ↓reduceIte] at hRes
            have hLiftDisp : dispatchResumeRepair sClean sClean.ledger nextSeq brClean headSha (normalizeCheckSteps rem) nowMs enf acc = .ok (led', br', cmds) →
                CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
                br'.branch.branch = brX.branch.branch ∧
                sm1StepMono s.ledger.sm1 led'.sm1 ∧
                cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
                cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
                cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
              intro hDC
              apply hLiftClean
              unfold resumeAfterTwoPartUpdate
              simp only [show brClean.stagedClosures.isEmpty = false from hEmp, Bool.false_eq_true, ↓reduceIte]
              rw [hFold]; dsimp only; rw [hUnr]; dsimp only; rw [hUnv]; dsimp only
              simp only [hRep, ↓reduceIte]
              exact hDC
            have hDispRel :
                dispatchResumeRepair sClean sClean.ledger nextSeq brClean headSha (normalizeCheckSteps rem) nowMs enf acc = .ok (led', br', cmds) ∨
                (∃ (fixer : ActorId) (a : String), led' = s.ledger ∧ cmds = [] ∧
                  br' = { brX with
                    stagedClosures := brX.stagedClosures.filter fun p => p.fixerActor != some fixer
                    phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})"))
                      (.resumeTwoPartClosure headSha CheckStep.allCore)
                    stepStartedAtMs := nowMs
                    lastActivityAtMs := nowMs }) := by
              cases hPol : brX.policy with
              | none => unfold dispatchResumeRepair at hRes; rw [hPol] at hRes; cases hRes
              | some pol =>
                unfold dispatchResumeRepair at hRes ⊢
                rw [hPol] at hRes
                have hPolClean : brClean.policy = some pol := hPol
                rw [hPolClean]
                dsimp only at hRes ⊢
                let repairStep := inferRepairStep (normalizeCheckSteps rem)
                let chargeAutoFix := enf && (acc.anyNonOwnerRepair || brX.stagedClosures.any (fun p => !(p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive)))
                have hBody : ∀ (ur mr : Nat) (b1X b1C : BranchRunState),
                    b1C = { b1X with phase := .sweeping .review [] br.submittedHead } →
                    ((if pol.disableProjectSettings = true then
                      .ok (s.ledger, { brX with phase := .parkedForOwner (NonEmptyList.singleton (.externalFixRequired repairStep "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume")) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else if (chargeAutoFix && decide (autoFixUsedForStep brX.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep)) = true then
                      .ok (s.ledger, { brX with phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted repairStep)) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else if ur + 1 > mr then
                      .ok (s.ledger, { brX with phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted repairStep)) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else
                      match acc.firstFixer? with
                      | some fixer =>
                        match validateActorsCompatibleWithExistingCertifiers { s with ledger := s.ledger, branchRuns := upsertBranchRun s.branchRuns brX } (brX.changes.map (fun x : ChangeRecord => x.changeId)) [fixer] (some (brX, brX.stagedClosures)) with
                        | .error (.authorityRejected (.authorFixerConflict a)) =>
                          .ok (s.ledger, { brX with stagedClosures := brX.stagedClosures.filter fun p => p.fixerActor != some fixer, phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})")) (.resumeTwoPartClosure headSha CheckStep.allCore), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                        | .error e => .error e
                        | .ok () => emitRepairCommitEffect s.ledger nextSeq (if chargeAutoFix = true then { b1X with autoFixUsed := bumpAutoFixUsed b1X.autoFixUsed repairStep } else b1X) repairStep fixer headSha CheckStep.allCore nowMs
                      | none =>
                        let reasons := acc.repairDefectIds.eraseDups.map ParkingReason.missingTwoPartClosure
                        let rs := (NonEmptyList.ofList? reasons).getD (NonEmptyList.singleton (.checkerProtocolViolation .verify "instance closure required"))
                        .ok (s.ledger, { brX with phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])) : Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand)) = .ok (led', br', cmds) →
                    ((if pol.disableProjectSettings = true then
                      .ok (sClean.ledger, { brClean with phase := .parkedForOwner (NonEmptyList.singleton (.externalFixRequired repairStep "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume")) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else if (chargeAutoFix && decide (autoFixUsedForStep brClean.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep)) = true then
                      .ok (sClean.ledger, { brClean with phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted repairStep)) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else if ur + 1 > mr then
                      .ok (sClean.ledger, { brClean with phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted repairStep)) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem)), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                    else
                      match acc.firstFixer? with
                      | some fixer =>
                        match validateActorsCompatibleWithExistingCertifiers { sClean with ledger := sClean.ledger, branchRuns := upsertBranchRun sClean.branchRuns brClean } (brClean.changes.map (fun x : ChangeRecord => x.changeId)) [fixer] (some (brClean, brClean.stagedClosures)) with
                        | .error (.authorityRejected (.authorFixerConflict a)) =>
                          .ok (sClean.ledger, { brClean with stagedClosures := brClean.stagedClosures.filter fun p => p.fixerActor != some fixer, phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})")) (.resumeTwoPartClosure headSha CheckStep.allCore), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])
                        | .error e => .error e
                        | .ok () => emitRepairCommitEffect sClean.ledger nextSeq (if chargeAutoFix = true then { b1C with autoFixUsed := bumpAutoFixUsed b1C.autoFixUsed repairStep } else b1C) repairStep fixer headSha CheckStep.allCore nowMs
                      | none =>
                        let reasons := acc.repairDefectIds.eraseDups.map ParkingReason.missingTwoPartClosure
                        let rs := (NonEmptyList.ofList? reasons).getD (NonEmptyList.singleton (.checkerProtocolViolation .verify "instance closure required"))
                        .ok (sClean.ledger, { brClean with phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore), stepStartedAtMs := nowMs, lastActivityAtMs := nowMs }, [])) : Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand)) = .ok (led', br', cmds) ∨
                    (∃ (fixer : ActorId) (a : String), led' = s.ledger ∧ cmds = [] ∧
                      br' = { brX with
                        stagedClosures := brX.stagedClosures.filter fun p => p.fixerActor != some fixer
                        phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})"))
                          (.resumeTwoPartClosure headSha CheckStep.allCore)
                        stepStartedAtMs := nowMs
                        lastActivityAtMs := nowMs }) := by
                  intro ur mr b1X b1C hB1Eq hBRes
                  cases h1 : pol.disableProjectSettings with
                  | true => left; simp only [h1, ↓reduceIte] at hBRes; simp only [↓reduceIte]; exact hBRes
                  | false =>
                    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hBRes
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases h2 : (chargeAutoFix && decide (autoFixUsedForStep brX.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep)) with
                    | true => left; simp only [h2, ↓reduceIte] at hBRes; simp only [↓reduceIte]; exact hBRes
                    | false =>
                      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBRes
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      by_cases h3 : ur + 1 > mr
                      · left; simp only [h3, ↓reduceIte] at hBRes ⊢; exact hBRes
                      · simp only [h3, ↓reduceIte] at hBRes ⊢
                        cases hFix : acc.firstFixer? with
                        | none => left; rw [hFix] at hBRes; exact hBRes
                        | some fixer =>
                          rw [hFix] at hBRes; dsimp only at hBRes ⊢
                          cases hVal : validateActorsCompatibleWithExistingCertifiers
                              { s with ledger := s.ledger, branchRuns := upsertBranchRun s.branchRuns brX }
                              (brX.changes.map (fun x : ChangeRecord => x.changeId)) [fixer] (some (brX, brX.stagedClosures)) with
                          | error e =>
                            rw [hVal] at hBRes
                            cases e with
                            | authorityRejected ae =>
                              cases ae with
                              | authorFixerConflict a =>
                                dsimp only at hBRes
                                injection hBRes with hp; injection hp with h1' h2'; injection h2' with h3' h4'
                                exact .inr ⟨fixer, a, h1'.symm, h4'.symm, h3'.symm⟩
                              | _ => cases hBRes
                            | _ => cases hBRes
                          | ok u =>
                            cases u; rw [hVal] at hBRes; dsimp only at hBRes
                            have hNdX : ((upsertBranchRun s.branchRuns brX).map (·.branch.branch)).Nodup := by
                              rw [upsertBranchRun_map_branch_replace hbr hbb]; exact hNd
                            have hValClean : validateActorsCompatibleWithExistingCertifiers
                                { sClean with ledger := sClean.ledger, branchRuns := upsertBranchRun sClean.branchRuns brClean }
                                (brClean.changes.map (·.changeId)) [fixer] (some (brClean, brClean.stagedClosures)) = .ok () := by
                              have h1' := validateActorsCompat_replace_br_sweeping
                                (s := { s with ledger := s.ledger, branchRuns := upsertBranchRun s.branchRuns brX })
                                (br := brX) (br' := brClean)
                                (extra? := some (brX, brX.stagedClosures)) (extra'? := some (brClean, brClean.stagedClosures))
                                (self_mem_upsertBranchRun s.branchRuns brX) hNdX rfl rfl rfl hntX rfl ⟨rfl, rfl⟩ hVal
                              dsimp only [sClean]
                              rw [upsertBranchRun_idem s.branchRuns brClean brClean rfl]
                              rw [upsertBranchRun_idem s.branchRuns brX brClean rfl] at h1'
                              exact h1'
                            left
                            rw [hValClean]; dsimp only
                            have hB2Eq : (if chargeAutoFix = true then { b1C with autoFixUsed := bumpAutoFixUsed b1C.autoFixUsed repairStep } else b1C) =
                                { (if chargeAutoFix = true then { b1X with autoFixUsed := bumpAutoFixUsed b1X.autoFixUsed repairStep } else b1X) with
                                  phase := .sweeping .review [] br.submittedHead } := by
                              by_cases hc : chargeAutoFix = true <;> simp [hc, hB1Eq]
                            rw [hB2Eq]
                            rw [emitRepairCommitEffect_phase_irrel]
                            exact hBRes
                cases hRs : inferRepairStep (normalizeCheckSteps rem) with
                | verify =>
                  rw [hRs] at hRes; dsimp only at hRes ⊢
                  have hB := hBody brX.verifyRepairRounds pol.verifyMaxFixRounds
                    { brX with verifyRepairRounds := brX.verifyRepairRounds + 1 }
                    { brClean with verifyRepairRounds := brClean.verifyRepairRounds + 1 } rfl
                  simp only [repairStep, chargeAutoFix, hRs, hPol, hPolClean] at hB hRes ⊢
                  exact hB hRes
                | rebase =>
                  rw [hRs] at hRes; dsimp only at hRes ⊢
                  have hB := hBody brX.reviewRepairRounds pol.reviewMaxFixRounds
                    { brX with reviewRepairRounds := brX.reviewRepairRounds + 1 }
                    { brClean with reviewRepairRounds := brClean.reviewRepairRounds + 1 } rfl
                  simp only [repairStep, chargeAutoFix, hRs, hPol, hPolClean] at hB hRes ⊢
                  exact hB hRes
                | review =>
                  rw [hRs] at hRes; dsimp only at hRes ⊢
                  have hB := hBody brX.reviewRepairRounds pol.reviewMaxFixRounds
                    { brX with reviewRepairRounds := brX.reviewRepairRounds + 1 }
                    { brClean with reviewRepairRounds := brClean.reviewRepairRounds + 1 } rfl
                  simp only [repairStep, chargeAutoFix, hRs, hPol, hPolClean] at hB hRes ⊢
                  exact hB hRes
                | document =>
                  rw [hRs] at hRes; dsimp only at hRes ⊢
                  have hB := hBody brX.reviewRepairRounds pol.reviewMaxFixRounds
                    { brX with reviewRepairRounds := brX.reviewRepairRounds + 1 }
                    { brClean with reviewRepairRounds := brClean.reviewRepairRounds + 1 } rfl
                  simp only [repairStep, chargeAutoFix, hRs, hPol, hPolClean] at hB hRes ⊢
                  exact hB hRes
                | lint =>
                  rw [hRs] at hRes; dsimp only at hRes ⊢
                  have hB := hBody brX.reviewRepairRounds pol.reviewMaxFixRounds
                    { brX with reviewRepairRounds := brX.reviewRepairRounds + 1 }
                    { brClean with reviewRepairRounds := brClean.reviewRepairRounds + 1 } rfl
                  simp only [repairStep, chargeAutoFix, hRs, hPol, hPolClean] at hB hRes ⊢
                  exact hB hRes
            rcases hDispRel with hDC | ⟨fixer, a, rfl, rfl, rfl⟩
            · exact hLiftDisp hDC
            · let brNew : BranchRunState :=
                { brX with
                  stagedClosures := brX.stagedClosures.filter fun p => p.fixerActor != some fixer
                  phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})"))
                    (.resumeTwoPartClosure headSha CheckStep.allCore)
                  stepStartedAtMs := nowMs
                  lastActivityAtMs := nowMs }
              have hCore : CoreInv ownership { sClean with seqNo := nextSeq, branchRuns := upsertBranchRun sClean.branchRuns brNew } :=
                coreInv_of_meta_update_seq hInvClean hBrCleanIn (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
                  rfl rfl rfl rfl rfl rfl (fun _ => rfl)
                  hBrCleanVal.2.2.1 hBrCleanVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                  (fun hne => by
                    have hBrNe : brClean.stagedClosures ≠ [] := fun h0 => by
                      apply hne; dsimp only [brNew]; rw [show brX.stagedClosures = [] from h0]; rfl
                    obtain ⟨_, hNdS, hAllS⟩ := hBrCleanVal.2.2.2.2.2.2.2.1 hBrNe
                    exact ⟨rfl, nodup_map_filter hNdS, fun p hp => hAllS p (List.mem_filter.mp hp).1⟩)
                  hBrCleanVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                  ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                  ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                  ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (fun k hk => Nat.le_trans (hInvClean.settledSeqLe brClean hBrCleanIn k hk) (Nat.le_of_lt hNextSeq))
                  (fun _ _ h => by cases h) (hInvClean.custodyValid brClean hBrCleanIn)
              have hUp : upsertBranchRun sClean.branchRuns brNew = upsertBranchRun s.branchRuns brNew :=
                upsertBranchRun_idem s.branchRuns brClean brNew rfl
              dsimp only [sClean] at hCore
              rw [hUp] at hCore
              exact ⟨hCore, rfl, sm1StepMono_refl _ hInvClean.sm1SourcesNodup, cmds_nil_safe _⟩

theorem applyUpstreamCommitVerified_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {src : DefectSource} {forms : NonEmptyList EliminationForm}
    {landedSha headSha verifiedSha : CommitSha} {certRec : PersistedAuthorityRecord}
    {churnAck : Option NonVacuousRationale} {rem : List CheckStep}
    {commitExists isAncOrPinned : Bool} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha rem))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyUpstreamCommitVerified s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      src forms landedSha certRec churnAck headSha rem verifiedSha commitExists isAncOrPinned = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 : rem.contains .verify = true → rem.contains .lint = true := by
    have h := (hInv.recheckWF br hbr).1
    rw [hPh] at h; exact h
  have hChurnOwn : churnAck.isSome = true → certRec.wasOwnerAuthority = true := by
    intro hcs
    have hv := (hBrVal.2.2.2.2.2.2.1 pending _ hPh).2.2 src forms landedSha certRec churnAck headSha rem rfl
    rw [hcs] at hv
    exact vsa_reqOwner_true_wasOwner hv
  have hPrunePark : ∀ (reason : ParkingReason),
      let brNew : BranchRunState :=
        { brSettled with
          stagedClosures := pruneStagedForSource brSettled.defects brSettled.stagedClosures src
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
          stepStartedAtMs := nowMs }
      StepPost ownership s
        { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
          branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [] := by
    intro reason brNew
    have hSub : ∀ p ∈ pruneStagedForSource brSettled.defects brSettled.stagedClosures src, p ∈ br.stagedClosures :=
      fun p hp => (List.mem_filter.mp hp).1
    have hCoreN : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
        (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
        (fun _ _ h => by cases h)
        (fun hne => by
          have hne0 : br.stagedClosures ≠ [] := fun h0 => hne (by simp [brNew, brSettled, pruneStagedForSource, h0])
          obtain ⟨_, hnd0, hall0⟩ := hBrVal.2.2.2.2.2.2.2.1 hne0
          refine ⟨rfl, nodup_map_filter_of_nodup hnd0, fun p hp => hall0 p (hSub p hp)⟩)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
        ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCoreN (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  unfold applyUpstreamCommitVerified at hStep
  cases hVer : (verifiedSha != landedSha) with
  | true => simp only [hVer, ↓reduceIte] at hStep; cases hStep
  | false =>
    simp only [hVer, Bool.false_eq_true, ↓reduceIte] at hStep
    cases hEx : (!commitExists || !isAncOrPinned) with
    | true =>
      simp only [hEx, ↓reduceIte] at hStep
      injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      exact hPrunePark _
    | false =>
      simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hME : (br.defects.filter (fun d => d.source == src)).isEmpty with
      | true => simp only [hME, ↓reduceIte] at hStep; cases hStep
      | false =>
        simp only [hME, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership certRec false
            (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger brSettled brSettled.defects src) true with
        | error _ =>
          rw [hAuth] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          exact hPrunePark _
        | ok u =>
          rw [hAuth] at hStep; dsimp only at hStep
          let verifiedCommits' := (brSettled.verifiedUpstreamCommits ++ [landedSha]).eraseDups
          let matchingDefs := brSettled.defects.filter (fun d => d.source == src)
          let hasMatchingElimForSource : Bool :=
            brSettled.stagedClosures.any fun p =>
              p.systemicAction == .proposeEliminatedUpstream forms landedSha &&
              matchingDefs.any (fun md => md.defectId == p.defectId)
          let newStaged :=
            matchingDefs.filterMap
              (buildVerifiedElimStagedProposal s.ledger.repo brSettled.stagedClosures hasMatchingElimForSource
                forms landedSha certRec churnAck)
          let newIds := newStaged.map (·.defectId)
          let keptStaged := brSettled.stagedClosures.filter fun p => !newIds.contains p.defectId
          let allStaged := orderProposalsForEval (keptStaged ++ newStaged)
          let brStaged : BranchRunState :=
            { brSettled with
              verifiedUpstreamCommits := verifiedCommits'
              stagedClosures := allStaged }
          let brStagedClean : BranchRunState :=
            { brStaged with phase := .sweeping .review [] br.submittedHead }
          let sStagedClean : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brStagedClean }
          have hDefNd : (br.defects.map (·.defectId)).Nodup := by
            have hAllNd := hInv.defectIdsNodup
            rw [List.map_append] at hAllNd
            have hBrNd := (List.nodup_append.mp hAllNd).2.1
            rw [List.map_flatMap] at hBrNd
            exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.defects.map (·.defectId)) hBrNd hbr
          have hBuildSpec : ∀ d p,
              buildVerifiedElimStagedProposal s.ledger.repo brSettled.stagedClosures hasMatchingElimForSource
                forms landedSha certRec churnAck d = some p →
              p.defectId = d.defectId ∧
              p.systemicAction = .proposeEliminatedUpstream forms landedSha ∧
              ((∃ prev ∈ br.stagedClosures, prev.defectId = d.defectId ∧
                  p.certifierRecord = prev.certifierRecord ∧
                  p.certifierRecord = certRec ∧
                  p.instanceAction = prev.instanceAction ∧
                  p.systemicAction = prev.systemicAction ∧
                  p.fixerActor = prev.fixerActor ∧
                  (p.churnAck = prev.churnAck ∨ certRec.wasOwnerAuthority = true)) ∨
                (p.certifierRecord = certRec ∧
                 (stagedProposalReqOwner p = false ∨ certRec.wasOwnerAuthority = true) ∧
                 (∀ fx, p.fixerActor = some fx → authorityConflictsWithAuthor certRec true fx = false))) := by
            intro d p hB
            unfold buildVerifiedElimStagedProposal at hB
            dsimp only at hB
            cases hPrev : brSettled.stagedClosures.find? (fun q => q.defectId == d.defectId) with
            | none =>
              rw [hPrev] at hB; dsimp only at hB
              cases hSkip : (((matchingShippedException? s.ledger.repo d).isSome || false) &&
                  !(certRec.wasOwnerAuthority && certRec.origin == .explicitInteractive)) with
              | true => simp only [hSkip, ↓reduceIte] at hB; cases hB
              | false =>
                simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hB
                injection hB with hpEq; subst hpEq
                refine ⟨rfl, rfl, .inr ⟨rfl, ?_, fun _ h => by cases h⟩⟩
                unfold stagedProposalReqOwner
                cases hca : churnAck.isSome with
                | true => right; exact hChurnOwn hca
                | false =>
                  unfold defaultInstanceActionForDefect
                  cases hm : matchingShippedException? s.ledger.repo d with
                  | none => left; simp
                  | some ic =>
                    cases ic with
                    | fixedBeforeLanding => left; simp
                    | scopedShippedException _ _ _ _ =>
                      right
                      rw [hm] at hSkip
                      simp only [Option.isSome_some, Bool.true_or, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at hSkip
                      exact hSkip.1
            | some prev =>
              rw [hPrev] at hB; dsimp only at hB
              let stagedShippedExc := isStagedOwnerShippedException s.ledger.repo prev
              let hasShippedExc := (matchingShippedException? s.ledger.repo d).isSome || stagedShippedExc
              cases hSkip : (((matchingShippedException? s.ledger.repo d).isSome || isStagedOwnerShippedException s.ledger.repo prev) && !(certRec.wasOwnerAuthority && certRec.origin == .explicitInteractive)) with
              | true => simp only [hSkip, ↓reduceIte] at hB; cases hB
              | false =>
                simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hB
                have hOwnOfShipped : hasShippedExc = true → certRec.wasOwnerAuthority = true := by
                  intro hsh
                  dsimp only [hasShippedExc, stagedShippedExc] at hsh
                  rw [hsh] at hSkip
                  simp only [Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at hSkip
                  exact hSkip.1
                cases hSameP : (prev.systemicAction == .proposeEliminatedUpstream forms landedSha &&
                    prev.certifierRecord == certRec) with
                | true =>
                  simp only [hSameP, ↓reduceIte] at hB; injection hB with hpEq; subst hpEq
                  have h12 := (Bool.and_eq_true _ _).mp hSameP
                  have hSysEq := beq_iff_eq.mp h12.1
                  have hCertEq := beq_iff_eq.mp h12.2
                  have hPrevMem := List.mem_of_find?_eq_some hPrev
                  have hPrevId := beq_iff_eq.mp (List.find?_some (p := fun q : PersistedClosureProposal => q.defectId == d.defectId) hPrev)
                  refine ⟨hPrevId, hSysEq, .inl ⟨prev, hPrevMem, hPrevId, rfl, hCertEq, rfl, rfl, rfl, ?_⟩⟩
                  cases hca : churnAck with
                  | none => left; rfl
                  | some _ => right; exact hChurnOwn (by simp [hca])
                | false =>
                  simp only [hSameP, Bool.false_eq_true, ↓reduceIte] at hB
                  cases hKeep : (prev.systemicAction == .keepStanding && hasMatchingElimForSource) with
                  | true => simp only [hKeep, ↓reduceIte] at hB; cases hB
                  | false =>
                    simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at hB
                    injection hB with hpEq; subst hpEq
                    refine ⟨rfl, rfl, .inr ⟨rfl, ?_, ?_⟩⟩
                    · unfold stagedProposalReqOwner
                      cases hca : churnAck.isSome with
                      | true => right; exact hChurnOwn hca
                      | false =>
                        cases hSE : stagedShippedExc with
                        | true =>
                          right; exact hOwnOfShipped (by simp [hasShippedExc, hSE])
                        | false =>
                          have hSE' : isStagedOwnerShippedException s.ledger.repo prev = false := hSE
                          simp only [hSE', Bool.false_eq_true, ↓reduceIte]
                          unfold defaultInstanceActionForDefect
                          cases hm : matchingShippedException? s.ledger.repo d with
                          | none => left; simp
                          | some ic =>
                            cases ic with
                            | fixedBeforeLanding => left; simp
                            | scopedShippedException _ _ _ _ =>
                              right; exact hOwnOfShipped (by simp [hasShippedExc, hm])
                    · intro fx hfx
                      dsimp only at hfx
                      cases hpf : prev.fixerActor with
                      | none => rw [hpf] at hfx; cases hfx
                      | some fx0 =>
                        rw [hpf] at hfx
                        cases hcf : authorityConflictsWithAuthor certRec true fx0 with
                        | true => simp only [hcf, ↓reduceIte] at hfx; cases hfx
                        | false => simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hfx; injection hfx with hfxEq; subst hfxEq; exact hcf
          have hNewNd : (newStaged.map (·.defectId)).Nodup := by
            have hMatchNd : (matchingDefs.map (·.defectId)).Nodup := nodup_map_filter_of_nodup hDefNd
            have hGo : ∀ (ds : List ChangeDefect), (ds.map (·.defectId)).Nodup →
                ((ds.filterMap (buildVerifiedElimStagedProposal s.ledger.repo brSettled.stagedClosures hasMatchingElimForSource
                  forms landedSha certRec churnAck)).map (·.defectId)).Nodup := by
              intro ds
              induction ds with
              | nil => intro _; exact List.Pairwise.nil
              | cons d rest ih =>
                intro hnd
                simp only [List.map_cons, List.nodup_cons] at hnd
                dsimp only [List.filterMap]
                cases hB : buildVerifiedElimStagedProposal s.ledger.repo brSettled.stagedClosures hasMatchingElimForSource
                    forms landedSha certRec churnAck d with
                | none => exact ih hnd.2
                | some p =>
                  simp only [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ih hnd.2⟩
                  intro hMem
                  obtain ⟨q, hqFM, hqId⟩ := List.mem_map.mp hMem
                  obtain ⟨d2, hd2In, hB2⟩ := List.mem_filterMap.mp hqFM
                  have hp1 := (hBuildSpec d p hB).1
                  have hq2 := (hBuildSpec d2 q hB2).1
                  exact hnd.1 (List.mem_map.mpr ⟨d2, hd2In, hq2.symm.trans (hqId.trans hp1)⟩)
            exact hGo matchingDefs hMatchNd
          have hAllNd : (allStaged.map (·.defectId)).Nodup := by
            apply orderProposalsForEval_nodup
            rw [List.map_append, List.nodup_append]
            have hKeptNd : (keptStaged.map (·.defectId)).Nodup := by
              cases hs0 : br.stagedClosures with
              | nil => simp [keptStaged, brSettled, hs0]
              | cons _ _ =>
                have hnd0 := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs0]; intro h; cases h)).2.1
                exact nodup_map_filter_of_nodup hnd0
            refine ⟨hKeptNd, hNewNd, ?_⟩
            intro id1 hid1 id2 hid2 heq
            subst heq
            obtain ⟨p, hpK, hpId⟩ := List.mem_map.mp hid1
            rw [List.mem_filter] at hpK
            have hCont : newIds.contains p.defectId = true := (list_contains_eq_true_iff _ _).mpr (hpId.symm ▸ hid2)
            rw [hCont] at hpK
            exact Bool.false_ne_true hpK.2
          have hVsaAcross : validateSnapshotAuthority s.ledger.ownership certRec false
              (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger brSettled brSettled.defects src) true
              "stagedClosures.certifierRecord" = .ok () := vsa_of_vpar hAuth
          have hCoreStagedClean : CoreInv ownership sStagedClean :=
            coreInv_of_meta_update hInv hbr (br' := brStagedClean) rfl rfl rfl rfl rfl rfl
              (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
              (fun _ _ h => by cases h)
              (fun _ => by
                refine ⟨rfl, hAllNd, fun p hp => ?_⟩
                rw [orderProposalsForEval_mem_iff, List.mem_append] at hp
                rcases hp with hpK | hpN
                · have hpOld : p ∈ br.stagedClosures := (List.mem_filter.mp hpK).1
                  exact (hBrVal.2.2.2.2.2.2.2.1 (by intro h0; rw [h0] at hpOld; cases hpOld)).2.2 p hpOld
                · obtain ⟨d, hdM, hB⟩ := List.mem_filterMap.mp hpN
                  rw [List.mem_filter] at hdM
                  have hdSrc : d.source = src := beq_iff_eq.mp hdM.2
                  obtain ⟨hpId, hpSys, hCase⟩ := hBuildSpec d p hB
                  have hfd : br.defects.find? (fun x => x.defectId == p.defectId) = some d := by
                    rw [hpId]; exact find?_eq_some_of_mem_nodup hDefNd hdM.1
                  refine ⟨d, hfd, ?_⟩
                  have hFE : stagedProposalForElim p = true := by unfold stagedProposalForElim; rw [hpSys]
                  rcases hCase with ⟨prev, hPrevMem, hPrevId, hPC, hPCert, hPI, hPS, hPFx, hPCh⟩ | ⟨hPC, hReqOrOwn, hFxNoConf⟩
                  · have hne0 : br.stagedClosures ≠ [] := fun h0 => by rw [h0] at hPrevMem; cases hPrevMem
                    obtain ⟨d0, hfd0, hAuth0⟩ := (hBrVal.2.2.2.2.2.2.2.1 hne0).2.2 prev hPrevMem
                    have hfd0' : br.defects.find? (fun x => x.defectId == prev.defectId) = some d := by
                      rw [hPrevId]; exact find?_eq_some_of_mem_nodup hDefNd hdM.1
                    rw [hfd0'] at hfd0; injection hfd0 with hd0Eq; subst hd0Eq
                    have hFE0 : stagedProposalForElim prev = true := by unfold stagedProposalForElim; rw [← hPS, hpSys]
                    have hSW : stagedProposalSourceWide p = true := by unfold stagedProposalSourceWide; rw [hFE]; rfl
                    have hSW0 : stagedProposalSourceWide prev = true := by unfold stagedProposalSourceWide; rw [hFE0]; rfl
                    have hAuthListEq : stagedProposalAuthors s brStagedClean d p = stagedProposalAuthors s br d prev := by
                      unfold stagedProposalAuthors; rw [hSW, hSW0, hPFx]
                    rw [hAuthListEq, hFE, hPC]
                    rw [hFE0] at hAuth0
                    rcases hPCh with hChEq | hOwnT
                    · have hReqEq : stagedProposalReqOwner p = stagedProposalReqOwner prev := by
                        unfold stagedProposalReqOwner; rw [hPI, hPS, hChEq]
                      rw [hReqEq]; exact hAuth0
                    · exact vsa_owner_reqOwner_irrel (hPC.symm.trans hPCert ▸ hOwnT) hAuth0
                  · rw [hPC, hFE]
                    have hSW : stagedProposalSourceWide p = true := by unfold stagedProposalSourceWide; rw [hFE]; rfl
                    have hBaseSub : ∀ a ∈ (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
                        lookupLedgerAuthors s.ledger d.attributedChanges (brStagedClean.changes ++ brStagedClean.ejectedChanges)).eraseDups,
                        a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger brSettled brSettled.defects src := by
                      intro a ha
                      rw [mem_eraseDups_iff, List.mem_append] at ha
                      rcases ha with hEl | hCur
                      · rw [hdSrc] at hEl
                        exact eliminationAuthors_sub_activeAuthorsForSourceAcrossRuns hInv brSettled brSettled.defects src _
                          (fun r hr => ⟨List.mem_of_find?_eq_some hr, beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hr)⟩) a hEl
                      · unfold activeAuthorsForSourceAcrossRuns
                        rw [mem_eraseDups_iff]
                        simp only [List.mem_append]
                        left; left; left
                        exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdM.1, hdM.2⟩, hCur⟩
                    have hExt : validateSnapshotAuthority s.ledger.ownership certRec false
                        (stagedProposalAuthors s brStagedClean d p) true "stagedClosures.certifierRecord" = .ok () := by
                      apply vsa_extend_compat hVsaAcross
                      intro a ha
                      unfold stagedProposalAuthors at ha
                      simp only [hSW, ↓reduceIte] at ha
                      cases hfx : p.fixerActor with
                      | none =>
                        rw [hfx] at ha; exact .inl (hBaseSub a ha)
                      | some fx =>
                        rw [hfx] at ha
                        rw [mem_eraseDups_iff, List.mem_cons] at ha
                        rcases ha with rfl | hInB
                        · exact .inr (hFxNoConf a hfx)
                        · exact .inl (hBaseSub a hInB)
                    rcases hReqOrOwn with hReqF | hOwnT
                    · rw [hReqF]; exact hExt
                    · exact vsa_owner_reqOwner_irrel hOwnT hExt)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
          let postSweepUnchanged :=
            rem.isEmpty &&
            allStaged.length == brSettled.stagedClosures.length &&
            allStaged.all (fun p => brSettled.stagedClosures.contains p)
          cases hRes2 : resumeAfterTwoPartUpdate s s.ledger (s.seqNo + 1) brStaged headSha rem nowMs [] true postSweepUnchanged with
          | error _ => rw [hRes2] at hStep; cases hStep
          | ok res =>
            rcases res with ⟨led', br', cmds0⟩
            rw [hRes2] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
              resumeAfterTwoPartUpdate_phase_clean_preserves (brX := brStaged) hbr hInv.branchNamesNodup
                rfl rfl rfl rfl rfl (by rw [hPh]; rfl) (by change br.phase.isTerminal = false; rw [hPh]; rfl)
                (Nat.lt_succ_self s.seqNo) hRwf0 hCoreStagedClean hRes2
            exact stepPost_finalize_seq (Nat.le_refl _) hCore hMono hAg hPub hPush

theorem applyPublishFactsReady_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {headSha : CommitSha} {plan : PrePushSafetyPlan}
    {livePr : Option ForgePRInfo} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPublishFacts headSha))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyPublishFactsReady s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      headSha plan livePr = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  unfold applyPublishFactsReady at hStep
  replace hStep := ite_error_eq_ok hStep
  dsimp only at hStep
  cases livePr with
  | none =>
    dsimp only at hStep
    replace hStep := ite_prop_error_eq_ok hStep
    cases hStgEmp : (!br.stagedClosures.isEmpty) with
    | true => simp only [hStgEmp, ↓reduceIte] at hStep; cases hStep
    | false =>
      simp only [hStgEmp, Bool.false_eq_true, ↓reduceIte] at hStep
      have hStgNil : br.stagedClosures = [] := by
        cases hs : br.stagedClosures with
        | nil => rfl
        | cons _ _ => simp [hs] at hStgEmp
      cases hUnr : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
      | some rs =>
        rw [hUnr] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { brSettled with
            custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead headSha
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h)
            (validateSnapshotCustody_restorePipeline (hInv.custodyValid br hbr))
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | none =>
        rw [hUnr] at hStep
        have hColNil : collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects = [] :=
          (nonEmptyList_ofList?_eq_none_iff _).mp hUnr
        have hAllClosed := allClosed_of_collectUnresolved_nil hColNil
        cases hPol : brSettled.policy with
        | none => rw [hPol] at hStep; cases hStep
        | some pol =>
          rw [hPol] at hStep; dsimp only at hStep
          have hBrPolEq : { brSettled with policy := some pol } = brSettled := by
            dsimp only [brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
          rw [hBrPolEq] at hStep
          cases hWt : requireActiveWorktreeId brSettled with
          | error _ => rw [hWt] at hStep; cases hStep
          | ok wtId =>
            rw [hWt] at hStep; dsimp only at hStep
            have hWtV := requireActiveWorktreeId_valid hWt
            injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            let effectiveBase := resolveEffectiveBaseBranch pol none
            let witness := PushSafetyWitness.forNewBranch plan
            let cmd := EffectCommand.pushWithSafety brSettled.runId witness
            let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId (s.seqNo + 1) .pushSafety cmd
            let brNew : BranchRunState :=
              { brSettled with
                custody := some (.pushInProgress wtId witness.proposedHead witness.archiveRef false)
                phase := .awaitingEffect pend (.afterPush witness.proposedHead effectiveBase none)
                stepStartedAtMs := nowMs }
            have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
                rfl rfl rfl rfl rfl rfl
                (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
                (fun p tgt hph => by
                  injection hph with hpEq htEq; subst hpEq; subst htEq
                  exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
                (fun hne => absurd hStgNil hne) hBrVal.2.2.2.2.2.2.2.2.1
                (fun _ => ⟨hStgNil, fun d hd => by
                  obtain ⟨hcl, r, hr, hsr, _, _⟩ := hAllClosed d hd
                  exact ⟨hcl, List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr hsr⟩⟩⟩)
                ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun p tgt hph => by
                  injection hph with hpEq htEq; subst hpEq; subst htEq
                  refine ⟨(fun _ hcmd => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd),
                    (fun rid hm => by simp only [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm; exact (beq_iff_eq.mp hm).symm),
                    (fun rid w hcmd => ?_)⟩
                  dsimp only [pend, mkPendingEffectAtSeq, cmd] at hcmd
                  injection hcmd with _ hw; subst hw
                  exact ⟨effectiveBase, by rw [PushSafetyWitness.forNewBranch_existingPr]; rfl⟩)
                ⟨(fun _ _ _ _ h => by cases h),
                 (fun p h bs prOpt hph => by
                    injection hph with hpEq htEq; subst hpEq; injection htEq with h1 _ h3; subst h1
                    exact ⟨witness, wtId, rfl, rfl,
                      (PushSafetyWitness.forNewBranch_existingPr plan).trans h3,
                      by rw [PushSafetyWitness.forNewBranch_prePushAttested]; rfl,
                      fun _ hPr => by rw [← h3] at hPr; cases hPr⟩)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (fun k hk => Nat.le_trans (hSetLe k hk) (Nat.le_succ s.seqNo))
                (fun p tgt hph => by
                  injection hph with hpEq htEq; subst hpEq; subst htEq
                  exact ⟨Nat.le_refl _, not_mem_settled_of_gt hSetLe (Nat.lt_succ_self s.seqNo),
                    by simp [pend, mkPendingEffectAtSeq, cmd, validatePendingEffectCommand, brNew], rfl,
                    fun _ _ _ _ _ _ _ h => by cases h⟩)
                (validateSnapshotCustody_pushInProgress_of_valid hWtV)
            have hAg : cmdsAgentSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro spec hmem; rcases List.mem_cons.mp hmem with h | h; cases h; cases h
            have hPub : cmdsPublishSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro rid hAny
              simp only [List.any_cons, List.any_nil, Bool.or_false, pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hAny
              exact ⟨brNew, self_mem_upsertBranchRun s.branchRuns brNew, beq_iff_eq.mp hAny, hAllClosed⟩
            have hPush : cmdsPushSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro rid w hmem
              rcases List.mem_cons.mp hmem with h | h
              · injection h with _ hwEq; subst hwEq
                rw [PushSafetyWitness.forNewBranch_plan, PushSafetyWitness.forNewBranch_existingPr]
                exact ⟨plan.isClean, plan.archiveValid, fun _ hPr => by cases hPr⟩
              · cases h
            have hFin := stepPost_finalize_seq (s := s) (nowMs := nowMs) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
            have hBrEq : { brNew with lastActivityAtMs := nowMs } =
                { brSettled with
                  policy := some pol,
                  custody := some (.pushInProgress wtId witness.proposedHead witness.archiveRef false),
                  phase := .awaitingEffect pend (.afterPush witness.proposedHead effectiveBase none),
                  stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
              dsimp only [brNew, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
            rw [hBrEq] at hFin; exact hFin
  | some pr =>
    dsimp only at hStep
    cases hPrBr : (pr.branch != br.branch.branch) with
    | true => simp only [hPrBr, ↓reduceIte] at hStep; cases hStep
    | false =>
      simp only [hPrBr, Bool.false_eq_true, ↓reduceIte] at hStep
      replace hStep := ite_prop_error_eq_ok hStep
      cases hStgEmp : (!br.stagedClosures.isEmpty) with
      | true => simp only [hStgEmp, ↓reduceIte] at hStep; cases hStep
      | false =>
        simp only [hStgEmp, Bool.false_eq_true, ↓reduceIte] at hStep
        have hStgNil : br.stagedClosures = [] := by
          cases hs : br.stagedClosures with
          | nil => rfl
          | cons _ _ => simp [hs] at hStgEmp
        cases hUnr : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
        | some rs =>
          rw [hUnr] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          let brNew : BranchRunState :=
            { brSettled with
              custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead headSha
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
              stepStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
              (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
              (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              hSetLe (fun _ _ h => by cases h)
              (validateSnapshotCustody_restorePipeline (hInv.custodyValid br hbr))
          exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        | none =>
          rw [hUnr] at hStep
          have hColNil : collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects = [] :=
            (nonEmptyList_ofList?_eq_none_iff _).mp hUnr
          have hAllClosed := allClosed_of_collectUnresolved_nil hColNil
          cases hPol : brSettled.policy with
          | none => rw [hPol] at hStep; cases hStep
          | some pol =>
            rw [hPol] at hStep; dsimp only at hStep
            injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            let effectiveBase := resolveEffectiveBaseBranch pol (some pr)
            let cmd := EffectCommand.writePrePushAttestation brSettled.runId pr.prRef plan.proposedHead
            let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId (s.seqNo + 1) .prePushAttest cmd
            let brNew : BranchRunState :=
              { brSettled with
                phase := .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef effectiveBase)
                stepStartedAtMs := nowMs }
            have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
                rfl rfl rfl rfl rfl rfl
                (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
                (fun p tgt hph => by
                  injection hph with hpEq htEq; subst hpEq; subst htEq
                  exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
                (fun hne => absurd hStgNil hne) hBrVal.2.2.2.2.2.2.2.2.1
                (fun _ => ⟨hStgNil, fun d hd => by
                  obtain ⟨hcl, r, hr, hsr, _, _⟩ := hAllClosed d hd
                  exact ⟨hcl, List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr hsr⟩⟩⟩)
                ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun p tgt hph => by
                  injection hph with hpEq _; subst hpEq
                  exact ⟨(fun _ hcmd => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd),
                    (fun rid hm => by simp only [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm; exact (beq_iff_eq.mp hm).symm),
                    (fun _ _ hcmd => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd)⟩)
                ⟨(fun p pl prR bs hph => by
                    injection hph with hpEq htEq; subst hpEq; injection htEq with h1 h2 _; subst h1; subst h2
                    exact ⟨rfl, rfl, rfl, rfl⟩),
                 (fun _ _ _ _ h => by cases h)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (fun k hk => Nat.le_trans (hSetLe k hk) (Nat.le_succ s.seqNo))
                (fun p tgt hph => by
                  injection hph with hpEq htEq; subst hpEq; subst htEq
                  exact ⟨Nat.le_refl _, not_mem_settled_of_gt hSetLe (Nat.lt_succ_self s.seqNo),
                    by simp [pend, mkPendingEffectAtSeq, cmd, validatePendingEffectCommand, brNew], rfl,
                    fun _ _ _ _ _ _ _ h => by cases h⟩)
                (hInv.custodyValid br hbr)
            have hAg : cmdsAgentSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro spec hmem; rcases List.mem_cons.mp hmem with h | h; cases h; cases h
            have hPub : cmdsPublishSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro rid hAny
              simp only [List.any_cons, List.any_nil, Bool.or_false, pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hAny
              exact ⟨brNew, self_mem_upsertBranchRun s.branchRuns brNew, beq_iff_eq.mp hAny, hAllClosed⟩
            have hPush : cmdsPushSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro rid w hmem; rcases List.mem_cons.mp hmem with h | h; cases h; cases h
            have hFin := stepPost_finalize_seq (s := s) (nowMs := nowMs) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
            have hBrEq : { brNew with lastActivityAtMs := nowMs } =
                { brSettled with
                  policy := some pol,
                  phase := .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef effectiveBase),
                  stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
              dsimp only [brNew, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
            rw [hBrEq] at hFin; exact hFin

theorem applyPrePushAttestationWritten_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey} {plan : PrePushSafetyPlan}
    {expectedPr attestedPr : PullRequestRef} {baseBranch : String} {attestedHead : CommitSha}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPrePushAttestation plan expectedPr baseBranch))
    (hKeyEq : pending.idempotencyKey = key)
    (hAttKey : ∃ k ∈ br.settledEffects ++ [key], k.repo = s.ledger.repo ∧ k.runId = br.runId ∧ k.tag = .prePushAttest)
    (hStep : applyPrePushAttestationWritten s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      plan expectedPr baseBranch attestedPr attestedHead = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  unfold applyPrePushAttestationWritten at hStep
  replace hStep := ite_error_eq_ok hStep
  replace hStep := ite_error_eq_ok hStep
  dsimp only at hStep
  replace hStep := ite_prop_error_eq_ok hStep
  cases hStgEmp : (!br.stagedClosures.isEmpty) with
  | true => simp only [hStgEmp, ↓reduceIte] at hStep; cases hStep
  | false =>
    simp only [hStgEmp, Bool.false_eq_true, ↓reduceIte] at hStep
    have hStgNil : br.stagedClosures = [] := by
      cases hs : br.stagedClosures with
      | nil => rfl
      | cons _ _ => simp [hs] at hStgEmp
    cases hUnr : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
    | some rs =>
      rw [hUnr] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      let brNew : BranchRunState :=
        { brSettled with
          custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead plan.proposedHead
          phase := .parkedForOwner rs (.resumeTwoPartClosure plan.proposedHead [])
          stepStartedAtMs := nowMs }
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
          (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
          (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          hSetLe (fun _ _ h => by cases h)
          (validateSnapshotCustody_restorePipeline (hInv.custodyValid br hbr))
      exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    | none =>
      rw [hUnr] at hStep
      have hColNil : collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects = [] :=
        (nonEmptyList_ofList?_eq_none_iff _).mp hUnr
      have hAllClosed := allClosed_of_collectUnresolved_nil hColNil
      cases hWt : requireActiveWorktreeId brSettled with
      | error _ => rw [hWt] at hStep; cases hStep
      | ok wtId =>
        rw [hWt] at hStep; dsimp only at hStep
        have hWtV := requireActiveWorktreeId_valid hWt
        injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let witness := PushSafetyWitness.afterVerifiedAttestation plan expectedPr
        let cmd := EffectCommand.pushWithSafety brSettled.runId witness
        let nextPend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId (s.seqNo + 1) .pushSafety cmd
        let brNew : BranchRunState :=
          { brSettled with
            custody := some (.pushInProgress wtId witness.proposedHead witness.archiveRef true)
            phase := .awaitingEffect nextPend (.afterPush witness.proposedHead baseBranch witness.existingPr)
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
            rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
            (fun p tgt hph => by
              injection hph with hpEq htEq; subst hpEq; subst htEq
              exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun hne => absurd hStgNil hne) hBrVal.2.2.2.2.2.2.2.2.1
            (fun _ => ⟨hStgNil, fun d hd => by
              obtain ⟨hcl, r, hr, hsr, _, _⟩ := hAllClosed d hd
              exact ⟨hcl, List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr hsr⟩⟩⟩)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hpEq htEq; subst hpEq; subst htEq
              refine ⟨(fun _ hcmd => by dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd),
                (fun rid hm => by simp only [nextPend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm; exact (beq_iff_eq.mp hm).symm),
                (fun rid w hcmd => ?_)⟩
              dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd
              injection hcmd with _ hw; subst hw
              exact ⟨baseBranch, rfl⟩)
            ⟨(fun _ _ _ _ h => by cases h),
             (fun p h bs prOpt hph => by
                injection hph with hpEq htEq; subst hpEq; injection htEq with h1 _ h3; subst h1
                exact ⟨witness, wtId, rfl, rfl, h3,
                  by rw [PushSafetyWitness.afterVerifiedAttestation_prePushAttested]; rfl,
                  fun prR _ => ⟨PushSafetyWitness.afterVerifiedAttestation_prePushAttested plan expectedPr, hAttKey⟩⟩)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hSetLe k hk) (Nat.le_succ s.seqNo))
            (fun p tgt hph => by
              injection hph with hpEq htEq; subst hpEq; subst htEq
              exact ⟨Nat.le_refl _, not_mem_settled_of_gt hSetLe (Nat.lt_succ_self s.seqNo),
                by simp [nextPend, mkPendingEffectAtSeq, cmd, validatePendingEffectCommand, brNew], rfl,
                fun _ _ _ _ _ _ _ h => by cases h⟩)
            (validateSnapshotCustody_pushInProgress_of_valid hWtV)
        have hAg : cmdsAgentSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [nextPend.command] := by
          intro spec hmem; rcases List.mem_cons.mp hmem with h | h; cases h; cases h
        have hPub : cmdsPublishSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [nextPend.command] := by
          intro rid hAny
          simp only [List.any_cons, List.any_nil, Bool.or_false, nextPend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hAny
          exact ⟨brNew, self_mem_upsertBranchRun s.branchRuns brNew, beq_iff_eq.mp hAny, hAllClosed⟩
        have hPush : cmdsPushSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [nextPend.command] := by
          intro rid w hmem
          rcases List.mem_cons.mp hmem with h | h
          · injection h with hRid hwEq; subst hRid; subst hwEq
            refine ⟨?_, ?_, fun prR _ =>
              ⟨PushSafetyWitness.afterVerifiedAttestation_prePushAttested plan expectedPr,
               brNew, self_mem_upsertBranchRun s.branchRuns brNew, rfl, ⟨wtId, rfl⟩, hAttKey⟩⟩
            · rw [PushSafetyWitness.afterVerifiedAttestation_plan]; exact plan.isClean
            · rw [PushSafetyWitness.afterVerifiedAttestation_plan]; exact plan.archiveValid
          · cases h
        exact stepPost_finalize_seq (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem applyPushSucceeded_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {proposedHead pushedHead : CommitSha} {baseBranch : String}
    {prOpt : Option PullRequestRef} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPush proposedHead baseBranch prOpt))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyPushSucceeded s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      proposedHead baseBranch pushedHead = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
  unfold applyPushSucceeded at hStep
  replace hStep := ite_error_eq_ok hStep
  injection hStep with hEq; unfold finalizeTransition at hEq
  injection hEq with hS hC; subst hS; subst hC
  let cmd := EffectCommand.publishPullRequest brSettled.runId brSettled.branch baseBranch pushedHead brSettled.closingRefs
  let nextPend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId (s.seqNo + 1) .publishPr cmd
  let brNew : BranchRunState :=
    { brSettled with
      phase := .awaitingEffect nextPend (.afterPublishPR pushedHead)
      stepStartedAtMs := nowMs }
  have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
    coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
      rfl rfl rfl rfl rfl rfl
      (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
      (fun p tgt hph => by
        injection hph with hpEq htEq; subst hpEq; subst htEq
        exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
      (fun hne => absurd hClosed.1 hne) hBrVal.2.2.2.2.2.2.2.2.1
      (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
      (fun p tgt hph => by
        injection hph with hpEq _; subst hpEq
        exact ⟨(fun _ hcmd => by dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd),
          (fun _ hm => by simp [nextPend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm),
          (fun _ _ hcmd => by dsimp only [nextPend, mkPendingEffectAtSeq, cmd] at hcmd; cases hcmd)⟩)
      ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
      ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun k hk => Nat.le_trans (hSetLe k hk) (Nat.le_succ s.seqNo))
      (fun p tgt hph => by
        injection hph with hpEq htEq; subst hpEq; subst htEq
        exact ⟨Nat.le_refl _, not_mem_settled_of_gt hSetLe (Nat.lt_succ_self s.seqNo),
          by simp [nextPend, mkPendingEffectAtSeq, cmd, validatePendingEffectCommand, brNew], rfl,
          fun _ _ _ _ _ _ _ h => by cases h⟩)
      (hInv.custodyValid br hbr)
  have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
    { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } nextPend.command
    (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
  exact stepPost_finalize_seq (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem applyPushCasConflict_ne_idempotentNoOp
    {P : Prop} {s s0 : KernelState} {nowMs : Nat} {brSettled : BranchRunState} {proposedHead : CommitSha}
    (h : applyPushCasConflict s nowMs brSettled proposedHead = .ok (.idempotentNoOp s0)) : P := by
  unfold applyPushCasConflict at h
  cases hW : requireActiveWorktreeId brSettled with
  | error _ => rw [hW] at h; cases h
  | ok _ => rw [hW] at h; exact not_idempotentNoOp_of_eq_finalize h

theorem applyPushCasConflict_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {proposedHead : CommitSha} {baseBranch : String}
    {prOpt : Option PullRequestRef} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPush proposedHead baseBranch prOpt))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyPushCasConflict s nowMs
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      proposedHead = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
  unfold applyPushCasConflict at hStep
  cases hWt : requireActiveWorktreeId brSettled with
  | error _ => rw [hWt] at hStep; cases hStep
  | ok wtId =>
    rw [hWt] at hStep; dsimp only at hStep
    have hWtV := requireActiveWorktreeId_valid hWt
    injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    let arch := match brSettled.custody with
      | some (.pushInProgress _ _ a _) => a
      | some (.strandedRecoverable _ _ a _) => a
      | _ => pendingArchiveRef
    let reason := ParkingReason.pushSafetyBlocked "remote ref advanced concurrently; CAS refused force overwrite"
    let brNew : BranchRunState :=
      { brSettled with
        custody := some (.strandedRecoverable wtId proposedHead arch .diverged)
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumePublish proposedHead)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
        (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
        (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne) hBrVal.2.2.2.2.2.2.2.2.1
        (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_strandedRecoverable_of_valid hWtV)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2

theorem applyPullRequestPublished_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {headSha pubHead : CommitSha} {prRef : PullRequestRef}
    {attestOk closesOk : Bool} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPublishPR headSha))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyPullRequestPublished s nowMs (s.seqNo + 1)
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      headSha prRef pubHead attestOk closesOk = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
  unfold applyPullRequestPublished at hStep
  replace hStep := ite_error_eq_ok hStep
  replace hStep := ite_error_eq_ok hStep
  replace hStep := ite_error_eq_ok hStep
  cases hPol : brSettled.policy with
  | none => rw [hPol] at hStep; cases hStep
  | some pol =>
    rw [hPol] at hStep; dsimp only at hStep
    cases hNoCi : pol.noCi with
    | true =>
      simp only [hNoCi, ↓reduceIte] at hStep
      let brPol : BranchRunState := { brSettled with policy := some pol }
      have hBrPolEq : brPol = brSettled := by
        dsimp only [brPol, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
      let withOverride := hasBranchRunOverride brPol
      let termOutcome : TerminalOutcomeKind :=
        if brPol.defects.isEmpty && !withOverride then
          .cleanPass headSha (some prRef)
        else
          .passedWithClosure headSha (some prRef) withOverride
      have hTermCons : match termOutcome with
          | .cleanPass _ _ => brPol.defects = [] ∧ hasBranchRunOverride brPol = false
          | .passedWithClosure _ _ pOv => (brPol.defects ≠ [] ∨ hasBranchRunOverride brPol = true) ∧ pOv = hasBranchRunOverride brPol
          | .aborted _ _ => True := by
        dsimp only [termOutcome]
        cases hCl : (brPol.defects.isEmpty && !withOverride) with
        | true =>
          simp only [↓reduceIte]
          have h12 := (Bool.and_eq_true _ _).mp hCl
          exact ⟨(by cases hDef : brPol.defects with | nil => rfl | cons _ _ => simp [hDef] at h12),
                 (by dsimp only [hasBranchRunOverride]; cases hv : withOverride <;> simp_all [withOverride, hasBranchRunOverride])⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, rfl⟩
          cases hDef : brPol.defects with
          | nil =>
            simp only [hDef, List.isEmpty_nil, Bool.true_and, Bool.not_eq_false'] at hCl
            exact .inr hCl
          | cons _ _ => exact .inl (fun h => by cases h)
      exact scheduleCleanupOrParkForSafety_preserves (br0 := brPol) hInv hbr rfl rfl rfl rfl rfl rfl
        (by rw [hPh]; rfl) (by rw [hBrPolEq]; exact hBrVal.2.2.1) hSetV hSetLe hClosed.1 hBrVal.2.2.2.2.2.2.2.2.1
        hClosed.2 hTermCons (hInv.custodyValid br hbr) hStep
    | false =>
      simp only [hNoCi, Bool.false_eq_true, ↓reduceIte] at hStep
      injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      let brNew : BranchRunState :=
        { brSettled with
          phase := .awaitingCI headSha prRef
          ciPollAttempts := 0
          stepStartedAtMs := nowMs }
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl
          (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetV
          (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne) hBrVal.2.2.2.2.2.2.2.2.1
          (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
      have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
        { s with branchRuns := upsertBranchRun s.branchRuns brNew } (.pollForgeCI brSettled.runId prRef headSha)
        (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
      have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      have hBrEq : { brNew with lastActivityAtMs := nowMs } =
          { brSettled with
            policy := some pol,
            phase := .awaitingCI headSha prRef,
            ciPollAttempts := 0,
            stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
        dsimp only [brNew, brSettled] at hPol ⊢; cases br; dsimp only at hPol ⊢; rw [hPol]
      rw [hBrEq] at hFin; exact hFin

theorem applyWorktreeCleaned_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey} {termOutcome : TerminalOutcomeKind}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterCleanup termOutcome))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyWorktreeCleaned s nowMs
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      termOutcome = .appended s' cmds) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hConsOld := hBrVal.2.2.2.2.2.2.2.2.2.2.2
  rw [hPh] at hConsOld
  have hStgNil : br.stagedClosures = [] := by
    cases hs : br.stagedClosures with
    | nil => rfl
    | cons _ _ =>
      have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1
      rw [hPh] at hAl; cases hAl
  unfold applyWorktreeCleaned at hStep
  cases termOutcome with
  | cleanPass headSha prRef =>
    dsimp only [finalizeTransition] at hStep
    injection hStep with hS hC; subst hS; subst hC
    have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
    let ledDone : RepoLedger :=
      { s.ledger with
        passedChangeSets := (s.ledger.passedChangeSets ++ [brSettled.changeSetId]).eraseDups
        totalPassedChangeSets := s.ledger.totalPassedChangeSets + 1
        pass1CleanChangeSets := s.ledger.pass1CleanChangeSets + 1 }
    have hInvLed : CoreInv ownership { s with ledger := ledDone } :=
      coreInv_of_ledger_passedChangeSets hInv rfl rfl rfl rfl rfl rfl (fun cs hcs =>
        (list_contains_eq_true_iff _ _).mpr ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ ((list_contains_eq_true_iff _ _).mp hcs))))
    let brDone : BranchRunState :=
      { brSettled with
        custody := some (.custodyReturned headSha none)
        phase := .cleanPass headSha prRef
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with ledger := ledDone, branchRuns := upsertBranchRun s.branchRuns brDone } :=
      coreInv_of_meta_update (s := { s with ledger := ledDone }) hInvLed hbr (br' := brDone)
        rfl rfl rfl rfl rfl rfl (fun h => by cases h)
        (hInvLed.branchRunsValid br hbr).2.2.1 hSetV
        (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed)
        ⟨(fun _ _ _ h => by cases h), hConsOld⟩ (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) rfl
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | passedWithClosure headSha prRef ov =>
    dsimp only [finalizeTransition] at hStep
    injection hStep with hS hC; subst hS; subst hC
    have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
    let ledDone : RepoLedger :=
      { s.ledger with
        passedChangeSets := (s.ledger.passedChangeSets ++ [brSettled.changeSetId]).eraseDups
        totalPassedChangeSets := s.ledger.totalPassedChangeSets + 1 }
    have hInvLed : CoreInv ownership { s with ledger := ledDone } :=
      coreInv_of_ledger_passedChangeSets hInv rfl rfl rfl rfl rfl rfl (fun cs hcs =>
        (list_contains_eq_true_iff _ _).mpr ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ ((list_contains_eq_true_iff _ _).mp hcs))))
    let brDone : BranchRunState :=
      { brSettled with
        custody := some (.custodyReturned headSha none)
        phase := .passedWithClosure headSha prRef ov
        passedWithOverride := ov
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with ledger := ledDone, branchRuns := upsertBranchRun s.branchRuns brDone } :=
      coreInv_of_meta_update (s := { s with ledger := ledDone }) hInvLed hbr (br' := brDone)
        rfl rfl rfl rfl rfl rfl (fun h => by cases h)
        (hInvLed.branchRunsValid br hbr).2.2.1 hSetV
        (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hConsOld.2 (fun _ => hClosed)
        ⟨(fun _ _ _ h => by cases h), hConsOld⟩ (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) rfl
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | aborted reason heldHead =>
    dsimp only [finalizeTransition] at hStep
    injection hStep with hS hC; subst hS; subst hC
    let brDone : BranchRunState :=
      { brSettled with
        custody := some (.custodyReturned heldHead none)
        phase := .aborted reason heldHead
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brDone } :=
      coreInv_of_meta_update hInv hbr (br' := brDone) rfl rfl rfl rfl rfl rfl (fun h => by cases h)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) rfl
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2

theorem applyEffectFailed_ne_idempotentNoOp
    {P : Prop} {s s0 : KernelState} {nowMs : Nat} {brSettled : BranchRunState}
    {target : EffectResumeTarget} {detail : String}
    (h : applyEffectFailed s nowMs brSettled target detail = .ok (.idempotentNoOp s0)) : P := by
  unfold applyEffectFailed at h
  cases target with
  | afterPush _ _ _ =>
    dsimp only at h
    cases hW : requireActiveWorktreeId brSettled with
    | error _ => rw [hW] at h; cases h
    | ok _ => rw [hW] at h; exact not_idempotentNoOp_of_eq_finalize h
  | afterPolicyLoad | afterWorktreePrepare | afterResweepWorktree _ _ _ _ | afterRebase _ _ | afterRepairCommit _ _ _
  | afterVerifyUpstreamCommit _ _ _ _ _ _ _ | afterPublishFacts _
  | afterPrePushAttestation _ _ _ | afterPublishPR _ | afterCleanup _ =>
    exact not_idempotentNoOp_of_eq_finalize h

theorem applyEffectFailed_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey} {target : EffectResumeTarget} {detail : String}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending target)
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : applyEffectFailed s nowMs
      { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
      target detail = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  let brSettled : BranchRunState :=
    { br with settledEffects := br.settledEffects ++ [key], reconcileAttempts := 0, lastActivityAtMs := nowMs }
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetV, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 := (hInv.recheckWF br hbr).1
  rw [hPh] at hRwf0
  unfold applyEffectFailed at hStep
  cases target with
  | afterPolicyLoad =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hStgNil : br.stagedClosures = [] := by
      cases hs : br.stagedClosures with
      | nil => rfl
      | cons _ _ => have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1; rw [hPh] at hAl; cases hAl
    let brNew : BranchRunState :=
      { brSettled with phase := .aborted s!"trusted policy load failed: {detail}" (currentHeadOfRun brSettled), stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => by cases h)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterWorktreePrepare =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hStgNil : br.stagedClosures = [] := by
      cases hs : br.stagedClosures with
      | nil => rfl
      | cons _ _ => have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1; rw [hPh] at hAl; cases hAl
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"worktree prepare failed: {detail}"))
          (.resumeWorktreePrepare brSettled.submittedHead)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), hStgNil⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterResweepWorktree parkedHead targetHead pendingRecheck repairStep =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    let brNew : BranchRunState :=
      { brSettled with
        verifiedUpstreamCommits := []
        custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"author re-sweep worktree prepare failed: {detail}"))
          (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h)
        (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterRebase baseHead pendingRecheck =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    let brNew : BranchRunState :=
      { brSettled with
        stagedClosures := []
        verifiedUpstreamCommits := []
        custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"rebase failed: {detail}"))
          (.resumeSweepStep .rebase baseHead (normalizeCheckSteps pendingRecheck))
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterRepairCommit baseHead nextRecheck _ =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    let normRecheck := normalizeCheckSteps nextRecheck
    let firstStep := (nextSweepStep? normRecheck).getD .rebase
    let brNew : BranchRunState :=
      { brSettled with
        stagedClosures := []
        verifiedUpstreamCommits := []
        custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"repair commit failed: {detail}"))
          (.resumeSweepStep firstStep baseHead normRecheck)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf nextRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterVerifyUpstreamCommit _ _ _ _ _ headSha rem =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"upstream commit verification failed: {detail}"))
          (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h)
        (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterPublishFacts headSha =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"publish facts preparation failed: {detail}"))
          (.resumePublish headSha)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterPrePushAttestation plan _ _ =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"pre-push attestation failed: {detail}"))
          (.resumePublish plan.proposedHead)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterPush proposedHead _ _ =>
    dsimp only at hStep
    cases hWt : requireActiveWorktreeId brSettled with
    | error _ => rw [hWt] at hStep; cases hStep
    | ok wtId =>
      rw [hWt] at hStep; dsimp only at hStep
      have hWtV := requireActiveWorktreeId_valid hWt
      injection hStep with hEq; unfold finalizeTransition at hEq
      injection hEq with hS hC; subst hS; subst hC
      have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
      let arch := match brSettled.custody with
        | some (.pushInProgress _ _ a _) => a
        | some (.strandedRecoverable _ _ a _) => a
        | _ => pendingArchiveRef
      let brNew : BranchRunState :=
        { brSettled with
          custody := some (.strandedRecoverable wtId proposedHead arch .unknown)
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"push failed: {detail}"))
            (.resumePublish proposedHead)
          stepStartedAtMs := nowMs }
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
          hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
          (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          hSetLe (fun _ _ h => by cases h)
          (validateSnapshotCustody_strandedRecoverable_of_valid hWtV)
      exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterPublishPR headSha =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"pull request publish failed: {detail}"))
          (.resumePublish headSha)
        stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | afterCleanup termOutcome =>
    dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
    injection hEq with hS hC; subst hS; subst hC
    have hStgNil : br.stagedClosures = [] := by
      cases hs : br.stagedClosures with
      | nil => rfl
      | cons _ _ => have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1; rw [hPh] at hAl; cases hAl
    have hConsOld := hBrVal.2.2.2.2.2.2.2.2.2.2.2
    rw [hPh] at hConsOld
    let brNew : BranchRunState :=
      { brSettled with
        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"worktree cleanup failed: {detail}"))
          (.resumeCleanup termOutcome)
        stepStartedAtMs := nowMs }
    have hReqCl : requiresClosedDefectsForPhase brNew.phase = true →
        brNew.stagedClosures = [] ∧ ∀ d ∈ brNew.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true := by
      intro hreq
      apply hBrVal.2.2.2.2.2.2.2.2.2.1
      rw [hPh]
      cases termOutcome <;> exact hreq
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetV (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
        hBrVal.2.2.2.2.2.2.2.2.1 hReqCl
        ⟨(fun _ _ _ h => by cases h), by dsimp only [brNew]; cases termOutcome <;> exact hConsOld⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2

theorem applyEffectCompleted_preserves
    {ownership : RepoOwnership} {s : KernelState} {nowMs : Nat}
    {key : IdempotencyKey} {outcome : EffectOutcome} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s)
    (hStep : applyEffectCompleted s nowMs key outcome = .ok disp) :
    StepDispPost ownership s disp := by
  unfold applyEffectCompleted at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep
    have hbr := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    cases hSett : br.settledEffects.contains key with
    | true =>
      simp only [hSett, ↓reduceIte] at hStep
      injection hStep with hEq; subst hEq; rfl
    | false =>
      simp only [hSett, Bool.false_eq_true, ↓reduceIte] at hStep
      replace hStep := ite_prop_error_eq_ok hStep
      cases hPh : br.phase with
      | awaitingEffect pending target =>
        rw [hPh] at hStep
        cases hKeyNe : (pending.idempotencyKey != key) with
        | true => simp only [hKeyNe, ↓reduceIte] at hStep; cases hStep
        | false =>
          simp only [hKeyNe, Bool.false_eq_true, ↓reduceIte] at hStep
          have hKeyEq : pending.idempotencyKey = key := by simpa [bne_iff_ne] using hKeyNe
          have hKeyValid : key.repo = s.ledger.repo ∧ key.runId = br.runId := by
            have hp := hBrVal.2.2.2.2.2.2.1 pending target hPh
            rw [hKeyEq] at hp; exact ⟨hp.1, hp.2.1⟩
          let brSettled : BranchRunState :=
            { br with
              settledEffects := br.settledEffects ++ [key]
              reconcileAttempts := 0
              lastActivityAtMs := nowMs }
          have hSetEq : { br with
              phase := .awaitingEffect pending target,
              settledEffects := br.settledEffects ++ [key],
              reconcileAttempts := 0,
              lastActivityAtMs := nowMs } = brSettled := by
            simp only [brSettled, ← hPh]
          rw [hSetEq] at hStep
          cases target with
          | afterPolicyLoad =>
            cases outcome with
            | policyLoaded pol =>
              cases disp with
              | idempotentNoOp s' =>
                unfold applyPolicyLoaded at hStep
                replace hStep := ite_error_eq_ok hStep; replace hStep := ite_error_eq_ok hStep
                exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyPolicyLoaded_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterWorktreePrepare =>
            cases outcome with
            | worktreePrepared wtId headSha cleanliness =>
              cases disp with
              | idempotentNoOp _ =>
                dsimp only at hStep
                unfold applyWorktreePrepared at hStep
                cases hW : validateWorktreeId wtId with
                | error _ => rw [hW] at hStep; cases hStep
                | ok _ =>
                  rw [hW] at hStep; dsimp only at hStep
                  replace hStep := ite_error_eq_ok hStep
                  cases hCl : (cleanliness != .clean) with
                  | true => simp only [hCl, ↓reduceIte] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                  | false =>
                    simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
                    cases hE : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) _ CheckStep.allCore headSha nowMs with
                    | error _ => rw [hE] at hStep; cases hStep
                    | ok res => rcases res with ⟨_, _, _⟩; rw [hE] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyWorktreePrepared_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterResweepWorktree parkedHead targetHead pendingRecheck repairStep =>
            cases outcome with
            | resweepWorktreePrepared obsHead cl prepOk mods =>
              cases disp with
              | idempotentNoOp _ =>
                dsimp only at hStep
                unfold applyResweepWorktreePrepared at hStep
                cases hP : brSettled.policy with
                | none => rw [hP] at hStep; cases hStep
                | some pol =>
                  rw [hP] at hStep; dsimp only at hStep
                  cases hU : (cl != .clean || !prepOk) with
                  | true => simp only [hU, ↓reduceIte] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                  | false =>
                    simp only [hU, Bool.false_eq_true, ↓reduceIte] at hStep
                    cases hHM : (obsHead != targetHead) with
                    | true => simp only [hHM, ↓reduceIte] at hStep; cases hStep
                    | false =>
                      simp only [hHM, Bool.false_eq_true, ↓reduceIte] at hStep
                      cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | some _ => rw [hMP] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                      | none =>
                        rw [hMP] at hStep; dsimp only at hStep
                        cases repairStep <;> dsimp only at hStep <;>
                        (split at hStep
                         · exact not_idempotentNoOp_of_eq_finalize hStep
                         · split at hStep
                           · cases hStep
                           · exact not_idempotentNoOp_of_eq_finalize hStep)
              | appended s' cmds =>
                exact applyResweepWorktreePrepared_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterRebase baseHead pendingRecheck =>
            cases outcome with
            | rebaseCompleted newHead cleanliness targetBaseAnc custodyPres modifiedPaths =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyRebaseCompleted at hStep
                cases hP : brSettled.policy with
                | none => rw [hP] at hStep; cases hStep
                | some pol =>
                  rw [hP] at hStep; dsimp only at hStep
                  cases hBad : (cleanliness != .clean || !targetBaseAnc || !custodyPres) with
                  | true => simp only [hBad, ↓reduceIte] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                  | false =>
                    simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
                    cases hPr : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                    | some _ => rw [hPr] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                    | none =>
                      rw [hPr] at hStep; dsimp only at hStep
                      cases hA : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) _ .rebase _ newHead nowMs with
                      | error _ => rw [hA] at hStep; cases hStep
                      | ok res => rcases res with ⟨_, _, _⟩; rw [hA] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyRebaseCompleted_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterRepairCommit baseHead nextRecheck dispatchedFixer =>
            cases outcome with
            | repairCommitLanded newHead cleanliness actualFixer modifiedPaths =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyRepairCommitLanded at hStep
                cases hP : brSettled.policy with
                | none => rw [hP] at hStep; cases hStep
                | some pol =>
                  rw [hP] at hStep; dsimp only at hStep
                  cases hR : resolveRepairActorCompatibility s brSettled _ with
                  | error _ => rw [hR] at hStep; cases hStep
                  | ok rp =>
                    rcases rp with ⟨brAC, sc?⟩; rw [hR] at hStep; dsimp only at hStep
                    cases hCl : (cleanliness != .clean) with
                    | true => simp only [hCl, ↓reduceIte] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                    | false =>
                      simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
                      replace hStep := ite_error_eq_ok hStep
                      cases sc? with
                      | some _ =>
                        cases hPr : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) <;>
                          (rw [hPr] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep)
                      | none =>
                        cases hPr : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                        | some _ => rw [hPr] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                        | none =>
                          rw [hPr] at hStep; dsimp only at hStep
                          cases hE : enterSweepStep s.branchRuns _ (s.seqNo + 1) _ _ newHead nowMs with
                          | error _ => rw [hE] at hStep; cases hStep
                          | ok res => rcases res with ⟨_, _, _⟩; rw [hE] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyRepairCommitLanded_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha rem =>
            cases outcome with
            | upstreamCommitVerified verifiedSha commitExists isAncOrPinned =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyUpstreamCommitVerified at hStep
                replace hStep := ite_error_eq_ok hStep
                cases hEx : (!commitExists || !isAncOrPinned) with
                | true => simp only [hEx, ↓reduceIte] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                | false =>
                  simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hStep
                  replace hStep := ite_error_eq_ok hStep
                  cases hA : validatePersistedAuthorityRecord s.ledger.ownership certRec false _ true with
                  | error _ => rw [hA] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                  | ok _ =>
                    rw [hA] at hStep; dsimp only at hStep
                    cases hR : resumeAfterTwoPartUpdate s s.ledger (s.seqNo + 1) _ headSha rem nowMs [] true _ with
                    | error _ => rw [hR] at hStep; cases hStep
                    | ok res => rcases res with ⟨_, _, _⟩; rw [hR] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyUpstreamCommitVerified_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterPublishFacts headSha =>
            cases outcome with
            | publishFactsReady plan livePr =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyPublishFactsReady at hStep
                replace hStep := ite_error_eq_ok hStep; dsimp only at hStep
                cases livePr with
                | none =>
                  dsimp only at hStep; replace hStep := ite_prop_error_eq_ok hStep
                  replace hStep := ite_error_eq_ok hStep
                  cases hU : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
                  | some _ => rw [hU] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                  | none =>
                    rw [hU] at hStep
                    cases hP : brSettled.policy with
                    | none => rw [hP] at hStep; cases hStep
                    | some _ =>
                      rw [hP] at hStep; dsimp only at hStep
                      cases hW : requireActiveWorktreeId brSettled with
                      | error _ => rw [hW] at hStep; cases hStep
                      | ok _ => rw [hW] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                | some pr =>
                  dsimp only at hStep
                  cases hPB : (pr.branch != brSettled.branch.branch) with
                  | true => simp only [hPB, ↓reduceIte] at hStep; cases hStep
                  | false =>
                    simp only [hPB, Bool.false_eq_true, ↓reduceIte] at hStep
                    replace hStep := ite_prop_error_eq_ok hStep; replace hStep := ite_error_eq_ok hStep
                    cases hU : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
                    | some _ => rw [hU] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                    | none =>
                      rw [hU] at hStep
                      cases hP : brSettled.policy with
                      | none => rw [hP] at hStep; cases hStep
                      | some _ => rw [hP] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyPublishFactsReady_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterPrePushAttestation plan expectedPr baseBranch =>
            cases outcome with
            | prePushAttestationWritten attestedPr attestedHead =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyPrePushAttestationWritten at hStep
                replace hStep := ite_error_eq_ok hStep; replace hStep := ite_error_eq_ok hStep
                dsimp only at hStep; replace hStep := ite_prop_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                cases hU : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
                | some _ => rw [hU] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
                | none =>
                  rw [hU] at hStep
                  cases hW : requireActiveWorktreeId brSettled with
                  | error _ => rw [hW] at hStep; cases hStep
                  | ok _ => rw [hW] at hStep; exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                have hAttTag := (hInv.prePushSafe br hbr).1 pending plan expectedPr baseBranch hPh
                have hAttKey : ∃ k ∈ br.settledEffects ++ [key], k.repo = s.ledger.repo ∧ k.runId = br.runId ∧ k.tag = .prePushAttest :=
                  ⟨key, List.mem_append_right _ List.mem_cons_self, hKeyValid.1, hKeyValid.2, hKeyEq ▸ hAttTag.2.1⟩
                exact applyPrePushAttestationWritten_preserves hInv hbr hPh hKeyEq hAttKey hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterPush proposedHead baseBranch prOpt =>
            cases outcome with
            | pushSucceeded pushedHead =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyPushSucceeded at hStep; replace hStep := ite_error_eq_ok hStep
                exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyPushSucceeded_preserves hInv hbr hPh hKeyEq hStep
            | pushCasConflict _ =>
              cases disp with
              | idempotentNoOp _ => exact applyPushCasConflict_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyPushCasConflict_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterPublishPR headSha =>
            cases outcome with
            | pullRequestPublished prRef _ pubHead attestOk closesOk =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyPullRequestPublished at hStep
                replace hStep := ite_error_eq_ok hStep; replace hStep := ite_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                cases hP : brSettled.policy with
                | none => rw [hP] at hStep; cases hStep
                | some pol =>
                  rw [hP] at hStep; dsimp only at hStep
                  cases hNC : pol.noCi with
                  | true =>
                    simp only [hNC, ↓reduceIte] at hStep
                    exact scheduleCleanupOrParkForSafety_ne_idempotentNoOp hStep
                  | false =>
                    simp only [hNC, Bool.false_eq_true, ↓reduceIte] at hStep
                    exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                exact applyPullRequestPublished_preserves hInv hbr hPh hKeyEq hStep
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterCleanup termOutcome =>
            cases outcome with
            | worktreeCleaned =>
              cases disp with
              | idempotentNoOp _ =>
                unfold applyWorktreeCleaned at hStep
                cases termOutcome <;> exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds => injection hStep with hEq; exact applyWorktreeCleaned_preserves hInv hbr hPh hKeyEq hEq
            | effectFailed detail =>
              cases disp with
              | idempotentNoOp _ => exact applyEffectFailed_ne_idempotentNoOp hStep
              | appended s' cmds => exact applyEffectFailed_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
      | _ => rw [hPh] at hStep; cases hStep

theorem handleForgeCIReported_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {runId : RunId} {ci : ForgeCIOutcome} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleForgeCIReported s nowMs (s.seqNo + 1) runId ci = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleForgeCIReported at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hbr := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    cases hPh : br.phase with
    | awaitingCI headSha prRef =>
      rw [hPh] at hStep; dsimp only at hStep
      have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
      replace hStep := ite_error_eq_ok hStep
      let withOverride := hasBranchRunOverride br
      let termOutcome : TerminalOutcomeKind :=
        if br.defects.isEmpty && !withOverride then .cleanPass headSha (some prRef)
        else .passedWithClosure headSha (some prRef) withOverride
      have hTermCons : match termOutcome with
          | .cleanPass _ _ => br.defects = [] ∧ hasBranchRunOverride br = false
          | .passedWithClosure _ _ pOv => (br.defects ≠ [] ∨ hasBranchRunOverride br = true) ∧ pOv = hasBranchRunOverride br
          | .aborted _ _ => True := by
        dsimp only [termOutcome]
        cases hCl : (br.defects.isEmpty && !withOverride) with
        | true =>
          simp only [↓reduceIte]
          have h12 := (Bool.and_eq_true _ _).mp hCl
          exact ⟨(by cases hDef : br.defects with | nil => rfl | cons _ _ => simp [hDef] at h12),
                 (by dsimp only [hasBranchRunOverride]; cases hv : withOverride <;> simp_all [withOverride, hasBranchRunOverride])⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, rfl⟩
          cases hDef : br.defects with
          | nil =>
            simp only [hDef, List.isEmpty_nil, Bool.true_and, Bool.not_eq_false'] at hCl
            exact .inr hCl
          | cons _ _ => exact .inl (fun h => by cases h)
      have hCleanOrPass :
          scheduleCleanupOrParkForSafety s nowMs (s.seqNo + 1) br headSha termOutcome = .ok (.appended s' cmds) →
          StepPost ownership s s' cmds := fun hSc =>
        scheduleCleanupOrParkForSafety_preserves hInv hbr rfl rfl rfl rfl rfl rfl
          (by rw [hPh]; rfl) hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (hInv.settledSeqLe br hbr)
          hClosed.1 hBrVal.2.2.2.2.2.2.2.2.1 hClosed.2 hTermCons (hInv.custodyValid br hbr) hSc
      have hParkCI : ∀ (pr : ParkingReason),
          let brNew : BranchRunState :=
            { br with
              ciPollAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeCI headSha prRef)
              stepStartedAtMs := nowMs }
          StepPost ownership s
            { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
              branchRuns := upsertBranchRun s.branchRuns { brNew with lastActivityAtMs := nowMs } } [] := by
        intro pr brNew
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun hne => absurd hClosed.1 hne) hBrVal.2.2.2.2.2.2.2.2.1
            (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      have hRetryCI :
          StepPost ownership s
            { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
              branchRuns := upsertBranchRun s.branchRuns
                { br with phase := .awaitingCI headSha prRef, ciPollAttempts := br.ciPollAttempts + 1, lastActivityAtMs := nowMs } }
            [.pollForgeCI br.runId prRef headSha] := by
        let brNew : BranchRunState := { br with ciPollAttempts := br.ciPollAttempts + 1 }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => h)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
            hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
            (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr)
            (hInv.recheckWF br hbr)
            (hInv.settledSeqLe br hbr) (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
        have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
          { s with branchRuns := upsertBranchRun s.branchRuns brNew } (.pollForgeCI br.runId prRef headSha)
          (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
        have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
        have hBrEq : { brNew with lastActivityAtMs := nowMs } =
            { br with phase := .awaitingCI headSha prRef, ciPollAttempts := br.ciPollAttempts + 1, lastActivityAtMs := nowMs } := by
          simp only [brNew, ← hPh]
        rw [hBrEq] at hFin
        exact hFin
      cases ci with
      | checksPassed _ =>
        exact hCleanOrPass hStep
      | noCiConfigured _ =>
        exact hCleanOrPass hStep
      | checksPending _ =>
        by_cases hLim : br.ciPollAttempts + 1 >= defaultMaxCIPollAttempts
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          exact hParkCI _
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          exact hRetryCI
      | emptyChecksRefused _ =>
        by_cases hGrace : br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts
        · simp only [hGrace, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          exact hRetryCI
        · simp only [hGrace, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          exact hParkCI _
      | reviewBotParked _ _ =>
        injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
        exact hParkCI _
      | checksFailed _ _ =>
        injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
        exact hParkCI _
    | _ => rw [hPh] at hStep; cases hStep

end

end VandVCore.Proofs
