module

public import LeanIntent.Required
public import VandVSpecification.Implementation

@[expose] public section

namespace VandVSpecification.BlindComparison

open LeanIntent
open VandVCore
open VandVCore.Obligations
open VandVCore.Proofs
open VandVSpecification.Records
open VandVSpecification.Implementation

theorem blind_case01_default_branch_rejected :
    ∀ b : BranchRef, b.branch ≠ b.defaultBranch :=
  fun b => b.notDefault

theorem blind_case09_vacuous_intent_rejected :
    ∀ i : NonVacuousIntent, isNonVacuousProse i.text maxOwnerIntentBytes = true :=
  fun i => i.valid

theorem blind_case25_allow_repo_commands_false_strips_commands :
    ∀ (ctx : RepoConfigTrustContext) (entries : List (String × YamlValue)) (cfg : DecodedRepoConfig),
      ctx.fromTrustedDefaultBranch = true →
      decodeYamlOptionalBool entries "allow_repo_commands" "allow_repo_commands" false = .ok false →
      decodeRepoConfigEntries ctx entries = .ok cfg →
      cfg.policy.commands = ⟨none, none, none, none⟩ ∧
      (match cfg.policy.testsAsEvidence with
        | .allow => True
        | .forbid cmd _ => cmd = none) :=
  repoConfigEntries_allowRepoCommands_false_strips

theorem blind_case30_420_no_surface_approval_clears_verify :
    CleanNoSurfaceApprovalClearsVerifyRecheck :=
  impl_o8_cleanNoSurfaceApprovalClearsVerifyRecheck

theorem blind_case32_409_verify_nogo_zero_findings_isolates_sm1 :
    VerifyNoGoZeroFindingSM1Isolation :=
  impl_o7_verifyNoGoZeroFindingSM1Isolation

theorem blind_case43_no_premature_sm1_mutation :
    NoPrematureSM1Mutation :=
  impl_o15_noPrematureSM1Mutation

theorem blind_case57_408_same_change_sibling_vs_distinct_expiry :
    SameChangeSiblingDeadlockFreedom :=
  impl_o6_sameChangeSiblingDeadlockFreedom

theorem blind_case60_multi_change_batch_recurrence :
    MultiChangeBatchRecurrence :=
  impl_o16_multiChangeBatchRecurrence

theorem blind_case64_non_owner_deferred_to_eliminated :
    ∀ (r : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (originOcc : OccurrenceKey) (forms : NonEmptyList EliminationForm) (sha : CommitSha)
      (checkerCert : PersistedAuthorityRecord),
      r.state = .deferredActive bounds cert originOcc →
      r.isChronicChurnActive = false →
      checkerCert.wasOwnerAuthority = false →
      ∃ r' sc,
        sm1ApplyEliminatedUpstream r originOcc false forms sha checkerCert none = .ok (r', sc) ∧
        r'.state = .eliminatedUpstream forms checkerCert sha := by
  intro r bounds cert originOcc forms sha checkerCert hSt hNoCh hChk
  unfold sm1ApplyEliminatedUpstream
  simp [hSt, hNoCh, hChk, SM1Record.requiresOwnerResolution, SM1State.isReservedOwnerState]

theorem blind_case76_irreversible_expiry_falsified_and_reopened :
    (∀ (r : SM1Record) (pb : NonEmptyList DeferralBound) (tr : DeferralExpiryTrigger)
        (occ : OccurrenceKey) (rep : Bool) (b : NonEmptyList DeferralBound) (c : PersistedAuthorityRecord),
      r.state = .deferredExpired pb tr →
      ∃ e, sm1ApplyDeferredWithinBounds r occ rep b c = .error e) ∧
    (∀ (r : SM1Record) (pf : NonEmptyList EliminationForm) (fa : OccurrenceKey)
        (occ : OccurrenceKey) (rep : Bool) (b : NonEmptyList DeferralBound) (c : PersistedAuthorityRecord),
      r.state = .eliminationFalsified pf fa →
      ∃ e, sm1ApplyDeferredWithinBounds r occ rep b c = .error e) ∧
    (∀ (r : SM1Record) (pa rc : PersistedAuthorityRecord) (rat : NonVacuousRationale)
        (occ : OccurrenceKey) (rep : Bool) (b : NonEmptyList DeferralBound) (c : PersistedAuthorityRecord),
      r.state = .reopenedByOwner pa rc rat →
      ∃ e, sm1ApplyDeferredWithinBounds r occ rep b c = .error e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r pb tr occ rep b c hSt
    exact ⟨_, o4_irreversibleDeferralExpiry.1 r pb tr occ rep b c hSt⟩
  · intro r pf fa occ rep b c hSt
    exact ⟨_, o5_falsifiedEliminationNoDefer.1 r pf fa occ rep b c hSt⟩
  · intro r pa rc rat occ rep b c hSt
    unfold sm1ApplyDeferredWithinBounds
    rw [hSt]
    exact ⟨_, rfl⟩

theorem blind_case80_owner_accepted_risk_stands_under_chronic_churn :
    ∀ (r : SM1Record) (cert : PersistedAuthorityRecord) (rat : NonVacuousRationale)
      (newOcc : OccurrenceKey) (thresh : Nat) (hThresh : thresh ≥ 2)
      (reopenCert : PersistedAuthorityRecord) (reopenRat : NonVacuousRationale),
      r.state = .ownerAcceptedRisk cert rat →
      sm1CoversOccurrence r newOcc = false →
      reopenCert.wasOwnerAuthority = true →
      reopenCert.origin = .explicitInteractive →
      ∃ r' rReopened,
        sm1ObserveOccurrence [r] r.source newOcc false thresh hThresh = [r'] ∧
        r'.state = .ownerAcceptedRisk cert rat ∧
        r'.isChronicChurnActive = false ∧
        sm1ReopenByOwner r' reopenCert reopenRat = .ok rReopened ∧
        rReopened.state = .reopenedByOwner cert reopenCert reopenRat := by
  intro r cert rat newOcc thresh hThresh reopenCert reopenRat hSt hNotSeen hOwn hOrig
  let r' : SM1Record :=
    { r with
      state := .ownerAcceptedRisk cert rat
      seenOccurrences := r.seenOccurrences.appendList [newOcc]
      repairIntroducedCount := r.repairIntroducedCount }
  refine ⟨r', { r' with state := .reopenedByOwner cert reopenCert reopenRat }, ?_, rfl, ?_, ?_, rfl⟩
  · unfold sm1ObserveOccurrence findSM1? upsertSM1
    simp [hNotSeen, hSt, r']
  · unfold SM1Record.isChronicChurnActive
    simp [r']
  · unfold sm1ReopenByOwner
    simp [hOwn, hOrig, r']

theorem blind_case83_unattended_owner_rejected :
    NoUnattendedOwnerAuthority :=
  impl_o2_noUnattendedOwnerAuthority

theorem blind_case95_fork5a_solo_human_owner_cannot_self_certify_elimination :
    ∀ (proof : OwnerAuthorityProof) (authors : List ActorId),
      proof.isHuman = true →
      authors.contains proof.actor = true →
      proof.validateForChangeAuthors proof.repo authors = .ok () ∧
      proof.validateForEliminationCertification proof.repo authors =
        .error (.authorFixerConflict proof.actor.value) := by
  intro proof authors hHuman hAuth
  refine ⟨?_, OwnerAuthorityProof.validateForEliminationCertification_rejects_author proof proof.repo authors rfl hAuth⟩
  unfold OwnerAuthorityProof.validateForChangeAuthors
  simp [hHuman]

theorem blind_case100_clean_set_immunity :
    CleanSetImmunity :=
  impl_o11_cleanSetImmunity

theorem blind_case108_ejection_splits_interaction_defect :
    ∀ (s : KernelState) (remainingIds : List ChangeId) (d : ChangeDefect)
      (keptDefs newEjected : List ChangeDefect) (cKeep cEject : ChangeId),
      cKeep ∈ d.attributedChanges.changes.toList →
      cEject ∈ d.attributedChanges.changes.toList →
      remainingIds.contains cKeep = true →
      remainingIds.contains cEject = false →
      splitEjectedRunDefects s remainingIds [] [] [d] = .ok (keptDefs, newEjected) →
      ∃ dKept dEjected,
        keptDefs = [dKept] ∧
        newEjected = [dEjected] ∧
        dKept.defectId = d.defectId ∧
        dEjected.defectId ≠ d.defectId ∧
        cKeep ∈ dKept.attributedChanges.changes.toList ∧
        cEject ∉ dKept.attributedChanges.changes.toList ∧
        cEject ∈ dEjected.attributedChanges.changes.toList ∧
        cKeep ∉ dEjected.attributedChanges.changes.toList := by
  intro s remainingIds d keptDefs newEjected cKeep cEject hKeepIn hEjectIn hKeepRem hEjectRem hSplit
  unfold splitEjectedRunDefects at hSplit
  dsimp only at hSplit
  let matched := d.attributedChanges.changes.toList.filter (fun c => !remainingIds.contains c)
  let unmatched := d.attributedChanges.changes.toList.filter (fun c => remainingIds.contains c)
  have hEjectMatched : cEject ∈ matched :=
    List.mem_filter.mpr ⟨hEjectIn, by rw [hEjectRem]; rfl⟩
  have hKeepUnmatched : cKeep ∈ unmatched :=
    List.mem_filter.mpr ⟨hKeepIn, hKeepRem⟩
  cases hM : NonEmptyList.ofList? matched with
  | none =>
    cases hml : matched with
    | nil => rw [hml] at hEjectMatched; cases hEjectMatched
    | cons _ _ => rw [hml] at hM; cases hM
  | some mNel =>
    rw [hM] at hSplit
    dsimp only at hSplit
    cases hU : NonEmptyList.ofList? unmatched with
    | none =>
      cases hul : unmatched with
      | nil => rw [hul] at hKeepUnmatched; cases hKeepUnmatched
      | cons _ _ => rw [hul] at hU; cases hU
    | some uNel =>
      rw [hU] at hSplit
      simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hSplit
      let dKept0 : ChangeDefect :=
        { d with
          attributedChanges := OccurrenceKey.normalize uNel
          instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize uNel) }
      cases hAlloc : allocateFreshDefectIdFromBase s [dKept0]
          s!"{d.defectId.value}-split" 1 with
      | error _ => rw [hAlloc] at hSplit; cases hSplit
      | ok freshId =>
        rw [hAlloc] at hSplit
        unfold splitEjectedRunDefects at hSplit
        cases hSplit
        have hFreshNe : freshId ≠ d.defectId := by
          have hNotUsed := allocateFreshDefectIdFromBase_fresh hAlloc
          have hNotIn := (isDefectIdUsed_false_extract hNotUsed).1
          intro hEq
          subst hEq
          exact hNotIn (List.mem_map.mpr ⟨dKept0, List.mem_cons_self, rfl⟩)
        have hMTolist : mNel.toList = matched := by
          cases hml : matched with
          | nil => rw [hml] at hM; cases hM
          | cons x xs => rw [hml] at hM; cases hM; rfl
        have hUTolist : uNel.toList = unmatched := by
          cases hul : unmatched with
          | nil => rw [hul] at hU; cases hU
          | cons x xs => rw [hul] at hU; cases hU; rfl
        let dEjected0 : ChangeDefect :=
          { d with
            defectId := freshId
            attributedChanges := OccurrenceKey.normalize mNel
            instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize mNel) }
        refine ⟨dKept0, dEjected0,
          rfl, rfl, rfl, hFreshNe, ?_, ?_, ?_, ?_⟩
        · exact (OccurrenceKey.normalize_mem_iff uNel cKeep).mpr (hUTolist ▸ hKeepUnmatched)
        · intro hc
          have hmem := (OccurrenceKey.normalize_mem_iff uNel cEject).mp hc
          rw [hUTolist] at hmem
          have hR := (List.mem_filter.mp hmem).2
          rw [hEjectRem] at hR; cases hR
        · exact (OccurrenceKey.normalize_mem_iff mNel cEject).mpr (hMTolist ▸ hEjectMatched)
        · intro hc
          have hmem := (OccurrenceKey.normalize_mem_iff mNel cKeep).mp hc
          rw [hMTolist] at hmem
          have hR := (List.mem_filter.mp hmem).2
          rw [hKeepRem] at hR; cases hR

theorem blind_case113_118_custody_and_prepush_attestation_safety :
    CustodyAndPrePushAttestationSafety :=
  impl_o14_custodyAndPrePushAttestationSafety

theorem blind_case120_failfast_same_branch_contention :
    ∀ (s : KernelState) (nowMs : Nat) (req : GateEntryRequest) (existing : BranchRunState),
      s.lastTimestampMs ≤ nowMs →
      req.repo = s.ledger.repo →
      req.ownership.repo = s.ledger.repo →
      req.ownership = s.ledger.ownership →
      (∀ c ∈ req.changes.toList, c.repo = s.ledger.repo) →
      findBranchRunByBranch? s req.branch.branch = some existing →
      existing.phase.isTerminal = false →
      step s nowMs (.enterChangeSet req) =
        .error (.branchHasNonTerminalRun req.branch.branch existing.runId) := by
  intro s nowMs req existing hTs hRepo hORepo hOwn hChRepo hFind hNonTerm
  have hNotLt : ¬ nowMs < s.lastTimestampMs := Nat.not_lt.mpr hTs
  have hAllOk : allExcept (fun c : ChangeRecord =>
      if c.repo != s.ledger.repo then Except.error (DomainRejection.repoMismatch s.ledger.repo c.repo) else Except.ok ())
      req.changes.toList = .ok () := by
    have hGen : ∀ (xs : List ChangeRecord), (∀ c ∈ xs, c.repo = s.ledger.repo) →
        allExcept (fun c : ChangeRecord =>
          if c.repo != s.ledger.repo then Except.error (DomainRejection.repoMismatch s.ledger.repo c.repo) else Except.ok ()) xs = .ok () := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c rest ih =>
        unfold allExcept
        have hc := hxs c List.mem_cons_self
        simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    exact hGen req.changes.toList hChRepo
  rw [hOwn] at hORepo
  unfold step stepPersisted handleEnterChangeSet checkEntryPreconditions
  simp only [eraseToPersistedEvent, hNotLt, ↓reduceIte, hRepo, hOwn, hORepo,
    bne_self_eq_false, Bool.false_eq_true, hAllOk, hFind, hNonTerm, Bool.not_false]

theorem blind_case126_idempotent_effect_settlement :
    IdempotentEffectSettlement :=
  impl_o9_idempotentEffectSettlement

theorem blind_case90_01_63_orphan_reap_clean_branch_deleted_and_human_only :
    ∃ (ownership1 ownership2 : RepoOwnership)
      (s1 s1' s2 s2' : KernelState) (t1 t2 : Nat)
      (req1 req2 : OrphanReapRequest) (br1 br1' br2 br2' : BranchRunState) (arch1 : String),
      ownership1.humanOnlyGovernance = true ∧
      NonOwnerReachable ownership1 s1 ∧
      findBranchRunByRunId? s1 req1.runId = some br1 ∧
      orphanRunKindOfPhase br1.phase = some .parked ∧
      req1.branchState = .verifiedAbsentLocallyAndRemote ∧
      req1.worktreeState = .presentClean br1.submittedHead arch1 ∧
      isValidArchiveRef arch1 = true ∧
      step s1 t1 (.reapOrphanRun req1) = .ok (.appended s1' []) ∧
      s1'.ledger = s1.ledger ∧
      findBranchRunByRunId? s1' req1.runId = some br1' ∧
      br1'.phase = .aborted (trimStr req1.reason) br1.submittedHead ∧
      br1'.custody = some (.custodyReturned br1.submittedHead (some arch1)) ∧
      NonOwnerReachable ownership2 s2 ∧
      findBranchRunByRunId? s2 req2.runId = some br2 ∧
      orphanRunKindOfPhase br2.phase = some .dead ∧
      req2.branchState = .unverifiable ∧
      t2 ≥ br2.lastActivityAtMs ∧
      t2 - br2.lastActivityAtMs ≥ req2.retentionMs ∧
      step s2 t2 (.reapOrphanRun req2) = .ok (.appended s2' []) ∧
      s2'.ledger = s2.ledger ∧
      findBranchRunByRunId? s2' req2.runId = some br2' ∧
      br2'.phase = .aborted (trimStr req2.reason) br2.submittedHead :=
  impl_o18_orphanReapFailClosed.2.2.2.2.2.2.2

theorem blind_case90_05_post_publish_cleanup_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
      findBranchRunByRunId? s req.runId = some br →
      ((∃ h pr, br.phase = .cleanPass h pr) ∨
        (∃ h c pr, br.phase = .passedWithClosure h c pr) ∨
        (∃ r h, br.phase = .aborted r h) ∨
        (∃ pend out, br.phase = .awaitingEffect pend (.afterCleanup out) ∧ out.isPublishedPass = true) ∨
        (∃ rs out, br.phase = .parkedForOwner rs (.resumeCleanup out) ∧ out.isPublishedPass = true)) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej := by
  intro s nowMs req br hFind hPh
  apply impl_o18_orphanReapFailClosed.2.1 s nowMs req br hFind
  rcases hPh with ⟨h, pr, hp⟩ | ⟨h, c, pr, hp⟩ | ⟨r, h, hp⟩ | ⟨pend, out, hp, hPub⟩ | ⟨rs, out, hp, hPub⟩
  · rw [hp]; rfl
  · rw [hp]; rfl
  · rw [hp]; rfl
  · rw [hp]; simp [orphanRunKindOfPhase, hPub]
  · rw [hp]; simp [orphanRunKindOfPhase, hPub]

theorem blind_case90_11_15_held_lock_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest),
      req.lockState = .held →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej :=
  impl_o18_orphanReapFailClosed.1

theorem blind_case90_16_23_dirty_moved_or_unreadable_worktree_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
      findBranchRunByRunId? s req.runId = some br →
      (currentHeadOfRun br ≠ br.submittedHead ∨
        (∃ h cl, req.worktreeState = .presentUnclean h cl) ∨
        (∃ det, req.worktreeState = .unreadable det) ∨
        (∃ h a, req.worktreeState = .presentClean h a ∧ h ≠ br.submittedHead)) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej := by
  intro s nowMs req br hFind hBad
  rcases hBad with hMoved | hUnclean | hUnreadable | ⟨h, a, hEq, hNe⟩
  · exact impl_o18_orphanReapFailClosed.2.2.1 s nowMs req br hFind (.inl hMoved)
  · exact impl_o18_orphanReapFailClosed.2.2.2.1 s nowMs req br hFind (.inl hUnclean)
  · exact impl_o18_orphanReapFailClosed.2.2.2.1 s nowMs req br hFind (.inr (.inl hUnreadable))
  · exact impl_o18_orphanReapFailClosed.2.2.2.1 s nowMs req br hFind (.inr (.inr (.inl ⟨h, a, hEq, .inl hNe⟩)))

theorem blind_case90_28_29_push_in_progress_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState)
      (wtId : String) (propHead : CommitSha) (archRef : String) (attested : Bool),
      findBranchRunByRunId? s req.runId = some br →
      br.custody = some (.pushInProgress wtId propHead archRef attested) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej := by
  intro s nowMs req br wtId propHead archRef attested hFind hCust
  apply impl_o18_orphanReapFailClosed.2.2.1 s nowMs req br hFind
  right
  rw [hCust]
  rfl

theorem blind_case90_35_42_unverifiable_or_active_branch_parked_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
      findBranchRunByRunId? s req.runId = some br →
      orphanRunKindOfPhase br.phase = some .parked →
      (req.branchState = .present ∨ req.branchState = .unverifiable) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej := by
  intro s nowMs req br hFind hParked hBr
  apply impl_o18_orphanReapFailClosed.2.2.2.2.1 s nowMs req br hFind hParked
  rcases hBr with hP | hU
  · rw [hP]; intro h; cases h
  · rw [hU]; intro h; cases h

theorem blind_case90_47_49_54_young_or_clock_skew_dead_rejected :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
      findBranchRunByRunId? s req.runId = some br →
      orphanRunKindOfPhase br.phase = some .dead →
      req.branchState ≠ .verifiedAbsentLocallyAndRemote →
      (nowMs < br.lastActivityAtMs ∨ nowMs - br.lastActivityAtMs < req.retentionMs) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej :=
  impl_o18_orphanReapFailClosed.2.2.2.2.2.1

theorem blind_case90_55_60_archive_required_for_worktree_or_pipeline_owned :
    ∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
      findBranchRunByRunId? s req.runId = some br →
      ((∃ h a, req.worktreeState = .presentClean h a ∧ isValidArchiveRef a = false) ∨
        (∃ a, req.worktreeState = .absent (some a) ∧ isValidArchiveRef a = false) ∨
        (req.worktreeState = .absent none ∧
          ∃ wtId sub cur cl, br.custody = some (.pipelineOwned wtId sub cur cl))) →
      ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej := by
  intro s nowMs req br hFind hBad
  apply impl_o18_orphanReapFailClosed.2.2.2.1 s nowMs req br hFind
  rcases hBad with ⟨h, a, hEq, hInv⟩ | ⟨a, hEq, hInv⟩ | ⟨hEq, wtId, sub, cur, cl, hCust⟩
  · exact .inr (.inr (.inl ⟨h, a, hEq, .inr hInv⟩))
  · exact .inr (.inr (.inr (.inl ⟨a, hEq, hInv⟩)))
  · exact .inr (.inr (.inr (.inr ⟨hEq, by rw [hCust]; rfl⟩)))

theorem blind_case130_bounded_replay_equivalence :
    ReplaySnapshotEquivalence :=
  impl_o1_replaySnapshotEquivalence

theorem blind_case_adr417_findingA_cross_branch_coordinator_conflict
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (cs1 cs2 : ChangeSetId) (run1 run2 : RunId)
    (br1 br2 : BranchRef) (head1 head2 : CommitSha)
    (def1 def2 : DefectId) (intent1 intent2 : NonVacuousIntent)
    (rat : NonVacuousRationale) (rc : RootCause)
    (hCh1NeCh2 : ch1 ≠ ch2) (hBr1NeBr2 : br1.branch ≠ br2.branch) (hRun1NeRun2 : run1 ≠ run2) :
    ∃ (ownership : RepoOwnership) (snap : Snapshot),
      validatePersistedSnapshot ownership snap =
        .error (.persistedAuthorityInvalid "sm1.ownerAcceptedRisk.acceptedBy: coordinator author/fixer conflict") :=
  ⟨_, _, validatePersistedSnapshot_rejects_cross_branch_coordinator_conflict
    repo alice bob ch1 ch2 cs1 cs2 run1 run2 br1 br2 head1 head2 def1 def2 intent1 intent2 rat rc
    hCh1NeCh2 hBr1NeBr2 hRun1NeRun2⟩

theorem blind_case_adr417_findingB_cross_branch_watermark_conflict
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (cs1 cs2 : ChangeSetId) (run1 run2 : RunId)
    (br1 br2 : BranchRef) (head1 head2 : CommitSha)
    (def1 : DefectId) (intent1 intent2 : NonVacuousIntent)
    (rat : NonVacuousRationale) (rc : RootCause)
    (hCh1NeCh2 : ch1 ≠ ch2) (hBr1NeBr2 : br1.branch ≠ br2.branch) (hRun1NeRun2 : run1 ≠ run2) :
    ∃ (ownership : RepoOwnership) (snap : Snapshot),
      validatePersistedSnapshot ownership snap =
        .error (.persistedAuthorityInvalid "sm1.watermark.acknowledgedBy: coordinator author/fixer conflict") :=
  ⟨_, _, validatePersistedSnapshot_rejects_cross_branch_watermark_conflict
    repo alice bob ch1 ch2 cs1 cs2 run1 run2 br1 br2 head1 head2 def1 intent1 intent2 rat rc
    hCh1NeCh2 hBr1NeBr2 hRun1NeRun2⟩

noncomputable def kernelStepBlindComparison : LeanIntent.BlindComparison kernelStepRecord :=
  .cases
    [ ⟨blind_case01_default_branch_rejected⟩
    , ⟨blind_case09_vacuous_intent_rejected⟩
    , ⟨blind_case25_allow_repo_commands_false_strips_commands⟩
    , ⟨blind_case30_420_no_surface_approval_clears_verify⟩
    , ⟨blind_case32_409_verify_nogo_zero_findings_isolates_sm1⟩
    , ⟨blind_case43_no_premature_sm1_mutation⟩
    , ⟨blind_case57_408_same_change_sibling_vs_distinct_expiry⟩
    , ⟨blind_case60_multi_change_batch_recurrence⟩
    , ⟨blind_case64_non_owner_deferred_to_eliminated⟩
    , ⟨blind_case76_irreversible_expiry_falsified_and_reopened⟩
    , ⟨blind_case80_owner_accepted_risk_stands_under_chronic_churn⟩
    , ⟨blind_case83_unattended_owner_rejected⟩
    , ⟨blind_case95_fork5a_solo_human_owner_cannot_self_certify_elimination⟩
    , ⟨blind_case100_clean_set_immunity⟩
    , ⟨blind_case108_ejection_splits_interaction_defect⟩
    , ⟨blind_case113_118_custody_and_prepush_attestation_safety⟩
    , ⟨blind_case120_failfast_same_branch_contention⟩
    , ⟨blind_case126_idempotent_effect_settlement⟩
    , ⟨blind_case90_01_63_orphan_reap_clean_branch_deleted_and_human_only⟩
    , ⟨blind_case90_05_post_publish_cleanup_rejected⟩
    , ⟨blind_case90_11_15_held_lock_rejected⟩
    , ⟨blind_case90_16_23_dirty_moved_or_unreadable_worktree_rejected⟩
    , ⟨blind_case90_28_29_push_in_progress_rejected⟩
    , ⟨blind_case90_35_42_unverifiable_or_active_branch_parked_rejected⟩
    , ⟨blind_case90_47_49_54_young_or_clock_skew_dead_rejected⟩
    , ⟨blind_case90_55_60_archive_required_for_worktree_or_pipeline_owned⟩ ]
    "Mechanizes key concrete verdicts from the independent 136-case Phase 4 blind reading over verbatim INTENT.md and domain-model.md plus the 2026-12-31 independent 75-case #90 orphan-GC blind reading (see specification/comparison-notes.md), including #408, #409, #420, Case 64, Case 76, Case 80, Case 95 (Fork 5a), Case 108, Case 120, Case 126, Fork 4, and #90 Cases 1-75 (including push_in_progress fail-closed rejection)."

noncomputable def replaySnapshotBlindComparison : LeanIntent.BlindComparison replaySnapshotRecord :=
  .cases
    [ ⟨blind_case130_bounded_replay_equivalence⟩
    , ⟨blind_case_adr417_findingA_cross_branch_coordinator_conflict⟩
    , ⟨blind_case_adr417_findingB_cross_branch_watermark_conflict⟩ ]
    "Mechanizes Case 130 bounded per-repo snapshot replay equivalence (O1) and ADR #417 cross-branch principal-switching snapshot validation rejections from the independent 136-case blind formalization."

end VandVSpecification.BlindComparison
