module

public import VandVCore.Proofs.CoreInvPublish

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem nel_ofList?_toList {α : Type} {xs : List α} {nel : NonEmptyList α}
    (h : NonEmptyList.ofList? xs = some nel) : nel.toList = xs := by
  cases xs with
  | nil => cases h
  | cons a t => injection h with heq; subst heq; rfl

theorem nodup_of_eraseDups_length_eq {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.eraseDups.length = xs.length) : xs.Nodup :=
  (eraseDups_length_eq_iff_nodup xs).mp h

theorem vpar_equiv_of_mem_iff
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord} {req : Bool}
    {as1 as2 : List ActorId} {fe : Bool}
    (hIff : ∀ a, a ∈ as1 ↔ a ∈ as2) :
    validatePersistedAuthorityRecord ownership rec req as1 fe =
    validatePersistedAuthorityRecord ownership rec req as2 fe := by
  have hCont : as1.contains rec.actor = as2.contains rec.actor := by
    cases h1 : as1.contains rec.actor with
    | true => exact ((list_contains_eq_true_iff _ _).mpr ((hIff _).mp ((list_contains_eq_true_iff _ _).mp h1))).symm
    | false =>
      cases h2 : as2.contains rec.actor with
      | false => rfl
      | true =>
        have hm1 := (hIff _).mpr ((list_contains_eq_true_iff _ _).mp h2)
        rw [(list_contains_eq_true_iff _ _).mpr hm1] at h1; cases h1
  unfold validatePersistedAuthorityRecord
  simp only [hCont]

theorem defectValid_of_sub_occ
    {led : RepoLedger} {extra1 extra2 : List ChangeRecord} {d d' : ChangeDefect}
    (hValid : defectValid led extra1 d)
    (hRec2 : ∀ c ∈ extra2, ∃ rec,
      led.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
      ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true)
    (hSrc : d'.source = d.source)
    (hIc : d'.instanceClosure = d.instanceClosure ∨
      d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges)
    (hSc : d'.systemicClosure = d.systemicClosure)
    (hSubOcc : ∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList) :
    defectValid led extra2 d' := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hValid
  have hLlaSub : ∀ a ∈ lookupLedgerAuthors led d'.attributedChanges extra2,
      a ∈ lookupLedgerAuthors led d.attributedChanges extra1 := by
    intro a ha
    rw [lookupLedgerAuthors_eq_empty_of_recorded hRec2] at ha
    rw [mem_lookupLedgerAuthors_iff] at ha ⊢
    rcases ha with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
    · have hCid : p.1 ∈ d.attributedChanges.changes.toList := hSubOcc p.1 ((nel_contains_iff_mem _ _).mp hpOcc)
      exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr hCid, haP⟩
    · cases h
  refine ⟨by rw [hSrc]; exact hd1, by rw [hSrc]; exact hd2,
    fun cid hcid => hd3 cid (hSubOcc cid hcid), ?_, ?_⟩
  · intro r app rat attr hic
    rcases hIc with hIcEq | hIcNar
    · rw [hIcEq] at hic
      obtain ⟨h1, h2, h3, h4⟩ := hd4 r app rat attr hic
      have hLlaAttr : ∀ a ∈ lookupLedgerAuthors led attr extra2,
          a ∈ lookupLedgerAuthors led attr extra1 := by
        intro a ha
        rw [lookupLedgerAuthors_eq_empty_of_recorded hRec2] at ha
        rw [mem_lookupLedgerAuthors_iff] at ha ⊢
        rcases ha with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
        · exact .inl ⟨p, hpIn, hpOcc, haP⟩
        · cases h
      refine ⟨h1, ?_, h3, vsa_sub (eraseDups_append_sub hLlaSub hLlaAttr) h4⟩
      have hall : ∀ c ∈ d.attributedChanges.changes.toList, attr.contains c = true := by
        unfold NonEmptyList.all at h2
        exact List.all_eq_true.mp h2
      unfold NonEmptyList.all
      exact List.all_eq_true.mpr (fun c hc => hall c (hSubOcc c hc))
    · rw [hIcNar] at hic; unfold narrowInstanceClosure at hic
      cases hOld : d.instanceClosure with
      | none => rw [hOld] at hic; cases hic
      | some ic0 =>
        cases ic0 with
        | fixedBeforeLanding => rw [hOld] at hic; cases hic
        | scopedShippedException r0 app0 rat0 attr0 =>
          rw [hOld] at hic
          injection hic with hEq; injection hEq with h1' h2' h3' h4'
          subst h1'; subst h2'; subst h3'; subst h4'
          obtain ⟨h1, _, _, h4⟩ := hd4 r0 app0 rat0 attr0 hOld
          refine ⟨h1, ?_, fun cid hcid => hd3 cid (hSubOcc cid hcid), vsa_sub (fun a ha => ?_) h4⟩
          · unfold NonEmptyList.all OccurrenceKey.contains
            simp only [Bool.and_eq_true]
            exact ⟨(nel_contains_iff_mem _ _).mpr List.mem_cons_self,
              List.all_eq_true.mpr (fun c hc => (nel_contains_iff_mem _ _).mpr (List.mem_cons_of_mem _ hc))⟩
          · rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with h | h <;> exact .inl (hLlaSub a h)
  · intro sc hsc
    rw [hSc] at hsc
    obtain ⟨h1, h2, h3⟩ := hd5 sc hsc
    refine ⟨by rw [hSrc]; exact h1, by rw [hSrc]; exact h2, ?_⟩
    cases sc <;> exact vsa_sub hLlaSub h3

theorem perm_flatMap {α β : Type} (f : α → List β) {l1 l2 : List α} (h : List.Perm l1 l2) :
    List.Perm (l1.flatMap f) (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact List.Perm.append_left (f a) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

theorem retryOrParkPendingEffect_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {target : EffectResumeTarget} {key : IdempotencyKey}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending target)
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : retryOrParkPendingEffect s br key pending target nowMs = .appended s' cmds) :
    StepPost ownership s s' cmds := by
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetExt, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 := (hInv.recheckWF br hbr).1
  rw [hPh] at hRwf0
  unfold retryOrParkPendingEffect at hStep
  let landingBlock? : Option (NonEmptyList ParkingReason) :=
    match pending.command with
    | .preparePublishFacts _ _ _ _ | .writePrePushAttestation _ _ _ | .pushWithSafety _ _ =>
      NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
    | _ => none
  cases hLB : landingBlock? with
  | some rs =>
    change (match landingBlock? with | some rs => _ | none => _) = _ at hStep
    rw [hLB] at hStep; unfold finalizeTransition at hStep
    injection hStep with hS hC; subst hS; subst hC
    let brParked : BranchRunState :=
      { br with
        settledEffects := br.settledEffects ++ [key]
        reconcileAttempts := 0
        custody := restorePipelineCustodyFromPush br.custody br.submittedHead (currentHeadOfRun br)
        phase := .parkedForOwner rs (.resumeTwoPartClosure (currentHeadOfRun br) [])
        stepStartedAtMs := nowMs
        lastActivityAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brParked } :=
      coreInv_of_meta_update hInv hbr (br' := brParked) rfl rfl rfl rfl rfl rfl
        (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hSetExt
        (fun _ _ h => by cases h) (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
        ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_restorePipeline (hInv.custodyValid br hbr))
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | none =>
    change (match landingBlock? with | some rs => _ | none => _) = _ at hStep
    rw [hLB] at hStep; dsimp only at hStep
    by_cases hLim : br.reconcileAttempts + 1 >= defaultMaxReconcileAttempts
    · simp only [hLim, ↓reduceIte] at hStep
      unfold finalizeTransition at hStep
      injection hStep with hS hC; subst hS; subst hC
      let brParked := parkOnReconcileLimit br key target nowMs
      have hCorePark : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brParked } := by
        dsimp only [brParked, parkOnReconcileLimit]
        cases target with
        | afterPolicyLoad | afterWorktreePrepare =>
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), rfl⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterRebase baseHead rem =>
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterResweepWorktree parkedHead targetHead rem repairStep =>
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterRepairCommit baseHead rem _ =>
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterVerifyUpstreamCommit _ _ _ _ _ h rem =>
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterPublishFacts h | afterPrePushAttestation _ _ _ | afterPush _ _ _ | afterPublishPR _ =>
          have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => ⟨rfl, hClosed.2⟩) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        | afterCleanup outcome =>
          have hConsOld := hBrVal.2.2.2.2.2.2.2.2.2.2.2
          rw [hPh] at hConsOld
          have hReqCl : requiresClosedDefectsForPhase (.parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "worktree cleanup reconciliation retry limit exceeded")) (.resumeCleanup outcome)) = true →
              ([] : List PersistedClosureProposal) = [] ∧ ∀ d ∈ br.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true := by
            intro hreq
            have hCl := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; cases outcome <;> exact hreq)
            exact ⟨rfl, hCl.2⟩
          exact coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 hReqCl
            ⟨(fun _ _ _ h => by cases h), by cases outcome <;> exact hConsOld⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            hSetLe (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
      exact stepPost_finalize hCorePark (sm1StepMono_refl _ hInv.sm1SourcesNodup)
        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    · simp only [hLim, ↓reduceIte] at hStep
      unfold finalizeTransition at hStep
      injection hStep with hS hC; subst hS; subst hC
      let brRetry : BranchRunState := { br with reconcileAttempts := br.reconcileAttempts + 1, lastActivityAtMs := nowMs }
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brRetry } :=
        coreInv_of_meta_update hInv hbr (br' := brRetry) rfl rfl rfl rfl rfl rfl (fun h => h)
          hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
          hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
          (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr)
          (hInv.recheckWF br hbr) (hInv.settledSeqLe br hbr)
          (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
      have hPendSafe := hInv.pendingAgentSafe br hbr pending target hPh
      have hAg : cmdsAgentSafe { s with branchRuns := upsertBranchRun s.branchRuns brRetry } [pending.command] := by
        intro spec hmem
        rcases List.mem_cons.mp hmem with hEq | hNil
        · obtain ⟨hrid, hfx⟩ := hPendSafe.1 spec hEq.symm
          exact ⟨brRetry, self_mem_upsertBranchRun s.branchRuns brRetry, hrid, hfx⟩
        · cases hNil
      have hPub : cmdsPublishSafe { s with branchRuns := upsertBranchRun s.branchRuns brRetry } [pending.command] := by
        intro rid hAny
        simp only [List.any_cons, List.any_nil, Bool.or_false] at hAny
        have hRidEq := hPendSafe.2.1 rid hAny
        have hColNil : collectUnresolvedParkingReasons s.ledger.sm1 br.defects = [] := by
          apply (nonEmptyList_ofList?_eq_none_iff _).mp
          dsimp only [landingBlock?] at hLB
          cases hcmd : pending.command <;> rw [hcmd] at hAny hLB <;> try cases hAny
          · exact hLB
          · exact hLB
          · exact hLB
        exact ⟨brRetry, self_mem_upsertBranchRun s.branchRuns brRetry, hRidEq.symm, allClosed_of_collectUnresolved_nil hColNil⟩
      have hPush : cmdsPushSafe { s with branchRuns := upsertBranchRun s.branchRuns brRetry } [pending.command] := by
        intro rid w hmem
        rcases List.mem_cons.mp hmem with hEq | hNil
        · refine ⟨w.plan.isClean, w.plan.archiveValid, fun prRef hPr => ?_⟩
          have hPubC : isPublishCmdFor rid pending.command = true := by rw [← hEq]; simp [isPublishCmdFor]
          have hRidEq := hPendSafe.2.1 rid hPubC
          obtain ⟨base, hTgtEq⟩ := hPendSafe.2.2 rid w hEq.symm
          rw [hTgtEq, hPr] at hPh
          obtain ⟨w0, wtId, hCmd0, _, _, hCust0, hPr0⟩ := (hInv.prePushSafe br hbr).2 pending w.plan.proposedHead base (some prRef) hPh
          rw [← hEq] at hCmd0; injection hCmd0 with _ hwEq; subst hwEq
          obtain ⟨hAtt, k, hkIn, hkV⟩ := hPr0 prRef rfl
          refine ⟨hAtt, brRetry, self_mem_upsertBranchRun s.branchRuns brRetry, hRidEq.symm,
            ⟨wtId, by dsimp only [brRetry]; rw [hCust0, hAtt]⟩, k, hkIn, hkV.1, hRidEq ▸ hkV.2.1, hkV.2.2⟩
        · cases hNil
      exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem retryOrParkPendingEffect_preserves_afterResweep
    {ownership : RepoOwnership} {s s' : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {parkedHead targetHead obsHead : CommitSha}
    {pendingRecheck : List CheckStep} {repairStep : CheckStep}
    {key : IdempotencyKey} {cl : WorktreeCleanliness}
    {verifiedUp : List CommitSha} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : retryOrParkPendingEffect s
      { br with
        custody := updateCustodyHead br.custody br.submittedHead obsHead cl
        verifiedUpstreamCommits := verifiedUp }
      key pending (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep) nowMs =
      .appended s' cmds) :
    StepPost ownership s s' cmds := by
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetExt, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 := (hInv.recheckWF br hbr).1
  rw [hPh] at hRwf0
  obtain ⟨ridC, repoC, branchC, phC, nhC, hCmdEq⟩ :=
    pendingEffect_afterResweep_command_eq (hInv.pendingMetaValid br hbr pending _ hPh).2.2.2.1
  unfold retryOrParkPendingEffect at hStep
  rw [hCmdEq] at hStep
  dsimp only at hStep
  by_cases hLim : br.reconcileAttempts + 1 >= defaultMaxReconcileAttempts
  · simp only [hLim, ↓reduceIte] at hStep
    unfold finalizeTransition at hStep
    injection hStep with hS hC; subst hS; subst hC
    let brParked := parkOnReconcileLimit
      { br with
        custody := updateCustodyHead br.custody br.submittedHead obsHead cl
        verifiedUpstreamCommits := verifiedUp }
      key (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep) nowMs
    have hCorePark : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brParked } :=
      coreInv_of_meta_update hInv hbr (br' := brParked) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
        hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        hSetLe (fun _ _ h => by cases h)
        (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
    exact stepPost_finalize hCorePark (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  · simp only [hLim, ↓reduceIte] at hStep
    unfold finalizeTransition at hStep
    injection hStep with hS hC; subst hS; subst hC
    let brRetry : BranchRunState :=
      { br with
        custody := updateCustodyHead br.custody br.submittedHead obsHead cl
        verifiedUpstreamCommits := verifiedUp
        reconcileAttempts := br.reconcileAttempts + 1
        lastActivityAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brRetry } :=
      coreInv_of_meta_update hInv hbr (br' := brRetry) rfl rfl rfl rfl rfl rfl (fun h => h)
        hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
        hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
        (hInv.pendingAgentSafe br hbr)
        ⟨(fun _ _ _ _ h => by rw [hPh] at h; cases h), (fun _ _ _ _ h => by rw [hPh] at h; cases h)⟩
        (hInv.recheckWF br hbr) (hInv.settledSeqLe br hbr)
        (hInv.pendingMetaValid br hbr)
        (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
    have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
      { s with branchRuns := upsertBranchRun s.branchRuns brRetry }
      (.prepareResweepWorktree ridC repoC branchC phC nhC)
      (fun _ h => by cases h)
      (fun _ => by simp [isPublishCmdFor])
      (fun _ _ h => by cases h)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem retryOrPark_not_noop {s s0 : KernelState} {br : BranchRunState} {key : IdempotencyKey}
    {pending : PendingEffect} {target : EffectResumeTarget} {nowMs : Nat} {P : Prop}
    (h : (Except.ok (retryOrParkPendingEffect s br key pending target nowMs) : Except DomainRejection StepJournalDisposition) = .ok (.idempotentNoOp s0)) : P := by
  unfold retryOrParkPendingEffect at h
  let lb : Option (NonEmptyList ParkingReason) :=
    match pending.command with
    | .preparePublishFacts _ _ _ _ | .writePrePushAttestation _ _ _ | .pushWithSafety _ _ =>
      NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
    | _ => none
  change Except.ok (match lb with | some _ => _ | none => _) = _ at h
  cases hLB : lb with
  | some _ => rw [hLB] at h; exact not_idempotentNoOp_of_eq_finalize h
  | none =>
    rw [hLB] at h; dsimp only at h
    by_cases hLim : br.reconcileAttempts + 1 >= defaultMaxReconcileAttempts
    · simp only [hLim, ↓reduceIte] at h; exact not_idempotentNoOp_of_eq_finalize h
    · simp only [hLim, ↓reduceIte] at h; exact not_idempotentNoOp_of_eq_finalize h

theorem reconcileResweepObserved_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {parkedHead targetHead obsHead : CommitSha} {pendingRecheck : List CheckStep} {repairStep : CheckStep}
    {cl : WorktreeCleanliness} {mods : List String} {nowMs : Nat} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : reconcileResweepObserved s nowMs br key pending
      (.afterResweepWorktree parkedHead targetHead pendingRecheck repairStep)
      parkedHead targetHead obsHead cl mods = .ok disp) :
    StepDispPost ownership s disp := by
  unfold reconcileResweepObserved at hStep
  cases hCl : (cl != WorktreeCleanliness.clean) with
  | true =>
    simp only [hCl, ↓reduceIte] at hStep
    exact applyEffectCompleted_preserves hInv hStep
  | false =>
    simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
    cases hHT : (obsHead == targetHead) with
    | true =>
      simp only [hHT, ↓reduceIte] at hStep
      cases hPrep : br.policy.bind (·.commands.prepare) with
      | none =>
        rw [hPrep] at hStep; dsimp only at hStep
        exact applyEffectCompleted_preserves hInv hStep
      | some _ =>
        rw [hPrep] at hStep; dsimp only at hStep
        cases disp with
        | idempotentNoOp _ => exact retryOrPark_not_noop hStep
        | appended s' cmds =>
          injection hStep with hEq
          exact retryOrParkPendingEffect_preserves_afterResweep hInv hbr hPh hKeyEq hEq
    | false =>
      simp only [hHT, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hHP : (obsHead == parkedHead) with
      | true =>
        simp only [hHP, ↓reduceIte] at hStep
        cases disp with
        | idempotentNoOp _ => exact retryOrPark_not_noop hStep
        | appended s' cmds =>
          injection hStep with hEq
          exact retryOrParkPendingEffect_preserves_afterResweep (verifiedUp := br.verifiedUpstreamCommits)
            hInv hbr hPh hKeyEq hEq
      | false =>
        simp only [hHP, Bool.false_eq_true, ↓reduceIte] at hStep
        exact applyEffectCompleted_preserves hInv hStep

theorem reconcileRebaseObserved_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {baseHead observedHead : CommitSha} {pendingRecheck : List CheckStep}
    {cleanliness : WorktreeCleanliness} {targetBaseAnc custodyPres : Bool}
    {modifiedPaths : List String} {nowMs : Nat} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterRebase baseHead pendingRecheck))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : reconcileRebaseObserved s nowMs br key pending (.afterRebase baseHead pendingRecheck)
      baseHead pendingRecheck observedHead cleanliness targetBaseAnc custodyPres modifiedPaths = .ok disp) :
    StepDispPost ownership s disp := by
  have hBrVal := hInv.branchRunsValid br hbr
  obtain ⟨hSetExt, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  have hRwf0 : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true := by
    have h := (hInv.recheckWF br hbr).1; rw [hPh] at h; exact h
  unfold reconcileRebaseObserved at hStep
  cases hCl : (cleanliness != .clean) with
  | true =>
    simp only [hCl, ↓reduceIte] at hStep
    cases disp with
    | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
    | appended s' cmds =>
      injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
      let parkRecheck := if observedHead != baseHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
      let brNew : BranchRunState :=
        { br with
          settledEffects := br.settledEffects ++ [key]
          stagedClosures := []
          verifiedUpstreamCommits := if observedHead != baseHead then [] else br.verifiedUpstreamCommits
          reconcileAttempts := 0
          custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"crashed rebase left unclean worktree: {reprStr cleanliness}"))
            (.resumeSweepStep .rebase observedHead parkRecheck)
          stepStartedAtMs := nowMs }
      have hPRwf : parkRecheck.contains .verify = true → parkRecheck.contains .lint = true := by
        dsimp only [parkRecheck]; split; exact checkStep_allCore_wf; exact normalizeCheckSteps_wf pendingRecheck hRwf0
      have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
          hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
          (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨hPRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          hSetLe (fun _ _ h => by cases h)
          (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
      exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  | false =>
    simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
    cases hMov : (observedHead != baseHead) with
    | true =>
      simp only [hMov, ↓reduceIte] at hStep
      cases hSafe : (targetBaseAnc && custodyPres) with
      | true =>
        simp only [hSafe, ↓reduceIte] at hStep
        exact applyEffectCompleted_preserves hInv hStep
      | false =>
        simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at hStep
        cases disp with
        | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
        | appended s' cmds =>
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          let brNew : BranchRunState :=
            { br with
              settledEffects := br.settledEffects ++ [key]
              stagedClosures := []
              verifiedUpstreamCommits := []
              reconcileAttempts := 0
              custody := updateCustodyHead br.custody br.submittedHead observedHead .clean
              phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "crashed rebase head moved without verified target-base ancestry or custody preservation"))
                (.resumeSweepStep .rebase observedHead CheckStep.allCore)
              stepStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
              hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              hSetLe (fun _ _ h => by cases h)
              (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
          exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    | false =>
      simp only [hMov, Bool.false_eq_true, ↓reduceIte] at hStep
      cases disp with
      | idempotentNoOp _ => exact retryOrPark_not_noop hStep
      | appended s' cmds =>
        injection hStep with hEq
        exact retryOrParkPendingEffect_preserves hInv hbr hPh hKeyEq hEq

theorem reconcilePushObserved_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {pending : PendingEffect} {key : IdempotencyKey}
    {proposedHead : CommitSha} {baseBranch : String} {prOpt : Option PullRequestRef}
    {remoteHead? : Option CommitSha} {nowMs : Nat} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hPh : br.phase = .awaitingEffect pending (.afterPush proposedHead baseBranch prOpt))
    (hKeyEq : pending.idempotencyKey = key)
    (hStep : reconcilePushObserved s nowMs br key pending (.afterPush proposedHead baseBranch prOpt)
      proposedHead remoteHead? = .ok disp) :
    StepDispPost ownership s disp := by
  have hBrVal := hInv.branchRunsValid br hbr
  have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
  obtain ⟨hSetExt, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
  unfold reconcilePushObserved at hStep
  cases remoteHead? with
  | some remoteSha =>
    dsimp only at hStep
    cases hEqH : (remoteSha == proposedHead) with
    | true =>
      simp only [hEqH, ↓reduceIte] at hStep
      exact applyEffectCompleted_preserves hInv hStep
    | false =>
      simp only [hEqH, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hCmd : pending.command with
      | pushWithSafety _ witness =>
        rw [hCmd] at hStep; dsimp only at hStep
        cases hExp : (witness.expectedRemoteHead == some remoteSha) with
        | true =>
          simp only [hExp, ↓reduceIte] at hStep
          cases disp with
          | idempotentNoOp _ => exact retryOrPark_not_noop hStep
          | appended s' cmds =>
            injection hStep with hEq
            exact retryOrParkPendingEffect_preserves hInv hbr hPh hKeyEq hEq
        | false =>
          simp only [hExp, Bool.false_eq_true, ↓reduceIte] at hStep
          exact applyEffectCompleted_preserves hInv hStep
      | _ => rw [hCmd] at hStep; cases hStep
  | none =>
    dsimp only at hStep
    cases hCmd : pending.command with
    | pushWithSafety _ witness =>
      rw [hCmd] at hStep; dsimp only at hStep
      cases hExp : witness.expectedRemoteHead.isNone with
      | true =>
        simp only [hExp, ↓reduceIte] at hStep
        cases disp with
        | idempotentNoOp _ => exact retryOrPark_not_noop hStep
        | appended s' cmds =>
          injection hStep with hEq
          exact retryOrParkPendingEffect_preserves hInv hbr hPh hKeyEq hEq
      | false =>
        simp only [hExp, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hWt : requireActiveWorktreeId br with
        | error _ => rw [hWt] at hStep; cases hStep
        | ok wtId =>
          rw [hWt] at hStep; dsimp only at hStep
          cases disp with
          | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
          | appended s' cmds =>
            injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
            let brNew : BranchRunState :=
              { br with
                settledEffects := br.settledEffects ++ [key]
                reconcileAttempts := 0
                custody := some (.strandedRecoverable wtId proposedHead witness.archiveRef .diverged)
                phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "remote ref externally deleted; CAS refused push retry"))
                  (.resumePublish proposedHead)
                stepStartedAtMs := nowMs }
            have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
                hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                hSetLe (fun _ _ h => by cases h)
                (validateSnapshotCustody_strandedRecoverable_of_valid (requireActiveWorktreeId_valid hWt))
            exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
              (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    | _ => rw [hCmd] at hStep; cases hStep

theorem handleReconcilePendingEffect_preserves
    {ownership : RepoOwnership} {s : KernelState} {nowMs : Nat}
    {key : IdempotencyKey} {observed : ObservedExternalFact} {disp : StepJournalDisposition}
    (hInv : CoreInv ownership s)
    (hStep : handleReconcilePendingEffect s nowMs key observed = .ok disp) :
    StepDispPost ownership s disp := by
  unfold handleReconcilePendingEffect at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hbr := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    cases hSett : br.settledEffects.contains key with
    | true =>
      simp only [hSett, ↓reduceIte] at hStep; injection hStep with hEq; subst hEq; rfl
    | false =>
      simp only [hSett, Bool.false_eq_true, ↓reduceIte] at hStep
      replace hStep := ite_prop_error_eq_ok hStep
      cases hPh : br.phase with
      | awaitingEffect pending target =>
        rw [hPh] at hStep; dsimp only at hStep
        cases hKeyNe : (pending.idempotencyKey != key) with
        | true => simp only [hKeyNe, ↓reduceIte] at hStep; cases hStep
        | false =>
          simp only [hKeyNe, Bool.false_eq_true, ↓reduceIte] at hStep
          have hKeyEq : pending.idempotencyKey = key := by simpa [bne_iff_ne] using hKeyNe
          obtain ⟨hSetExt, hSetLe⟩ := settledEffects_append_valid hInv hbr hPh hKeyEq
          have hRwf0 := (hInv.recheckWF br hbr).1
          rw [hPh] at hRwf0
          have hRetryDisp : (Except.ok (retryOrParkPendingEffect s br key pending target nowMs) : Except DomainRejection StepJournalDisposition) = .ok disp →
              StepDispPost ownership s disp := by
            intro hR
            cases disp with
            | idempotentNoOp _ => exact retryOrPark_not_noop hR
            | appended s' cmds =>
              injection hR with hEq
              exact retryOrParkPendingEffect_preserves hInv hbr hPh hKeyEq hEq
          cases target with
          | afterPolicyLoad =>
            cases observed with
            | policyObserved pol => exact applyEffectCompleted_preserves hInv hStep
            | _ => cases hStep
          | afterWorktreePrepare =>
            cases observed with
            | worktreeObserved wtId headSha cleanliness =>
              dsimp only at hStep
              cases hWt : validateWorktreeId wtId with
              | error _ => rw [hWt] at hStep; cases hStep
              | ok cleanWtId =>
                rw [hWt] at hStep; dsimp only at hStep
                cases hHM : (headSha != br.submittedHead) with
                | true =>
                  simp only [hHM, ↓reduceIte] at hStep
                  cases disp with
                  | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
                  | appended s' cmds =>
                    injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
                    have hStgNil : br.stagedClosures = [] := by
                      cases hs : br.stagedClosures with
                      | nil => rfl
                      | cons _ _ => have hAl := (hBrVal.2.2.2.2.2.2.2.1 (by rw [hs]; intro h; cases h)).1; rw [hPh] at hAl; cases hAl
                    let brNew : BranchRunState :=
                      { br with
                        settledEffects := br.settledEffects ++ [key]
                        reconcileAttempts := 0
                        custody := some (.pipelineOwned cleanWtId br.submittedHead headSha cleanliness)
                        phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"observed worktree head {headSha.value} does not match submittedHead {br.submittedHead.value}"))
                          (.resumeWorktreePrepare br.submittedHead)
                        stepStartedAtMs := nowMs }
                    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
                      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                        hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd hStgNil hne)
                        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), hStgNil⟩
                        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                        hSetLe (fun _ _ h => by cases h)
                        (validateSnapshotCustody_pipelineOwned_of_valid (validateWorktreeId_valid hWt))
                    have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                    exact hFin
                | false =>
                  simp only [hHM, Bool.false_eq_true, ↓reduceIte] at hStep
                  exact applyEffectCompleted_preserves hInv hStep
            | worktreeMissing => exact hRetryDisp hStep
            | _ => cases hStep
          | afterResweepWorktree parkedHead targetHead pendingRecheck repairStep =>
            cases observed with
            | resweepWorktreeObserved obsHead cl mods =>
              exact reconcileResweepObserved_preserves hInv hbr hPh hKeyEq hStep
            | worktreeMissing =>
              cases disp with
              | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
                let brNew : BranchRunState :=
                  { br with
                    settledEffects := br.settledEffects ++ [key]
                    stagedClosures := []
                    verifiedUpstreamCommits := []
                    reconcileAttempts := 0
                    custody := degradeCustodyCleanliness br.custody br.submittedHead
                    phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "worktree missing during author re-sweep reconciliation"))
                      (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
                    stepStartedAtMs := nowMs }
                have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
                  coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                    hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
                    hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                    (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    hSetLe (fun _ _ h => by cases h)
                    (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
                exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
            | _ => cases hStep
          | afterRebase baseHead pendingRecheck =>
            cases observed with
            | rebaseObserved observedHead cleanliness targetBaseAnc custodyPres modifiedPaths =>
              exact reconcileRebaseObserved_preserves hInv hbr hPh hKeyEq hStep
            | worktreeMissing =>
              cases disp with
              | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
                let brNew : BranchRunState :=
                  { br with
                    settledEffects := br.settledEffects ++ [key]
                    stagedClosures := []
                    verifiedUpstreamCommits := []
                    reconcileAttempts := 0
                    custody := degradeCustodyCleanliness br.custody br.submittedHead
                    phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "worktree missing during rebase reconciliation"))
                      (.resumeSweepStep .rebase baseHead (normalizeCheckSteps pendingRecheck))
                    stepStartedAtMs := nowMs }
                have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
                  coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                    hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
                    hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                    (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    hSetLe (fun _ _ h => by cases h)
                    (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
                exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
            | _ => cases hStep
          | afterRepairCommit baseHead nextRecheck dispatchedFixer =>
            cases observed with
            | repairCommitObserved observedHead cleanliness actualFixer? modifiedPaths =>
              cases hCl : (cleanliness != .clean) with
              | true =>
                simp only [hCl, ↓reduceIte] at hStep
                exact applyEffectCompleted_preserves hInv hStep
              | false =>
                simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
                cases hMov : (observedHead != baseHead) with
                | true =>
                  simp only [hMov, ↓reduceIte] at hStep
                  cases actualFixer? with
                  | none => cases hStep
                  | some actualFixer => exact applyEffectCompleted_preserves hInv hStep
                | false =>
                  simp only [hMov, Bool.false_eq_true, ↓reduceIte] at hStep
                  exact hRetryDisp hStep
            | worktreeMissing =>
              cases disp with
              | idempotentNoOp _ => exact not_idempotentNoOp_of_eq_finalize hStep
              | appended s' cmds =>
                injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
                let normRecheck := normalizeCheckSteps nextRecheck
                let firstStep := (nextSweepStep? normRecheck).getD .rebase
                let brNew : BranchRunState :=
                  { br with
                    settledEffects := br.settledEffects ++ [key]
                    stagedClosures := []
                    verifiedUpstreamCommits := []
                    reconcileAttempts := 0
                    custody := degradeCustodyCleanliness br.custody br.submittedHead
                    phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "worktree missing during repair commit reconciliation"))
                      (.resumeSweepStep firstStep baseHead normRecheck)
                    stepStartedAtMs := nowMs }
                have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
                  coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                    hBrVal.2.2.1 hSetExt (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
                    hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                    (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨normalizeCheckSteps_wf nextRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    hSetLe (fun _ _ h => by cases h)
                    (validateSnapshotCustody_degradeCustodyCleanliness (hInv.custodyValid br hbr))
                exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
            | _ => cases hStep
          | afterVerifyUpstreamCommit _ _ _ _ _ _ _ =>
            cases observed with
            | upstreamCommitObserved _ _ _ => exact applyEffectCompleted_preserves hInv hStep
            | _ => cases hStep
          | afterPublishFacts _ =>
            cases observed with
            | publishFactsObserved _ _ => exact applyEffectCompleted_preserves hInv hStep
            | _ => cases hStep
          | afterPrePushAttestation plan expectedPr baseBranch =>
            cases observed with
            | prePushAttestationObserved prRef sha =>
              replace hStep := ite_error_eq_ok hStep
              cases hS : (sha == plan.proposedHead) with
              | true =>
                simp only [hS, ↓reduceIte] at hStep
                exact applyEffectCompleted_preserves hInv hStep
              | false =>
                simp only [hS, Bool.false_eq_true, ↓reduceIte] at hStep
                exact hRetryDisp hStep
            | prePushAttestationMissing => exact hRetryDisp hStep
            | _ => cases hStep
          | afterPush proposedHead baseBranch prOpt =>
            cases observed with
            | remoteRefObserved remoteHead? =>
              exact reconcilePushObserved_preserves hInv hbr hPh hKeyEq hStep
            | _ => cases hStep
          | afterPublishPR headSha =>
            cases observed with
            | pullRequestObserved prRef baseBranch obsHead attestOk closesOk =>
              cases hOk : (obsHead == headSha && attestOk && closesOk) with
              | true =>
                simp only [hOk, ↓reduceIte] at hStep
                exact applyEffectCompleted_preserves hInv hStep
              | false =>
                simp only [hOk, Bool.false_eq_true, ↓reduceIte] at hStep
                exact hRetryDisp hStep
            | pullRequestMissing => exact hRetryDisp hStep
            | _ => cases hStep
          | afterCleanup termOutcome =>
            cases observed with
            | worktreeMissing => exact applyEffectCompleted_preserves hInv hStep
            | worktreeObserved _ _ _ => exact hRetryDisp hStep
            | _ => cases hStep
      | _ => rw [hPh] at hStep; cases hStep

theorem handleResumeInterruptedStep_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {runId : RunId} {observedHead : CommitSha} {cleanliness : WorktreeCleanliness}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleResumeInterruptedStep s nowMs runId observedHead cleanliness = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleResumeInterruptedStep at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hbr := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    have hRwf0 := (hInv.recheckWF br hbr).1
    cases hPh : br.phase with
    | sweeping activeStep pendingRecheck sweptHead =>
      rw [hPh] at hStep hRwf0; dsimp only at hStep
      cases hBad : (cleanliness != .clean || observedHead != sweptHead) with
      | true =>
        simp only [hBad, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
        let nextRecheck := if observedHead != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
        let brNew : BranchRunState :=
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != sweptHead then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked
              s!"interrupted {reprStr activeStep} step observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == sweptHead})"))
              (.resumeSweepStep activeStep observedHead nextRecheck)
            stepStartedAtMs := nowMs }
        have hNRwf : nextRecheck.contains .verify = true → nextRecheck.contains .lint = true := by
          dsimp only [nextRecheck]; split; exact checkStep_allCore_wf; exact normalizeCheckSteps_wf pendingRecheck hRwf0
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨hNRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | false =>
        simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases hLim : br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          let brNew : BranchRunState :=
            { br with
              stagedClosures := []
              stepResumeAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted activeStep))
                (.resumeSweepStep activeStep sweptHead (normalizeCheckSteps pendingRecheck))
              stepStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
          exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        · simp only [hLim, ↓reduceIte] at hStep
          cases hCmd : checkStepCommands br activeStep sweptHead with
          | error _ => rw [hCmd] at hStep; cases hStep
          | ok cmds0 =>
            rw [hCmd] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            obtain ⟨hAg0, hPub0, hPush0⟩ := checkStepCommands_safe br activeStep sweptHead cmds0 hCmd
            let brNew : BranchRunState := { br with stepResumeAttempts := br.stepResumeAttempts + 1 }
            have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => h)
                hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
                hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
                (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr)
                (hInv.recheckWF br hbr) (hInv.settledSeqLe br hbr)
                (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
            have hAg : cmdsAgentSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } cmds0 := by
              intro spec hm; obtain ⟨hr, hnf⟩ := hAg0 spec hm
              exact ⟨brNew, self_mem_upsertBranchRun _ _, hr, fun st fx htk => absurd htk (hnf st fx)⟩
            have hPub : cmdsPublishSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } cmds0 := by
              intro rid hm; rw [hPub0 rid] at hm; cases hm
            have hPush : cmdsPushSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } cmds0 := by
              intro rid w hm; exact absurd hm (hPush0 rid w)
            have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
            have hBrEq : { brNew with lastActivityAtMs := nowMs } =
                { br with phase := .sweeping activeStep pendingRecheck sweptHead, stepResumeAttempts := br.stepResumeAttempts + 1, lastActivityAtMs := nowMs } := by
              simp only [brNew, ← hPh]
            rw [hBrEq] at hFin; exact hFin
    | firstPrinciplesRCA openIds pendingRecheck sweptHead =>
      rw [hPh] at hStep hRwf0; dsimp only at hStep
      cases hBad : (cleanliness != .clean || observedHead != sweptHead) with
      | true =>
        simp only [hBad, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
        let normRecheck := normalizeCheckSteps pendingRecheck
        let brNew : BranchRunState :=
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != sweptHead then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked
              s!"interrupted firstPrinciplesRCA observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == sweptHead})"))
              (.resumeSweepStep ((nextSweepStep? normRecheck).getD .rebase) observedHead CheckStep.allCore)
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | false =>
        simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases hLim : br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          let normRecheck := normalizeCheckSteps pendingRecheck
          let st := (nextSweepStep? normRecheck).getD .review
          let brNew : BranchRunState :=
            { br with
              stagedClosures := []
              stepResumeAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted st))
                (.resumeTwoPartClosure sweptHead normRecheck)
              stepStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨normalizeCheckSteps_wf pendingRecheck hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
          exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        · simp only [hLim, ↓reduceIte] at hStep
          cases hPol : br.policy with
          | none => rw [hPol] at hStep; cases hStep
          | some pol =>
            rw [hPol] at hStep; dsimp only at hStep
            cases hWt : requireActiveWorktreeId br with
            | error _ => rw [hWt] at hStep; cases hStep
            | ok wtId =>
              rw [hWt] at hStep; dsimp only at hStep
              cases hN : resolveStepNeutralization pol .readOnlyRca wtId with
              | error _ => rw [hN] at hStep; cases hStep
              | ok neut =>
                rw [hN] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                let brNew : BranchRunState := { br with stepResumeAttempts := br.stepResumeAttempts + 1 }
                have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
                  coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => h)
                    hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
                    hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
                    (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr)
                    (hInv.recheckWF br hbr) (hInv.settledSeqLe br hbr)
                    (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
                let cmd := EffectCommand.invokeNeutralizedAgent ⟨br.runId, .readOnlyRca, neut, sweptHead, changeIntentsOf br, false⟩
                have hAg : cmdsAgentSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } [cmd] := by
                  intro spec hm
                  rcases List.mem_cons.mp hm with hEqC | hNil
                  · injection hEqC with hsp; subst hsp
                    exact ⟨brNew, self_mem_upsertBranchRun _ _, rfl, fun _ _ h => by cases h⟩
                  · cases hNil
                have hPub : cmdsPublishSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } [cmd] := by
                  intro rid hm; simp [cmd, isPublishCmdFor] at hm
                have hPush : cmdsPushSafe { s with branchRuns := upsertBranchRun s.branchRuns brNew } [cmd] := by
                  intro rid w hm; rcases List.mem_cons.mp hm with h | h; dsimp only [cmd] at h; cases h; cases h
                have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
                have hBrEq : { brNew with lastActivityAtMs := nowMs } =
                    { br with
                      policy := some pol,
                      phase := .firstPrinciplesRCA openIds pendingRecheck sweptHead,
                      stepResumeAttempts := br.stepResumeAttempts + 1,
                      lastActivityAtMs := nowMs } := by
                  simp only [brNew, ← hPh, ← hPol]
                rw [hBrEq] at hFin; exact hFin
    | awaitingCI headSha prRef =>
      rw [hPh] at hStep; dsimp only at hStep
      have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
      cases hBad : (cleanliness != .clean || observedHead != headSha) with
      | true =>
        simp only [hBad, ↓reduceIte] at hStep
        injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != headSha then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked
              s!"interrupted awaitingCI observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == headSha})"))
              (.resumeCI headSha prRef)
            stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => ⟨rfl, hClosed.2⟩) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h)
            (validateSnapshotCustody_updateCustodyHead (hInv.custodyValid br hbr))
        exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
      | false =>
        simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases hLim : br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          let brNew : BranchRunState :=
            { br with
              stepResumeAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton (.forgeCIBlocking "interrupted CI poll resume limit exceeded"))
                (.resumeCI headSha prRef)
              stepStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
          exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
            (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        · simp only [hLim, ↓reduceIte] at hStep
          injection hStep with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
          let brNew : BranchRunState := { br with stepResumeAttempts := br.stepResumeAttempts + 1 }
          have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => h)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
              hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
              (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr)
              (hInv.recheckWF br hbr) (hInv.settledSeqLe br hbr)
              (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
          have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
            { s with branchRuns := upsertBranchRun s.branchRuns brNew } (.pollForgeCI br.runId prRef headSha)
            (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
          have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
          have hBrEq : { brNew with lastActivityAtMs := nowMs } =
              { br with phase := .awaitingCI headSha prRef, stepResumeAttempts := br.stepResumeAttempts + 1, lastActivityAtMs := nowMs } := by
            simp only [brNew, ← hPh]
          rw [hBrEq] at hFin; exact hFin
    | _ => rw [hPh] at hStep; cases hStep

theorem splitTransferEjectedDefects_spec
    {s : KernelState} {cids : List ChangeId} {trAcc remAcc rest trOut remOut : List ChangeDefect}
    (hNdIn : ((remAcc ++ rest ++ trAcc).map (·.defectId)).Nodup)
    (hDisjBr : ∀ d ∈ remAcc ++ rest ++ trAcc, ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId)
    (hAllInS : ∀ d ∈ remAcc ++ rest, d.defectId ∈ s.ledger.ejectedDefects.map (·.defectId))
    (hSplit : splitTransferEjectedDefects s cids trAcc remAcc rest = .ok (trOut, remOut)) :
    ((remOut ++ trOut).map (·.defectId)).Nodup ∧
    (∀ d ∈ remOut ++ trOut, ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId) ∧
    (∀ d' ∈ trOut, d' ∈ trAcc ∨
      ∃ d ∈ rest, d'.source = d.source ∧
        (d'.instanceClosure = d.instanceClosure ∨
          d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges) ∧
        d'.systemicClosure = d.systemicClosure ∧
        (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList ∧ cids.contains cid = true)) ∧
    (∀ d' ∈ remOut, d' ∈ remAcc ∨
      ∃ d ∈ rest, d'.source = d.source ∧
        (d'.instanceClosure = d.instanceClosure ∨
          d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges) ∧
        d'.systemicClosure = d.systemicClosure ∧
        (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList)) := by
  induction rest generalizing trAcc remAcc trOut remOut with
  | nil =>
    unfold splitTransferEjectedDefects at hSplit
    injection hSplit with hp; injection hp with h1 h2; subst h1; subst h2
    simp only [List.append_nil] at hNdIn hDisjBr
    exact ⟨hNdIn, hDisjBr, fun d' hd' => .inl hd', fun d' hd' => .inl hd'⟩
  | cons d tl ih =>
    unfold splitTransferEjectedDefects at hSplit
    dsimp only at hSplit
    have hNdMove : ((remAcc ++ [d] ++ tl ++ trAcc).map (·.defectId)).Nodup := by
      simpa [List.append_assoc] using hNdIn
    have hDisjMove : ∀ x ∈ remAcc ++ [d] ++ tl ++ trAcc, ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId := by
      intro x hx; exact hDisjBr x (by simpa [List.append_assoc] using hx)
    have hAllMove : ∀ x ∈ remAcc ++ [d] ++ tl, x.defectId ∈ s.ledger.ejectedDefects.map (·.defectId) := by
      intro x hx; exact hAllInS x (by simpa [List.append_assoc] using hx)
    have hAllDrop : ∀ x ∈ remAcc ++ tl, x.defectId ∈ s.ledger.ejectedDefects.map (·.defectId) := by
      intro x hx
      rcases List.mem_append.mp hx with hR | hT
      · exact hAllInS x (List.mem_append_left _ hR)
      · exact hAllInS x (List.mem_append_right _ (List.mem_cons_of_mem _ hT))
    cases hM : NonEmptyList.ofList? (d.attributedChanges.changes.toList.filter (fun cid => cids.contains cid)) with
    | none =>
      rw [hM] at hSplit
      obtain ⟨h1, h2, h3, h4⟩ := ih hNdMove hDisjMove hAllMove hSplit
      refine ⟨h1, h2, fun d' hd' => ?_, fun d' hd' => ?_⟩
      · rcases h3 d' hd' with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
        · exact .inl hA
        · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩
      · rcases h4 d' hd' with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
        · rcases List.mem_append.mp hA with hR | hD
          · exact .inl hR
          · rcases List.mem_cons.mp hD with hEq | hN
            · exact .inr ⟨d, List.mem_cons_self, by rw [hEq], .inl (by rw [hEq]), by rw [hEq], fun _ h => by rw [hEq] at h; exact h⟩
            · cases hN
        · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩
    | some matchedNel =>
      rw [hM] at hSplit; dsimp only at hSplit
      have hMList := nel_ofList?_toList hM
      have hMOcc : ∀ cid ∈ (OccurrenceKey.normalize matchedNel).changes.toList,
          cid ∈ d.attributedChanges.changes.toList ∧ cids.contains cid = true := by
        intro cid hcid
        have hm := (OccurrenceKey.normalize_mem_iff matchedNel cid).mp hcid
        rw [hMList, List.mem_filter] at hm
        exact hm
      cases hU : NonEmptyList.ofList? (d.attributedChanges.changes.toList.filter (fun cid => !cids.contains cid)) with
      | none =>
        rw [hU] at hSplit; dsimp only at hSplit
        let d' := if OccurrenceKey.normalize matchedNel == d.attributedChanges then d
          else { d with
            attributedChanges := OccurrenceKey.normalize matchedNel
            instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize matchedNel) }
        have hd'Props : d'.defectId = d.defectId ∧ d'.source = d.source ∧
            (d'.instanceClosure = d.instanceClosure ∨
              d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges) ∧
            d'.systemicClosure = d.systemicClosure ∧
            (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList ∧ cids.contains cid = true) := by
          dsimp only [d']
          cases hEq : (OccurrenceKey.normalize matchedNel == d.attributedChanges) with
          | true =>
            have hOccEq := beq_iff_eq.mp hEq
            exact ⟨rfl, rfl, .inl rfl, rfl, fun cid hcid => hMOcc cid (hOccEq.symm ▸ hcid)⟩
          | false =>
            exact ⟨rfl, rfl, .inr rfl, rfl, hMOcc⟩
        have hNdNext : ((remAcc ++ tl ++ (trAcc ++ [d'])).map (·.defectId)).Nodup := by
          have hP : List.Perm ((remAcc ++ tl ++ (trAcc ++ [d'])).map (·.defectId))
              ((remAcc ++ d :: tl ++ trAcc).map (·.defectId)) := by
            simp only [List.map_append, List.map_cons, List.map_nil, hd'Props.1]
            have h1 := List.perm_append_comm (l₁ := trAcc.map (·.defectId)) (l₂ := [d.defectId])
            have h2 := List.Perm.append_left ((remAcc.map (·.defectId)) ++ (tl.map (·.defectId))) h1
            have h3 : List.Perm (remAcc.map (·.defectId) ++ tl.map (·.defectId) ++ ([d.defectId] ++ trAcc.map (·.defectId)))
                (remAcc.map (·.defectId) ++ ([d.defectId] ++ tl.map (·.defectId)) ++ trAcc.map (·.defectId)) := by
              simp only [List.append_assoc]
              apply List.Perm.append_left
              have := List.perm_append_comm (l₁ := tl.map (·.defectId)) (l₂ := [d.defectId])
              have h4 := List.Perm.append_right (trAcc.map (·.defectId)) this
              simp only [List.append_assoc] at h4 ⊢
              exact h4
            exact List.Perm.trans h2 h3
          exact (List.Perm.nodup_iff hP).mpr hNdIn
        have hDisjNext : ∀ x ∈ remAcc ++ tl ++ (trAcc ++ [d']), ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId := by
          intro x hx
          rcases List.mem_append.mp hx with hRT | hTr
          · rcases List.mem_append.mp hRT with hR | hT
            · exact hDisjBr x (List.mem_append_left _ (List.mem_append_left _ hR))
            · exact hDisjBr x (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hT)))
          · rcases List.mem_append.mp hTr with hA | hD
            · exact hDisjBr x (List.mem_append_right _ hA)
            · rcases List.mem_cons.mp hD with rfl | hN
              · rw [hd'Props.1]; exact hDisjBr d (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              · cases hN
        obtain ⟨h1, h2, h3, h4⟩ := ih hNdNext hDisjNext hAllDrop hSplit
        refine ⟨h1, h2, fun x hx => ?_, fun x hx => ?_⟩
        · rcases h3 x hx with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
          · rcases List.mem_append.mp hA with hT | hD
            · exact .inl hT
            · rcases List.mem_cons.mp hD with rfl | hN
              · exact .inr ⟨d, List.mem_cons_self, hd'Props.2.1, hd'Props.2.2.1, hd'Props.2.2.2.1, hd'Props.2.2.2.2⟩
              · cases hN
          · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩
        · rcases h4 x hx with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
          · exact .inl hA
          · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩
      | some unmatchedNel =>
        rw [hU] at hSplit; dsimp only at hSplit
        have hUList := nel_ofList?_toList hU
        have hUOcc : ∀ cid ∈ (OccurrenceKey.normalize unmatchedNel).changes.toList,
            cid ∈ d.attributedChanges.changes.toList := by
          intro cid hcid
          have hm := (OccurrenceKey.normalize_mem_iff unmatchedNel cid).mp hcid
          rw [hUList, List.mem_filter] at hm
          exact hm.1
        cases hAlloc : allocateFreshDefectIdFromBase s trAcc s!"{d.defectId.value}-split" (trAcc.length + 1) with
        | error _ => rw [hAlloc] at hSplit; cases hSplit
        | ok freshId =>
          rw [hAlloc] at hSplit; dsimp only at hSplit
          obtain ⟨hNotTr, hNotEjS, hNotBrS⟩ := isDefectIdUsed_false_extract (allocateFreshDefectIdFromBase_fresh hAlloc)
          let residual :=
            { d with
              attributedChanges := OccurrenceKey.normalize unmatchedNel
              instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize unmatchedNel) }
          let splitDef :=
            { d with
              defectId := freshId
              attributedChanges := OccurrenceKey.normalize matchedNel
              instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize matchedNel) }
          have hNdMid : ((remAcc ++ [residual] ++ tl ++ trAcc).map (·.defectId)).Nodup := by
            have hMapEq : (remAcc ++ [residual] ++ tl ++ trAcc).map (·.defectId) =
                (remAcc ++ d :: tl ++ trAcc).map (·.defectId) := by
              simp only [List.map_append, List.map_cons, List.map_nil, residual, List.append_assoc]; rfl
            rw [hMapEq]; exact hNdIn
          have hFreshNotMid : freshId ∉ (remAcc ++ [residual] ++ tl ++ trAcc).map (·.defectId) := by
            intro hMem
            obtain ⟨x, hxIn, hxId⟩ := List.mem_map.mp hMem
            rcases List.mem_append.mp hxIn with h12 | hTr
            · rcases List.mem_append.mp h12 with h1 | hTl
              · rcases List.mem_append.mp h1 with hRem | hRes
                · exact hNotEjS (hxId ▸ hAllInS x (List.mem_append_left _ hRem))
                · rcases List.mem_cons.mp hRes with hEq | hN
                  · have hId : x.defectId = d.defectId := by rw [hEq]
                    exact hNotEjS ((hId.symm.trans hxId) ▸ hAllInS d (List.mem_append_right _ List.mem_cons_self))
                  · cases hN
              · exact hNotEjS (hxId ▸ hAllInS x (List.mem_append_right _ (List.mem_cons_of_mem _ hTl)))
            · exact hNotTr (List.mem_map.mpr ⟨x, hTr, hxId⟩)
          have hNdNext : ((remAcc ++ [residual] ++ tl ++ (trAcc ++ [splitDef])).map (·.defectId)).Nodup := by
            have hEq : (remAcc ++ [residual] ++ tl ++ (trAcc ++ [splitDef])).map (·.defectId) =
                (remAcc ++ [residual] ++ tl ++ trAcc).map (·.defectId) ++ [freshId] := by
              simp only [List.map_append, List.map_cons, List.map_nil, splitDef, List.append_assoc]
            rw [hEq, List.nodup_append]
            refine ⟨hNdMid, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, ?_⟩
            intro a ha b hb heq; subst heq
            rcases List.mem_cons.mp hb with rfl | hN
            · exact hFreshNotMid ha
            · cases hN
          have hDisjNext : ∀ x ∈ remAcc ++ [residual] ++ tl ++ (trAcc ++ [splitDef]),
              ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId := by
            intro x hx b hb d0 hd0
            rcases List.mem_append.mp hx with h12 | hTrS
            · rcases List.mem_append.mp h12 with h1 | hTl
              · rcases List.mem_append.mp h1 with hRem | hRes
                · exact hDisjBr x (List.mem_append_left _ (List.mem_append_left _ hRem)) b hb d0 hd0
                · rcases List.mem_cons.mp hRes with rfl | hN
                  · exact hDisjBr d (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) b hb d0 hd0
                  · cases hN
              · exact hDisjBr x (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hTl))) b hb d0 hd0
            · rcases List.mem_append.mp hTrS with hTr | hSp
              · exact hDisjBr x (List.mem_append_right _ hTr) b hb d0 hd0
              · rcases List.mem_cons.mp hSp with hEq | hN
                · exact fun heq => hNotBrS b hb (List.mem_map.mpr ⟨d0, hd0, (by rw [hEq] at heq; exact heq.symm)⟩)
                · cases hN
          have hAllNext : ∀ x ∈ remAcc ++ [residual] ++ tl, x.defectId ∈ s.ledger.ejectedDefects.map (·.defectId) := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | hTl
            · rcases List.mem_append.mp h1 with hRem | hRes
              · exact hAllInS x (List.mem_append_left _ hRem)
              · rcases List.mem_cons.mp hRes with rfl | hN
                · exact hAllInS d (List.mem_append_right _ List.mem_cons_self)
                · cases hN
            · exact hAllInS x (List.mem_append_right _ (List.mem_cons_of_mem _ hTl))
          obtain ⟨h1, h2, h3, h4⟩ := ih hNdNext hDisjNext hAllNext hSplit
          refine ⟨h1, h2, fun x hx => ?_, fun x hx => ?_⟩
          · rcases h3 x hx with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
            · rcases List.mem_append.mp hA with hT | hSp
              · exact .inl hT
              · rcases List.mem_cons.mp hSp with rfl | hN
                · exact .inr ⟨d, List.mem_cons_self, rfl, .inr rfl, rfl, hMOcc⟩
                · cases hN
            · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩
          · rcases h4 x hx with hA | ⟨d0, hd0, hs, hi, hsc, ho⟩
            · rcases List.mem_append.mp hA with hR | hRes
              · exact .inl hR
              · rcases List.mem_cons.mp hRes with rfl | hN
                · exact .inr ⟨d, List.mem_cons_self, rfl, .inr rfl, rfl, hUOcc⟩
                · cases hN
            · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hi, hsc, ho⟩

theorem upsertBranchRun_perm {runs : List BranchRunState} {newBr : BranchRunState}
    (hNd : (runs.map (·.branch.branch)).Nodup) :
    ∃ rest : List BranchRunState,
      List.Perm (upsertBranchRun runs newBr) (newBr :: rest) ∧
      List.Sublist rest runs ∧
      (∀ b ∈ rest, b.branch.branch ≠ newBr.branch.branch) := by
  unfold upsertBranchRun
  cases hAny : runs.any (fun br => br.branch.branch == newBr.branch.branch) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨runs, List.perm_append_singleton newBr runs, List.Sublist.refl _, ?_⟩
    intro b hb heq
    have hT : runs.any (fun x => x.branch.branch == newBr.branch.branch) = true :=
      List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr heq⟩
    rw [hT] at hAny; cases hAny
  | true =>
    simp only [↓reduceIte]
    have hGo : ∀ (xs : List BranchRunState),
        (xs.map (·.branch.branch)).Nodup →
        xs.any (fun br => br.branch.branch == newBr.branch.branch) = true →
        ∃ rest : List BranchRunState,
          List.Perm (xs.map fun br => if br.branch.branch == newBr.branch.branch then newBr else br) (newBr :: rest) ∧
          List.Sublist rest xs ∧
          (∀ b ∈ rest, b.branch.branch ≠ newBr.branch.branch) := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x tl ih =>
        intro hnd hA
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.any_cons, Bool.or_eq_true] at hA
        by_cases hxb : (x.branch.branch == newBr.branch.branch) = true
        · have hxEq := beq_iff_eq.mp hxb
          have hTlNe : ∀ y ∈ tl, y.branch.branch ≠ newBr.branch.branch := fun y hy heq =>
            hnd.1 (List.mem_map.mpr ⟨y, hy, heq.trans hxEq.symm⟩)
          have hMapTl : tl.map (fun br => if br.branch.branch == newBr.branch.branch then newBr else br) = tl := by
            conv => rhs; rw [← List.map_id tl]
            apply List.map_congr_left; intro y hy
            have hF : (y.branch.branch == newBr.branch.branch) = false := beq_false_of_ne (hTlNe y hy)
            simp only [hF, Bool.false_eq_true, ↓reduceIte, id_eq]
          simp only [List.map_cons, hxb, ↓reduceIte, hMapTl]
          exact ⟨tl, List.Perm.refl _, List.Sublist.cons x (List.Sublist.refl tl), hTlNe⟩
        · have hATl : tl.any (fun br => br.branch.branch == newBr.branch.branch) = true :=
            hA.resolve_left hxb
          obtain ⟨rest, hP, hSub, hNe⟩ := ih hnd.2 hATl
          simp only [List.map_cons, hxb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨x :: rest, List.Perm.trans (List.Perm.cons x hP) (List.Perm.swap newBr x rest),
            List.Sublist.cons_cons x hSub, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hbR
          · exact fun heq => hxb (beq_iff_eq.mpr heq)
          · exact hNe b hbR
    exact hGo runs hNd hAny

theorem handleEnterChangeSet_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {req : GateEntryRequest} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleEnterChangeSet s nowMs (s.seqNo + 1) req = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleEnterChangeSet at hStep
  cases hPre : checkEntryPreconditions s req with
  | error _ => rw [hPre] at hStep; cases hStep
  | ok uPre =>
    rw [hPre] at hStep; dsimp only at hStep
    unfold checkEntryPreconditions at hPre
    have hReqRepoEq : req.repo = s.ledger.repo := by
      cases h : (req.repo != s.ledger.repo) with
      | false => simpa [bne_iff_ne] using h
      | true => simp only [h, ↓reduceIte] at hPre; cases hPre
    replace hPre := ite_error_eq_ok hPre
    replace hPre := ite_error_eq_ok hPre
    replace hPre := ite_error_eq_ok hPre
    cases hChRepo : allExcept (fun c => if c.repo != s.ledger.repo then Except.error (DomainRejection.repoMismatch s.ledger.repo c.repo) else Except.ok ()) req.changes.toList with
    | error _ => rw [hChRepo] at hPre; cases hPre
    | ok _ =>
      rw [hChRepo] at hPre; dsimp only at hPre
      have hReqChRepo : ∀ c ∈ req.changes.toList, c.repo = s.ledger.repo := by
        intro c hc
        have h1 := (allExcept_ok_iff _ _).mp hChRepo c hc
        cases hne : (c.repo != s.ledger.repo) with
        | true => simp only [hne, ↓reduceIte] at h1; cases h1
        | false => simpa [bne_iff_ne] using hne
      let changeIds := req.changes.toList.map (·.changeId)
      have hPreAfterBr : (if s.branchRuns.any (fun br => br.runId == req.runId) then Except.error (DomainRejection.invalidPhase "fresh runId" req.runId.value)
          else
            if changeIds.eraseDups.length != changeIds.length then
              Except.error (DomainRejection.authorityRejected (.duplicateIdentifier "changes" "duplicate change_id in changeset entry"))
            else
              allExcept (fun br => if !br.phase.isTerminal then
                allExcept (fun cid => if br.changes.any (fun c => c.changeId == cid) then Except.error (DomainRejection.changeAlreadyActiveInOtherRun cid br.runId) else Except.ok ()) changeIds
                else Except.ok ()) s.branchRuns) = .ok () := by
        cases hf : findBranchRunByBranch? s req.branch.branch with
        | none => rw [hf] at hPre; exact hPre
        | some ex =>
          rw [hf] at hPre; dsimp only at hPre
          cases ht : ex.phase.isTerminal with
          | false => simp only [ht, Bool.not_false, ↓reduceIte] at hPre; cases hPre
          | true => simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPre; exact hPre
      have hFreshRunId : ∀ b ∈ s.branchRuns, b.runId ≠ req.runId := by
        cases hAny : s.branchRuns.any (fun br => br.runId == req.runId) with
        | true => simp only [hAny, ↓reduceIte] at hPreAfterBr; cases hPreAfterBr
        | false =>
          intro b hb heq
          have hT : s.branchRuns.any (fun br => br.runId == req.runId) = true :=
            List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr heq⟩
          rw [hT] at hAny; cases hAny
      replace hPreAfterBr := ite_error_eq_ok hPreAfterBr
      have hCidsNd : changeIds.Nodup := by
        cases hLen : (changeIds.eraseDups.length != changeIds.length) with
        | true => simp only [hLen, ↓reduceIte] at hPreAfterBr; cases hPreAfterBr
        | false => exact nodup_of_eraseDups_length_eq (by simpa [bne_iff_ne] using hLen)
      replace hPreAfterBr := ite_error_eq_ok hPreAfterBr
      have hCidsDisj : ∀ b ∈ s.branchRuns, b.phase.isTerminal = false →
          ∀ c ∈ b.changes, ∀ cid ∈ changeIds, c.changeId ≠ cid := by
        intro b hb hnt c hc cid hcid heq
        have h1 := (allExcept_ok_iff _ _).mp hPreAfterBr b hb
        simp only [hnt, Bool.not_false, ↓reduceIte] at h1
        have h2 := (allExcept_ok_iff _ _).mp h1 cid hcid
        have hAny : b.changes.any (fun x => x.changeId == cid) = true :=
          List.any_eq_true.mpr ⟨c, hc, beq_iff_eq.mpr heq⟩
        simp only [hAny, ↓reduceIte] at h2; cases h2
      cases hMerge : mergeEntryChanges s s.ledger req.changes.toList with
      | error _ => rw [hMerge] at hStep; cases hStep
      | ok mRes =>
        rcases mRes with ⟨led1, mergedChanges⟩
        rw [hMerge] at hStep; dsimp only at hStep
        obtain ⟨hInv1, hm1, hm2, hm3, hm4, _, _, hmLen, hmIds, hmCh, _⟩ :=
          mergeEntryChanges_preserves_coreInv (led := s.ledger) hInv rfl rfl hReqChRepo hMerge
        cases hSplit : splitTransferEjectedDefects s changeIds [] [] led1.ejectedDefects with
        | error _ => rw [hSplit] at hStep; cases hStep
        | ok sRes =>
          rcases sRes with ⟨transferred, remainingEjected⟩
          rw [hSplit] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          have hNdIn : (([] ++ led1.ejectedDefects ++ []).map (fun d : ChangeDefect => d.defectId)).Nodup := by
            simp only [List.nil_append, List.append_nil, hm4]
            have h := hInv.defectIdsNodup; rw [List.map_append] at h; exact (List.nodup_append.mp h).1
          have hDisjIn : ∀ d ∈ [] ++ led1.ejectedDefects ++ [], ∀ b ∈ s.branchRuns, ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId := by
            intro d hd b hb d0 hd0 heq
            simp only [List.nil_append, List.append_nil, hm4] at hd
            have h := hInv.defectIdsNodup; rw [List.map_append, List.nodup_append] at h
            exact h.2.2 d.defectId (List.mem_map.mpr ⟨d, hd, rfl⟩) d0.defectId
              (List.mem_map.mpr ⟨d0, List.mem_flatMap.mpr ⟨b, hb, hd0⟩, rfl⟩) heq
          have hAllInS : ∀ d ∈ [] ++ led1.ejectedDefects, d.defectId ∈ s.ledger.ejectedDefects.map (·.defectId) := by
            intro d hd; simp only [List.nil_append, hm4] at hd; exact List.mem_map.mpr ⟨d, hd, rfl⟩
          obtain ⟨hSpNd, hSpDisj, hTrOrig, hRemOrig⟩ := splitTransferEjectedDefects_spec hNdIn hDisjIn hAllInS hSplit
          let led2 : RepoLedger := { led1 with ejectedDefects := remainingEjected }
          let loadCmd := EffectCommand.loadTrustedPolicy req.repo req.branch.defaultBranch
          let pending := mkPendingEffectAtSeq req.repo req.runId (s.seqNo + 1) .loadPolicy loadCmd
          let newBr : BranchRunState :=
            { branch := req.branch, runId := req.runId, changeSetId := req.changeSetId,
              submittedHead := req.submittedHead, closingRefs := req.closingRefs, policy := none,
              changes := mergedChanges, ejectedChanges := [], sweptChanges := changeIds,
              lastObservedChangedPaths := [], custody := some (.userOwned req.submittedHead),
              phase := .awaitingEffect pending .afterPolicyLoad, defects := transferred,
              stagedClosures := [], verifiedUpstreamCommits := [], settledEffects := [],
              reviewRepairRounds := 0, verifyRepairRounds := 0, autoFixUsed := zeroAutoFixBudgets,
              reconcileAttempts := 0, stepResumeAttempts := 0, ciPollAttempts := 0,
              sweepsCompleted := 0, passedWithOverride := hasActiveShippedException transferred,
              ciOverrideRationale := none, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs,
              lastActivityAtMs := nowMs }
          let s2 : KernelState := { s with seqNo := s.seqNo + 1, ledger := led2, branchRuns := upsertBranchRun s.branchRuns newBr }
          obtain ⟨rest, hPerm, hSubRuns, hRestNe⟩ := upsertBranchRun_perm (runs := s.branchRuns) (newBr := newBr) hInv.branchNamesNodup
          have hMemUp : ∀ b ∈ upsertBranchRun s.branchRuns newBr,
              b = newBr ∨ (b ∈ s.branchRuns ∧ b.branch.branch ≠ req.branch.branch) := by
            intro b hb
            rcases List.mem_cons.mp (hPerm.subset hb) with rfl | hbR
            · exact .inl rfl
            · exact .inr ⟨hSubRuns.subset hbR, hRestNe b hbR⟩
          have hRecMerged : ∀ c ∈ mergedChanges ++ ([] : List ChangeRecord), ∃ rec,
              led2.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
              ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true := by
            intro c hc; simp only [List.append_nil] at hc; exact (hmCh c hc).2
          have hDefAuthorsSub : ∀ src (pred : ChangeDefect → Bool),
              (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
              ∀ a, a ∈ defectsAuthorsForSource (takeSnapshot s2) led2 src pred →
                a ∈ defectsAuthorsForSource (takeSnapshot { s with ledger := led1 }) led1 src pred := by
            intro src pred hPred a ha
            unfold defectsAuthorsForSource takeSnapshot at ha ⊢
            dsimp only [s2, led2] at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hRem | hBr
            · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hRem
              rw [List.mem_filter, Bool.and_eq_true] at hd'F
              rcases hRemOrig d' hd'F.1 with hNil | ⟨d, hdIn, hsrc, _, hsc, hsub⟩
              · cases hNil
              · left
                refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, (Bool.and_eq_true _ _).mpr ⟨by rw [← hsrc]; exact hd'F.2.1, by rw [← hPred d' d hsc]; exact hd'F.2.2⟩⟩, ?_⟩
                rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)), haP⟩
                · cases h
            · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
              obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
              rw [List.mem_filter, Bool.and_eq_true] at hd'F
              rcases hMemUp b hbIn with rfl | ⟨hbOld, _⟩
              · rcases hTrOrig d' hd'F.1 with hNil | ⟨d, hdIn, hsrc, _, hsc, hsub⟩
                · cases hNil
                · left
                  refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, (Bool.and_eq_true _ _).mpr ⟨by rw [← hsrc]; exact hd'F.2.1, by rw [← hPred d' d hsc]; exact hd'F.2.2⟩⟩, ?_⟩
                  rw [lookupLedgerAuthors_eq_empty_of_recorded hRecMerged] at haD
                  rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                  rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                  · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                  · cases h
              · exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hd'F.1, (Bool.and_eq_true _ _).mpr hd'F.2⟩, haD⟩⟩)
          have hElimSub : ∀ src sm1? a,
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s2) led2 src sm1? →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := led1 }) led1 src sm1? := by
            intro src sm1? a ha
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
            dsimp only [s2, led2] at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hActEj | hSeen
            · left
              rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
              rcases hActEj with hAct | hEj
              · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
                rw [List.mem_filter] at hbF
                obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                rw [List.mem_filter] at hd'F
                rcases hMemUp b hbF.1 with rfl | ⟨hbOld, _⟩
                · rcases hTrOrig d' hd'F.1 with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
                  · cases hNil
                  · right
                    refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hsrc]; exact hd'F.2⟩, ?_⟩
                    rw [lookupLedgerAuthors_eq_empty_of_recorded hRecMerged] at haD
                    rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                    rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                    · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                    · cases h
                · exact .inl (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩,
                    List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr hd'F, haD⟩⟩)
              · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hEj
                rw [List.mem_filter] at hd'F
                rcases hRemOrig d' hd'F.1 with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
                · cases hNil
                · right
                  refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hsrc]; exact hd'F.2⟩, ?_⟩
                  rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                  rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                  · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)), haP⟩
                  · cases h
            · exact .inr hSeen
          have hSubFlatMap : ∀ {α β : Type} {f : α → List β} {l1 l2 : List α},
              List.Sublist l1 l2 → List.Sublist (l1.flatMap f) (l2.flatMap f) := by
            intro α β f l1 l2 hSub
            induction hSub with
            | slnil => exact List.Sublist.slnil
            | cons a _ ih => exact List.Sublist.trans ih (List.sublist_append_right _ _)
            | cons_cons a _ ih => exact List.Sublist.append (List.Sublist.refl _) ih
          have hCore2 : CoreInv ownership s2 :=
            { repoEq := hm1.trans hInv.repoEq
              ownershipEq := hm2.trans hInv.ownershipEq
              branchNamesNodup := by
                apply (List.Perm.nodup_iff (List.Perm.map _ hPerm)).mpr
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, List.Pairwise.sublist (List.Sublist.map _ hSubRuns) hInv.branchNamesNodup⟩
                obtain ⟨b, hb, hbb⟩ := List.mem_map.mp hm; exact hRestNe b hb hbb
              runIdsNodup := by
                apply (List.Perm.nodup_iff (List.Perm.map _ hPerm)).mpr
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, List.Pairwise.sublist (List.Sublist.map _ hSubRuns) hInv.runIdsNodup⟩
                obtain ⟨b, hb, hrid⟩ := List.mem_map.mp hm; exact hFreshRunId b (hSubRuns.subset hb) hrid
              nonTerminalChangesNodup := by
                have hP := perm_flatMap (fun br : BranchRunState => br.changes.map (·.changeId))
                  (List.Perm.filter (fun br : BranchRunState => !br.phase.isTerminal) hPerm)
                apply (List.Perm.nodup_iff hP).mpr
                simp only [List.filter_cons, newBr, SM2Phase.isTerminal, Bool.not_false, ↓reduceIte, List.flatMap_cons, List.nodup_append]
                refine ⟨by rw [hmIds]; exact hCidsNd,
                  List.Pairwise.sublist (hSubFlatMap (List.Sublist.filter _ hSubRuns)) hInv.nonTerminalChangesNodup, ?_⟩
                intro cid1 hc1 cid2 hc2 heq; subst heq
                rw [hmIds] at hc1
                obtain ⟨b, hbF, hcB⟩ := List.mem_flatMap.mp hc2
                rw [List.mem_filter] at hbF
                obtain ⟨c, hcIn, hcId⟩ := List.mem_map.mp hcB
                have hnt : b.phase.isTerminal = false := by
                  cases ht : b.phase.isTerminal with
                  | false => rfl
                  | true => unfold SM2Phase.isTerminal at ht; rw [ht] at hbF; cases hbF.2
                exact hCidsDisj b (hSubRuns.subset hbF.1) hnt c hcIn cid1 hc1 hcId
              changeAuthorKeysNodup := hInv1.changeAuthorKeysNodup
              sm1SourcesNodup := hInv1.sm1SourcesNodup
              defectIdsNodup := by
                have hP := List.Perm.map (·.defectId) (List.Perm.append_left remainingEjected (perm_flatMap (·.defects) hPerm))
                apply (List.Perm.nodup_iff hP).mpr
                have hAssoc : (remainingEjected ++ (newBr :: rest).flatMap (·.defects)).map (·.defectId) =
                    (remainingEjected ++ transferred).map (·.defectId) ++ (rest.flatMap (·.defects)).map (·.defectId) := by
                  simp only [List.flatMap_cons, List.map_append, List.append_assoc, newBr]
                rw [hAssoc, List.nodup_append]
                have hBrNd : ((s.branchRuns.flatMap (·.defects)).map (·.defectId)).Nodup := by
                  have h := hInv.defectIdsNodup; rw [List.map_append] at h; exact (List.nodup_append.mp h).2.1
                refine ⟨hSpNd, List.Pairwise.sublist (List.Sublist.map _ (hSubFlatMap hSubRuns)) hBrNd, ?_⟩
                intro id1 h1 id2 h2 heq; subst heq
                obtain ⟨d1, hd1, hd1Id⟩ := List.mem_map.mp h1
                obtain ⟨d2, hd2, hd2Id⟩ := List.mem_map.mp h2
                obtain ⟨b, hbIn, hd2B⟩ := List.mem_flatMap.mp hd2
                exact hSpDisj d1 hd1 b (hSubRuns.subset hbIn) d2 hd2B (hd1Id.trans hd2Id.symm)
              sm1Valid := by
                intro r hr
                obtain ⟨r1, r2, r3, r4⟩ := hInv1.sm1Valid r hr
                refine ⟨r1, r2, ?_, ?_⟩
                · cases hst : r.state with
                  | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                    rw [hst] at r3; exact r3
                  | deferredActive _ _ _ =>
                    rw [hst] at r3
                    exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_sub (hElimSub r.source (some r)) r3.2.2.2⟩
                  | eliminatedUpstream _ _ _ =>
                    rw [hst] at r3; exact vsa_sub (hElimSub r.source (some r)) r3
                  | ownerAcceptedRisk _ _ =>
                    rw [hst] at r3
                    exact vsa_sub (eraseDups_append_sub (hElimSub r.source (some r))
                      (hDefAuthorsSub r.source _ (fun _ _ h => by simp [h]))) r3
                  | reopenedByOwner _ _ _ =>
                    rw [hst] at r3
                    exact ⟨vsa_sub (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun _ _ h => by simp [h]))) r3.1,
                           vsa_sub (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun _ _ h => by simp [h]))) r3.2⟩
                · intro wm hwm
                  obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                  exact ⟨w1, w2, vsa_sub (eraseDups_append_sub (hElimSub r.source (some r))
                    (hDefAuthorsSub r.source _ (fun _ _ h => by simp [h]))) w3⟩
              ejectedDefectsValid := by
                intro d' hd'
                rcases hRemOrig d' hd' with hNil | ⟨d, hdIn, hsrc, hic, hsc, hsub⟩
                · cases hNil
                · exact defectValid_of_sub_occ (hInv1.ejectedDefectsValid d hdIn) (fun _ h => by cases h) hsrc hic hsc hsub
              branchRunsValid := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · refine ⟨?_, ?_, (fun _ h => by cases h), ?_, ?_, (fun _ h => by cases h), ?_, (fun h => absurd rfl h), by simp [newBr, hasBranchRunOverride], (fun h => by cases h), ⟨(fun _ _ _ h => by cases h), trivial⟩⟩
                  · intro hnil; dsimp only [newBr] at hnil; rw [hnil] at hmLen; cases hC : req.changes.toList with
                    | nil => exact absurd hC (by unfold NonEmptyList.toList; intro h; cases h)
                    | cons _ _ => rw [hC] at hmLen; cases hmLen
                  · intro cid hcid
                    have hInM : cid ∈ mergedChanges.map (·.changeId) := hmIds.symm ▸ hcid
                    obtain ⟨c, hcIn, hcId⟩ := List.mem_map.mp hInM
                    obtain ⟨_, rec, hfind, _⟩ := hmCh c hcIn
                    exact List.any_eq_true.mpr ⟨(c.changeId, rec), List.mem_of_find?_eq_some hfind, beq_iff_eq.mpr hcId⟩
                  · intro c hc
                    simp only [newBr, List.append_nil] at hc
                    obtain ⟨hcr, rec, hf, hm⟩ := hmCh c hc
                    exact ⟨hcr.trans hm1.symm, rec, hf, hm⟩
                  · intro d' hd'
                    rcases hTrOrig d' hd' with hNil | ⟨d, hdIn, hsrc, hic, hsc, hsub⟩
                    · cases hNil
                    · exact ⟨fun cid hcid => (hsub cid hcid).2,
                        defectValid_of_sub_occ (hInv1.ejectedDefectsValid d hdIn) hRecMerged hsrc hic hsc (fun cid hcid => (hsub cid hcid).1)⟩
                  · intro p tgt hph
                    injection hph with hpEq htEq; subst hpEq; subst htEq
                    exact ⟨hReqRepoEq.trans hm1.symm, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv1.branchRunsValid b hbOld
                  refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, b9, b10, b11⟩
                  · intro p tgt hph
                    obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                    exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
                      vsa_sub (hElimSub src _) (p3 src forms ls cert ca hs rem ht)⟩
                  · intro hne
                    obtain ⟨s1, s2, s3⟩ := b8 hne
                    refine ⟨s1, s2, fun p hp => ?_⟩
                    obtain ⟨d, hfd, hauth⟩ := s3 p hp
                    refine ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ h => h)) hauth⟩
              escapesValid := hInv1.escapesValid
              pendingAgentSafe := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · intro p tgt hph
                  injection hph with hpEq _; subst hpEq
                  exact ⟨(fun _ hc => by dsimp only [pending, mkPendingEffectAtSeq, loadCmd] at hc; cases hc),
                    (fun _ hm => by simp [pending, mkPendingEffectAtSeq, loadCmd, isPublishCmdFor] at hm),
                    (fun _ _ hc => by dsimp only [pending, mkPendingEffectAtSeq, loadCmd] at hc; cases hc)⟩
                · exact hInv1.pendingAgentSafe b hbOld
              prePushSafe := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                · exact hInv1.prePushSafe b hbOld
              recheckWF := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · exact ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                · exact hInv1.recheckWF b hbOld
              defectChangesInSeen := by
                intro d' hd'
                have hFromOrig : ∀ d ∈ led1.ejectedDefects,
                    (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList) →
                    d'.source = d.source →
                    ∃ r ∈ led2.sm1, r.source = d'.source ∧
                      ∀ cid ∈ d'.attributedChanges.changes.toList, ∃ occ ∈ r.seenOccurrences.toList, occ.contains cid = true := by
                  intro d hdIn hsub hsrc
                  obtain ⟨r, hr, hsr, hcov⟩ := hInv1.defectChangesInSeen d (List.mem_append_left _ hdIn)
                  exact ⟨r, hr, hsr.trans hsrc.symm, fun cid hcid => hcov cid (hsub cid hcid)⟩
                rcases List.mem_append.mp hd' with hRem | hBr
                · rcases hRemOrig d' hRem with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
                  · cases hNil
                  · exact hFromOrig d hdIn hsub hsrc
                · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                  rcases hMemUp b hbIn with rfl | ⟨hbOld, _⟩
                  · rcases hTrOrig d' hdB with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
                    · cases hNil
                    · exact hFromOrig d hdIn (fun cid hcid => (hsub cid hcid).1) hsrc
                  · exact hInv1.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdB⟩))
              sm1SeenNodup := hInv1.sm1SeenNodup
              branchChangesNodup := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · simp only [newBr, List.append_nil]; rw [hmIds]; exact hCidsNd
                · exact hInv1.branchChangesNodup b hbOld
              settledSeqLe := by
                intro b hb k hk
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · cases hk
                · exact Nat.le_trans (hInv1.settledSeqLe b hbOld k hk) (Nat.le_succ _)
              pendingMetaValid := by
                intro b hb p tgt hph
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · injection hph with hpEq htEq; subst hpEq; subst htEq
                  refine ⟨Nat.le_refl _, rfl, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                  dsimp only [s2, pending, mkPendingEffectAtSeq, loadCmd, led2]
                  unfold validatePendingEffectCommand
                  simp only [hm1, hReqRepoEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                · obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv1.pendingMetaValid b hbOld p tgt hph
                  exact ⟨Nat.le_trans pm1 (Nat.le_succ _), pm2, pm3, pm4, pm5⟩
              custodyValid := by
                intro b hb
                rcases hMemUp b hb with rfl | ⟨hbOld, _⟩
                · rfl
                · exact hInv1.custodyValid b hbOld
              escapesOccInLedger := hInv1.escapesOccInLedger }
          have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe s2 pending.command
            (fun _ h => by dsimp only [pending, mkPendingEffectAtSeq, loadCmd] at h; cases h)
            (fun _ => rfl)
            (fun _ _ h => by dsimp only [pending, mkPendingEffectAtSeq, loadCmd] at h; cases h)
          exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore2 (by change sm1StepMono s.ledger.sm1 led1.sm1; rw [hm3]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush

theorem splitEjectedRunDefects_spec
    {s : KernelState} {br : BranchRunState} {remIds : List ChangeId}
    {keptAcc ejAcc rest keptOut ejOut : List ChangeDefect}
    (hNdIn : ((keptAcc ++ rest ++ ejAcc).map (·.defectId)).Nodup)
    (hDisjOther : ∀ d ∈ keptAcc ++ rest ++ ejAcc,
      (∀ e ∈ s.ledger.ejectedDefects, d.defectId ≠ e.defectId) ∧
      (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId))
    (hRestInBr : ∀ d ∈ rest, d.defectId ∈ br.defects.map (·.defectId))
    (hbr : br ∈ s.branchRuns)
    (hSplit : splitEjectedRunDefects s remIds keptAcc ejAcc rest = .ok (keptOut, ejOut)) :
    ((keptOut ++ ejOut).map (·.defectId)).Nodup ∧
    (∀ d ∈ keptOut ++ ejOut,
      (∀ e ∈ s.ledger.ejectedDefects, d.defectId ≠ e.defectId) ∧
      (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId)) ∧
    (∀ d' ∈ keptOut, d' ∈ keptAcc ∨
      ∃ d ∈ rest, d'.defectId = d.defectId ∧ d'.source = d.source ∧
        (d'.instanceClosure = d.instanceClosure ∨
          d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges) ∧
        d'.systemicClosure = d.systemicClosure ∧
        (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList ∧ remIds.contains cid = true)) ∧
    (∀ d' ∈ ejOut, d' ∈ ejAcc ∨
      ∃ d ∈ rest, d'.source = d.source ∧
        (d'.instanceClosure = d.instanceClosure ∨
          d'.instanceClosure = narrowInstanceClosure d.instanceClosure d'.attributedChanges) ∧
        d'.systemicClosure = d.systemicClosure ∧
        (∀ cid ∈ d'.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList ∧ remIds.contains cid = false)) ∧
    (∀ d ∈ rest, ∀ cid ∈ d.attributedChanges.changes.toList,
      ∃ d' ∈ keptOut ++ ejOut, d'.source = d.source ∧ d'.systemicClosure = d.systemicClosure ∧
        cid ∈ d'.attributedChanges.changes.toList) := by
  induction rest generalizing keptAcc ejAcc keptOut ejOut with
  | nil =>
    unfold splitEjectedRunDefects at hSplit
    injection hSplit with hp; injection hp with h1 h2; subst h1; subst h2
    simp only [List.append_nil] at hNdIn hDisjOther
    exact ⟨hNdIn, hDisjOther, fun _ h => .inl h, fun _ h => .inl h, fun _ h => by cases h⟩
  | cons d tl ih =>
    unfold splitEjectedRunDefects at hSplit; dsimp only at hSplit
    have hRestTl : ∀ x ∈ tl, x.defectId ∈ br.defects.map (·.defectId) :=
      fun x hx => hRestInBr x (List.mem_cons_of_mem _ hx)
    have hNdMove : ((keptAcc ++ [d] ++ tl ++ ejAcc).map (·.defectId)).Nodup := by
      simpa [List.append_assoc] using hNdIn
    have hDisjMove : ∀ x ∈ keptAcc ++ [d] ++ tl ++ ejAcc,
        (∀ e ∈ s.ledger.ejectedDefects, x.defectId ≠ e.defectId) ∧
        (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId) :=
      fun x hx => hDisjOther x (by simpa [List.append_assoc] using hx)
    have hSubEj : ∀ (kA eA rs kO eO : List ChangeDefect),
        splitEjectedRunDefects s remIds kA eA rs = .ok (kO, eO) → ∀ x ∈ eA, x ∈ eO := by
      intro kA eA rs
      induction rs generalizing kA eA with
      | nil => intro kO eO hS x hx; unfold splitEjectedRunDefects at hS; injection hS with hp; injection hp with _ h2; subst h2; exact hx
      | cons r rT ihr =>
        intro kO eO hS x hx
        unfold splitEjectedRunDefects at hS; dsimp only at hS
        cases hM2 : NonEmptyList.ofList? (r.attributedChanges.changes.toList.filter (fun c => !remIds.contains c)) with
        | none => rw [hM2] at hS; exact ihr _ _ _ _ hS x hx
        | some _ =>
          rw [hM2] at hS; dsimp only at hS
          cases hU2 : NonEmptyList.ofList? (r.attributedChanges.changes.toList.filter (fun c => remIds.contains c)) with
          | none => rw [hU2] at hS; exact ihr _ _ _ _ hS x (List.mem_append_left _ hx)
          | some _ =>
            rw [hU2] at hS; dsimp only at hS
            cases hA2 : allocateFreshDefectIdFromBase s _ _ _ with
            | error _ => rw [hA2] at hS; cases hS
            | ok _ => rw [hA2] at hS; exact ihr _ _ _ _ hS x (List.mem_append_left _ hx)
    have hSubKept : ∀ (kA eA rs kO eO : List ChangeDefect),
        splitEjectedRunDefects s remIds kA eA rs = .ok (kO, eO) → ∀ x ∈ kA, x ∈ kO := by
      intro kA eA rs
      induction rs generalizing kA eA with
      | nil => intro kO eO hS x hx; unfold splitEjectedRunDefects at hS; injection hS with hp; injection hp with h1 _; subst h1; exact hx
      | cons r rT ihr =>
        intro kO eO hS x hx
        unfold splitEjectedRunDefects at hS; dsimp only at hS
        cases hM2 : NonEmptyList.ofList? (r.attributedChanges.changes.toList.filter (fun c => !remIds.contains c)) with
        | none => rw [hM2] at hS; exact ihr _ _ _ _ hS x (List.mem_append_left _ hx)
        | some _ =>
          rw [hM2] at hS; dsimp only at hS
          cases hU2 : NonEmptyList.ofList? (r.attributedChanges.changes.toList.filter (fun c => remIds.contains c)) with
          | none => rw [hU2] at hS; exact ihr _ _ _ _ hS x hx
          | some _ =>
            rw [hU2] at hS; dsimp only at hS
            cases hA2 : allocateFreshDefectIdFromBase s _ _ _ with
            | error _ => rw [hA2] at hS; cases hS
            | ok _ => rw [hA2] at hS; exact ihr _ _ _ _ hS x (List.mem_append_left _ hx)
    cases hM : NonEmptyList.ofList? (d.attributedChanges.changes.toList.filter (fun c => !remIds.contains c)) with
    | none =>
      rw [hM] at hSplit
      have hAllInRem : ∀ cid ∈ d.attributedChanges.changes.toList, remIds.contains cid = true := by
        intro cid hcid
        cases hr : remIds.contains cid with
        | true => rfl
        | false =>
          have hFilt : cid ∈ d.attributedChanges.changes.toList.filter (fun c => !remIds.contains c) :=
            List.mem_filter.mpr ⟨hcid, by rw [hr]; rfl⟩
          rw [(nonEmptyList_ofList?_eq_none_iff _).mp hM] at hFilt; cases hFilt
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hNdMove hDisjMove hRestTl hSplit
      have hDInOut : d ∈ keptOut ++ ejOut :=
        List.mem_append_left _ (hSubKept _ _ _ _ _ hSplit d (List.mem_append_right _ List.mem_cons_self))
      refine ⟨h1, h2, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h3 x hx with hA | ⟨d0, hd0, hi0, hs, hic, hsc, ho⟩
        · rcases List.mem_append.mp hA with hK | hD
          · exact .inl hK
          · rcases List.mem_cons.mp hD with hEq | hN
            · exact .inr ⟨d, List.mem_cons_self, by rw [hEq], by rw [hEq], .inl (by rw [hEq]), by rw [hEq], fun c hc => ⟨by rw [hEq] at hc; exact hc, hAllInRem c (by rw [hEq] at hc; exact hc)⟩⟩
            · cases hN
        · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hi0, hs, hic, hsc, ho⟩
      · rcases h4 x hx with hA | ⟨d0, hd0, hs, hic, hsc, ho⟩
        · exact .inl hA
        · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hic, hsc, ho⟩
      · rcases List.mem_cons.mp hx with hEq | hxT
        · intro cid hcid; exact ⟨d, hDInOut, by rw [hEq], by rw [hEq], by rw [hEq] at hcid; exact hcid⟩
        · exact h5 x hxT
    | some matchedNel =>
      rw [hM] at hSplit; dsimp only at hSplit
      have hMList := nel_ofList?_toList hM
      have hMOcc : ∀ cid ∈ (OccurrenceKey.normalize matchedNel).changes.toList,
          cid ∈ d.attributedChanges.changes.toList ∧ remIds.contains cid = false := by
        intro cid hcid
        have hm := (OccurrenceKey.normalize_mem_iff matchedNel cid).mp hcid
        rw [hMList, List.mem_filter] at hm
        exact ⟨hm.1, by cases h : remIds.contains cid <;> simp_all⟩
      cases hU : NonEmptyList.ofList? (d.attributedChanges.changes.toList.filter (fun c => remIds.contains c)) with
      | none =>
        rw [hU] at hSplit; dsimp only at hSplit
        let dEj := if OccurrenceKey.normalize matchedNel == d.attributedChanges then d
          else
            { d with
              attributedChanges := OccurrenceKey.normalize matchedNel
              instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize matchedNel) }
        have hdEjProps : dEj.defectId = d.defectId ∧ dEj.source = d.source ∧
            (dEj.instanceClosure = d.instanceClosure ∨
              dEj.instanceClosure = narrowInstanceClosure d.instanceClosure dEj.attributedChanges) ∧
            dEj.systemicClosure = d.systemicClosure ∧
            (∀ cid ∈ dEj.attributedChanges.changes.toList, cid ∈ d.attributedChanges.changes.toList ∧ remIds.contains cid = false) ∧
            (∀ cid ∈ d.attributedChanges.changes.toList, cid ∈ dEj.attributedChanges.changes.toList) := by
          have hAllNotRem : ∀ cid ∈ d.attributedChanges.changes.toList, remIds.contains cid = false := by
            intro cid hcid
            cases hr : remIds.contains cid with
            | false => rfl
            | true =>
              have hF : cid ∈ d.attributedChanges.changes.toList.filter (fun c => remIds.contains c) :=
                List.mem_filter.mpr ⟨hcid, hr⟩
              rw [(nonEmptyList_ofList?_eq_none_iff _).mp hU] at hF; cases hF
          dsimp only [dEj]
          cases hEq : (OccurrenceKey.normalize matchedNel == d.attributedChanges) with
          | true =>
            have hOccEq := beq_iff_eq.mp hEq
            exact ⟨rfl, rfl, .inl rfl, rfl, fun cid hcid => hMOcc cid (hOccEq.symm ▸ hcid), fun _ h => h⟩
          | false =>
            refine ⟨rfl, rfl, .inr rfl, rfl, hMOcc, fun cid hcid => ?_⟩
            apply (OccurrenceKey.normalize_mem_iff matchedNel cid).mpr
            rw [hMList, List.mem_filter]
            exact ⟨hcid, by rw [hAllNotRem cid hcid]; rfl⟩
        have hNdNext : ((keptAcc ++ tl ++ (ejAcc ++ [dEj])).map (·.defectId)).Nodup := by
          have hP : List.Perm ((keptAcc ++ tl ++ (ejAcc ++ [dEj])).map (·.defectId))
              ((keptAcc ++ d :: tl ++ ejAcc).map (·.defectId)) := by
            simp only [List.map_append, List.map_cons, List.map_nil, hdEjProps.1]
            have h1 := List.perm_append_comm (l₁ := ejAcc.map (·.defectId)) (l₂ := [d.defectId])
            have h2 := List.Perm.append_left ((keptAcc.map (·.defectId)) ++ (tl.map (·.defectId))) h1
            have h3 : List.Perm (keptAcc.map (·.defectId) ++ tl.map (·.defectId) ++ ([d.defectId] ++ ejAcc.map (·.defectId)))
                (keptAcc.map (·.defectId) ++ ([d.defectId] ++ tl.map (·.defectId)) ++ ejAcc.map (·.defectId)) := by
              simp only [List.append_assoc]
              apply List.Perm.append_left
              have h4 := List.Perm.append_right (ejAcc.map (·.defectId)) (List.perm_append_comm (l₁ := tl.map (·.defectId)) (l₂ := [d.defectId]))
              simp only [List.append_assoc] at h4 ⊢
              exact h4
            exact List.Perm.trans h2 h3
          exact (List.Perm.nodup_iff hP).mpr hNdIn
        have hDisjNext : ∀ x ∈ keptAcc ++ tl ++ (ejAcc ++ [dEj]),
            (∀ e ∈ s.ledger.ejectedDefects, x.defectId ≠ e.defectId) ∧
            (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId) := by
          intro x hx
          rcases List.mem_append.mp hx with hKT | hEA
          · rcases List.mem_append.mp hKT with hK | hT
            · exact hDisjOther x (List.mem_append_left _ (List.mem_append_left _ hK))
            · exact hDisjOther x (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hT)))
          · rcases List.mem_append.mp hEA with hE | hD
            · exact hDisjOther x (List.mem_append_right _ hE)
            · rcases List.mem_cons.mp hD with rfl | hN
              · rw [hdEjProps.1]; exact hDisjOther d (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              · cases hN
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih hNdNext hDisjNext hRestTl hSplit
        have hdEjOut : dEj ∈ keptOut ++ ejOut :=
          List.mem_append_right _ (hSubEj _ _ _ _ _ hSplit dEj (List.mem_append_right _ List.mem_cons_self))
        refine ⟨h1, h2, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · rcases h3 x hx with hA | ⟨d0, hd0, hi0, hs, hic, hsc, ho⟩
          · exact .inl hA
          · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hi0, hs, hic, hsc, ho⟩
        · rcases h4 x hx with hA | ⟨d0, hd0, hs, hic, hsc, ho⟩
          · rcases List.mem_append.mp hA with hE | hD
            · exact .inl hE
            · rcases List.mem_cons.mp hD with rfl | hN
              · exact .inr ⟨d, List.mem_cons_self, hdEjProps.2.1, hdEjProps.2.2.1, hdEjProps.2.2.2.1, hdEjProps.2.2.2.2.1⟩
              · cases hN
          · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hic, hsc, ho⟩
        · rcases List.mem_cons.mp hx with rfl | hxT
          · intro cid hcid; exact ⟨dEj, hdEjOut, hdEjProps.2.1, hdEjProps.2.2.2.1, hdEjProps.2.2.2.2.2 cid hcid⟩
          · exact h5 x hxT
      | some unmatchedNel =>
        rw [hU] at hSplit; dsimp only at hSplit
        have hUList := nel_ofList?_toList hU
        have hUOcc : ∀ cid ∈ (OccurrenceKey.normalize unmatchedNel).changes.toList,
            cid ∈ d.attributedChanges.changes.toList ∧ remIds.contains cid = true := by
          intro cid hcid
          have hm := (OccurrenceKey.normalize_mem_iff unmatchedNel cid).mp hcid
          rw [hUList, List.mem_filter] at hm
          exact hm
        let keptD : ChangeDefect :=
          { d with
            attributedChanges := OccurrenceKey.normalize unmatchedNel
            instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize unmatchedNel) }
        let kept' := keptAcc ++ [keptD]
        cases hAlloc : allocateFreshDefectIdFromBase s (kept' ++ ejAcc) s!"{d.defectId.value}-split" (ejAcc.length + 1) with
        | error _ => rw [hAlloc] at hSplit; cases hSplit
        | ok freshId =>
          rw [hAlloc] at hSplit; dsimp only at hSplit
          obtain ⟨hNotCur, hNotEjS, hNotBrS⟩ := isDefectIdUsed_false_extract (allocateFreshDefectIdFromBase_fresh hAlloc)
          let splitDef : ChangeDefect :=
            { d with
              defectId := freshId
              attributedChanges := OccurrenceKey.normalize matchedNel
              instanceClosure := narrowInstanceClosure d.instanceClosure (OccurrenceKey.normalize matchedNel) }
          have hNdMid : ((kept' ++ tl ++ ejAcc).map (·.defectId)).Nodup := by
            have hMapEq : (kept' ++ tl ++ ejAcc).map (·.defectId) = (keptAcc ++ d :: tl ++ ejAcc).map (·.defectId) := by
              simp only [List.map_append, List.map_cons, List.map_nil, kept', keptD, List.append_assoc]; rfl
            rw [hMapEq]; exact hNdIn
          have hFreshNotMid : freshId ∉ (kept' ++ tl ++ ejAcc).map (·.defectId) := by
            intro hMem
            obtain ⟨x, hxIn, hxId⟩ := List.mem_map.mp hMem
            rcases List.mem_append.mp hxIn with hKT | hE
            · rcases List.mem_append.mp hKT with hK | hT
              · exact hNotCur (List.mem_map.mpr ⟨x, List.mem_append_left _ hK, hxId⟩)
              · exact hNotBrS br hbr (hxId ▸ hRestTl x hT)
            · exact hNotCur (List.mem_map.mpr ⟨x, List.mem_append_right _ hE, hxId⟩)
          have hNdNext : ((kept' ++ tl ++ (ejAcc ++ [splitDef])).map (·.defectId)).Nodup := by
            have hEq : (kept' ++ tl ++ (ejAcc ++ [splitDef])).map (·.defectId) =
                (kept' ++ tl ++ ejAcc).map (·.defectId) ++ [freshId] := by
              simp only [List.map_append, List.map_cons, List.map_nil, splitDef, List.append_assoc]
            rw [hEq, List.nodup_append]
            refine ⟨hNdMid, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, ?_⟩
            intro a ha b hb heq; subst heq
            rcases List.mem_cons.mp hb with rfl | hN; exact hFreshNotMid ha; cases hN
          have hDisjNext : ∀ x ∈ kept' ++ tl ++ (ejAcc ++ [splitDef]),
              (∀ e ∈ s.ledger.ejectedDefects, x.defectId ≠ e.defectId) ∧
              (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, x.defectId ≠ d0.defectId) := by
            intro x hx
            rcases List.mem_append.mp hx with hKT | hES
            · rcases List.mem_append.mp hKT with hK | hT
              · rcases List.mem_append.mp hK with hK0 | hKD
                · exact hDisjOther x (List.mem_append_left _ (List.mem_append_left _ hK0))
                · rcases List.mem_cons.mp hKD with rfl | hN
                  · exact hDisjOther d (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                  · cases hN
              · exact hDisjOther x (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hT)))
            · rcases List.mem_append.mp hES with hE | hS
              · exact hDisjOther x (List.mem_append_right _ hE)
              · rcases List.mem_cons.mp hS with hEq | hN
                · exact ⟨fun e he heq => hNotEjS (List.mem_map.mpr ⟨e, he, (by rw [hEq] at heq; exact heq.symm)⟩),
                    fun b hb _ d0 hd0 heq => hNotBrS b hb (List.mem_map.mpr ⟨d0, hd0, (by rw [hEq] at heq; exact heq.symm)⟩)⟩
                · cases hN
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih hNdNext hDisjNext hRestTl hSplit
          have hKeptDOut : keptD ∈ keptOut ++ ejOut :=
            List.mem_append_left _ (hSubKept _ _ _ _ _ hSplit keptD (List.mem_append_right _ List.mem_cons_self))
          have hSplitOut : splitDef ∈ keptOut ++ ejOut :=
            List.mem_append_right _ (hSubEj _ _ _ _ _ hSplit splitDef (List.mem_append_right _ List.mem_cons_self))
          refine ⟨h1, h2, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
          · rcases h3 x hx with hA | ⟨d0, hd0, hi0, hs, hic, hsc, ho⟩
            · rcases List.mem_append.mp hA with hK0 | hKD
              · exact .inl hK0
              · rcases List.mem_cons.mp hKD with rfl | hN
                · exact .inr ⟨d, List.mem_cons_self, rfl, rfl, .inr rfl, rfl, hUOcc⟩
                · cases hN
            · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hi0, hs, hic, hsc, ho⟩
          · rcases h4 x hx with hA | ⟨d0, hd0, hs, hic, hsc, ho⟩
            · rcases List.mem_append.mp hA with hE0 | hSD
              · exact .inl hE0
              · rcases List.mem_cons.mp hSD with rfl | hN
                · exact .inr ⟨d, List.mem_cons_self, rfl, .inr rfl, rfl, hMOcc⟩
                · cases hN
            · exact .inr ⟨d0, List.mem_cons_of_mem _ hd0, hs, hic, hsc, ho⟩
          · rcases List.mem_cons.mp hx with rfl | hxT
            · intro cid hcid
              cases hr : remIds.contains cid with
              | true =>
                refine ⟨keptD, hKeptDOut, rfl, rfl, ?_⟩
                apply (OccurrenceKey.normalize_mem_iff unmatchedNel cid).mpr
                rw [hUList, List.mem_filter]; exact ⟨hcid, hr⟩
              | false =>
                refine ⟨splitDef, hSplitOut, rfl, rfl, ?_⟩
                apply (OccurrenceKey.normalize_mem_iff matchedNel cid).mpr
                rw [hMList, List.mem_filter]; exact ⟨hcid, by rw [hr]; rfl⟩
            · exact h5 x hxT

theorem evaluateSingleProposal_runs_equiv
    {runs1 runs2 : List BranchRunState} {led : RepoLedger} {br : BranchRunState}
    {sweptHead : CommitSha} {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal}
    (hOtherEq : (runs1.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
      (runs2.filter fun b => !b.phase.isTerminal && b.runId != br.runId))
    (hDefAuthIff : ∀ src (pred : ChangeDefect → Bool),
      (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
      ∀ a, a ∈ defectsAuthorsForSourceInRuns runs1 led src pred ↔
           a ∈ defectsAuthorsForSourceInRuns runs2 led src pred)
    (hSrcWideIff : ∀ src sm a,
      a ∈ sourceWideAuthorsInRuns runs1 led src sm ↔
      a ∈ sourceWideAuthorsInRuns runs2 led src sm) :
    evaluateSingleProposal runs1 led br sweptHead defs sm1s expSm1s prop =
    evaluateSingleProposal runs2 led br sweptHead defs sm1s expSm1s prop := by
  have hActEq : ∀ src, activeAuthorsForSourceAcrossRuns runs1 led br defs src =
      activeAuthorsForSourceAcrossRuns runs2 led br defs src := by
    intro src; unfold activeAuthorsForSourceAcrossRuns; rw [hOtherEq]
  have hOarEq : ∀ src newA rec sm,
      validateOwnerAcceptedRiskCrossBranch runs1 led src newA rec sm =
      validateOwnerAcceptedRiskCrossBranch runs2 led src newA rec sm := by
    intro src newA rec sm
    have hV1 : ∀ (p : ChangeDefect → Bool),
        (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → p d1 = p d2) →
        validatePersistedAuthorityRecord led.ownership rec true
          (sourceWideAuthorsInRuns runs1 led src sm ++ defectsAuthorsForSourceInRuns runs1 led src p).eraseDups false =
        validatePersistedAuthorityRecord led.ownership rec true
          (sourceWideAuthorsInRuns runs2 led src sm ++ defectsAuthorsForSourceInRuns runs2 led src p).eraseDups false :=
      fun p hp => vpar_equiv_of_mem_iff (fun a => by
        simp only [mem_eraseDups_iff, List.mem_append, hSrcWideIff src sm a, hDefAuthIff src p hp a])
    have hAppNew : ∀ a,
        a ∈ (sourceWideAuthorsInRuns runs1 led src sm ++ newA).eraseDups ↔
        a ∈ (sourceWideAuthorsInRuns runs2 led src sm ++ newA).eraseDups := by
      intro a
      simp only [mem_eraseDups_iff, List.mem_append, hSrcWideIff src sm a]
    unfold validateOwnerAcceptedRiskCrossBranch; dsimp only
    rw [hV1 _ (fun _ _ h => by simp [h])]
    cases validatePersistedAuthorityRecord led.ownership rec true _ false with
    | error _ => rfl
    | ok _ =>
      dsimp only
      have hWm : (match sm.watermark with
          | some wm =>
            if wm.acknowledgedBy.actor == rec.actor then
              validatePersistedAuthorityRecord led.ownership wm.acknowledgedBy true (sourceWideAuthorsInRuns runs1 led src sm ++ newA).eraseDups false
            else .ok ()
          | none => .ok ()) =
          (match sm.watermark with
          | some wm =>
            if wm.acknowledgedBy.actor == rec.actor then
              validatePersistedAuthorityRecord led.ownership wm.acknowledgedBy true (sourceWideAuthorsInRuns runs2 led src sm ++ newA).eraseDups false
            else .ok ()
          | none => .ok ()) := by
        cases sm.watermark with
        | none => rfl
        | some wm =>
          dsimp only; split
          · exact vpar_equiv_of_mem_iff hAppNew
          · rfl
      cases sm.state with
      | ownerAcceptedRisk priorAcc _ =>
        dsimp only
        by_cases hpa : (priorAcc.actor == rec.actor) = true
        · simp only [hpa, ↓reduceIte]
          rw [vpar_equiv_of_mem_iff hAppNew]
          cases validatePersistedAuthorityRecord led.ownership priorAcc true _ false with
          | error _ => rfl
          | ok _ => exact hWm
        · simp only [hpa, Bool.false_eq_true, ↓reduceIte]; exact hWm
      | _ => exact hWm
  unfold evaluateSingleProposal evalSystemicProposal
  simp only [hActEq, hOarEq]

theorem foldStagedProposals_runs_equiv
    {runs1 runs2 : List BranchRunState} {led : RepoLedger} {br : BranchRunState}
    {sweptHead : CommitSha} {allowStale : Bool} {newPropIds : List DefectId}
    {acc : StagedFoldAcc} {ps : List PersistedClosureProposal}
    (hOtherEq : (runs1.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
      (runs2.filter fun b => !b.phase.isTerminal && b.runId != br.runId))
    (hDefAuthIff : ∀ src (pred : ChangeDefect → Bool),
      (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
      ∀ a, a ∈ defectsAuthorsForSourceInRuns runs1 led src pred ↔
           a ∈ defectsAuthorsForSourceInRuns runs2 led src pred)
    (hSrcWideIff : ∀ src sm a,
      a ∈ sourceWideAuthorsInRuns runs1 led src sm ↔
      a ∈ sourceWideAuthorsInRuns runs2 led src sm) :
    foldStagedProposals runs1 led br sweptHead allowStale newPropIds acc ps =
    foldStagedProposals runs2 led br sweptHead allowStale newPropIds acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p tl ih =>
    unfold foldStagedProposals
    rw [evaluateSingleProposal_runs_equiv hOtherEq hDefAuthIff hSrcWideIff]
    cases evaluateSingleProposal runs2 led br sweptHead acc.defs acc.sm1s acc.expSm1s p with
    | ok res =>
      dsimp only
      have hImmEq : evaluateSingleProposal runs1 { led with sm1 := acc.immediateSm1s } br sweptHead acc.defs acc.immediateSm1s acc.immediateSm1s p =
          evaluateSingleProposal runs2 { led with sm1 := acc.immediateSm1s } br sweptHead acc.defs acc.immediateSm1s acc.immediateSm1s p :=
        evaluateSingleProposal_runs_equiv hOtherEq hDefAuthIff hSrcWideIff
      rw [hImmEq]
      exact ih
    | error e =>
      dsimp only
      split
      · cases stagedEvalStaleReason? e with | none => rfl | some _ => exact ih
      · rfl

theorem enterSweepStep_runs_equiv
    {runs1 runs2 : List BranchRunState} {led : RepoLedger} {br : BranchRunState}
    {nextSeq nowMs : Nat} {rem : List CheckStep} {head : CommitSha}
    (hOtherEq : (runs1.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
      (runs2.filter fun b => !b.phase.isTerminal && b.runId != br.runId))
    (hDefAuthIff : ∀ src (pred : ChangeDefect → Bool),
      (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
      ∀ a, a ∈ defectsAuthorsForSourceInRuns runs1 led src pred ↔
           a ∈ defectsAuthorsForSourceInRuns runs2 led src pred)
    (hSrcWideIff : ∀ src sm a,
      a ∈ sourceWideAuthorsInRuns runs1 led src sm ↔
      a ∈ sourceWideAuthorsInRuns runs2 led src sm) :
    enterSweepStep runs1 led nextSeq br rem head nowMs =
    enterSweepStep runs2 led nextSeq br rem head nowMs := by
  unfold enterSweepStep; dsimp only
  cases nextSweepStep? (normalizeCheckSteps rem) with
  | some st => cases st <;> rfl
  | none =>
    dsimp only; unfold commitStagedClosures
    cases br.stagedClosures.isEmpty with
    | true => rfl
    | false => dsimp only; rw [foldStagedProposals_runs_equiv hOtherEq hDefAuthIff hSrcWideIff]

theorem resumeAfterTwoPartUpdate_runs_equiv
    {s : KernelState} {led : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {headSha : CommitSha} {rem : List CheckStep}
    {pres : List ParkingReason} {enf swept : Bool}
    (hbr0 : br0 ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hDefAuthIff : ∀ src (pred : ChangeDefect → Bool),
      (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
      ∀ a, a ∈ defectsAuthorsForSourceInRuns s.branchRuns led src pred ↔
           a ∈ defectsAuthorsForSourceInRuns (upsertBranchRun s.branchRuns br) led src pred)
    (hSrcWideIff : ∀ src sm a,
      a ∈ sourceWideAuthorsInRuns s.branchRuns led src sm ↔
      a ∈ sourceWideAuthorsInRuns (upsertBranchRun s.branchRuns br) led src sm) :
    resumeAfterTwoPartUpdate s led nextSeq br headSha rem nowMs pres enf swept =
    resumeAfterTwoPartUpdate { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
      led nextSeq br headSha rem nowMs pres enf swept := by
  have hOtherEq : (s.branchRuns.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
      ((upsertBranchRun s.branchRuns br).filter fun b => !b.phase.isTerminal && b.runId != br.runId) := by
    rw [upsertBranchRun_replace_map hbr0 hbb]
    have hgo : ∀ (xs : List BranchRunState),
        (∀ x ∈ xs, (x.branch.branch == br0.branch.branch) = true → x = br0) →
        (xs.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
        ((xs.map fun x => if x.branch.branch == br0.branch.branch then br else x).filter
          fun b => !b.phase.isTerminal && b.runId != br.runId) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x tl ih =>
        intro huniq
        simp only [List.map_cons, List.filter_cons]
        rw [ih (fun y hy => huniq y (List.mem_cons_of_mem _ hy))]
        by_cases hxb : (x.branch.branch == br0.branch.branch) = true
        · have hx := huniq x List.mem_cons_self hxb; subst hx
          simp only [beq_self_eq_true, ↓reduceIte, hrid, bne_self_eq_false, Bool.and_false, Bool.false_eq_true]
        · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    exact hgo s.branchRuns (fun x hx hxb => mem_eq_of_map_nodup hNd hx hbr0 (beq_iff_eq.mp hxb))
  unfold resumeAfterTwoPartUpdate
  cases br.stagedClosures.isEmpty with
  | true =>
    dsimp only
    cases NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons led.sm1 br.defects).eraseDups with
    | some _ => rfl
    | none => exact enterSweepStep_runs_equiv hOtherEq hDefAuthIff hSrcWideIff
  | false =>
    dsimp only
    rw [foldStagedProposals_runs_equiv hOtherEq hDefAuthIff hSrcWideIff]
    cases foldStagedProposals (upsertBranchRun s.branchRuns br) led br headSha true [] (initStagedFoldAcc led br) (orderProposalsForEval br.stagedClosures) with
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
            exact enterSweepStep_runs_equiv hOtherEq hDefAuthIff hSrcWideIff

theorem handleEjectChange_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {runId : RunId} {cid : ChangeId} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleEjectChange s nowMs (s.seqNo + 1) runId cid = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleEjectChange at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    have hbr := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    have hAllowPhase :
        match br.phase with
        | .sweeping _ _ _
        | .firstPrinciplesRCA _ _ _
        | .parkedForOwner _ (.clearVerifyNoSurface _ _)
        | .parkedForOwner _ (.resumeWorktreePrepare _)
        | .parkedForOwner _ (.resumeTwoPartClosure _ _)
        | .parkedForOwner _ (.resumeSweepStep _ _ _) => True
        | _ => False := by
      cases hPh : br.phase with
      | sweeping _ _ _ | firstPrinciplesRCA _ _ _ => trivial
      | parkedForOwner _ tgt =>
        cases tgt with
        | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeTwoPartClosure _ _ | resumeSweepStep _ _ _ => trivial
        | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ => rw [hPh] at hStep; cases hStep
      | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
        rw [hPh] at hStep; cases hStep
    have hAllowEject : br.phase.isTerminal = false ∧ requiresClosedDefectsForPhase br.phase = false ∧
        allowStagedClosuresInPhase br.phase = true := by
      cases hPh : br.phase with
      | sweeping _ _ _ | firstPrinciplesRCA _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | parkedForOwner _ tgt =>
        cases tgt with
        | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeTwoPartClosure _ _ | resumeSweepStep _ _ _ =>
          exact ⟨rfl, rfl, rfl⟩
        | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ => rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
      | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
        rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
    have hCoreStep :
        ∀ (ejectedRec : ChangeRecord) (keptDefs newEjected : List ChangeDefect),
        br.changes.find? (fun c => c.changeId == cid) = some ejectedRec →
        (br.changes.filter (fun c => c.changeId != cid)).isEmpty = false →
        splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects = .ok (keptDefs, newEjected) →
        let remainingChanges := br.changes.filter (fun c => c.changeId != cid)
        let led1 : RepoLedger := { s.ledger with ejectedDefects := s.ledger.ejectedDefects ++ newEjected }
        let updatedEjectedChanges :=
          if br.ejectedChanges.any (fun c => c.changeId == cid) then br.ejectedChanges
          else br.ejectedChanges ++ [ejectedRec]
        let keptIds := keptDefs.map (·.defectId)
        let keptStaged := br.stagedClosures.filter fun p => keptIds.contains p.defectId
        let br1 : BranchRunState :=
          { br with
            changes := remainingChanges, ejectedChanges := updatedEjectedChanges,
            sweptChanges := br.sweptChanges.filter (· != cid), defects := keptDefs,
            stagedClosures := keptStaged,
            passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome }
        CoreInv ownership { s with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 } ∧
        (∀ src (pred : ChangeDefect → Bool),
          (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
          ∀ a, a ∈ defectsAuthorsForSourceInRuns s.branchRuns led1 src pred ↔
               a ∈ defectsAuthorsForSourceInRuns (upsertBranchRun s.branchRuns br1) led1 src pred) ∧
        (∀ src sm a,
          a ∈ sourceWideAuthorsInRuns s.branchRuns led1 src sm ↔
          a ∈ sourceWideAuthorsInRuns (upsertBranchRun s.branchRuns br1) led1 src sm) := by
      intro ejectedRec keptDefs newEjected hFindEj hRemNE hSplit
      intro remainingChanges led1 updatedEjectedChanges keptIds keptStaged br1
      have hEjRecMem := List.mem_of_find?_eq_some hFindEj
      have hAllChSub : ∀ c ∈ br1.changes ++ br1.ejectedChanges, c ∈ br.changes ++ br.ejectedChanges := by
        intro c hc
        rcases List.mem_append.mp hc with hC | hE
        · exact List.mem_append_left _ (List.mem_filter.mp hC).1
        · dsimp only [br1, updatedEjectedChanges] at hE
          split at hE
          · exact List.mem_append_right _ hE
          · rcases List.mem_append.mp hE with hE0 | hE1
            · exact List.mem_append_right _ hE0
            · rcases List.mem_cons.mp hE1 with rfl | hN; exact List.mem_append_left _ hEjRecMem; cases hN
      have hRecBr1 : ∀ c ∈ br1.changes ++ br1.ejectedChanges, ∃ rec,
          led1.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
          ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true := by
        intro c hc; obtain ⟨_, rec, hf, hm⟩ := hBrVal.2.2.2.1 c (hAllChSub c hc); exact ⟨rec, hf, hm⟩
      have hRecBr : ∀ c ∈ br.changes ++ br.ejectedChanges, ∃ rec,
          led1.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
          ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true := by
        intro c hc; obtain ⟨_, rec, hf, hm⟩ := hBrVal.2.2.2.1 c hc; exact ⟨rec, hf, hm⟩
      have hNdBrDef : (([] ++ br.defects ++ []).map (fun d : ChangeDefect => d.defectId)).Nodup := by
        simp only [List.nil_append, List.append_nil]
        have h := hInv.defectIdsNodup; rw [List.map_append] at h
        have h2 := (List.nodup_append.mp h).2.1; rw [List.map_flatMap] at h2
        exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.defects.map (·.defectId)) h2 hbr
      have hDisjBrDef : ∀ d ∈ [] ++ br.defects ++ [],
          (∀ e ∈ s.ledger.ejectedDefects, d.defectId ≠ e.defectId) ∧
          (∀ b ∈ s.branchRuns, b.branch.branch ≠ br.branch.branch → ∀ d0 ∈ b.defects, d.defectId ≠ d0.defectId) := by
        intro d hd; simp only [List.nil_append, List.append_nil] at hd
        have h := hInv.defectIdsNodup; rw [List.map_append, List.nodup_append] at h
        refine ⟨fun e he heq => h.2.2 e.defectId (List.mem_map.mpr ⟨e, he, rfl⟩) d.defectId
            (List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨br, hbr, hd⟩, rfl⟩) heq.symm, ?_⟩
        intro b hb hne d0 hd0 heq
        have hBrNd := h.2.1; rw [List.map_flatMap] at hBrNd
        have hGo : ∀ (xs : List BranchRunState),
            (xs.flatMap fun x => x.defects.map (·.defectId)).Nodup →
            (∀ x y, x ∈ xs → y ∈ xs → x.branch.branch = y.branch.branch → x = y) →
            ∀ x y, x ∈ xs → y ∈ xs → x.branch.branch ≠ y.branch.branch →
              ∀ dx ∈ x.defects, ∀ dy ∈ y.defects, dx.defectId ≠ dy.defectId := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ h; cases h
          | cons u tl ih =>
            intro hnd huniq x y hx hy hxy dx hdx dy hdy heq2
            simp only [List.flatMap_cons, List.nodup_append] at hnd
            rcases List.mem_cons.mp hx with rfl | hxT <;> rcases List.mem_cons.mp hy with rfl | hyT
            · exact hxy rfl
            · exact hnd.2.2 dx.defectId (List.mem_map.mpr ⟨dx, hdx, rfl⟩) dy.defectId
                (List.mem_flatMap.mpr ⟨y, hyT, List.mem_map.mpr ⟨dy, hdy, rfl⟩⟩) heq2
            · exact hnd.2.2 dy.defectId (List.mem_map.mpr ⟨dy, hdy, rfl⟩) dx.defectId
                (List.mem_flatMap.mpr ⟨x, hxT, List.mem_map.mpr ⟨dx, hdx, rfl⟩⟩) heq2.symm
            · exact ih hnd.2.1 (fun a c ha hc => huniq a c (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hc))
                x y hxT hyT hxy dx hdx dy hdy heq2
        exact hGo s.branchRuns hBrNd (fun x y hx hy he => mem_eq_of_map_nodup hInv.branchNamesNodup hx hy he)
          br b hbr hb hne.symm d hd d0 hd0 heq
      have hRestInBr : ∀ d ∈ br.defects, d.defectId ∈ br.defects.map (·.defectId) :=
        fun d hd => List.mem_map.mpr ⟨d, hd, rfl⟩
      obtain ⟨hSpNd, hSpDisj, hKeptOrig, hEjOrig, hCovAll⟩ :=
        splitEjectedRunDefects_spec hNdBrDef hDisjBrDef hRestInBr hbr hSplit
      let s1 : KernelState := { s with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 }
      have hDefAuthIff : ∀ src (pred : ChangeDefect → Bool),
          (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
          ∀ a, a ∈ defectsAuthorsForSourceInRuns s.branchRuns led1 src pred ↔
               a ∈ defectsAuthorsForSourceInRuns (upsertBranchRun s.branchRuns br1) led1 src pred := by
        intro src pred hPred a
        unfold defectsAuthorsForSourceInRuns
        rw [mem_eraseDups_iff, mem_eraseDups_iff, List.mem_append, List.mem_append]
        have hFromBrToSplit : ∀ d ∈ br.defects, d.source = src → pred d = true →
            a ∈ lookupLedgerAuthors led1 d.attributedChanges [] →
            a ∈ (led1.ejectedDefects.filter fun d => d.source == src && pred d).flatMap (fun d => lookupLedgerAuthors led1 d.attributedChanges []) ∨
            a ∈ (upsertBranchRun s.branchRuns br1).flatMap (fun b => (b.defects.filter fun d => d.source == src && pred d).flatMap fun d =>
              lookupLedgerAuthors led1 d.attributedChanges (b.changes ++ b.ejectedChanges)) := by
          intro d hd hsrc hpr haL
          rw [mem_lookupLedgerAuthors_iff] at haL
          rcases haL with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
          · obtain ⟨d', hd'In, hsrc', hsc', hcid'⟩ := hCovAll d hd p.1 ((nel_contains_iff_mem _ _).mp hpOcc)
            rcases List.mem_append.mp hd'In with hK | hE
            · right
              refine List.mem_flatMap.mpr ⟨br1, self_mem_upsertBranchRun s.branchRuns br1,
                List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hK, (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr (hsrc'.trans hsrc), by rw [hPred d' d hsc']; exact hpr⟩⟩, ?_⟩⟩
              rw [mem_lookupLedgerAuthors_iff]
              exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr hcid', haP⟩
            · left
              refine List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨List.mem_append_right _ hE, (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr (hsrc'.trans hsrc), by rw [hPred d' d hsc']; exact hpr⟩⟩, ?_⟩
              rw [mem_lookupLedgerAuthors_iff]
              exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr hcid', haP⟩
          · cases h
        constructor
        · intro ha
          rcases ha with hEj | hBr
          · exact .inl hEj
          · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
            obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
            rw [List.mem_filter, Bool.and_eq_true] at hdF
            by_cases hbb : b.branch.branch = br.branch.branch
            · have hbEq := mem_eq_of_map_nodup hInv.branchNamesNodup hbIn hbr hbb; subst hbEq
              rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr] at haD
              exact hFromBrToSplit d hdF.1 (beq_iff_eq.mp hdF.2.1) hdF.2.2 haD
            · right
              have hbUp : b ∈ upsertBranchRun s.branchRuns br1 :=
                (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mpr (.inr ⟨hbIn, fun heq => hbb (heq ▸ rfl)⟩)
              exact List.mem_flatMap.mpr ⟨b, hbUp, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, (Bool.and_eq_true _ _).mpr hdF.2⟩, haD⟩⟩
        · intro ha
          rcases ha with hEj | hBr
          · exact .inl hEj
          · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
            obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
            rw [List.mem_filter, Bool.and_eq_true] at hd'F
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
            · rcases hKeptOrig d' hd'F.1 with hNil | ⟨d, hdIn, _, hsrc, _, hsc, hsub⟩
              · cases hNil
              · right
                refine List.mem_flatMap.mpr ⟨br, hbr,
                  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, (Bool.and_eq_true _ _).mpr ⟨by rw [← hsrc]; exact hd'F.2.1, by rw [← hPred d' d hsc]; exact hd'F.2.2⟩⟩, ?_⟩⟩
                rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr1] at haD
                rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                · cases h
            · exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hd'F.1, (Bool.and_eq_true _ _).mpr hd'F.2⟩, haD⟩⟩)
      have hDefAuthorsSubS : ∀ src (pred : ChangeDefect → Bool),
          (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
          ∀ a, a ∈ defectsAuthorsForSource (takeSnapshot s1) led1 src pred →
               a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
        intro src pred hPred a ha
        unfold defectsAuthorsForSource takeSnapshot at ha ⊢
        dsimp only [s1, led1] at ha ⊢
        rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
        rcases ha with hEj | hBr
        · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hEj
          rw [List.mem_filter, Bool.and_eq_true] at hd'F
          rcases List.mem_append.mp hd'F.1 with hOld | hNew
          · exact .inl (List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hOld, (Bool.and_eq_true _ _).mpr hd'F.2⟩, haD⟩)
          · rcases hEjOrig d' hNew with hNil | ⟨d, hdIn, hsrc, _, hsc, hsub⟩
            · cases hNil
            · right
              refine List.mem_flatMap.mpr ⟨br, hbr,
                List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, (Bool.and_eq_true _ _).mpr ⟨by rw [← hsrc]; exact hd'F.2.1, by rw [← hPred d' d hsc]; exact hd'F.2.2⟩⟩, ?_⟩⟩
              rw [mem_lookupLedgerAuthors_iff] at haD ⊢
              rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
              · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
              · cases h
        · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
          obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
          rw [List.mem_filter, Bool.and_eq_true] at hd'F
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
          · rcases hKeptOrig d' hd'F.1 with hNil | ⟨d, hdIn, _, hsrc, _, hsc, hsub⟩
            · cases hNil
            · right
              refine List.mem_flatMap.mpr ⟨br, hbr,
                List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, (Bool.and_eq_true _ _).mpr ⟨by rw [← hsrc]; exact hd'F.2.1, by rw [← hPred d' d hsc]; exact hd'F.2.2⟩⟩, ?_⟩⟩
              rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr1] at haD
              rw [mem_lookupLedgerAuthors_iff] at haD ⊢
              rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
              · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
              · cases h
          · exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hd'F.1, (Bool.and_eq_true _ _).mpr hd'F.2⟩, haD⟩⟩)
      have hElimSubS : ∀ src sm1? a,
          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src sm1? →
          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
        intro src sm1? a ha
        unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
        dsimp only [s1, led1] at ha ⊢
        rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
        rcases ha with hActEj | hSeen
        · left
          rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
          rcases hActEj with hAct | hEj
          · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
            rw [List.mem_filter] at hbF
            obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
            rw [List.mem_filter] at hd'F
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbF.1 with rfl | ⟨hbOld, _⟩
            · rcases hKeptOrig d' hd'F.1 with hNil | ⟨d, hdIn, _, hsrc, _, _, hsub⟩
              · cases hNil
              · left
                refine List.mem_flatMap.mpr ⟨br, List.mem_filter.mpr ⟨hbr, hbF.2⟩,
                  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hsrc]; exact hd'F.2⟩, ?_⟩⟩
                rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr1] at haD
                rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                · cases h
            · exact .inl (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩,
                List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr hd'F, haD⟩⟩)
          · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hEj
            rw [List.mem_filter] at hd'F
            rcases List.mem_append.mp hd'F.1 with hOld | hNew
            · exact .inr (List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hOld, hd'F.2⟩, haD⟩)
            · rcases hEjOrig d' hNew with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
              · cases hNil
              · left
                refine List.mem_flatMap.mpr ⟨br, List.mem_filter.mpr ⟨hbr, by simp [hAllowEject.1]⟩,
                  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hsrc]; exact hd'F.2⟩, ?_⟩⟩
                rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                · cases h
        · exact .inr hSeen
      have hCore1 : CoreInv ownership s1 :=
        { repoEq := hInv.repoEq
          ownershipEq := hInv.ownershipEq
          branchNamesNodup := by
            dsimp only [s1]
            rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
            have hEq : s.branchRuns.map ((·.branch.branch) ∘ fun b => if b.branch.branch == br.branch.branch then br1 else b) =
                s.branchRuns.map (·.branch.branch) := by
              apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
              by_cases h : (x.branch.branch == br.branch.branch) = true
              · simp only [h, ↓reduceIte]; exact (beq_iff_eq.mp h).symm
              · simp only [h, Bool.false_eq_true, ↓reduceIte]
            rw [hEq]; exact hInv.branchNamesNodup
          runIdsNodup := by
            dsimp only [s1]
            rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
            have hEq : s.branchRuns.map ((·.runId) ∘ fun b => if b.branch.branch == br.branch.branch then br1 else b) =
                s.branchRuns.map (·.runId) := by
              apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
              by_cases h : (x.branch.branch == br.branch.branch) = true
              · have heq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst heq
                simp only [beq_self_eq_true, ↓reduceIte]; rfl
              · simp only [h, Bool.false_eq_true, ↓reduceIte]
            rw [hEq]; exact hInv.runIdsNodup
          nonTerminalChangesNodup :=
            nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup
              rfl (fun h => h)
              (fun cid hcid => by
                obtain ⟨c, hc, hcId⟩ := List.mem_map.mp hcid
                exact List.mem_map.mpr ⟨c, (List.mem_filter.mp hc).1, hcId⟩)
              (fun _ => nodup_map_filter_of_nodup (by
                have h := hInv.nonTerminalChangesNodup
                exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.changes.map (·.changeId)) h
                  (List.mem_filter.mpr ⟨hbr, by simp [hAllowEject.1]⟩)))
          changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
          sm1SourcesNodup := hInv.sm1SourcesNodup
          defectIdsNodup := by
            obtain ⟨rest, hPerm, hSubRuns, hRestNe⟩ := upsertBranchRun_perm (runs := s.branchRuns) (newBr := br1) hInv.branchNamesNodup
            have hP := List.Perm.map (·.defectId) (List.Perm.append_left led1.ejectedDefects (perm_flatMap (·.defects) hPerm))
            apply (List.Perm.nodup_iff hP).mpr
            have hSubFlatMap : ∀ {α β : Type} {f : α → List β} {l1 l2 : List α},
                List.Sublist l1 l2 → List.Sublist (l1.flatMap f) (l2.flatMap f) := by
              intro α β f l1 l2 hSub
              induction hSub with
              | slnil => exact List.Sublist.slnil
              | cons a _ ih => exact List.Sublist.trans ih (List.sublist_append_right _ _)
              | cons_cons a _ ih => exact List.Sublist.append (List.Sublist.refl _) ih
            have hPerm2 : List.Perm ((led1.ejectedDefects ++ (br1 :: rest).flatMap (·.defects)).map (·.defectId))
                ((keptDefs ++ newEjected).map (·.defectId) ++ (s.ledger.ejectedDefects ++ rest.flatMap (·.defects)).map (·.defectId)) := by
              simp only [led1, List.flatMap_cons, br1, List.map_append]
              have h1 : List.Perm (s.ledger.ejectedDefects.map (·.defectId) ++ (newEjected.map (·.defectId) ++ keptDefs.map (·.defectId)))
                  ((newEjected.map (·.defectId) ++ keptDefs.map (·.defectId)) ++ s.ledger.ejectedDefects.map (·.defectId)) :=
                List.perm_append_comm
              have h2 : List.Perm ((newEjected.map (·.defectId) ++ keptDefs.map (·.defectId)) ++ s.ledger.ejectedDefects.map (·.defectId))
                  ((keptDefs.map (·.defectId) ++ newEjected.map (·.defectId)) ++ s.ledger.ejectedDefects.map (·.defectId)) :=
                List.Perm.append_right _ List.perm_append_comm
              have h3 := List.Perm.append_right (rest.flatMap (·.defects) |>.map (·.defectId)) (List.Perm.trans h1 h2)
              simp only [List.append_assoc] at h3 ⊢
              exact h3
            apply (List.Perm.nodup_iff hPerm2).mpr
            rw [List.nodup_append]
            have hOldSub : List.Sublist ((s.ledger.ejectedDefects ++ rest.flatMap (·.defects)).map (·.defectId))
                ((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).map (·.defectId)) :=
              List.Sublist.map _ (List.Sublist.append (List.Sublist.refl _) (hSubFlatMap hSubRuns))
            refine ⟨hSpNd, List.Pairwise.sublist hOldSub hInv.defectIdsNodup, ?_⟩
            intro id1 h1 id2 h2 heq; subst heq
            obtain ⟨d1, hd1, hd1Id⟩ := List.mem_map.mp h1
            obtain ⟨d2, hd2, hd2Id⟩ := List.mem_map.mp h2
            rcases List.mem_append.mp hd2 with hE | hB
            · exact (hSpDisj d1 hd1).1 d2 hE (hd1Id.trans hd2Id.symm)
            · obtain ⟨b, hbIn, hd2B⟩ := List.mem_flatMap.mp hB
              exact (hSpDisj d1 hd1).2 b (hSubRuns.subset hbIn) (hRestNe b hbIn) d2 hd2B (hd1Id.trans hd2Id.symm)
          sm1Valid := by
            intro r hr
            obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
            refine ⟨r1, r2, ?_, ?_⟩
            · cases hst : r.state with
              | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                rw [hst] at r3; exact r3
              | deferredActive _ _ _ =>
                rw [hst] at r3
                exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_sub (hElimSubS r.source (some r)) r3.2.2.2⟩
              | eliminatedUpstream _ _ _ =>
                rw [hst] at r3; exact vsa_sub (hElimSubS r.source (some r)) r3
              | ownerAcceptedRisk _ _ =>
                rw [hst] at r3
                exact vsa_sub (eraseDups_append_sub (hElimSubS r.source (some r))
                  (hDefAuthorsSubS r.source _ (fun _ _ h => by simp [h]))) r3
              | reopenedByOwner _ _ _ =>
                rw [hst] at r3
                exact ⟨vsa_sub (eraseDups_append_sub (hElimSubS r.source (some r))
                         (hDefAuthorsSubS r.source _ (fun _ _ h => by simp [h]))) r3.1,
                       vsa_sub (eraseDups_append_sub (hElimSubS r.source (some r))
                         (hDefAuthorsSubS r.source _ (fun _ _ h => by simp [h]))) r3.2⟩
            · intro wm hwm
              obtain ⟨w1, w2, w3⟩ := r4 wm hwm
              exact ⟨w1, w2, vsa_sub (eraseDups_append_sub (hElimSubS r.source (some r))
                (hDefAuthorsSubS r.source _ (fun _ _ h => by simp [h]))) w3⟩
          ejectedDefectsValid := by
            intro d' hd'
            rcases List.mem_append.mp hd' with hOld | hNew
            · exact hInv.ejectedDefectsValid d' hOld
            · rcases hEjOrig d' hNew with hNil | ⟨d, hdIn, hsrc, hic, hsc, hsub⟩
              · cases hNil
              · exact defectValid_of_sub_occ (hBrVal.2.2.2.2.1 d hdIn).2 (fun _ h => by cases h) hsrc hic hsc (fun c hc => (hsub c hc).1)
          branchRunsValid := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · refine ⟨(fun hnil => by dsimp only [br1, remainingChanges] at hnil; rw [hnil] at hRemNE; cases hRemNE),
                (fun c hc => hBrVal.2.1 c (List.mem_filter.mp hc).1), hBrVal.2.2.1,
                (fun c hc => hBrVal.2.2.2.1 c (hAllChSub c hc)), ?_, hBrVal.2.2.2.2.2.1, ?_, ?_, rfl,
                (fun h => by rw [hAllowEject.2.1] at h; cases h), ?_⟩
              · intro d' hd'
                rcases hKeptOrig d' hd' with hNil | ⟨d, hdIn, _, hsrc, hic, hsc, hsub⟩
                · cases hNil
                · refine ⟨fun c hc => ?_, defectValid_of_sub_occ (hBrVal.2.2.2.2.1 d hdIn).2 hRecBr1 hsrc hic hsc (fun c hc => (hsub c hc).1)⟩
                  have h1 := (hBrVal.2.2.2.2.1 d hdIn).1 c (hsub c hc).1
                  have hInRem : c ∈ remainingChanges.map (·.changeId) := (list_contains_eq_true_iff _ _).mp (hsub c hc).2
                  obtain ⟨ch, hch, hchId⟩ := List.mem_map.mp hInRem
                  have hNeCid : (c != cid) = true := by rw [← hchId]; exact (List.mem_filter.mp hch).2
                  exact (list_contains_eq_true_iff _ _).mpr (List.mem_filter.mpr ⟨(list_contains_eq_true_iff _ _).mp h1, hNeCid⟩)
              · intro p tgt hph
                obtain ⟨p1, p2, p3⟩ := hBrVal.2.2.2.2.2.2.1 p tgt hph
                exact ⟨p1, p2, fun src forms ls cert ca hs rem ht => vsa_sub (hElimSubS src _) (p3 src forms ls cert ca hs rem ht)⟩
              · intro hne
                have hne0 : br.stagedClosures ≠ [] := fun h0 => hne (by simp [br1, keptStaged, h0])
                obtain ⟨_, hnd0, hall0⟩ := hBrVal.2.2.2.2.2.2.2.1 hne0
                refine ⟨hAllowEject.2.2, nodup_map_filter_of_nodup hnd0, fun p hp => ?_⟩
                have hpF := List.mem_filter.mp hp
                obtain ⟨d0, hfd0, hauth0⟩ := hall0 p hpF.1
                have hpInKept : p.defectId ∈ keptIds := (list_contains_eq_true_iff _ _).mp hpF.2
                obtain ⟨d', hd'In, hd'Id⟩ := List.mem_map.mp hpInKept
                have hKeptNd : (keptDefs.map (·.defectId)).Nodup := by
                  rw [List.map_append] at hSpNd; exact (List.nodup_append.mp hSpNd).1
                have hfd' : keptDefs.find? (fun x => x.defectId == p.defectId) = some d' := by
                  rw [← hd'Id]; exact find?_eq_some_of_mem_nodup hKeptNd hd'In
                rcases hKeptOrig d' hd'In with hNil | ⟨d1, hd1In, hd1Id, hsrc, _, _, hsub⟩
                · cases hNil
                · have hd0Eq : d1 = d0 := by
                    have hfd1 : br.defects.find? (fun x => x.defectId == p.defectId) = some d1 := by
                      rw [← hd'Id, hd1Id]; exact find?_eq_some_of_mem_nodup (by simpa using hNdBrDef) hd1In
                    rw [hfd1] at hfd0; injection hfd0
                  subst hd0Eq
                  refine ⟨d', hfd', vsa_sub ?_ hauth0⟩
                  have hSubDef : ∀ a ∈ lookupLedgerAuthors led1 d'.attributedChanges (br1.changes ++ br1.ejectedChanges),
                      a ∈ lookupLedgerAuthors s.ledger d1.attributedChanges (br.changes ++ br.ejectedChanges) := by
                    intro a ha
                    rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr1] at ha
                    rw [mem_lookupLedgerAuthors_iff] at ha ⊢
                    rcases ha with ⟨q, hqIn, hqOcc, haQ⟩ | ⟨_, h, _, _⟩
                    · exact .inl ⟨q, hqIn, (nel_contains_iff_mem _ _).mpr (hsub q.1 ((nel_contains_iff_mem _ _).mp hqOcc)).1, haQ⟩
                    · cases h
                  exact stagedProposalAuthors_sub (by rw [hsrc]; exact hElimSubS d1.source _) hSubDef
              · refine ⟨hBrVal.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
                cases hPh : br.phase with
                | sweeping _ _ _ | firstPrinciplesRCA _ _ _ => trivial
                | parkedForOwner _ tgt =>
                  cases tgt with
                  | clearVerifyNoSurface _ _ | resumeTwoPartClosure _ _ | resumeSweepStep _ _ _ => trivial
                  | resumeWorktreePrepare _ =>
                    have hC := hBrVal.2.2.2.2.2.2.2.2.2.2.2; rw [hPh] at hC
                    simp only [br1, keptStaged, hC, List.filter_nil]
                  | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ => rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
                | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
                  rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
            · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
              refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, b9, b10, b11⟩
              · intro p tgt hph
                obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                exact ⟨p1, p2, fun src forms ls cert ca hs rem ht => vsa_sub (hElimSubS src _) (p3 src forms ls cert ca hs rem ht)⟩
              · intro hne
                obtain ⟨s1, s2, s3⟩ := b8 hne
                refine ⟨s1, s2, fun p hp => ?_⟩
                obtain ⟨d, hfd, hauth⟩ := s3 p hp
                refine ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimSubS d.source _) (fun _ h => h)) hauth⟩
          escapesValid := hInv.escapesValid
          pendingAgentSafe := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · exact hInv.pendingAgentSafe br hbr
            · exact hInv.pendingAgentSafe b hbOld
          prePushSafe := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · exact hInv.prePushSafe br hbr
            · exact hInv.prePushSafe b hbOld
          recheckWF := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · exact hInv.recheckWF br hbr
            · exact hInv.recheckWF b hbOld
          defectChangesInSeen := by
            intro d' hd'
            rcases List.mem_append.mp hd' with hEj | hBr
            · rcases List.mem_append.mp hEj with hOld | hNew
              · exact hInv.defectChangesInSeen d' (List.mem_append_left _ hOld)
              · rcases hEjOrig d' hNew with hNil | ⟨d, hdIn, hsrc, _, _, hsub⟩
                · cases hNil
                · obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdIn⟩))
                  exact ⟨r, hr, hsr.trans hsrc.symm, fun c hc => hcov c (hsub c hc).1⟩
            · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
              rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
              · rcases hKeptOrig d' hdB with hNil | ⟨d, hdIn, _, hsrc, _, _, hsub⟩
                · cases hNil
                · obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdIn⟩))
                  exact ⟨r, hr, hsr.trans hsrc.symm, fun c hc => hcov c (hsub c hc).1⟩
              · exact hInv.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdB⟩))
          sm1SeenNodup := hInv.sm1SeenNodup
          branchChangesNodup := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · have hSubBase : List.Sublist ((remainingChanges ++ br.ejectedChanges).map (·.changeId))
                  ((br.changes ++ br.ejectedChanges).map (·.changeId)) :=
                List.Sublist.map _ (List.Sublist.append List.filter_sublist (List.Sublist.refl _))
              have hNdBase : ((remainingChanges ++ br.ejectedChanges).map (·.changeId)).Nodup :=
                List.Pairwise.sublist hSubBase (hInv.branchChangesNodup br hbr)
              dsimp only [br1, updatedEjectedChanges]
              cases hAnyE : br.ejectedChanges.any (fun c => c.changeId == cid) with
              | true => simp only [↓reduceIte]; exact hNdBase
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hEjCid : ejectedRec.changeId = cid :=
                  beq_iff_eq.mp (List.find?_some (p := fun c : ChangeRecord => c.changeId == cid) hFindEj)
                rw [← List.append_assoc, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
                refine ⟨hNdBase, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, ?_⟩
                intro c1 hc1 c2 hc2 heq; subst heq
                rcases List.mem_cons.mp hc2 with rfl | hN
                · rw [hEjCid] at hc1
                  obtain ⟨ch, hch, hchId⟩ := List.mem_map.mp hc1
                  rcases List.mem_append.mp hch with hRem | hEjOld
                  · have hNe : (ch.changeId != cid) = true := (List.mem_filter.mp hRem).2
                    rw [hchId, bne_self_eq_false] at hNe; cases hNe
                  · have hT : br.ejectedChanges.any (fun c => c.changeId == cid) = true :=
                      List.any_eq_true.mpr ⟨ch, hEjOld, beq_iff_eq.mpr hchId⟩
                    rw [hT] at hAnyE; cases hAnyE
                · cases hN
            · exact hInv.branchChangesNodup b hbOld
          settledSeqLe := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · exact hInv.settledSeqLe br hbr
            · exact hInv.settledSeqLe b hbOld
          pendingMetaValid := by
            intro b hb p tgt hph
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · dsimp only [br1] at hph; rw [hph] at hAllowPhase; exact False.elim hAllowPhase
            · exact hInv.pendingMetaValid b hbOld p tgt hph
          custodyValid := by
            intro b hb
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
            · exact hInv.custodyValid br hbr
            · exact hInv.custodyValid b hbOld
          escapesOccInLedger := hInv.escapesOccInLedger }
      have hSrcWideIff : ∀ src sm a,
          a ∈ sourceWideAuthorsInRuns s.branchRuns led1 src sm ↔
          a ∈ sourceWideAuthorsInRuns (upsertBranchRun s.branchRuns br1) led1 src sm := by
        intro src sm a
        unfold sourceWideAuthorsInRuns
        simp only [mem_eraseDups_iff, List.mem_append]
        constructor
        · intro ha
          rcases ha with (hAct | hEj) | hSeen
          · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
            rw [List.mem_filter] at hbF
            obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
            rw [List.mem_filter] at hdF
            by_cases hbb : b.branch.branch = br.branch.branch
            · have hbEq := mem_eq_of_map_nodup hInv.branchNamesNodup hbF.1 hbr hbb; subst hbEq
              rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr] at haD
              rw [mem_lookupLedgerAuthors_iff] at haD
              rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
              · obtain ⟨d', hd'In, hsrc', _, hcid'⟩ := hCovAll d hdF.1 p.1 ((nel_contains_iff_mem _ _).mp hpOcc)
                rcases List.mem_append.mp hd'In with hK | hE
                · left; left
                  refine List.mem_flatMap.mpr ⟨br1, List.mem_filter.mpr ⟨self_mem_upsertBranchRun s.branchRuns br1, by simp [br1, hAllowEject.1]⟩,
                    List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hK, beq_iff_eq.mpr (hsrc'.trans (beq_iff_eq.mp hdF.2))⟩, ?_⟩⟩
                  rw [mem_lookupLedgerAuthors_iff]
                  exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr hcid', haP⟩
                · left; right
                  refine List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨List.mem_append_right _ hE, beq_iff_eq.mpr (hsrc'.trans (beq_iff_eq.mp hdF.2))⟩, ?_⟩
                  rw [mem_lookupLedgerAuthors_iff]
                  exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr hcid', haP⟩
              · cases h
            · left; left
              have hbUp : b ∈ upsertBranchRun s.branchRuns br1 :=
                (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mpr (.inr ⟨hbF.1, fun heq => hbb (heq ▸ rfl)⟩)
              exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbUp, hbF.2⟩,
                List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, haD⟩⟩
          · exact .inl (.inr hEj)
          · exact .inr hSeen
        · intro ha
          rcases ha with (hAct | hEj) | hSeen
          · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
            rw [List.mem_filter] at hbF
            obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
            rw [List.mem_filter] at hd'F
            rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbF.1 with rfl | ⟨hbOld, _⟩
            · rcases hKeptOrig d' hd'F.1 with hNil | ⟨d, hdIn, _, hsrc, _, _, hsub⟩
              · cases hNil
              · left; left
                refine List.mem_flatMap.mpr ⟨br, List.mem_filter.mpr ⟨hbr, by simp [hAllowEject.1]⟩,
                  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hsrc]; exact hd'F.2⟩, ?_⟩⟩
                rw [lookupLedgerAuthors_eq_empty_of_recorded hRecBr1] at haD
                rw [mem_lookupLedgerAuthors_iff] at haD ⊢
                rcases haD with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                · exact .inl ⟨p, hpIn, (nel_contains_iff_mem _ _).mpr (hsub p.1 ((nel_contains_iff_mem _ _).mp hpOcc)).1, haP⟩
                · cases h
            · left; left
              exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩,
                List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr hd'F, haD⟩⟩
          · exact .inl (.inr hEj)
          · exact .inr hSeen
      exact ⟨hCore1, hDefAuthIff, hSrcWideIff⟩
    let ejectBody : Except DomainRejection StepJournalDisposition :=
      match br.changes.find? (fun c => c.changeId == cid) with
      | none => .error (.unknownChangeId cid)
      | some ejectedRec =>
        let remainingChanges := br.changes.filter (fun c => c.changeId != cid)
        if remainingChanges.isEmpty then .error .cannotEjectLastChange
        else
          let remainingIds := remainingChanges.map (·.changeId)
          match splitEjectedRunDefects s remainingIds [] [] br.defects with
          | .error err => .error err
          | .ok (keptDefs, newEjected) =>
            let led1 := { s.ledger with ejectedDefects := s.ledger.ejectedDefects ++ newEjected }
            let updatedEjectedChanges :=
              if br.ejectedChanges.any (fun c => c.changeId == cid) then br.ejectedChanges
              else br.ejectedChanges ++ [ejectedRec]
            let keptIds := keptDefs.map (·.defectId)
            let keptStaged := br.stagedClosures.filter fun p => keptIds.contains p.defectId
            let br1 :=
              { br with
                changes := remainingChanges, ejectedChanges := updatedEjectedChanges,
                sweptChanges := br.sweptChanges.filter (· != cid), defects := keptDefs,
                stagedClosures := keptStaged,
                passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome }
            match br1.phase with
            | .firstPrinciplesRCA openIds rem sweptHead =>
              let remainingOpen := openIds.toList.filter (fun id => keptIds.contains id)
              match NonEmptyList.ofList? remainingOpen with
              | some nel => .ok (finalizeTransition s led1 { br1 with phase := .firstPrinciplesRCA nel rem sweptHead } nowMs [])
              | none =>
                match resumeAfterTwoPartUpdate s led1 (s.seqNo + 1) br1 sweptHead rem nowMs [] true with
                | .error err => .error err
                | .ok (led', br', cmds0) => .ok (finalizeTransition s led' br' nowMs cmds0)
            | .parkedForOwner reasons (.resumeTwoPartClosure headSha rem) =>
              let preservedEffort :=
                if keptDefs.isEmpty then []
                else reasons.toList.filter fun
                  | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
                  | _ => false
              match resumeAfterTwoPartUpdate s led1 (s.seqNo + 1) br1 headSha rem nowMs preservedEffort true with
              | .error err => .error err
              | .ok (led', br', cmds0) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds0)
            | _ => .ok (finalizeTransition s led1 br1 nowMs [])
    have hEjectBody : ejectBody = .ok (.appended s' cmds) → StepPost ownership s s' cmds := by
      intro hBody
      dsimp only [ejectBody] at hBody
      cases hFind : br.changes.find? (fun c => c.changeId == cid) with
      | none => rw [hFind] at hBody; cases hBody
      | some ejectedRec =>
        rw [hFind] at hBody; dsimp only at hBody
        cases hRemE : (br.changes.filter (fun c => c.changeId != cid)).isEmpty with
        | true => simp only [hRemE, ↓reduceIte] at hBody; cases hBody
        | false =>
          simp only [hRemE, Bool.false_eq_true, ↓reduceIte] at hBody
          cases hSp : splitEjectedRunDefects s ((br.changes.filter (fun c => c.changeId != cid)).map (·.changeId)) [] [] br.defects with
          | error _ => rw [hSp] at hBody; cases hBody
          | ok spRes =>
            rcases spRes with ⟨keptDefs, newEjected⟩
            rw [hSp] at hBody; dsimp only at hBody
            obtain ⟨hCore1, hDefAuthIff, hSrcWideIff⟩ := hCoreStep ejectedRec keptDefs newEjected hFind hRemE hSp
            let remainingChanges := br.changes.filter (fun c => c.changeId != cid)
            let led1 : RepoLedger := { s.ledger with ejectedDefects := s.ledger.ejectedDefects ++ newEjected }
            let updatedEjectedChanges :=
              if br.ejectedChanges.any (fun c => c.changeId == cid) then br.ejectedChanges
              else br.ejectedChanges ++ [ejectedRec]
            let keptIds := keptDefs.map (·.defectId)
            let keptStaged := br.stagedClosures.filter fun p => keptIds.contains p.defectId
            let br1 : BranchRunState :=
              { br with
                changes := remainingChanges, ejectedChanges := updatedEjectedChanges,
                sweptChanges := br.sweptChanges.filter (· != cid), defects := keptDefs,
                stagedClosures := keptStaged,
                passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome }
            let s1 : KernelState := { s with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 }
            have hBr1In : br1 ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br1
            have hBr1Val := hCore1.branchRunsValid br1 hBr1In
            have hRwf1 := (hCore1.recheckWF br1 hBr1In).1
            cases hPh1 : br.phase with
            | firstPrinciplesRCA openIds rem sweptHead =>
              rw [hPh1] at hBody hRwf1; dsimp only at hBody
              cases hRO : NonEmptyList.ofList? (openIds.toList.filter (fun id => keptIds.contains id)) with
              | some nel =>
                rw [hRO] at hBody; injection hBody with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                let brNew : BranchRunState := { br1 with phase := .firstPrinciplesRCA nel rem sweptHead }
                have hCoreN : CoreInv ownership { s1 with branchRuns := upsertBranchRun s1.branchRuns brNew } :=
                  coreInv_of_meta_update hCore1 hBr1In (br' := brNew) rfl rfl rfl rfl rfl rfl
                    (fun _ => by dsimp only [br1]; rw [hPh1]; rfl) hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1
                    (fun _ _ h => by cases h) (fun hne => ⟨rfl, (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
                    hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                    (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨hRwf1, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    (hCore1.settledSeqLe br1 hBr1In) (fun _ _ h => by cases h) (hCore1.custodyValid br1 hBr1In)
                have hUp : upsertBranchRun s1.branchRuns brNew = upsertBranchRun s.branchRuns brNew :=
                  upsertBranchRun_idem s.branchRuns br1 brNew rfl
                dsimp only [s1] at hCoreN; rw [hUp] at hCoreN
                exact stepPost_finalize (s := s) (led' := led1) (br' := brNew) (nowMs := nowMs) (cmds := [])
                  hCoreN (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
              | none =>
                rw [hRO] at hBody
                have hBr1Eq : { br with
                    changes := remainingChanges, ejectedChanges := updatedEjectedChanges,
                    sweptChanges := br.sweptChanges.filter (· != cid), phase := .firstPrinciplesRCA openIds rem sweptHead,
                    defects := keptDefs, stagedClosures := keptStaged,
                    passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome } = br1 := by
                  simp only [br1, ← hPh1]
                rw [hBr1Eq] at hBody
                rw [resumeAfterTwoPartUpdate_runs_equiv hbr hInv.branchNamesNodup (br0 := br) (br := br1) rfl rfl hDefAuthIff hSrcWideIff] at hBody
                cases hRes : resumeAfterTwoPartUpdate s1 led1 (s.seqNo + 1) br1 sweptHead rem nowMs [] true with
                | error _ => rw [hRes] at hBody; cases hBody
                | ok res =>
                  rcases res with ⟨led', br', cmds0⟩
                  rw [hRes] at hBody; injection hBody with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                    resumeAfterTwoPartUpdate_preserves_self hCore1 hBr1In (by dsimp only [br1]; rw [hPh1]; rfl) (Nat.lt_succ_self s.seqNo) hRwf1 hRes
                  have hUp : upsertBranchRun s1.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                    upsertBranchRun_idem s.branchRuns br1 br' hbb'.symm
                  dsimp only [s1] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
                  exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
            | parkedForOwner reasons tgt =>
              cases tgt with
              | resumeTwoPartClosure headSha rem =>
                rw [hPh1] at hBody hRwf1; dsimp only at hBody
                let preservedEffort :=
                  if keptDefs.isEmpty then []
                  else reasons.toList.filter fun
                    | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
                    | _ => false
                have hBr1Eq : { br with
                    changes := remainingChanges, ejectedChanges := updatedEjectedChanges,
                    sweptChanges := br.sweptChanges.filter (· != cid), phase := .parkedForOwner reasons (.resumeTwoPartClosure headSha rem),
                    defects := keptDefs, stagedClosures := keptStaged,
                    passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome } = br1 := by
                  simp only [br1, ← hPh1]
                rw [hBr1Eq] at hBody
                rw [resumeAfterTwoPartUpdate_runs_equiv hbr hInv.branchNamesNodup (br0 := br) (br := br1) rfl rfl hDefAuthIff hSrcWideIff] at hBody
                cases hRes : resumeAfterTwoPartUpdate s1 led1 (s.seqNo + 1) br1 headSha rem nowMs preservedEffort true with
                | error _ => rw [hRes] at hBody; cases hBody
                | ok res =>
                  rcases res with ⟨led', br', cmds0⟩
                  rw [hRes] at hBody; injection hBody with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                    resumeAfterTwoPartUpdate_preserves_self hCore1 hBr1In (by dsimp only [br1]; rw [hPh1]; rfl) (Nat.lt_succ_self s.seqNo) hRwf1 hRes
                  have hUp : upsertBranchRun s1.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                    upsertBranchRun_idem s.branchRuns br1 br' hbb'.symm
                  dsimp only [s1] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
                  exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
              | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeResweepPrepare _ _ _ _ | resumeSweepStep _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ =>
                rw [hPh1] at hBody; dsimp only at hBody
                injection hBody with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
                simp only [← hPh1]
                exact stepPost_finalize (s := s) (led' := led1) (br' := br1) (nowMs := nowMs) (cmds := [])
                  hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
            | sweeping _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
              rw [hPh1] at hBody; dsimp only at hBody
              injection hBody with hEq; unfold finalizeTransition at hEq; injection hEq with hS hC; subst hS; subst hC
              simp only [← hPh1]
              exact stepPost_finalize (s := s) (led' := led1) (br' := br1) (nowMs := nowMs) (cmds := [])
                hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
    have hOuterEq :
        (match br.phase with
        | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _
        | .parkedForOwner _ (.clearVerifyNoSurface _ _)
        | .parkedForOwner _ (.resumeWorktreePrepare _)
        | .parkedForOwner _ (.resumeTwoPartClosure _ _)
        | .parkedForOwner _ (.resumeSweepStep _ _ _) => ejectBody
        | .parkedForOwner _ (.resumePublish _) | .parkedForOwner _ (.resumeCI _ _) | .parkedForOwner _ (.resumeCleanup _) =>
          .error (.invalidPhase "pre-publish sweeping, firstPrinciplesRCA, or parkedForOwner" (reprStr br.phase))
        | other =>
          .error (.invalidPhase "sweeping, firstPrinciplesRCA, or parkedForOwner" (reprStr other))) = ejectBody := by
      cases hPh : br.phase with
      | sweeping _ _ _ | firstPrinciplesRCA _ _ _ => rfl
      | parkedForOwner _ tgt =>
        cases tgt with
        | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeTwoPartClosure _ _ | resumeSweepStep _ _ _ => rfl
        | resumeResweepPrepare _ _ _ _ | resumePublish _ | resumeCI _ _ | resumeCleanup _ => rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
      | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
        rw [hPh] at hAllowPhase; exact False.elim hAllowPhase
    exact hEjectBody (hOuterEq.symm.trans hStep)

theorem handleRecordGateEscape_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {esc : GateEscape} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleRecordGateEscape s nowMs (s.seqNo + 1) esc = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleRecordGateEscape at hStep
  cases hR : (esc.repo != s.ledger.repo) with
  | true => simp only [hR, ↓reduceIte] at hStep; cases hStep
  | false =>
    simp only [hR, Bool.false_eq_true, ↓reduceIte] at hStep
    cases hS : (esc.source.repo != s.ledger.repo) with
    | true => simp only [hS, ↓reduceIte] at hStep; cases hStep
    | false =>
      simp only [hS, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hP : (!s.ledger.passedChangeSets.contains esc.originChangeSetId) with
      | true => simp only [hP, ↓reduceIte] at hStep; cases hStep
      | false =>
        simp only [hP, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hOcc : allExcept
            (fun cid =>
              if s.ledger.changeAuthors.any (fun p => p.1 == cid) then Except.ok ()
              else Except.error (DomainRejection.unknownChangeId cid))
            esc.attributedChanges.changes.toList with
        | error _ => rw [hOcc] at hStep; cases hStep
        | ok _ =>
          rw [hOcc] at hStep
          injection hStep with hEq; injection hEq with hSt hC; subst hSt; subst hC
          have hEscValid : escapeValid s.ledger esc :=
            ⟨by simpa [bne_iff_ne] using hR, by simpa [bne_iff_ne] using hS,
             by cases hc : s.ledger.passedChangeSets.contains esc.originChangeSetId <;> simp_all⟩
          have hEscOcc : occInLedger s.ledger esc.attributedChanges := by
            intro cid hcid
            have h1 := (allExcept_ok_iff _ _).mp hOcc cid hcid
            cases ha : s.ledger.changeAuthors.any (fun p => p.1 == cid) with
            | true => rfl
            | false => simp only [ha, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          let led' : RepoLedger := { s.ledger with gateEscapes := s.ledger.gateEscapes ++ [esc] }
          let s' : KernelState := { s with ledger := led', seqNo := s.seqNo + 1, lastTimestampMs := nowMs }
          have hCore : CoreInv ownership s' :=
            { repoEq := hInv.repoEq, ownershipEq := hInv.ownershipEq,
              branchNamesNodup := hInv.branchNamesNodup, runIdsNodup := hInv.runIdsNodup,
              nonTerminalChangesNodup := hInv.nonTerminalChangesNodup,
              changeAuthorKeysNodup := hInv.changeAuthorKeysNodup,
              sm1SourcesNodup := hInv.sm1SourcesNodup, defectIdsNodup := hInv.defectIdsNodup,
              sm1Valid := hInv.sm1Valid, ejectedDefectsValid := hInv.ejectedDefectsValid,
              branchRunsValid := hInv.branchRunsValid,
              escapesValid := by
                intro e he
                rcases List.mem_append.mp he with hOld | hNew
                · exact hInv.escapesValid e hOld
                · rcases List.mem_cons.mp hNew with rfl | hN
                  · exact hEscValid
                  · cases hN
              pendingAgentSafe := hInv.pendingAgentSafe, prePushSafe := hInv.prePushSafe,
              recheckWF := hInv.recheckWF,
              defectChangesInSeen := hInv.defectChangesInSeen,
              sm1SeenNodup := hInv.sm1SeenNodup,
              branchChangesNodup := hInv.branchChangesNodup,
              settledSeqLe := fun br hbr k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _),
              pendingMetaValid := fun br hbr p tgt hph => by
                obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid br hbr p tgt hph
                exact ⟨Nat.le_trans pm1 (Nat.le_succ _), pm2, pm3, pm4, pm5⟩,
              custodyValid := hInv.custodyValid,
              escapesOccInLedger := by
                intro e he
                rcases List.mem_append.mp he with hOld | hNew
                · exact hInv.escapesOccInLedger e hOld
                · rcases List.mem_cons.mp hNew with rfl | hN
                  · exact hEscOcc
                  · cases hN }
          exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup,
            cmdsAgentSafe_nil _, cmdsPublishSafe_nil _, cmdsPushSafe_nil _⟩

theorem handleAuthorResweep_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {runId : RunId}
    {newHead : CommitSha} {authorActors : NonEmptyList ActorId}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleAuthorResweep s nowMs (s.seqNo + 1) runId newHead authorActors = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleAuthorResweep at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    have hbr : br ∈ s.branchRuns := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    rw [hReq] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · rename_i pol _
      cases hPh : br.phase with
      | parkedForOwner reasons tgt =>
        rw [hPh] at hStep
        cases tgt with
        | resumeTwoPartClosure parkedHead rem =>
          dsimp only at hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          cases hCust : requireCleanPipelineCustody br with
          | error _ => rw [hCust] at hStep; cases hStep
          | ok _ =>
            rw [hCust] at hStep; dsimp only at hStep
            cases hComp : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId))
                (authorActors.toList.eraseDups.filter fun a => !isActorRecordedOnAllChanges br a) none with
            | error _ => rw [hComp] at hStep; cases hStep
            | ok uComp =>
              cases uComp; rw [hComp] at hStep; dsimp only at hStep
              let actors := authorActors.toList.eraseDups
              let newActors := actors.filter fun a => !isActorRecordedOnAllChanges br a
              let brClean : BranchRunState := { br with phase := .sweeping .review [] br.submittedHead }
              have hCoreSC : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brClean } :=
                coreInv_of_meta_update hInv hbr (br' := brClean) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                  hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                  (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
                  hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                  (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                  ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
              have hValSC : validateActorsCompatibleWithExistingCertifiers
                  { s with branchRuns := upsertBranchRun s.branchRuns brClean }
                  (brClean.changes.map (·.changeId)) newActors none = .ok () :=
                validateActorsCompat_replace_br_sweeping hbr hInv.branchNamesNodup
                  rfl rfl rfl (by rw [hPh]; rfl) rfl trivial hComp
              have hCompatEach : ∀ a ∈ actors, isActorRecordedOnAllChanges brClean a = true ∨
                  validateActorsCompatibleWithExistingCertifiers
                    { s with branchRuns := upsertBranchRun s.branchRuns brClean }
                    (brClean.changes.map (·.changeId)) [a] none = .ok () := by
                intro a ha
                cases hRec : isActorRecordedOnAllChanges br a with
                | true => left; exact hRec
                | false =>
                  right
                  have haNew : a ∈ newActors := List.mem_filter.mpr ⟨ha, by simp [hRec]⟩
                  exact validateActorsCompat_subset_actors (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hN; exact haNew; cases hN) hValSC
              have hFoldClean := fold_recordFixerOnRun_preserves (s := s) (br := brClean)
                (led := s.ledger) (xs := actors) hCoreSC hCompatEach
              have hFoldRel := fold_recordFixerOnRun_phase_irrel s.ledger br (.sweeping .review [] br.submittedHead) actors
              rcases hPair : actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, br) with ⟨ledFix, br1⟩
              rw [hPair] at hStep; dsimp only at hStep
              injection hStep with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              have hLedFixEq : (actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brClean)).1 = ledFix := by
                rw [hFoldRel.1, hPair]
              have hBr1CleanEq : (actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brClean)).2 =
                  { br1 with phase := .sweeping .review [] br.submittedHead } := by
                rw [hFoldRel.2, hPair]
              let br1Clean : BranchRunState := { br1 with phase := .sweeping .review [] br.submittedHead }
              obtain ⟨hCoreFix', _, _, hSm1Fix', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFoldClean
              have hCoreFix : CoreInv ownership { s with ledger := ledFix, branchRuns := upsertBranchRun s.branchRuns br1Clean } := by
                dsimp only [br1Clean]; rw [← hLedFixEq, ← hBr1CleanEq]; exact hCoreFix'
              have hLedFixSm1 : ledFix.sm1 = s.ledger.sm1 := by rw [← hLedFixEq]; exact hSm1Fix'
              have hRwf0 : rem.contains .verify = true → rem.contains .lint = true := by
                have h := (hInv.recheckWF br hbr).1
                rw [hPh] at h; exact h
              let sFix : KernelState := { s with ledger := ledFix, branchRuns := upsertBranchRun s.branchRuns br1Clean }
              have hBr1In : br1Clean ∈ sFix.branchRuns := self_mem_upsertBranchRun s.branchRuns br1Clean
              have hBr1Val := hCoreFix.branchRunsValid br1Clean hBr1In
              let repairStep := resweepRepairStep reasons rem
              let normRem := normalizeCheckSteps rem
              let cmd := EffectCommand.prepareResweepWorktree br1.runId ledFix.repo br1.branch parkedHead newHead
              let pend := mkPendingEffectAtSeq ledFix.repo br1.runId (s.seqNo + 1) .prepareResweep cmd
              let brNew : BranchRunState :=
                { br1 with
                  phase := .awaitingEffect pend (.afterResweepWorktree parkedHead newHead normRem repairStep)
                  reconcileAttempts := 0
                  stepStartedAtMs := nowMs
                  roundStartedAtMs := nowMs }
              have hCore1 : CoreInv ownership { sFix with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun sFix.branchRuns brNew } :=
                coreInv_of_meta_update_seq hCoreFix hBr1In (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
                  rfl rfl rfl rfl rfl rfl (fun _ => rfl)
                  hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1
                  (fun p tgt hp => by
                    injection hp with hpEq htEq; subst hpEq; subst htEq
                    exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
                  (fun hne => ⟨rfl, (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
                  hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                  ⟨(fun _ _ _ h => by cases h), trivial⟩
                  (fun p tgt hp => by
                    injection hp with hpEq _; subst hpEq
                    exact ⟨(fun _ h => by cases h),
                      (fun _ hm => by simp [pend, cmd, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                      (fun _ _ h => by cases h)⟩)
                  ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                  ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (fun k hk => Nat.le_trans (hCoreFix.settledSeqLe br1Clean hBr1In k hk) (Nat.le_succ s.seqNo))
                  (fun p tgt hp => by
                    injection hp with hpEq htEq; subst hpEq; subst htEq
                    exact ⟨Nat.le_refl _, not_mem_settled_of_gt (hCoreFix.settledSeqLe br1Clean hBr1In) (Nat.lt_succ_self s.seqNo),
                      by simp [sFix, pend, cmd, mkPendingEffectAtSeq, validatePendingEffectCommand, brNew],
                      by simp [pend, cmd, mkPendingEffectAtSeq, IdempotencyKey.derive, validatePendingEffectCompatibility],
                      fun _ _ _ _ _ _ _ h => by cases h⟩)
                  (hCoreFix.custodyValid br1Clean hBr1In)
              have hUp : upsertBranchRun sFix.branchRuns brNew = upsertBranchRun s.branchRuns brNew :=
                upsertBranchRun_idem s.branchRuns br1Clean brNew rfl
              dsimp only [sFix] at hCore1; rw [hUp] at hCore1
              have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
                { s with ledger := ledFix, seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
                (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
              have hMono : sm1StepMono s.ledger.sm1 ledFix.sm1 := by
                rw [hLedFixSm1]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup
              exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 hMono hAg hPub hPush
        | _ => cases hStep
      | _ => rw [hPh] at hStep; cases hStep

theorem handleReapOrphanRun_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {req : OrphanReapRequest}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleReapOrphanRun s nowMs req = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleReapOrphanRun at hStep
  cases hReq : requireBranchRun s req.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    have hbr : br ∈ s.branchRuns := requireBranchRun_mem hReq
    have hBrVal := hInv.branchRunsValid br hbr
    rw [hReq] at hStep; dsimp only at hStep
    cases hLock : req.lockState with
    | held => rw [hLock] at hStep; cases hStep
    | unlockedOrMissing =>
      rw [hLock] at hStep; dsimp only at hStep
      cases hKind : orphanRunKindOfPhase br.phase with
      | none => rw [hKind] at hStep; cases hStep
      | some kind =>
        rw [hKind] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        cases hWt : orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
        | error _ => rw [hWt] at hStep; cases hStep
        | ok archivedRef? =>
          rw [hWt] at hStep; dsimp only at hStep
          cases hTrig : orphanReapTrigger? kind req.branchState br.lastActivityAtMs nowMs req.retentionMs with
          | none => rw [hTrig] at hStep; cases hStep
          | some trig =>
            rw [hTrig] at hStep; dsimp only at hStep
            replace hStep := ite_error_eq_ok hStep
            replace hStep := ite_error_eq_ok hStep
            let br' : BranchRunState :=
              { br with
                stagedClosures := []
                custody := some (.custodyReturned br.submittedHead archivedRef?)
                phase := .aborted (trimStr req.reason) br.submittedHead
                reconcileAttempts := 0
                stepResumeAttempts := 0
                ciPollAttempts := 0
                stepStartedAtMs := nowMs }
            have hCore' : CoreInv ownership (match finalizeTransition s s.ledger br' nowMs [] with
                | .appended s1 _ => s1 | .idempotentNoOp s1 => s1) :=
              coreInv_finalize_sameBranch_meta hInv hbr (br' := br') (nowMs := nowMs) (cmds := [])
                rfl rfl rfl rfl rfl rfl (fun h => by cases h)
                hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                (fun h => absurd rfl h) hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun _ _ h => by cases h)
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (fun k hk => Nat.le_succ_of_le (hInv.settledSeqLe br hbr k hk))
                (fun _ _ h => by cases h)
                rfl
            injection hStep with hEq
            dsimp only [br'] at hCore'
            rw [hEq] at hCore'
            injection hEq with hS hC
            subst hS; subst hC
            exact ⟨hCore', rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup,
              cmdsAgentSafe_nil _, cmdsPublishSafe_nil _, cmdsPushSafe_nil _⟩

end

end VandVCore.Proofs


