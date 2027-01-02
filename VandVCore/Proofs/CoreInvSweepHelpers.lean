module

public import VandVCore.Proofs.CoreInvProposals

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem coreInv_of_seq_ts {ownership : RepoOwnership} {s : KernelState} {seq' ts' : Nat}
    (hInv : CoreInv ownership s) (hseq : s.seqNo ≤ seq') :
    CoreInv ownership { s with seqNo := seq', lastTimestampMs := ts' } :=
  { repoEq := hInv.repoEq
    ownershipEq := hInv.ownershipEq
    branchNamesNodup := hInv.branchNamesNodup
    runIdsNodup := hInv.runIdsNodup
    nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
    changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
    sm1SourcesNodup := hInv.sm1SourcesNodup
    defectIdsNodup := hInv.defectIdsNodup
    sm1Valid := hInv.sm1Valid
    ejectedDefectsValid := hInv.ejectedDefectsValid
    branchRunsValid := hInv.branchRunsValid
    escapesValid := hInv.escapesValid
    pendingAgentSafe := hInv.pendingAgentSafe
    prePushSafe := hInv.prePushSafe
    recheckWF := hInv.recheckWF
    defectChangesInSeen := hInv.defectChangesInSeen
    sm1SeenNodup := hInv.sm1SeenNodup
    branchChangesNodup := hInv.branchChangesNodup
    settledSeqLe := fun br hbr k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) hseq
    pendingMetaValid := fun br hbr p tgt hph =>
      let pm := hInv.pendingMetaValid br hbr p tgt hph
      ⟨Nat.le_trans pm.1 hseq, pm.2.1, pm.2.2.1, pm.2.2.2.1, pm.2.2.2.2⟩
    custodyValid := hInv.custodyValid
    escapesOccInLedger := hInv.escapesOccInLedger }

theorem coreInv_of_meta_update_seq
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState} {seq' : Nat}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hseq : s.seqNo ≤ seq')
    (hbb : br'.branch.branch = br.branch.branch)
    (hrid : br'.runId = br.runId)
    (hch : br'.changes = br.changes)
    (hej : br'.ejectedChanges = br.ejectedChanges)
    (hsw : br'.sweptChanges = br.sweptChanges)
    (hdef : br'.defects = br.defects)
    (hTerm : br'.phase.isTerminal = false → br.phase.isTerminal = false)
    (hpol : ∀ pol, br'.policy = some pol →
      pol.repo = s.ledger.repo ∧ pol.trustedDefaultBranch = br'.branch.defaultBranch)
    (hset : ∀ k ∈ br'.settledEffects, k.repo = s.ledger.repo ∧ k.runId = br'.runId)
    (hpend : ∀ p tgt, br'.phase = .awaitingEffect p tgt →
      p.idempotencyKey.repo = s.ledger.repo ∧
      p.idempotencyKey.runId = br'.runId ∧
      (∀ src forms landedSha certRec churnAck hSha rem,
        tgt = .afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem →
        validateSnapshotAuthority s.ledger.ownership certRec churnAck.isSome
          (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
          "afterVerifyUpstreamCommit.certRec" = .ok ()))
    (hstg : br'.stagedClosures ≠ [] →
      allowStagedClosuresInPhase br'.phase = true ∧
      (br'.stagedClosures.map (·.defectId)).Nodup ∧
      ∀ p ∈ br'.stagedClosures,
        ∃ d, br'.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br' d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ())
    (hov : br'.passedWithOverride = hasBranchRunOverride br')
    (hclosed : requiresClosedDefectsForPhase br'.phase = true →
      br'.stagedClosures = [] ∧
      ∀ d ∈ br'.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true)
    (hphc : branchRunPhaseConsistency br')
    (hsafe : isSafePhase br')
    (hpre : prePushPhaseInv s.ledger.repo br')
    (hrwf : sweepRecheckWF br'.phase)
    (hsetLe : ∀ k ∈ br'.settledEffects, k.seqNo ≤ seq')
    (hpendM : ∀ p tgt, br'.phase = .awaitingEffect p tgt →
      pendingMetaFor { s with seqNo := seq' } br' p tgt)
    (hcust : validateSnapshotCustody br'.custody = .ok ()) :
    CoreInv ownership { s with seqNo := seq', branchRuns := upsertBranchRun s.branchRuns br' } := by
  let s1 : KernelState := { s with seqNo := seq', branchRuns := upsertBranchRun s.branchRuns br' }
  have hElimSub : ∀ src sm1? a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src sm1? →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
    intro src sm1? a ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · left
      exact activeAuthorsForSourceInSnapshot_subset_of_upsertBr hbr hInv.branchNamesNodup hbb hTerm hch hej
        (fun d' hd' => ⟨d', hdef ▸ hd', rfl, rfl⟩) hAct
    · exact .inr hSeen
  have hDefSub : ∀ src pred a,
      a ∈ defectsAuthorsForSource (takeSnapshot s1) s1.ledger src pred →
      a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
    intro src pred a ha
    exact defectsAuthorsForSource_subset_of_upsertBr hbr hInv.branchNamesNodup hbb hch hej
      (fun d' hd' => ⟨d', hdef ▸ hd', rfl, rfl, rfl⟩) ha
  have hbrOld := hInv.branchRunsValid br hbr
  exact
    { repoEq := hInv.repoEq
      ownershipEq := hInv.ownershipEq
      branchNamesNodup := by rw [upsertBranchRun_map_branch_replace hbr hbb]; exact hInv.branchNamesNodup
      runIdsNodup := nodup_map_runId_upsertBranchRun hbr hInv.branchNamesNodup hInv.runIdsNodup hbb hrid
      nonTerminalChangesNodup := by
        apply nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup hbb hTerm
        · intro cid hcid; simpa [hch] using hcid
        · intro hnt'
          have hntOld : (!br.phase.isTerminal) = true := by simp [hTerm hnt']
          have hmem : br ∈ s.branchRuns.filter fun b => !b.phase.isTerminal :=
            List.mem_filter.mpr ⟨hbr, hntOld⟩
          simpa [hch] using nodup_of_mem_flatMap hInv.nonTerminalChangesNodup hmem
      changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
      sm1SourcesNodup := hInv.sm1SourcesNodup
      defectIdsNodup := defectIds_nodup_upsertBranchRun_same_defects hbr hInv.branchNamesNodup
        hInv.defectIdsNodup hbb (by simp [hdef])
      sm1Valid := by
        intro r hr
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hInv.sm1Valid r hr
        refine ⟨hr1, hr2, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ _ => rw [hst] at hr3; exact hr3
          | eliminationFalsified _ _ => rw [hst] at hr3; exact hr3
          | deferredActive _ _ _ =>
            rw [hst] at hr3
            exact ⟨hr3.1, hr3.2.1, hr3.2.2.1, vsa_sub (hElimSub r.source (some r)) hr3.2.2.2⟩
          | eliminatedUpstream _ _ _ =>
            rw [hst] at hr3
            exact vsa_sub (hElimSub r.source (some r)) hr3
          | ownerAcceptedRisk _ _ =>
            rw [hst] at hr3
            exact vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3
          | reopenedByOwner _ _ _ =>
            rw [hst] at hr3
            exact ⟨vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3.1,
                   vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3.2⟩
        · intro wm hwm
          obtain ⟨hws, hwc, hwa⟩ := hr4 wm hwm
          exact ⟨hws, hwc, vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hwa⟩
      ejectedDefectsValid := hInv.ejectedDefectsValid
      branchRunsValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · refine ⟨by simpa [hch] using hbrOld.1,
                  by simpa [hsw] using hbrOld.2.1,
                  hpol,
                  by simpa [hch, hej] using hbrOld.2.2.2.1,
                  by simpa [hsw, hdef, hch, hej] using hbrOld.2.2.2.2.1,
                  hset, ?_, ?_, hov, hclosed, hphc⟩
          · intro p tgt hph
            obtain ⟨h1, h2, h3⟩ := hpend p tgt hph
            exact ⟨h1, h2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (hElimSub src _) (h3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨h1, h2, h3⟩ := hstg hne
            refine ⟨h1, h2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := h3 p hp
            exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha)) hauth⟩
        · obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩ := hInv.branchRunsValid b hbOld
          refine ⟨hb1, hb2, hb3, hb4, hb5, hb6, ?_, ?_, hb9, hb10, hb11⟩
          · intro p tgt hph
            obtain ⟨h1, h2, h3⟩ := hb7 p tgt hph
            exact ⟨h1, h2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (hElimSub src _) (h3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨h1, h2, h3⟩ := hb8 hne
            refine ⟨h1, h2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := h3 p hp
            exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha)) hauth⟩
      escapesValid := hInv.escapesValid
      pendingAgentSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hsafe
        · exact hInv.pendingAgentSafe b hbOld
      prePushSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hpre
        · exact hInv.prePushSafe b hbOld
      recheckWF := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hrwf
        · exact hInv.recheckWF b hbOld
      defectChangesInSeen := by
        intro d hd
        rcases List.mem_append.mp hd with hEj | hBr
        · exact hInv.defectChangesInSeen d (List.mem_append_left _ hEj)
        · obtain ⟨b, hbIn, hdIn⟩ := List.mem_flatMap.mp hBr
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hbIn with rfl | ⟨hbOld, _⟩
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdef ▸ hdIn⟩))
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdIn⟩))
      sm1SeenNodup := hInv.sm1SeenNodup
      branchChangesNodup := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · simpa [hch, hej] using hInv.branchChangesNodup br hbr
        · exact hInv.branchChangesNodup b hbOld
      settledSeqLe := by
        intro b hb k hk
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hsetLe k hk
        · exact Nat.le_trans (hInv.settledSeqLe b hbOld k hk) hseq
      pendingMetaValid := by
        intro b hb p tgt hph
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hpendM p tgt hph
        · let pm := hInv.pendingMetaValid b hbOld p tgt hph
          exact ⟨Nat.le_trans pm.1 hseq, pm.2.1, pm.2.2.1, pm.2.2.2.1, pm.2.2.2.2⟩
      custodyValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hcust
        · exact hInv.custodyValid b hbOld
      escapesOccInLedger := hInv.escapesOccInLedger }

theorem coreInv_of_meta_update
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hbb : br'.branch.branch = br.branch.branch)
    (hrid : br'.runId = br.runId)
    (hch : br'.changes = br.changes)
    (hej : br'.ejectedChanges = br.ejectedChanges)
    (hsw : br'.sweptChanges = br.sweptChanges)
    (hdef : br'.defects = br.defects)
    (hTerm : br'.phase.isTerminal = false → br.phase.isTerminal = false)
    (hpol : ∀ pol, br'.policy = some pol →
      pol.repo = s.ledger.repo ∧ pol.trustedDefaultBranch = br'.branch.defaultBranch)
    (hset : ∀ k ∈ br'.settledEffects, k.repo = s.ledger.repo ∧ k.runId = br'.runId)
    (hpend : ∀ p tgt, br'.phase = .awaitingEffect p tgt →
      p.idempotencyKey.repo = s.ledger.repo ∧
      p.idempotencyKey.runId = br'.runId ∧
      (∀ src forms landedSha certRec churnAck hSha rem,
        tgt = .afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem →
        validateSnapshotAuthority s.ledger.ownership certRec churnAck.isSome
          (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
          "afterVerifyUpstreamCommit.certRec" = .ok ()))
    (hstg : br'.stagedClosures ≠ [] →
      allowStagedClosuresInPhase br'.phase = true ∧
      (br'.stagedClosures.map (·.defectId)).Nodup ∧
      ∀ p ∈ br'.stagedClosures,
        ∃ d, br'.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br' d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ())
    (hov : br'.passedWithOverride = hasBranchRunOverride br')
    (hclosed : requiresClosedDefectsForPhase br'.phase = true →
      br'.stagedClosures = [] ∧
      ∀ d ∈ br'.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true)
    (hphc : branchRunPhaseConsistency br')
    (hsafe : isSafePhase br')
    (hpre : prePushPhaseInv s.ledger.repo br')
    (hrwf : sweepRecheckWF br'.phase)
    (hsetLe : ∀ k ∈ br'.settledEffects, k.seqNo ≤ s.seqNo)
    (hpendM : ∀ p tgt, br'.phase = .awaitingEffect p tgt → pendingMetaFor s br' p tgt)
    (hcust : validateSnapshotCustody br'.custody = .ok ()) :
    CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns br' } :=
  coreInv_of_meta_update_seq hInv hbr (Nat.le_refl _) hbb hrid hch hej hsw hdef hTerm hpol hset
    hpend hstg hov hclosed hphc hsafe hpre hrwf hsetLe hpendM hcust

theorem upsertBranchRun_idem (runs : List BranchRunState) (br1 br2 : BranchRunState)
    (hbb : br1.branch.branch = br2.branch.branch) :
    upsertBranchRun (upsertBranchRun runs br1) br2 = upsertBranchRun runs br2 := by
  unfold upsertBranchRun
  by_cases hAny : runs.any (fun r => r.branch.branch == br1.branch.branch) = true
  · have hAny2 : runs.any (fun r => r.branch.branch == br2.branch.branch) = true := by rw [← hbb]; exact hAny
    have hAnyMap : (runs.map fun r => if r.branch.branch == br1.branch.branch then br1 else r).any (fun r => r.branch.branch == br2.branch.branch) = true := by
      obtain ⟨r, hr, hrb⟩ := List.any_eq_true.mp hAny
      exact List.any_eq_true.mpr ⟨if r.branch.branch == br1.branch.branch then br1 else r,
        List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [hrb]; simp [hbb]⟩
    simp only [hAny, hAny2, hAnyMap, ↓reduceIte, List.map_map]
    apply List.map_congr_left; intro r _; dsimp only [Function.comp_def]
    by_cases h : (r.branch.branch == br1.branch.branch) = true
    · have h2 : (r.branch.branch == br2.branch.branch) = true := by rw [← hbb]; exact h
      simp only [h2, ↓reduceIte, hbb, beq_self_eq_true]
    · have h2 : (r.branch.branch == br2.branch.branch) = false := by
        cases hc : (r.branch.branch == br2.branch.branch)
        · rfl
        · exfalso; rw [← hbb] at hc; exact h hc
      simp only [h, h2, Bool.false_eq_true, ↓reduceIte]
  · have hAnyF : runs.any (fun r => r.branch.branch == br1.branch.branch) = false := by
      cases hx : runs.any (fun r => r.branch.branch == br1.branch.branch)
      · rfl
      · exact absurd hx hAny
    have hAny2F : runs.any (fun r => r.branch.branch == br2.branch.branch) = false := by rw [← hbb]; exact hAnyF
    have hAnyApp : (runs ++ [br1]).any (fun r => r.branch.branch == br2.branch.branch) = true :=
      List.any_eq_true.mpr ⟨br1, List.mem_append_right _ List.mem_cons_self, beq_iff_eq.mpr hbb⟩
    simp only [hAny2F, hAnyApp, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, hbb, beq_self_eq_true]
    have hMapId : runs.map (fun r => if r.branch.branch == br2.branch.branch then br2 else r) = runs := by
      conv => rhs; rw [← List.map_id runs]
      apply List.map_congr_left; intro r hr
      have hne : (r.branch.branch == br2.branch.branch) = false := by
        cases hc : (r.branch.branch == br2.branch.branch)
        · rfl
        · exfalso
          have hT : runs.any (fun r => r.branch.branch == br2.branch.branch) = true :=
            List.any_eq_true.mpr ⟨r, hr, hc⟩
          rw [hAny2F] at hT; cases hT
      simp [hne]
    rw [hMapId]

theorem coreInv_finalize_of_br_state_seq_round
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger} {br' : BranchRunState}
    {seqMid nowMs roundMs : Nat}
    (hSeqLe : seqMid ≤ s.seqNo + 1)
    (hInv : CoreInv ownership { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }) :
    CoreInv ownership
      { ledger := led'
        seqNo := s.seqNo + 1
        lastTimestampMs := nowMs
        branchRuns := upsertBranchRun s.branchRuns
          { br' with roundStartedAtMs := roundMs, lastActivityAtMs := nowMs } } := by
  let s1 : KernelState := { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }
  have hbr1 : br' ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br'
  have hVal := hInv.branchRunsValid br' hbr1
  have hUpd := coreInv_of_meta_update_seq (s := s1) (br := br')
    (br' := { br' with roundStartedAtMs := roundMs, lastActivityAtMs := nowMs })
    (seq' := s.seqNo + 1) hInv hbr1 hSeqLe rfl rfl rfl rfl rfl rfl (fun h => h)
    hVal.2.2.1 hVal.2.2.2.2.2.1 hVal.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.1
    hVal.2.2.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.2.2.2
    (hInv.pendingAgentSafe br' hbr1) (hInv.prePushSafe br' hbr1) (hInv.recheckWF br' hbr1)
    (fun k hk => Nat.le_trans (hInv.settledSeqLe br' hbr1 k hk) hSeqLe)
    (fun p tgt hph =>
      let pm := hInv.pendingMetaValid br' hbr1 p tgt hph
      ⟨Nat.le_trans pm.1 hSeqLe, pm.2.1, pm.2.2.1, pm.2.2.2.1, pm.2.2.2.2⟩)
    (hInv.custodyValid br' hbr1)
  have hTs := coreInv_of_seq_ts (seq' := s.seqNo + 1) (ts' := nowMs) hUpd (Nat.le_refl _)
  dsimp only [s1] at hTs ⊢
  rw [upsertBranchRun_idem s.branchRuns br' { br' with roundStartedAtMs := roundMs, lastActivityAtMs := nowMs } rfl] at hTs
  exact hTs

theorem coreInv_finalize_of_br_state_seq
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger} {br' : BranchRunState}
    {seqMid nowMs : Nat} {cmds : List EffectCommand}
    (hSeqLe : seqMid ≤ s.seqNo + 1)
    (hInv : CoreInv ownership { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }) :
    CoreInv ownership (match finalizeTransition s led' br' nowMs cmds with
      | .appended s' _ => s' | .idempotentNoOp s' => s') := by
  let s1 : KernelState := { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }
  have hbr1 : br' ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br'
  have hVal := hInv.branchRunsValid br' hbr1
  have hUpd := coreInv_of_meta_update_seq (s := s1) (br := br') (br' := { br' with lastActivityAtMs := nowMs })
    (seq' := s.seqNo + 1) hInv hbr1 hSeqLe rfl rfl rfl rfl rfl rfl (fun h => h)
    hVal.2.2.1 hVal.2.2.2.2.2.1 hVal.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.1
    hVal.2.2.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.2.2.1 hVal.2.2.2.2.2.2.2.2.2.2
    (hInv.pendingAgentSafe br' hbr1) (hInv.prePushSafe br' hbr1) (hInv.recheckWF br' hbr1)
    (fun k hk => Nat.le_trans (hInv.settledSeqLe br' hbr1 k hk) hSeqLe)
    (fun p tgt hph =>
      let pm := hInv.pendingMetaValid br' hbr1 p tgt hph
      ⟨Nat.le_trans pm.1 hSeqLe, pm.2.1, pm.2.2.1, pm.2.2.2.1, pm.2.2.2.2⟩)
    (hInv.custodyValid br' hbr1)
  have hTs := coreInv_of_seq_ts (seq' := s.seqNo + 1) (ts' := nowMs) hUpd (Nat.le_refl _)
  dsimp only [finalizeTransition, s1] at hTs ⊢
  rw [upsertBranchRun_idem s.branchRuns br' { br' with lastActivityAtMs := nowMs } rfl] at hTs
  exact hTs

theorem not_mem_settled_of_gt {settled : List IdempotencyKey} {k : IdempotencyKey} {n : Nat}
    (hle : ∀ x ∈ settled, x.seqNo ≤ n) (hgt : n < k.seqNo) :
    settled.contains k = false := by
  cases h : settled.contains k with
  | false => rfl
  | true =>
    exfalso
    have hmem : k ∈ settled := List.contains_iff_mem.mp h
    exact Nat.not_lt.mpr (hle k hmem) hgt

theorem coreInv_finalize_of_br_state
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger} {br' : BranchRunState}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }) :
    CoreInv ownership (match finalizeTransition s led' br' nowMs cmds with
      | .appended s' _ => s' | .idempotentNoOp s' => s') :=
  coreInv_finalize_of_br_state_seq (seqMid := s.seqNo) (cmds := cmds) (Nat.le_succ s.seqNo) hInv

theorem normalizeCheckSteps_wf (xs : List CheckStep)
    (h : xs.contains .verify = true → xs.contains .lint = true) :
    (normalizeCheckSteps xs).contains .verify = true → (normalizeCheckSteps xs).contains .lint = true := by
  unfold normalizeCheckSteps CheckStep.allCore
  cases hrb : xs.contains .rebase <;> cases hrv : xs.contains .review <;>
    cases hdc : xs.contains .document <;> cases hvf : xs.contains .verify <;>
    cases hln : xs.contains .lint <;> simp_all

theorem nextSweepStep?_lint_no_verify (xs : List CheckStep)
    (h : nextSweepStep? (normalizeCheckSteps xs) = some .lint) :
    (normalizeCheckSteps xs).contains .verify = false := by
  unfold nextSweepStep? at h
  unfold normalizeCheckSteps CheckStep.allCore at h ⊢
  cases hrb : xs.contains .rebase <;> cases hrv : xs.contains .review <;>
    cases hdc : xs.contains .document <;> cases hvf : xs.contains .verify <;>
    cases hln : xs.contains .lint <;> simp_all

theorem nextSweepStep?_verify_has_verify (xs : List CheckStep)
    (h : nextSweepStep? (normalizeCheckSteps xs) = some .verify) :
    (normalizeCheckSteps xs).contains .verify = true := by
  unfold nextSweepStep? at h
  unfold normalizeCheckSteps CheckStep.allCore at h ⊢
  cases hrb : xs.contains .rebase <;> cases hrv : xs.contains .review <;>
    cases hdc : xs.contains .document <;> cases hvf : xs.contains .verify <;>
    cases hln : xs.contains .lint <;> simp_all

theorem removeCheckStep_contains (xs : List CheckStep) (st x : CheckStep) :
    (removeCheckStep xs st).contains x = (xs.contains x && (x != st)) := by
  unfold removeCheckStep
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.contains_cons]
    by_cases h1 : (a != st) = true
    · simp only [h1, ↓reduceIte, List.contains_cons, ih]
      by_cases h2 : (x == a) = true
      · have heq := beq_iff_eq.mp h2; subst heq; simp [h1]
      · simp [h2]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases h2 : (x == a) = true
      · have heq := beq_iff_eq.mp h2; subst heq; simp [h1]
      · simp [h2]

theorem removeCheckStep_wf (xs : List CheckStep) (cleared : CheckStep)
    (h : xs.contains .verify = true → xs.contains .lint = true)
    (hNotLint : cleared = .lint → xs.contains .verify = false) :
    (removeCheckStep xs cleared).contains .verify = true → (removeCheckStep xs cleared).contains .lint = true := by
  rw [removeCheckStep_contains, removeCheckStep_contains]
  intro hv
  have hv1 := (Bool.and_eq_true _ _).mp hv
  cases cleared with
  | lint => rw [hNotLint rfl] at hv1; cases hv1.1
  | verify => simp [bne] at hv1
  | rebase | review | document =>
    rw [h hv1.1]; decide

theorem checkStep_allCore_wf :
    (CheckStep.allCore.contains .verify = true → CheckStep.allCore.contains .lint = true) := by
  intro _; decide

theorem resolveStepNeutralization_fixer_policy (pol : TrustedPolicySnapshot)
    (st : CheckStep) (fx : ActorId) (wtId : String) (neut : NeutralizationDecision)
    (h : resolveStepNeutralization pol (.fixerRepair st fx) wtId = .ok neut) :
    pol.disableProjectSettings = false := by
  unfold resolveStepNeutralization at h; dsimp only at h
  cases hd : pol.disableProjectSettings with
  | false => rfl
  | true =>
    obtain ⟨err, herr⟩ := decideAgentNeutralization_disable_rejects_unsafe
      { disableProjectSettings := pol.disableProjectSettings
        turnKind := .fixerRepair st fx
        hasIsolatedEmptyCwd := true
        cwdInsideTargetRepo := false
        ancestorHasWorkspaceMarker := false
        detectedAncestorMarkers := []
        usesCheckoutOverlay := false
        isResumedSession := false
        hasNonAllowlistedFlag := false
        targetWorktreeRel := wtId
        allowlistedFlags := [] } hd (.inl ⟨st, fx, rfl⟩)
    rw [herr] at h; cases h

theorem cmds_nil_safe (s' : KernelState) :
    cmdsAgentSafe s' [] ∧ cmdsPublishSafe s' [] ∧ cmdsPushSafe s' [] :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem cmds_singleton_nonAgent_nonPublish_safe (s' : KernelState) (cmd : EffectCommand)
    (h1 : ∀ spec, cmd ≠ .invokeNeutralizedAgent spec)
    (h2 : ∀ rid, isPublishCmdFor rid cmd = false)
    (h3 : ∀ rid w, cmd ≠ .pushWithSafety rid w) :
    cmdsAgentSafe s' [cmd] ∧ cmdsPublishSafe s' [cmd] ∧ cmdsPushSafe s' [cmd] := by
  refine ⟨fun spec hm => ?_, fun rid hm => ?_, fun rid w hm => ?_⟩
  · rcases List.mem_singleton.mp hm with heq; exact absurd heq.symm (h1 spec)
  · simp [h2 rid] at hm
  · rcases List.mem_singleton.mp hm with heq; exact absurd heq.symm (h3 rid w)

theorem validateActorsCompat_subset_actors
    {s : KernelState} {cids : List ChangeId} {a1 a2 : List ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hsub : ∀ a ∈ a1, a ∈ a2)
    (hok : validateActorsCompatibleWithExistingCertifiers s cids a2 extra? = .ok ()) :
    validateActorsCompatibleWithExistingCertifiers s cids a1 extra? = .ok () := by
  have hAuthSub : ∀ rec forElim,
      checkCertifierAgainstActors a2 rec forElim = .ok () →
      checkCertifierAgainstActors a1 rec forElim = .ok () := by
    intro rec forElim h
    unfold checkCertifierAgainstActors at h ⊢
    rw [allExcept_ok_iff] at h ⊢
    exact fun a ha => h a (hsub a ha)
  have hIf : ∀ (c : Bool) rec forElim,
      (if c then checkCertifierAgainstActors a2 rec forElim else .ok ()) = .ok () →
      (if c then checkCertifierAgainstActors a1 rec forElim else .ok ()) = .ok () := by
    intro c rec forElim h; cases c <;> simp at h ⊢; exact hAuthSub rec forElim h
  have hBind : ∀ (x y z w : Except DomainRejection Unit),
      (x = .ok () → z = .ok ()) → (y = .ok () → w = .ok ()) →
      (match x with | Except.error err => Except.error err | Except.ok () => y) = .ok () →
      (match z with | Except.error err => Except.error err | Except.ok () => w) = .ok () := by
    intro x y z w hxz hyw h
    cases x with
    | error _ => cases h
    | ok u => cases u; rw [hxz rfl]; exact hyw h
  have hDefSub : ∀ occHits d,
      checkDefectCertifiersCompatibility occHits a2 d = .ok () →
      checkDefectCertifiersCompatibility occHits a1 d = .ok () := by
    intro occHits d h
    unfold checkDefectCertifiersCompatibility at h ⊢
    refine hBind _ _ _ _ ?_ ?_ h
    · cases d.instanceClosure with
      | none => exact fun x => x
      | some ic => cases ic with
        | fixedBeforeLanding => exact fun x => x
        | scopedShippedException _ app _ _ => exact hIf _ app false
    · cases hoh : occHits d.attributedChanges with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases d.systemicClosure with
        | none => exact fun x => x
        | some sc => cases sc <;> exact hAuthSub _ _
  have hPropSub : ∀ occHits actDefs srcSeen br0 ps,
      checkProposalListCertifiersCompatibility occHits actDefs srcSeen a2 br0 ps = .ok () →
      checkProposalListCertifiersCompatibility occHits actDefs srcSeen a1 br0 ps = .ok () := by
    intro occHits actDefs srcSeen br0 ps h
    unfold checkProposalListCertifiersCompatibility at h ⊢
    rw [allExcept_ok_iff] at h ⊢
    intro p hp
    have hp2 := h p hp
    cases hfd : br0.defects.find? (fun d => d.defectId == p.defectId) with
    | none => simp
    | some d =>
      rw [hfd] at hp2
      simp only at hp2 ⊢
      exact hIf _ _ _ hp2
  have hBrSub : ∀ occHits actDefs srcSeen br0,
      checkBranchRunCertifiersCompatibility occHits actDefs srcSeen a2 br0 = .ok () →
      checkBranchRunCertifiersCompatibility occHits actDefs srcSeen a1 br0 = .ok () := by
    intro occHits actDefs srcSeen br0 h
    unfold checkBranchRunCertifiersCompatibility at h ⊢
    refine hBind _ _ _ _ (hPropSub occHits actDefs srcSeen br0 br0.stagedClosures) ?_ h
    cases br0.phase with
    | awaitingEffect _ tgt =>
      cases tgt with
      | afterVerifyUpstreamCommit _ _ _ cert _ _ _ => exact hIf _ cert true
      | _ => exact fun x => x
    | _ => exact fun x => x
  have hSm1Sub : ∀ occHits allDefs actDefs r,
      checkSM1CertifiersCompatibility occHits allDefs actDefs a2 r = .ok () →
      checkSM1CertifiersCompatibility occHits allDefs actDefs a1 r = .ok () := by
    intro occHits allDefs actDefs r h
    unfold checkSM1CertifiersCompatibility at h ⊢
    refine hBind _ _ _ _ ?_ ?_ h
    · cases r.state with
      | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ => exact fun x => x
      | deferredActive _ cert _ => exact hIf _ cert false
      | eliminatedUpstream _ cert _ => exact hIf _ cert true
      | ownerAcceptedRisk acc _ => exact hIf _ acc false
      | reopenedByOwner priorAcc reop _ => exact hBind _ _ _ _ (hIf _ priorAcc false) (hIf _ reop false)
    · cases r.watermark with
      | none => exact fun x => x
      | some wm => exact hIf _ wm.acknowledgedBy false
  unfold validateActorsCompatibleWithExistingCertifiers at hok ⊢
  dsimp only at hok ⊢
  refine hBind _ _ _ _ (fun h1 => (allExcept_ok_iff _ _).mpr (fun d hd => hDefSub _ d ((allExcept_ok_iff _ _).mp h1 d hd))) ?_ hok
  refine hBind _ _ _ _ (fun h2 => (allExcept_ok_iff _ _).mpr (fun b hb => hBrSub _ _ _ b ((allExcept_ok_iff _ _).mp h2 b hb))) ?_
  refine hBind _ _ _ _ (fun h3 => by cases extra? with | none => rfl | some p => exact hPropSub _ _ _ p.1 p.2 h3) ?_
  exact fun h4 => (allExcept_ok_iff _ _).mpr (fun r hr => hSm1Sub _ _ _ r ((allExcept_ok_iff _ _).mp h4 r hr))

theorem validateActorsCompat_replace_br_staged
    {s : KernelState} {br br' : BranchRunState} {cids : List ChangeId} {actors : List ActorId}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hdef : br'.defects = br.defects)
    (hTerm : br'.phase.isTerminal = br.phase.isTerminal)
    (hPhase : br'.phase = br.phase)
    (hok : validateActorsCompatibleWithExistingCertifiers s cids actors (some (br, br'.stagedClosures)) = .ok ()) :
    validateActorsCompatibleWithExistingCertifiers { s with branchRuns := upsertBranchRun s.branchRuns br' } cids actors none = .ok () := by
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
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · rename_i h2
      split at hok
      · cases hok
      · rename_i h3
        suffices h2' : allExcept
            (checkBranchRunCertifiersCompatibility
              (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
              actors)
            (upsertBranchRun s.branchRuns br') = .ok () by
          rw [h2']; dsimp only; exact hok
        rw [allExcept_ok_iff]
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hNd hbb b).mp hb with rfl | ⟨hbOld, _⟩
        · have hOldBr := (allExcept_ok_iff _ _).mp h2 br hbr
          unfold checkBranchRunCertifiersCompatibility at hOldBr ⊢
          split at hOldBr
          · cases hOldBr
          · have hStg' : checkProposalListCertifiersCompatibility
                (fun occ => occ.changes.toList.any fun cid => cids.contains cid)
                (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (·.defects))
                (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any fun occ => occ.changes.toList.any fun cid => cids.contains cid)
                actors b b.stagedClosures = .ok () := by
              unfold checkProposalListCertifiersCompatibility at h3 ⊢; rw [hdef]; exact h3
            rw [hStg']; dsimp only; rw [hPhase, hdef]; exact hOldBr
        · exact (allExcept_ok_iff _ _).mp h2 b hbOld

theorem elimAuthors_stateOfProposalAcc_eq_orig
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s : List SM1Record}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNdSm1 : (sm1s.map (·.source)).Nodup)
    (hDefShape : defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hSm1SameSeen : ∀ r ∈ sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (src : DefectSource) :
    ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfProposalAcc s br defs sm1s sweptHead)) { s.ledger with sm1 := sm1s } src,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
  let brP : BranchRunState :=
    { br with
      phase := .sweeping .review [] sweptHead
      defects := defs
      stagedClosures := []
      passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
  intro a ha
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
  rcases ha with hActEj | hSeen
  · left
    rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
    rcases hActEj with hAct | hEj
    · left
      obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
      rw [List.mem_filter] at hbF
      obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hdB
      rw [List.mem_filter] at hd1F
      rcases (mem_upsertBranchRun_replace_iff hbr hInvS.branchNamesNodup (br' := brP) rfl b).mp hbF.1 with rfl | ⟨hbOld, _⟩
      · have hMemTri : (d1.defectId, d1.source, d1.attributedChanges) ∈ br.defects.map (fun x => (x.defectId, x.source, x.attributedChanges)) := by
          rw [← hDefShape]; exact List.mem_map.mpr ⟨d1, hd1F.1, rfl⟩
        obtain ⟨d0, hd0In, hTri⟩ := List.mem_map.mp hMemTri
        injection hTri with _ h2; injection h2 with h3 h4
        exact List.mem_flatMap.mpr ⟨br, List.mem_filter.mpr ⟨hbr, by simp [hnt]⟩,
          List.mem_flatMap.mpr ⟨d0, List.mem_filter.mpr ⟨hd0In, by rw [h3]; exact hd1F.2⟩, by rw [h4]; exact ha1⟩⟩
      · exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩,
          List.mem_flatMap.mpr ⟨d1, List.mem_filter.mpr hd1F, ha1⟩⟩
    · exact .inr hEj
  · right
    cases hf1 : sm1s.find? (fun r => r.source == src) with
    | none => rw [hf1] at hSeen; cases hSeen
    | some r1 =>
      rw [hf1] at hSeen
      have hr1In := List.mem_of_find?_eq_some hf1
      have hr1Src : r1.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf1)
      obtain ⟨r0, hr0In, hsr0, hso0, _⟩ := hSm1SameSeen r1 hr1In
      have hf0 : s.ledger.sm1.find? (fun r => r.source == src) = some r0 := by
        rw [← hr1Src, hsr0]; exact find?_eq_some_of_mem_nodup hInvS.sm1SourcesNodup hr0In
      have _ := hNdSm1
      rw [hf0]; dsimp only; rw [← hso0]; exact hSeen

theorem applyImmediateOwnerProposals_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {imms : List PersistedClosureProposal} {ledCur led' : RepoLedger} {brCur br' : BranchRunState}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hLedCur : ledCur = { s.ledger with sm1 := ledCur.sm1 })
    (hBrCur : brCur = { br with defects := brCur.defects, passedWithOverride := hasActiveShippedException brCur.defects || br.ciOverrideRationale.isSome })
    (hInvP : CoreInv ownership (stateOfProposalAcc s br brCur.defects ledCur.sm1 sweptHead))
    (hDefShape : brCur.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hSm1SameSeen : ∀ r ∈ ledCur.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (happ : applyImmediateOwnerProposals s.branchRuns ledCur brCur sweptHead imms = .ok (led', br')) :
    led' = { s.ledger with sm1 := led'.sm1 } ∧
    br' = { br with defects := br'.defects, passedWithOverride := hasActiveShippedException br'.defects || br.ciOverrideRationale.isSome } ∧
    CoreInv ownership (stateOfProposalAcc s br br'.defects led'.sm1 sweptHead) ∧
    sm1PastDeferMono ledCur.sm1 led'.sm1 ∧
    br'.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
    (∀ r ∈ led'.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) := by
  induction imms generalizing ledCur brCur with
  | nil =>
    unfold applyImmediateOwnerProposals at happ
    injection happ with hp; injection hp with h1 h2; subst h1; subst h2
    exact ⟨hLedCur, hBrCur, hInvP, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, hDefShape, hSm1SameSeen⟩
  | cons imm rest ih =>
    unfold applyImmediateOwnerProposals at happ
    cases hev : evaluateSingleProposal (upsertBranchRun s.branchRuns brCur) ledCur brCur sweptHead brCur.defects ledCur.sm1 ledCur.sm1 imm with
    | error _ => rw [hev] at happ; cases happ
    | ok res =>
      rw [hev] at happ; dsimp only at happ
      let sP := stateOfProposalAcc s br brCur.defects ledCur.sm1 sweptHead
      let brP : BranchRunState :=
        { br with
          phase := .sweeping .review [] sweptHead
          defects := brCur.defects
          stagedClosures := []
          passedWithOverride := hasActiveShippedException brCur.defects || br.ciOverrideRationale.isSome }
      have hEvEq : evaluateSingleProposal (upsertBranchRun s.branchRuns brCur) ledCur brCur sweptHead brCur.defects ledCur.sm1 ledCur.sm1 imm =
          evaluateSingleProposal sP.branchRuns sP.ledger brP sweptHead brCur.defects ledCur.sm1 ledCur.sm1 imm := by
        rw [hLedCur]
        exact evaluateSingleProposal_stateOfProposalAcc_eq hbr hInvS.branchNamesNodup hInvS.runIdsNodup brCur
          (by rw [hBrCur]) (by rw [hBrCur]) (by rw [hBrCur]; exact hnt) (by rw [hBrCur]) (by rw [hBrCur]) (by rw [hBrCur]) rfl
      rw [hEvEq] at hev
      have hBrPIn : brP ∈ sP.branchRuns := self_mem_upsertBranchRun s.branchRuns brP
      have hExpSrcSelf : ∀ src (r : SM1Record) a,
          r.source = src →
          (∃ r0 ∈ sP.ledger.sm1, r0.source = src ∧ r.seenOccurrences = r0.seenOccurrences) →
          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src (some r) →
          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src := by
        intro src r a _ ⟨r0, hr0, hsr0, hso0⟩ ha
        unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
        rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
        rcases ha with hAct | hSeen
        · exact .inl hAct
        · right
          have hf0 : sP.ledger.sm1.find? (fun x => x.source == src) = some r0 := by
            rw [← hsr0]; exact find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hr0
          rw [hf0]; dsimp only; rw [← hso0]; exact hSeen
      obtain ⟨hInv1, hMono1, _, hShape1, hSeen1, _, _, _, _, _⟩ :=
        evaluateSingleProposal_preserves (s := sP) (sExp := sP) (br := brP) hInvP hBrPIn rfl
          (coreInv_stateOfProposalAcc_init hInvP hBrPIn rfl) rfl rfl rfl
          (defectsAuthorsForSource_sub_elim hInvP)
          hExpSrcSelf
          hInvP.sm1SourcesNodup (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
          (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
          (fun r hr _ wm hwm => (hInvP.sm1Valid r hr).2.2.2 wm hwm)
          (fun d1 hd1 _ _ _ hsc => .inr ⟨d1, hd1, rfl, rfl, rfl, hsc⟩)
          hev
      have hStateEq : stateOfProposalAcc sP brP res.defects res.sm1s sweptHead =
          stateOfProposalAcc s br res.defects res.sm1s sweptHead := by
        unfold stateOfProposalAcc sP
        congr 1
        exact upsertBranchRun_idem s.branchRuns brP
          { br with
            phase := .sweeping .review [] sweptHead
            defects := res.defects
            stagedClosures := []
            passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome } rfl
      rw [hStateEq] at hInv1
      have hSeen1S : ∀ r ∈ res.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount := by
        intro r hr
        obtain ⟨r1, hr1, hsr1, hso1, hric1⟩ := hSeen1 r hr
        obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen r1 hr1
        exact ⟨r0, hr0, hsr1.trans hsr0, hso1.trans hso0, hric1.trans hric0⟩
      have hLed1 : { ledCur with sm1 := res.sm1s } = { s.ledger with sm1 := res.sm1s } := by rw [hLedCur]
      have hBr1 : { brCur with defects := res.defects, passedWithOverride := hasActiveShippedException res.defects || brCur.ciOverrideRationale.isSome } =
          { br with defects := res.defects, passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome } := by
        rw [hBrCur]
      split at happ
      · cases happ
      · obtain ⟨hL', hB', hI', hM', hSh', hSn'⟩ := ih hLed1 hBr1 hInv1 (hShape1.trans hDefShape) hSeen1S happ
        exact ⟨hL', hB', hI', sm1PastDeferMono_trans hMono1 hM', hSh', hSn'⟩

theorem stepPost_finalize_seq_round
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {br' : BranchRunState} {seqMid nowMs roundMs : Nat} {cmds : List EffectCommand}
    (hSeqLe : seqMid ≤ s.seqNo + 1)
    (hInv : CoreInv ownership { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' })
    (hMono : sm1StepMono s.ledger.sm1 led'.sm1)
    (hAg : cmdsAgentSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPub : cmdsPublishSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPush : cmdsPushSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds) :
    StepPost ownership s
      { ledger := led'
        seqNo := s.seqNo + 1
        lastTimestampMs := nowMs
        branchRuns := upsertBranchRun s.branchRuns
          { br' with roundStartedAtMs := roundMs, lastActivityAtMs := nowMs } } cmds := by
  let sMid : KernelState := { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }
  let brFin : BranchRunState := { br' with roundStartedAtMs := roundMs, lastActivityAtMs := nowMs }
  let sFin : KernelState :=
    { ledger := led', seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
      branchRuns := upsertBranchRun s.branchRuns brFin }
  have hBrMid : br' ∈ sMid.branchRuns := self_mem_upsertBranchRun s.branchRuns br'
  have hUpFin : sFin.branchRuns = upsertBranchRun sMid.branchRuns brFin :=
    (upsertBranchRun_idem s.branchRuns br' brFin rfl).symm
  have hMapBr : ∀ b ∈ sMid.branchRuns, ∃ b' ∈ sFin.branchRuns,
      b'.runId = b.runId ∧ b'.policy = b.policy ∧ b'.defects = b.defects ∧
      b'.custody = b.custody ∧ b'.settledEffects = b.settledEffects := by
    intro b hb
    by_cases hbb : b.branch.branch = br'.branch.branch
    · have heq := mem_eq_of_map_nodup hInv.branchNamesNodup hb hBrMid hbb; subst heq
      exact ⟨brFin, self_mem_upsertBranchRun s.branchRuns brFin, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨b, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [hUpFin]
      exact (mem_upsertBranchRun_replace_iff hBrMid hInv.branchNamesNodup (br' := brFin) rfl b).mpr
        (.inr ⟨hb, fun heq => hbb (congrArg (fun x => x.branch.branch) heq)⟩)
  refine
    { inv := coreInv_finalize_of_br_state_seq_round hSeqLe hInv
      seqEq := rfl
      sm1Mono := hMono
      agentSafe := fun spec hm => by
        obtain ⟨b, hb, hr, hp⟩ := hAg spec hm
        obtain ⟨b', hb', hr', hp', _, _, _⟩ := hMapBr b hb
        exact ⟨b', hb', hr.trans hr'.symm, fun st fx htk => hp' ▸ hp st fx htk⟩
      publishSafe := fun rid hm => by
        obtain ⟨b, hb, hr, hdefs⟩ := hPub rid hm
        obtain ⟨b', hb', hr', _, hd', _, _⟩ := hMapBr b hb
        exact ⟨b', hb', hr'.trans hr, fun d hd => hdefs d (hd' ▸ hd)⟩
      pushSafe := fun rid w hm => by
        obtain ⟨h1, h2, h3⟩ := hPush rid w hm
        refine ⟨h1, h2, fun prRef hpr => ?_⟩
        obtain ⟨ha, b, hb, hr, hc, hs⟩ := h3 prRef hpr
        obtain ⟨b', hb', hr', _, _, hc', hs'⟩ := hMapBr b hb
        exact ⟨ha, b', hb', hr'.trans hr, hc' ▸ hc, hs' ▸ hs⟩ }

theorem stepPost_finalize_seq
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {br' : BranchRunState} {seqMid nowMs : Nat} {cmds : List EffectCommand}
    (hSeqLe : seqMid ≤ s.seqNo + 1)
    (hInv : CoreInv ownership { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' })
    (hMono : sm1StepMono s.ledger.sm1 led'.sm1)
    (hAg : cmdsAgentSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPub : cmdsPublishSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPush : cmdsPushSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds) :
    StepPost ownership s
      { ledger := led'
        seqNo := s.seqNo + 1
        lastTimestampMs := nowMs
        branchRuns := upsertBranchRun s.branchRuns { br' with lastActivityAtMs := nowMs } } cmds := by
  let sMid : KernelState := { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }
  let brFin : BranchRunState := { br' with lastActivityAtMs := nowMs }
  let sFin : KernelState :=
    { ledger := led', seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
      branchRuns := upsertBranchRun s.branchRuns brFin }
  have hBrMid : br' ∈ sMid.branchRuns := self_mem_upsertBranchRun s.branchRuns br'
  have hUpFin : sFin.branchRuns = upsertBranchRun sMid.branchRuns brFin :=
    (upsertBranchRun_idem s.branchRuns br' brFin rfl).symm
  have hMapBr : ∀ b ∈ sMid.branchRuns, ∃ b' ∈ sFin.branchRuns,
      b'.runId = b.runId ∧ b'.policy = b.policy ∧ b'.defects = b.defects ∧
      b'.custody = b.custody ∧ b'.settledEffects = b.settledEffects := by
    intro b hb
    by_cases hbb : b.branch.branch = br'.branch.branch
    · have heq := mem_eq_of_map_nodup hInv.branchNamesNodup hb hBrMid hbb; subst heq
      exact ⟨brFin, self_mem_upsertBranchRun s.branchRuns brFin, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨b, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [hUpFin]
      exact (mem_upsertBranchRun_replace_iff hBrMid hInv.branchNamesNodup (br' := brFin) rfl b).mpr
        (.inr ⟨hb, fun heq => hbb (congrArg (fun x => x.branch.branch) heq)⟩)
  refine
    { inv := coreInv_finalize_of_br_state_seq (cmds := cmds) hSeqLe hInv
      seqEq := rfl
      sm1Mono := hMono
      agentSafe := fun spec hm => by
        obtain ⟨b, hb, hr, hp⟩ := hAg spec hm
        obtain ⟨b', hb', hr', hp', _, _, _⟩ := hMapBr b hb
        exact ⟨b', hb', hr.trans hr'.symm, fun st fx htk => hp' ▸ hp st fx htk⟩
      publishSafe := fun rid hm => by
        obtain ⟨b, hb, hr, hdefs⟩ := hPub rid hm
        obtain ⟨b', hb', hr', _, hd', _, _⟩ := hMapBr b hb
        exact ⟨b', hb', hr'.trans hr, fun d hd => hdefs d (hd' ▸ hd)⟩
      pushSafe := fun rid w hm => by
        obtain ⟨h1, h2, h3⟩ := hPush rid w hm
        refine ⟨h1, h2, fun prRef hpr => ?_⟩
        obtain ⟨ha, b, hb, hr, hc, hs⟩ := h3 prRef hpr
        obtain ⟨b', hb', hr', _, _, hc', hs'⟩ := hMapBr b hb
        exact ⟨ha, b', hb', hr'.trans hr, hc' ▸ hc, hs' ▸ hs⟩ }

theorem stepPost_finalize
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {br' : BranchRunState} {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' })
    (hMono : sm1StepMono s.ledger.sm1 led'.sm1)
    (hAg : cmdsAgentSafe { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPub : cmdsPublishSafe { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPush : cmdsPushSafe { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds) :
    StepPost ownership s
      { ledger := led'
        seqNo := s.seqNo + 1
        lastTimestampMs := nowMs
        branchRuns := upsertBranchRun s.branchRuns { br' with lastActivityAtMs := nowMs } } cmds :=
  stepPost_finalize_seq (seqMid := s.seqNo) (Nat.le_succ s.seqNo) hInv hMono hAg hPub hPush

theorem stepPost_finalize_seq_resetRound
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {br' : BranchRunState} {seqMid nowMs : Nat} {cmds : List EffectCommand}
    (hSeqLe : seqMid ≤ s.seqNo + 1)
    (hInv : CoreInv ownership { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' })
    (hMono : sm1StepMono s.ledger.sm1 led'.sm1)
    (hAg : cmdsAgentSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPub : cmdsPublishSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds)
    (hPush : cmdsPushSafe { s with seqNo := seqMid, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds) :
    StepPost ownership s
      { ledger := led'
        seqNo := s.seqNo + 1
        lastTimestampMs := nowMs
        branchRuns := upsertBranchRun s.branchRuns
          { resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs } } cmds := by
  unfold resetRoundIfWorking
  split
  · exact stepPost_finalize_seq_round (br' := br') (roundMs := nowMs) hSeqLe hInv hMono hAg hPub hPush
  · exact stepPost_finalize_seq hSeqLe hInv hMono hAg hPub hPush

theorem evaluateSingleProposal_upsert_self_eq
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEq : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    evaluateSingleProposal runs ledger br sweptHead defs sm1s expSm1s prop =
    evaluateSingleProposal (upsertBranchRun runs br) ledger br sweptHead defs sm1s expSm1s prop := by
  have hOthEq : (runs.filter fun b => !b.phase.isTerminal && b.runId != br.runId) =
      ((upsertBranchRun runs br).filter fun b => !b.phase.isTerminal && b.runId != br.runId) := by
    rw [upsertBranchRun_replace_map hbr0 hbb, List.filter_map]
    have hF : runs.filter ((fun b => !b.phase.isTerminal && b.runId != br.runId) ∘
          fun b => if b.branch.branch == br0.branch.branch then br else b) =
        runs.filter fun b => !b.phase.isTerminal && b.runId != br.runId := by
      apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
      by_cases h : (b.branch.branch == br0.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd hb hbr0 (beq_iff_eq.mp h); subst heq
        simp [hrid]
      · simp [h]
    rw [hF]
    conv => lhs; rw [← List.map_id (runs.filter fun b => !b.phase.isTerminal && b.runId != br.runId)]
    apply List.map_congr_left; intro b hb
    by_cases h : (b.branch.branch == br0.branch.branch) = true
    · exfalso
      have heq := mem_eq_of_map_nodup hNd (List.mem_filter.mp hb).1 hbr0 (beq_iff_eq.mp h); subst heq
      have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2
      simp [bne, hrid] at h12
    · simp [h]
  have hElimEq : ∀ src,
      activeAuthorsForSourceAcrossRuns runs ledger br defs src =
      activeAuthorsForSourceAcrossRuns (upsertBranchRun runs br) ledger br defs src := by
    intro src; unfold activeAuthorsForSourceAcrossRuns; dsimp only; rw [hOthEq]
  have hDefListEq : ∀ (src : DefectSource) (pred : ChangeDefect → Bool)
      (_hPred : ∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2),
      (br.defects.filter fun d => d.source == src && pred d).flatMap
        (fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
      (br0.defects.filter fun d => d.source == src && pred d).flatMap
        (fun d => lookupLedgerAuthors ledger d.attributedChanges (br0.changes ++ br0.ejectedChanges)) := by
    intro src pred hPred
    have hgo : ∀ (xs ys : List ChangeDefect),
        xs.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
          ys.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) →
        (xs.filter fun d => d.source == src && pred d).flatMap
          (fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
        (ys.filter fun d => d.source == src && pred d).flatMap
          (fun d => lookupLedgerAuthors ledger d.attributedChanges (br0.changes ++ br0.ejectedChanges)) := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
      | cons x xt ih =>
        intro ys h; cases ys with
        | nil => cases h
        | cons y yt =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hs, ha, hsc⟩, hrest⟩ := h
          simp only [List.filter_cons, hs, hPred x y hsc]
          split
          · rw [List.flatMap_cons, List.flatMap_cons, ha, hAuthEq, ih yt hrest]
          · exact ih yt hrest
    exact hgo br.defects br0.defects hDefEq
  have hDefRunsEq : ∀ src (pred : ChangeDefect → Bool)
      (_hPred : ∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2),
      defectsAuthorsForSourceInRuns runs ledger src pred =
      defectsAuthorsForSourceInRuns (upsertBranchRun runs br) ledger src pred := by
    intro src pred hPred
    unfold defectsAuthorsForSourceInRuns; dsimp only
    rw [upsertBranchRun_replace_map hbr0 hbb, List.flatMap_map]
    have hFm : runs.flatMap (fun b => (b.defects.filter fun d => d.source == src && pred d).flatMap
          fun d => lookupLedgerAuthors ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) =
        runs.flatMap (fun b => ((if b.branch.branch == br0.branch.branch then br else b).defects.filter fun d => d.source == src && pred d).flatMap
          fun d => lookupLedgerAuthors ledger d.attributedChanges
            ((if b.branch.branch == br0.branch.branch then br else b).changes ++
             (if b.branch.branch == br0.branch.branch then br else b).ejectedChanges)) := by
      apply list_flatMap_congr; intro b hb
      by_cases h : (b.branch.branch == br0.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd hb hbr0 (beq_iff_eq.mp h); subst heq
        simp only [h, ↓reduceIte]
        exact (hDefListEq src pred hPred).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  have hSrcWideEq : ∀ src sm,
      sourceWideAuthorsInRuns runs ledger src sm =
      sourceWideAuthorsInRuns (upsertBranchRun runs br) ledger src sm := by
    intro src sm
    unfold sourceWideAuthorsInRuns; dsimp only
    rw [upsertBranchRun_replace_map hbr0 hbb, List.filter_map, List.flatMap_map]
    have hF : runs.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br0.branch.branch then br else b) =
        runs.filter fun b => !b.phase.isTerminal := by
      apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
      by_cases h : (b.branch.branch == br0.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd hb hbr0 (beq_iff_eq.mp h); subst heq
        simp [hTerm]
      · simp [h]
    rw [hF]
    have hFm : (runs.filter fun b => !b.phase.isTerminal).flatMap
          (fun b => (b.defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) =
        (runs.filter fun b => !b.phase.isTerminal).flatMap
          (fun b => ((if b.branch.branch == br0.branch.branch then br else b).defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors ledger d.attributedChanges
              ((if b.branch.branch == br0.branch.branch then br else b).changes ++
               (if b.branch.branch == br0.branch.branch then br else b).ejectedChanges)) := by
      apply list_flatMap_congr; intro b hb
      by_cases h : (b.branch.branch == br0.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd (List.mem_filter.mp hb).1 hbr0 (beq_iff_eq.mp h); subst heq
        simp only [h, ↓reduceIte]
        have hEqTrue := hDefListEq src (fun _ => true) (fun _ _ _ => rfl)
        simpa [Bool.and_true] using hEqTrue.symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  unfold evaluateSingleProposal
  cases defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rfl
  | some d =>
    dsimp only
    rw [hElimEq d.source]
    have hSysEq : ∀ sm instCl,
        evalSystemicProposal runs ledger br sweptHead d sm
          (activeAuthorsForOccurrence ledger br d.attributedChanges)
          (activeAuthorsForSourceAcrossRuns (upsertBranchRun runs br) ledger br defs d.source)
          sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) instCl =
        evalSystemicProposal (upsertBranchRun runs br) ledger br sweptHead d sm
          (activeAuthorsForOccurrence ledger br d.attributedChanges)
          (activeAuthorsForSourceAcrossRuns (upsertBranchRun runs br) ledger br defs d.source)
          sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) instCl := by
      intro sm instCl; unfold evalSystemicProposal
      split
      · rfl
      · cases prop.systemicAction with
        | keepStanding | proposeDeferredWithinBounds _ | proposeEliminatedUpstream _ _ => rfl
        | requestOwnerAcceptedRisk _ =>
          dsimp only
          split
          · cases validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true
                (activeAuthorsForOccurrence ledger br d.attributedChanges) false with
            | error _ => rfl
            | ok u2 =>
              cases u2; dsimp only
              unfold validateOwnerAcceptedRiskCrossBranch; dsimp only
              rw [hSrcWideEq, hDefRunsEq d.source _ (fun d1 d2 hsc => by simp [hsc])]
          · rfl
    have hTail : ∀ (reqO bElim : Bool) (cAuth : List ActorId),
        (match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cAuth bElim with
          | Except.error err => Except.error err
          | Except.ok () =>
            match findSM1? sm1s d.source with
            | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
            | some sm =>
              match evalInstanceProposal ledger sweptHead d
                  (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
                  (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
              | Except.error err => Except.error err
              | Except.ok instRes =>
                match evalSystemicProposal runs ledger br sweptHead d sm
                    (activeAuthorsForOccurrence ledger br d.attributedChanges)
                    (activeAuthorsForSourceAcrossRuns (upsertBranchRun runs br) ledger br defs d.source)
                    sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) instRes.instClosure? with
                | Except.error err => Except.error err
                | Except.ok sysRes =>
                  let updatedDef :=
                    { d with
                      instanceClosure := instRes.instClosure?.orElse (fun _ => d.instanceClosure)
                      systemicClosure := sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) }
                  let defects' := defs.map fun (x : ChangeDefect) => if x.defectId == d.defectId then updatedDef else x
                  let isImmediateOwnerOnly :=
                    (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) &&
                    !instRes.needsRepair &&
                    instRes.parkReasons.isEmpty &&
                    sysRes.parkReasons.isEmpty &&
                    sysRes.unverifiedCommit?.isNone &&
                    instRes.instClosure?.isSome &&
                    sysRes.sysClosure?.isSome &&
                    (match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) &&
                    (match prop.systemicAction with | .requestOwnerAcceptedRisk _ | .keepStanding => true | _ => false)
                  Except.ok
                    ({ defects := defects'
                       sm1s := sysRes.sm1s
                       expirySm1s := sysRes.expirySm1s
                       parkReasons := instRes.parkReasons ++ sysRes.parkReasons
                       needsRepairCommit := instRes.needsRepair
                       unverifiedCommit? := sysRes.unverifiedCommit?
                       isNonOwner := !(prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive)
                       isImmediateOwnerOnly := isImmediateOwnerOnly } : ProposalEvalOutcome)) =
        (match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cAuth bElim with
          | Except.error err => Except.error err
          | Except.ok () =>
            match findSM1? sm1s d.source with
            | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
            | some sm =>
              match evalInstanceProposal ledger sweptHead d
                  (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
                  (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
              | Except.error err => Except.error err
              | Except.ok instRes =>
                match evalSystemicProposal (upsertBranchRun runs br) ledger br sweptHead d sm
                    (activeAuthorsForOccurrence ledger br d.attributedChanges)
                    (activeAuthorsForSourceAcrossRuns (upsertBranchRun runs br) ledger br defs d.source)
                    sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) instRes.instClosure? with
                | Except.error err => Except.error err
                | Except.ok sysRes =>
                  let updatedDef :=
                    { d with
                      instanceClosure := instRes.instClosure?.orElse (fun _ => d.instanceClosure)
                      systemicClosure := sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) }
                  let defects' := defs.map fun (x : ChangeDefect) => if x.defectId == d.defectId then updatedDef else x
                  let isImmediateOwnerOnly :=
                    (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) &&
                    !instRes.needsRepair &&
                    instRes.parkReasons.isEmpty &&
                    sysRes.parkReasons.isEmpty &&
                    sysRes.unverifiedCommit?.isNone &&
                    instRes.instClosure?.isSome &&
                    sysRes.sysClosure?.isSome &&
                    (match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) &&
                    (match prop.systemicAction with | .requestOwnerAcceptedRisk _ | .keepStanding => true | _ => false)
                  Except.ok
                    ({ defects := defects'
                       sm1s := sysRes.sm1s
                       expirySm1s := sysRes.expirySm1s
                       parkReasons := instRes.parkReasons ++ sysRes.parkReasons
                       needsRepairCommit := instRes.needsRepair
                       unverifiedCommit? := sysRes.unverifiedCommit?
                       isNonOwner := !(prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive)
                       isImmediateOwnerOnly := isImmediateOwnerOnly } : ProposalEvalOutcome)) := by
      intro reqO bElim cAuth
      cases validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cAuth bElim with
      | error _ => rfl
      | ok u =>
        cases u; dsimp only
        cases findSM1? sm1s d.source with
        | none => rfl
        | some sm =>
          dsimp only
          cases evalInstanceProposal ledger sweptHead d
              (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
              (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
          | error _ => rfl
          | ok instRes =>
            dsimp only; rw [hSysEq sm instRes.instClosure?]
    exact hTail _ _ _

theorem foldStagedProposals_upsert_self_eq
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState} {sweptHead : CommitSha}
    {allowStale : Bool} {newPropIds : List DefectId} {acc : StagedFoldAcc} {ps : List PersistedClosureProposal}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEq : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    foldStagedProposals runs ledger br sweptHead allowStale newPropIds acc ps =
    foldStagedProposals (upsertBranchRun runs br) ledger br sweptHead allowStale newPropIds acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    unfold foldStagedProposals
    rw [evaluateSingleProposal_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq]
    cases evaluateSingleProposal (upsertBranchRun runs br) ledger br sweptHead acc.defs acc.sm1s acc.expSm1s p with
    | ok res =>
      dsimp only
      have hAuthEqImm : ∀ occ, lookupLedgerAuthors { ledger with sm1 := acc.immediateSm1s } occ (br.changes ++ br.ejectedChanges) =
          lookupLedgerAuthors { ledger with sm1 := acc.immediateSm1s } occ (br0.changes ++ br0.ejectedChanges) := hAuthEq
      have hImmEq := evaluateSingleProposal_upsert_self_eq (ledger := { ledger with sm1 := acc.immediateSm1s })
        (defs := acc.defs) (sm1s := acc.immediateSm1s) (expSm1s := acc.immediateSm1s) (prop := p) (sweptHead := sweptHead)
        hbr0 hNd hbb hrid hTerm hDefEq hAuthEqImm
      rw [hImmEq]
      exact ih
    | error e =>
      dsimp only
      split
      · cases stagedEvalStaleReason? e with
        | none => rfl
        | some _ => exact ih
      · rfl

theorem commitStagedClosures_upsert_self_eq
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState} {sweptHead : CommitSha}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEq : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    commitStagedClosures runs ledger br sweptHead =
    commitStagedClosures (upsertBranchRun runs br) ledger br sweptHead := by
  unfold commitStagedClosures
  split
  · rfl
  · dsimp only; rw [foldStagedProposals_upsert_self_eq hbr0 hNd hbb hrid hTerm hDefEq hAuthEq]

theorem ingestConfirmedDefects_openIds_nil_spec
    {s : KernelState} {ledger : RepoLedger} {br : BranchRunState}
    {detectedAtHead : CommitSha} {findings : List ConfirmedDefectFinding}
    {sIng : KernelState} {br1 : BranchRunState}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hDefNd : (br.defects.map (·.defectId)).Nodup)
    (hing : ingestConfirmedDefects s ledger br detectedAtHead findings = .ok (sIng, br1, [])) :
    br1.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
    ∀ b0 ∈ sIng.branchRuns, b0.branch.branch = br.branch.branch →
      b0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
        br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
      b0.changes = br.changes ∧ b0.ejectedChanges = br.ejectedChanges := by
  have hLoop : ∀ (thresh : Nat) (hT : thresh ≥ 2) (fs : List ConfirmedDefectFinding) (acc acc' : IngestAcc),
      (acc.defects.map (·.defectId)).Nodup →
      acc'.openIds = [] →
      ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hT acc fs = .ok acc' →
      acc.openIds = [] ∧
      acc'.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
        acc.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
      (∀ b0 ∈ acc'.sibRuns, b0.branch.branch = br.branch.branch →
        ∃ b1 ∈ acc.sibRuns, b1.branch.branch = br.branch.branch ∧
          b0.defects = b1.defects ∧ b0.changes = b1.changes ∧ b0.ejectedChanges = b1.ejectedChanges) := by
    intro thresh hT fs
    induction fs with
    | nil =>
      intro acc acc' _ hNil hL
      unfold ingestConfirmedDefectsLoop at hL; injection hL with heq; subst heq
      exact ⟨hNil, rfl, fun b0 hb0 hbb => ⟨b0, hb0, hbb, rfl, rfl, rfl⟩⟩
    | cons f rest ih =>
      intro acc acc' hAccNd hNil hL
      unfold ingestConfirmedDefectsLoop at hL
      cases hs1 : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hT acc f with
      | error _ => rw [hs1] at hL; cases hL
      | ok acc1 =>
        rw [hs1] at hL
        unfold ingestSingleConfirmedDefect at hs1
        dsimp only at hs1
        split at hs1
        · cases hs1
        · split at hs1
          · cases hs1
          · split at hs1
            · cases hs1
            · split at hs1
              · cases hs1
              · cases hfd : acc.defects.find? (fun d => defectMatchesFinding d f) with
                | none =>
                  rw [hfd] at hs1; dsimp only at hs1
                  split at hs1
                  · cases hs1
                  · injection hs1 with heq; subst heq
                    have hGrow : ∀ (fs0 : List ConfirmedDefectFinding) (a0 a1 : IngestAcc),
                        a0.openIds ≠ [] → ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hT a0 fs0 = .ok a1 →
                        a1.openIds ≠ [] := by
                      intro fs0
                      induction fs0 with
                      | nil => intro a0 a1 hne h; unfold ingestConfirmedDefectsLoop at h; injection h with e; subst e; exact hne
                      | cons f0 r0 ihr =>
                        intro a0 a1 hne h; unfold ingestConfirmedDefectsLoop at h
                        cases hs0 : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hT a0 f0 with
                        | error _ => rw [hs0] at h; cases h
                        | ok aMid =>
                          rw [hs0] at h
                          have hNeMid : aMid.openIds ≠ [] := by
                            unfold ingestSingleConfirmedDefect at hs0
                            dsimp only at hs0
                            split at hs0
                            · cases hs0
                            · split at hs0
                              · cases hs0
                              · split at hs0
                                · cases hs0
                                · split at hs0
                                  · cases hs0
                                  · cases hfd0 : a0.defects.find? (fun d => defectMatchesFinding d f0) with
                                    | none =>
                                      rw [hfd0] at hs0; dsimp only at hs0
                                      split at hs0
                                      · cases hs0
                                      · injection hs0 with e; subst e; simp
                                    | some _ =>
                                      rw [hfd0] at hs0; dsimp only at hs0
                                      split at hs0
                                      · injection hs0 with e; subst e; simp
                                      · injection hs0 with e; subst e; exact hne
                          exact ihr aMid a1 hNeMid h
                    exact absurd hNil (hGrow rest _ acc' (by simp) hL)
                | some existing =>
                  rw [hfd] at hs1; dsimp only at hs1
                  split at hs1
                  · injection hs1 with heq; subst heq
                    have hGrow : ∀ (fs0 : List ConfirmedDefectFinding) (a0 a1 : IngestAcc),
                        a0.openIds ≠ [] → ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hT a0 fs0 = .ok a1 →
                        a1.openIds ≠ [] := by
                      intro fs0
                      induction fs0 with
                      | nil => intro a0 a1 hne h; unfold ingestConfirmedDefectsLoop at h; injection h with e; subst e; exact hne
                      | cons f0 r0 ihr =>
                        intro a0 a1 hne h; unfold ingestConfirmedDefectsLoop at h
                        cases hs0 : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hT a0 f0 with
                        | error _ => rw [hs0] at h; cases h
                        | ok aMid =>
                          rw [hs0] at h
                          have hNeMid : aMid.openIds ≠ [] := by
                            unfold ingestSingleConfirmedDefect at hs0
                            dsimp only at hs0
                            split at hs0
                            · cases hs0
                            · split at hs0
                              · cases hs0
                              · split at hs0
                                · cases hs0
                                · split at hs0
                                  · cases hs0
                                  · cases hfd0 : a0.defects.find? (fun d => defectMatchesFinding d f0) with
                                    | none =>
                                      rw [hfd0] at hs0; dsimp only at hs0
                                      split at hs0
                                      · cases hs0
                                      · injection hs0 with e; subst e; simp
                                    | some _ =>
                                      rw [hfd0] at hs0; dsimp only at hs0
                                      split at hs0
                                      · injection hs0 with e; subst e; simp
                                      · injection hs0 with e; subst e; exact hne
                          exact ihr aMid a1 hNeMid h
                    exact absurd hNil (hGrow rest _ acc' (by simp) hL)
                  · injection hs1 with heq; subst heq
                    have hExIn := List.mem_of_find?_eq_some hfd
                    have hIdsEq : (acc.defects.map fun x => if x.defectId == existing.defectId then { existing with detectedAtHead := detectedAtHead } else x).map (·.defectId) =
                        acc.defects.map (·.defectId) := by
                      rw [List.map_map]
                      apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                      by_cases h : (x.defectId == existing.defectId) = true
                      · have heq := mem_eq_of_map_nodup hAccNd hx hExIn (beq_iff_eq.mp h); subst heq; simp
                      · simp [h]
                    obtain ⟨h1Nil, h1Def, h1Sib⟩ := ih _ acc' (hIdsEq ▸ hAccNd) hNil hL
                    refine ⟨h1Nil, ?_, ?_⟩
                    · rw [h1Def, List.map_map]
                      apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                      by_cases h : (x.defectId == existing.defectId) = true
                      · have heq := mem_eq_of_map_nodup hAccNd hx hExIn (beq_iff_eq.mp h); subst heq; simp
                      · simp [h]
                    · intro b0 hb0 hbb
                      obtain ⟨bMid, hbMid, hbbM, hdM, hcM, heM⟩ := h1Sib b0 hb0 hbb
                      obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hbMid
                      have hPrune := pruneSingleSib_fields (sib := b1) (curRunId := br.runId) (src := f.source) (fAuthors := activeAuthorsForOccurrence ledger br f.attributedChanges)
                      exact ⟨b1, hb1, by rw [← congrArg (·.branch) hPrune.1]; exact hbbM,
                        hdM.trans hPrune.2.2.2.2.2.2.2.1, hcM.trans hPrune.2.2.2.2.1, heM.trans hPrune.2.2.2.2.2.1⟩
  unfold ingestConfirmedDefects at hing
  dsimp only at hing
  split at hing
  · cases hing
  · rename_i res hLoopOk
    injection hing with hp; injection hp with h1 h2; injection h2 with h3 h4
    subst h1; subst h3
    have hResNil : res.openIds = [] := by
      cases hL : res.openIds with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ res.openIds.eraseDups := (mem_eraseDups_iff _ _).mpr (by rw [hL]; exact List.mem_cons_self)
        rw [h4] at hx; cases hx
    obtain ⟨_, hDefM, hSibM⟩ := hLoop _ _ findings _ res hDefNd hResNil hLoopOk
    refine ⟨hDefM, fun b0 hb0 hbb => ?_⟩
    obtain ⟨b1, hb1, hbb1, hd1, hc1, he1⟩ := hSibM b0 hb0 hbb
    have hEqBr := mem_eq_of_map_nodup hNd hb1 hbr hbb1; subst hEqBr
    exact ⟨by rw [hd1], hc1, he1⟩

theorem enterFirstPrinciplesRCA_preserves
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {openIds : NonEmptyList DefectId} {pendingRecheck : List CheckStep} {headSha : CommitSha}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hRwf : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true)
    (hEn : enterFirstPrinciplesRCA br openIds pendingRecheck headSha nowMs = .ok (br', cmds)) :
    CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns br' } ∧
    cmdsAgentSafe { s with branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  unfold enterFirstPrinciplesRCA at hEn
  cases hpol : br.policy with
  | none => rw [hpol] at hEn; cases hEn
  | some pol =>
    rw [hpol] at hEn; dsimp only at hEn
    cases hwt : requireActiveWorktreeId br with
    | error _ => rw [hwt] at hEn; cases hEn
    | ok wtId =>
      rw [hwt] at hEn; dsimp only at hEn
      cases hneut : resolveStepNeutralization pol .readOnlyRca wtId with
      | error _ => rw [hneut] at hEn; cases hEn
      | ok neut =>
        rw [hneut] at hEn; injection hEn with hp; injection hp with h1 h2; subst h1; subst h2
        have hBrVal := hInv.branchRunsValid br hbr
        let brNew : BranchRunState :=
          { br with
            phase := .firstPrinciplesRCA openIds (normalizeCheckSteps pendingRecheck) headSha
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } := by
          apply coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        rw [← hpol]
        refine ⟨hCore, ?_, ?_, ?_⟩
        · intro spec hm
          simp only [List.mem_singleton, EffectCommand.invokeNeutralizedAgent.injEq] at hm
          subst hm
          exact ⟨brNew, self_mem_upsertBranchRun _ _, rfl, fun _ _ h => by cases h⟩
        · intro rid hm; simp [isPublishCmdFor] at hm
        · intro rid w hm; simp at hm

theorem emitRepairCommitEffect_preserves
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {repairStep : CheckStep}
    {fixerActor : ActorId} {baseHead : CommitSha} {nextRecheck : List CheckStep}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : nextRecheck.contains .verify = true → nextRecheck.contains .lint = true)
    (hCompat : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] none = .ok ())
    (hEm : emitRepairCommitEffect s.ledger nextSeq br repairStep fixerActor baseHead nextRecheck nowMs = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    led'.sm1 = s.ledger.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  unfold emitRepairCommitEffect at hEm
  cases hpol : br.policy with
  | none => rw [hpol] at hEm; cases hEm
  | some pol =>
    rw [hpol] at hEm; dsimp only at hEm
    cases hwt : requireCleanPipelineCustody br with
    | error _ => rw [hwt] at hEm; cases hEm
    | ok wtId =>
      rw [hwt] at hEm; dsimp only at hEm
      have hInvFix : CoreInv ownership
          { s with
            ledger := (recordFixerOnRun s.ledger br fixerActor).1
            branchRuns := upsertBranchRun s.branchRuns (recordFixerOnRun s.ledger br fixerActor).2 } :=
        coreInv_of_recordFixerOnRun hInv hbr hCompat
      let led1 := (recordFixerOnRun s.ledger br fixerActor).1
      let br1 := (recordFixerOnRun s.ledger br fixerActor).2
      let s1 : KernelState := { s with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 }
      have hBr1In : br1 ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br1
      have hSpec := recordFixerOnChanges_spec (ledger := s.ledger) (fixer := fixerActor) (cs := br.changes) hInv.changeAuthorKeysNodup
      have hSm1Eq : led1.sm1 = s.ledger.sm1 := hSpec.2.2.1
      have hBr1Fields : br1.branch = br.branch ∧ br1.runId = br.runId ∧ br1.policy = br.policy ∧ br1.phase = br.phase := by
        unfold br1 recordFixerOnRun; exact ⟨rfl, rfl, rfl, rfl⟩
      cases hneut : resolveStepNeutralization pol (.fixerRepair repairStep fixerActor) wtId with
      | error _ => rw [hneut] at hEm; cases hEm
      | ok neut =>
        rw [hneut] at hEm; injection hEm with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        have hDisF : pol.disableProjectSettings = false := resolveStepNeutralization_fixer_policy pol repairStep fixerActor _ neut hneut
        have hBr1Val := hInvFix.branchRunsValid br1 hBr1In
        let pend := mkPendingEffectAtSeq led1.repo br1.runId nextSeq .repairCommit
          (.invokeNeutralizedAgent ⟨br1.runId, .fixerRepair repairStep fixerActor, neut, baseHead, changeIntentsOf br1, false⟩)
        let brWait : BranchRunState :=
          { br1 with
            phase := .awaitingEffect pend (.afterRepairCommit baseHead (normalizeCheckSteps nextRecheck) fixerActor)
            reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs, lastActivityAtMs := nowMs }
        have hCore1 : CoreInv ownership { s1 with seqNo := nextSeq, branchRuns := upsertBranchRun s1.branchRuns brWait } := by
          apply coreInv_of_meta_update_seq hInvFix hBr1In (br' := brWait) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hBr1Fields.2.2.2 ▸ hnt)
            hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun hne => ⟨rfl, (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
            hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hp' _; subst hp'
              refine ⟨(fun spec hcmd => ?_), (fun rid hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                (fun rid w hcmd => by dsimp only [pend, mkPendingEffectAtSeq] at hcmd; cases hcmd)⟩
              dsimp only [pend, mkPendingEffectAtSeq] at hcmd
              injection hcmd with hsp; subst hsp
              exact ⟨rfl, fun _ _ _ => ⟨pol, hBr1Fields.2.2.1.trans hpol, hDisF⟩⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf nextRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInvFix.settledSeqLe br1 hBr1In k hk) (Nat.le_of_lt hNextSeq))
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInvFix.settledSeqLe br1 hBr1In) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
              simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brWait])
            (hInvFix.custodyValid br1 hBr1In)
        have hUp : upsertBranchRun s1.branchRuns brWait = upsertBranchRun s.branchRuns brWait :=
          upsertBranchRun_idem s.branchRuns br1 brWait rfl
        dsimp only [s1] at hCore1; rw [hUp] at hCore1
        refine ⟨hCore1, hSm1Eq, ?_, ?_, ?_⟩
        · intro spec hm
          simp only [List.mem_singleton, mkPendingEffectAtSeq, EffectCommand.invokeNeutralizedAgent.injEq] at hm
          subst hm
          exact ⟨brWait, self_mem_upsertBranchRun _ _, rfl, fun _ _ _ => ⟨pol, hBr1Fields.2.2.1.trans hpol, hDisF⟩⟩
        · intro rid hm; simp [mkPendingEffectAtSeq, isPublishCmdFor] at hm
        · intro rid w hm; simp [mkPendingEffectAtSeq] at hm

theorem enterSweepStep_preserves_self
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {pendingRecheck : List CheckStep}
    {headSha : CommitSha} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true)
    (hEnt : enterSweepStep s.branchRuns s.ledger nextSeq br pendingRecheck headSha nowMs = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    br'.branch.branch = br.branch.branch ∧
    sm1StepMono s.ledger.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  unfold enterSweepStep at hEnt
  dsimp only at hEnt
  have hBrVal := hInv.branchRunsValid br hbr
  cases hNext : nextSweepStep? (normalizeCheckSteps pendingRecheck) with
  | some nextSt =>
    rw [hNext] at hEnt
    cases hSt : nextSt with
    | rebase =>
      rw [hSt] at hEnt; dsimp only at hEnt
      cases hpol : br.policy with
      | none => rw [hpol] at hEnt; cases hEnt
      | some pol =>
        rw [hpol] at hEnt; injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .sweepRebase
          (.runTrustedCommand br.runId .rebase (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge"))
        let brNew : BranchRunState :=
          { br with
            phase := .awaitingEffect pend (.afterRebase headSha (normalizeCheckSteps pendingRecheck))
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } := by
          apply coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
            (fun p tgt hph => by injection hph with hp' ht'; subst hp'; subst ht'; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hp' _; subst hp'
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
              simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brNew])
            (hInv.custodyValid br hbr)
        rw [← hpol]
        refine ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, ?_⟩
        exact cmds_singleton_nonAgent_nonPublish_safe _ _ (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
    | review | document | verify | lint =>
      rw [hSt] at hEnt; dsimp only at hEnt
      cases hCmd : checkStepCommands br nextSt headSha with
      | error _ => rw [hSt] at hCmd; rw [hCmd] at hEnt; cases hEnt
      | ok cmds0 =>
        rw [hSt] at hCmd hNext; rw [hCmd] at hEnt
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        obtain ⟨hAg0, hPub0, hPush0⟩ := checkStepCommands_safe br _ headSha cmds0 hCmd
        let brNew : BranchRunState :=
          { br with
            phase := .sweeping nextSt (normalizeCheckSteps pendingRecheck) headSha
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } := by
          apply coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf pendingRecheck hRwf,
             (fun rem h hEq => by dsimp only [brNew] at hEq; rw [hSt] at hEq; cases hEq <;> exact nextSweepStep?_lint_no_verify pendingRecheck hNext),
             (fun rem h hEq => by dsimp only [brNew] at hEq; rw [hSt] at hEq; cases hEq <;> exact nextSweepStep?_verify_has_verify pendingRecheck hNext)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        rw [← hSt]
        refine ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, ?_, ?_, ?_⟩
        · intro spec hm
          obtain ⟨hr, hnf⟩ := hAg0 spec hm
          exact ⟨brNew, self_mem_upsertBranchRun _ _, hr, fun st fx htk => absurd htk (hnf st fx)⟩
        · intro rid hm; rw [hPub0 rid] at hm; cases hm
        · intro rid w hm; exact absurd hm (hPush0 rid w)
  | none =>
    rw [hNext] at hEnt; dsimp only at hEnt
    cases hCom : commitStagedClosures s.branchRuns s.ledger br headSha with
    | error _ => rw [hCom] at hEnt; cases hEnt
    | ok out =>
      rw [hCom] at hEnt
      have hComSpec := commitStagedClosures_preserves hInv hbr hnt hCom
      cases out with
      | needsRepair rs =>
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let brNew : BranchRunState :=
          { br with
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore)
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } := by
          apply coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
      | needsVerifyUpstream src forms landedSha certRec churnAck =>
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .verifyUpstreamCommit
          (.verifyUpstreamCommit br.runId s.ledger.repo src landedSha headSha)
        let brNew : BranchRunState :=
          { br with
            phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha [])
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } := by
          apply coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨rfl, rfl, fun src' forms' ls' cert' ca' hs' rem' ht => ?_⟩
              injection ht with e1 _ _ e4 e5 _ _; subst e1; subst e4; subst e5; exact hComSpec.2.2)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hp' _; subst hp'
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextSeq, ?_, rfl, ?_⟩
              · simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brNew, hComSpec.1]
              · intro src' _ _ _ _ _ _ ht; injection ht with e1 _ _ _ _ _ _; subst e1
                exact ⟨hComSpec.1, hComSpec.2.1⟩)
            (hInv.custodyValid br hbr)
        refine ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, ?_⟩
        exact cmds_singleton_nonAgent_nonPublish_safe _ _ (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
      | committed ledC brC stagedPrs =>
        obtain ⟨hLedC, hBrC, hInvP, hMonoC, _⟩ := hComSpec
        dsimp only at hEnt
        cases hUnr : NonEmptyList.ofList? (stagedPrs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups with
        | some rs =>
          rw [hUnr] at hEnt; injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
          subst h1; subst h3; subst h4
          let brPh : BranchRunState :=
            { br with
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
              defects := brC.defects
              stagedClosures := []
              passedWithOverride := hasActiveShippedException brC.defects || br.ciOverrideRationale.isSome }
          have hCorePh : CoreInv ownership
              { s with
                ledger := { s.ledger with sm1 := ledC.sm1 }
                branchRuns := upsertBranchRun s.branchRuns brPh } :=
            coreInv_of_stateOfProposalAcc_with_phase hInvP hbr rfl
              (fun _ _ h => by cases h) (fun h => absurd rfl h) (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun _ _ h => by cases h)
          let brOut : BranchRunState :=
            { brC with
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hBrMidEq : brOut = { brPh with stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
            dsimp only [brOut, brPh]; rw [hBrC]
          let sPh : KernelState := { s with ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh }
          have hCorePh' : CoreInv ownership sPh := by
            have : sPh = { s with ledger := { s.ledger with sm1 := ledC.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
              dsimp only [sPh]; rw [hLedC]
            rw [this]; exact hCorePh
          have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun s.branchRuns brPh
          have hPhVal := hCorePh'.branchRunsValid brPh hBrPhIn
          have hCoreFin : CoreInv ownership { sPh with seqNo := nextSeq, branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
            coreInv_of_meta_update_seq hCorePh' hBrPhIn (br' := brOut) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
              (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq])
              (fun _ => rfl) (by rw [hBrMidEq]; exact hPhVal.2.2.1) (by rw [hBrMidEq]; exact hPhVal.2.2.2.2.2.1)
              (fun _ _ h => by cases h) (by rw [hBrMidEq]; intro h; exact absurd rfl h)
              (by rw [hBrMidEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun k hk => by rw [hBrMidEq] at hk; exact Nat.le_trans (hCorePh'.settledSeqLe brPh hBrPhIn k hk) (Nat.le_of_lt hNextSeq))
              (fun _ _ h => by cases h)
              (by rw [hBrMidEq]; exact hCorePh'.custodyValid brPh hBrPhIn)
          dsimp only [sPh] at hCoreFin
          rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrMidEq])] at hCoreFin
          exact ⟨hCoreFin, by change brOut.branch.branch = br.branch.branch; rw [hBrMidEq], hMonoC, cmds_nil_safe _⟩
        | none =>
          rw [hUnr] at hEnt; injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
          subst h1; subst h3; subst h4
          have hNilList : (stagedPrs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups = [] := by
            cases hL : (stagedPrs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups with
            | nil => rfl
            | cons _ _ => rw [hL] at hUnr; cases hUnr
          have hColNil : collectUnresolvedParkingReasons ledC.sm1 brC.defects = [] := by
            cases hL : collectUnresolvedParkingReasons ledC.sm1 brC.defects with
            | nil => rfl
            | cons x _ =>
              have hx : x ∈ (stagedPrs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups :=
                (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ (by rw [hL]; exact List.mem_cons_self))
              rw [hNilList] at hx; cases hx
          have hAllClosed := (collectUnresolvedParkingReasons_eq_nil_iff ledC.sm1 brC.defects).mp hColNil
          let pend := mkPendingEffectAtSeq ledC.repo brC.runId nextSeq .preparePublishFacts
            (.preparePublishFacts brC.runId ledC.repo brC.branch headSha)
          let brPh : BranchRunState :=
            { br with
              phase := .awaitingEffect pend (.afterPublishFacts headSha)
              defects := brC.defects
              stagedClosures := []
              passedWithOverride := hasActiveShippedException brC.defects || br.ciOverrideRationale.isSome }
          let brOut : BranchRunState :=
            { brC with
              phase := .awaitingEffect pend (.afterPublishFacts headSha)
              reconcileAttempts := 0
              stepResumeAttempts := 0
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hBrMidEq : brOut = { brPh with reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
            dsimp only [brOut, brPh]; rw [hBrC]
          have hCorePh : CoreInv ownership
              { s with
                seqNo := nextSeq
                ledger := { s.ledger with sm1 := ledC.sm1 }
                branchRuns := upsertBranchRun s.branchRuns brPh } :=
            coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
              (coreInv_of_seq_ts hInvP (Nat.le_of_lt hNextSeq)) hbr rfl
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                exact ⟨by dsimp only [pend, mkPendingEffectAtSeq]; rw [hLedC]; rfl,
                       by dsimp only [pend, mkPendingEffectAtSeq]; rw [hBrC]; rfl,
                       fun _ _ _ _ _ _ _ h => by cases h⟩)
              (fun h => absurd rfl h)
              (fun _ => ⟨rfl, fun d hd => by
                obtain ⟨hcl, r, hr, _, _⟩ := hAllClosed d hd
                unfold findSM1? at hr
                exact ⟨hcl, List.any_eq_true.mpr ⟨r, List.mem_of_find?_eq_some hr, List.find?_some (p := fun x : SM1Record => x.source == d.source) hr⟩⟩⟩)
              ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun p tgt hph => by
                injection hph with hp' _; subst hp'
                exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                  (fun rid hm => by simp only [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm; rw [hBrC] at hm; exact (beq_iff_eq.mp hm).symm),
                  (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, stateOfProposalAcc, show ledC.repo = s.ledger.repo by rw [hLedC], show brC.runId = br.runId by rw [hBrC]])
          let sPh : KernelState := { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh }
          have hCorePh' : CoreInv ownership sPh := by
            have : sPh = { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := ledC.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
              dsimp only [sPh]; rw [hLedC]
            rw [this]; exact hCorePh
          have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun s.branchRuns brPh
          have hPhVal := hCorePh'.branchRunsValid brPh hBrPhIn
          have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
            coreInv_of_meta_update hCorePh' hBrPhIn (br' := brOut)
              (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq]) (by rw [hBrMidEq])
              (fun _ => rfl) (by rw [hBrMidEq]; exact hPhVal.2.2.1) (by rw [hBrMidEq]; exact hPhVal.2.2.2.2.2.1)
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
              (by rw [hBrMidEq]; intro h; exact absurd rfl h)
              (by rw [hBrMidEq]; exact hPhVal.2.2.2.2.2.2.2.2.1)
              (fun _ => ⟨by dsimp only [brOut]; rw [hBrC], fun d hd => by
                obtain ⟨hcl, r, hr, _, _⟩ := hAllClosed d hd
                unfold findSM1? at hr
                exact ⟨hcl, List.any_eq_true.mpr ⟨r, List.mem_of_find?_eq_some hr, List.find?_some (p := fun x : SM1Record => x.source == d.source) hr⟩⟩⟩)
              ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun p tgt hph => by
                injection hph with hp' _; subst hp'
                exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                  (fun rid hm => by simp only [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm; exact (beq_iff_eq.mp hm).symm),
                  (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (by rw [hBrMidEq]; exact hCorePh'.settledSeqLe brPh hBrPhIn)
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                refine ⟨Nat.le_refl _, by rw [hBrMidEq]; exact not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brOut, sPh])
              (by rw [hBrMidEq]; exact hCorePh'.custodyValid brPh hBrPhIn)
          dsimp only [sPh] at hCoreFin
          rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrMidEq])] at hCoreFin
          refine ⟨hCoreFin, by change brOut.branch.branch = br.branch.branch; rw [hBrMidEq], hMonoC, ?_, ?_, ?_⟩
          · intro spec hm; simp [mkPendingEffectAtSeq] at hm
          · intro rid hm
            simp only [mkPendingEffectAtSeq, List.any_cons, List.any_nil, Bool.or_false, isPublishCmdFor] at hm
            refine ⟨brOut, self_mem_upsertBranchRun _ _, beq_iff_eq.mp hm, fun d hd => ?_⟩
            obtain ⟨hcl, r, hr, hst, hch⟩ := hAllClosed d hd
            unfold findSM1? at hr
            exact ⟨hcl, r, List.mem_of_find?_eq_some hr, beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == d.source) hr), hst, hch⟩
          · intro rid w hm; simp [mkPendingEffectAtSeq] at hm

theorem advanceAfterCleanStep_preserves_self
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {clearedStep : CheckStep}
    {pendingRecheck : List CheckStep} {headSha : CommitSha} {lintCov : Bool} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true)
    (hNotLint : clearedStep = .lint → pendingRecheck.contains .verify = false)
    (hLintCov : lintCov = true → clearedStep = .verify)
    (hAdv : advanceAfterCleanStep s.branchRuns s.ledger nextSeq br clearedStep pendingRecheck headSha nowMs lintCov = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    br'.branch.branch = br.branch.branch ∧
    sm1StepMono s.ledger.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  unfold advanceAfterCleanStep at hAdv
  dsimp only at hAdv
  let br1 := { br with sweepsCompleted := br.sweepsCompleted + 1, stepResumeAttempts := 0 }
  let s1 := { s with branchRuns := upsertBranchRun s.branchRuns br1 }
  have hBrVal := hInv.branchRunsValid br hbr
  have hCore1 : CoreInv ownership s1 :=
    coreInv_of_meta_update hInv hbr rfl rfl rfl rfl rfl rfl (fun _ => hnt)
      hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.1
      hBrVal.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.1 hBrVal.2.2.2.2.2.2.2.2.2.2
      (hInv.pendingAgentSafe br hbr) (hInv.prePushSafe br hbr) (hInv.recheckWF br hbr)
      (hInv.settledSeqLe br hbr) (hInv.pendingMetaValid br hbr) (hInv.custodyValid br hbr)
  have hRemWf : (if lintCov then removeCheckStep (removeCheckStep pendingRecheck clearedStep) .lint else removeCheckStep pendingRecheck clearedStep).contains .verify = true →
      (if lintCov then removeCheckStep (removeCheckStep pendingRecheck clearedStep) .lint else removeCheckStep pendingRecheck clearedStep).contains .lint = true := by
    cases hlc : lintCov with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact removeCheckStep_wf pendingRecheck clearedStep hRwf hNotLint
    | true =>
      simp only [↓reduceIte]
      rw [hLintCov hlc, removeCheckStep_contains, removeCheckStep_contains]
      intro hv; simp [bne] at hv
  have hEntEq : enterSweepStep s.branchRuns s.ledger nextSeq br1
      (if lintCov then removeCheckStep (removeCheckStep pendingRecheck clearedStep) .lint else removeCheckStep pendingRecheck clearedStep) headSha nowMs =
      enterSweepStep s1.branchRuns s1.ledger nextSeq br1
      (if lintCov then removeCheckStep (removeCheckStep pendingRecheck clearedStep) .lint else removeCheckStep pendingRecheck clearedStep) headSha nowMs := by
    unfold enterSweepStep; dsimp only
    split
    · rfl
    · rfl
    · rw [commitStagedClosures_upsert_self_eq (br0 := br) (br := br1) hbr hInv.branchNamesNodup rfl rfl rfl rfl (fun _ => rfl)]
  rw [hEntEq] at hAdv
  obtain ⟨hCore, hbb, hMono, hAg, hPub, hPush⟩ :=
    enterSweepStep_preserves_self hCore1 (self_mem_upsertBranchRun s.branchRuns br1) hnt hNextSeq hRemWf hAdv
  have hUpEq : upsertBranchRun s1.branchRuns br' = upsertBranchRun s.branchRuns br' :=
    upsertBranchRun_idem s.branchRuns br1 br' hbb.symm
  dsimp only [s1] at hCore hAg hPub hPush
  rw [hUpEq] at hCore hAg hPub hPush
  exact ⟨hCore, hbb, hMono, hAg, hPub, hPush⟩

end

end VandVCore.Proofs