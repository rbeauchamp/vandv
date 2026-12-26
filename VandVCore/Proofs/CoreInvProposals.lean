module

public import VandVCore.Proofs.CoreInvIngest

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem orderProposalsForEval_mem_iff (ps : List PersistedClosureProposal) (p : PersistedClosureProposal) :
    p ∈ orderProposalsForEval ps ↔ p ∈ ps := by
  unfold orderProposalsForEval
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hp
    cases hsa : p.systemicAction with
    | requestOwnerAcceptedRisk _ => left; left; exact ⟨hp, by simp [proposalEvalRank]⟩
    | proposeEliminatedUpstream _ _ => left; right; exact ⟨hp, by simp [proposalEvalRank]⟩
    | proposeDeferredWithinBounds _ => left; right; exact ⟨hp, by simp [proposalEvalRank]⟩
    | keepStanding => right; exact ⟨hp, by simp [proposalEvalRank]⟩

theorem orderProposalsForEval_nodup {ps : List PersistedClosureProposal}
    (hnd : (ps.map (·.defectId)).Nodup) :
    ((orderProposalsForEval ps).map (·.defectId)).Nodup := by
  unfold orderProposalsForEval
  simp only [List.map_append]
  have h0 := nodup_map_filter (p := fun x : PersistedClosureProposal => proposalEvalRank x.systemicAction == 0) hnd
  have h1 := nodup_map_filter (p := fun x : PersistedClosureProposal => proposalEvalRank x.systemicAction == 1) hnd
  have h2 := nodup_map_filter (p := fun x : PersistedClosureProposal => proposalEvalRank x.systemicAction == 2) hnd
  have hdisj : ∀ (k1 k2 : Nat), k1 ≠ k2 →
      ∀ a ∈ (ps.filter fun x => proposalEvalRank x.systemicAction == k1).map (·.defectId),
      ∀ b ∈ (ps.filter fun x => proposalEvalRank x.systemicAction == k2).map (·.defectId), a ≠ b := by
    intro k1 k2 hne a ha b hb hab
    subst hab
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p2, hp2, hp2eq⟩ := List.mem_map.mp hb
    rw [List.mem_filter] at hp1 hp2
    have heq := mem_eq_of_map_nodup hnd hp1.1 hp2.1 hp2eq.symm
    subst heq
    exact hne ((beq_iff_eq.mp hp1.2).symm.trans (beq_iff_eq.mp hp2.2))
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h0, h1, hdisj 0 1 (by decide)⟩, h2, ?_⟩
  intro a ha b hb
  rcases List.mem_append.mp ha with h0a | h1a
  · exact hdisj 0 2 (by decide) a h0a b hb
  · exact hdisj 1 2 (by decide) a h1a b hb

theorem orderProposalsForEval_isEmpty_iff (ps : List PersistedClosureProposal) :
    (orderProposalsForEval ps).isEmpty = ps.isEmpty := by
  cases h : ps.isEmpty with
  | true =>
    have hnil : ps = [] := List.isEmpty_iff.mp h
    subst hnil; rfl
  | false =>
    cases h2 : (orderProposalsForEval ps).isEmpty with
    | false => rfl
    | true =>
      exfalso
      cases ps with
      | nil => simp at h
      | cons p rest =>
        have hin : p ∈ orderProposalsForEval (p :: rest) :=
          (orderProposalsForEval_mem_iff _ _).mpr List.mem_cons_self
        have hnil := List.isEmpty_iff.mp h2
        rw [hnil] at hin; cases hin

def stateOfProposalAcc
    (s : KernelState) (br : BranchRunState)
    (defs : List ChangeDefect) (sm1s : List SM1Record) (sweptHead : CommitSha) : KernelState :=
  { s with
    ledger := { s.ledger with sm1 := sm1s }
    branchRuns := upsertBranchRun s.branchRuns
      { br with
        phase := .sweeping .review [] sweptHead
        defects := defs
        stagedClosures := []
        passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome } }

theorem validatePersisted_of_sub {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {req1 req2 : Bool} {a1 a2 : List ActorId} {fe : Bool}
    (h : validatePersistedAuthorityRecord ownership rec req1 a1 fe = .ok ())
    (hreq : req2 = true → req1 = true)
    (hsub : ∀ a ∈ a2, a ∈ a1) :
    validatePersistedAuthorityRecord ownership rec req2 a2 fe = .ok () := by
  have h1 := (validatePersisted_iff_snapshot ownership rec req1 a1 fe "").mp h
  have h2 : validateSnapshotAuthority ownership rec req2 a1 fe "" = .ok () := by
    cases req2 with
    | true => rw [hreq rfl] at h1; exact h1
    | false =>
      cases req1 with
      | false => exact h1
      | true =>
        have hok := (validateSnapshotAuthority_ok_iff ownership rec true a1 fe "").mp h1
        apply (validateSnapshotAuthority_ok_iff ownership rec false a1 fe "").mpr
        refine ⟨hok.1, ?_⟩
        rcases hok.2 with ⟨p1, p2, p3, p4, p5⟩ | ⟨p1, p2, p3, p4, p5, p6⟩ | ⟨_, _, p3, _⟩
        · exact .inl ⟨p1, p2, p3, p4, p5⟩
        · exact .inr (.inl ⟨p1, p2, p3, p4, p5, p6⟩)
        · cases p3
  exact (validatePersisted_iff_snapshot ownership rec req2 a2 fe "").mpr (vsa_sub hsub h2)

theorem validatePersisted_isExplicitOwner {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {a : List ActorId} {fe : Bool}
    (h : validatePersistedAuthorityRecord ownership rec true a fe = .ok ()) :
    (rec.wasOwnerAuthority && rec.origin == .explicitInteractive) = true := by
  have hok := (validateSnapshotAuthority_ok_iff ownership rec true a fe "").mp
    ((validatePersisted_iff_snapshot ownership rec true a fe "").mp h)
  rcases hok.2 with ⟨_, p2, p3, _, _⟩ | ⟨_, p2, p3, _, _, _⟩ | ⟨_, _, p3, _⟩
  · simp [p2, p3]
  · simp [p2, p3]
  · cases p3

theorem coreInv_stateOfProposalAcc_init
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false) :
    CoreInv ownership (stateOfProposalAcc s br br.defects s.ledger.sm1 sweptHead) := by
  let br' : BranchRunState :=
    { br with
      phase := .sweeping .review [] sweptHead
      defects := br.defects
      stagedClosures := []
      passedWithOverride := hasActiveShippedException br.defects || br.ciOverrideRationale.isSome }
  have hBrVal := hInv.branchRunsValid br hbr
  have hUp : (stateOfProposalAcc s br br.defects s.ledger.sm1 sweptHead).branchRuns = upsertBranchRun s.branchRuns br' := rfl
  have hElimSub : ∀ src sm1? a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfProposalAcc s br br.defects s.ledger.sm1 sweptHead)) s.ledger src sm1? →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
    intro src sm1? a ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · left
      exact activeAuthorsForSourceInSnapshot_subset_of_upsertBr (br' := br') hbr hInv.branchNamesNodup rfl
        (fun _ => hnt) rfl rfl (fun d hd => ⟨d, hd, rfl, rfl⟩) hAct
    · exact .inr hSeen
  have hDefSub : ∀ src pred a,
      a ∈ defectsAuthorsForSource (takeSnapshot (stateOfProposalAcc s br br.defects s.ledger.sm1 sweptHead)) s.ledger src pred →
      a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
    intro src pred a ha
    exact defectsAuthorsForSource_subset_of_upsertBr (br' := br') hbr hInv.branchNamesNodup rfl rfl rfl
      (fun d hd => ⟨d, hd, rfl, rfl, rfl⟩) ha
  exact
    { repoEq := hInv.repoEq
      ownershipEq := hInv.ownershipEq
      branchNamesNodup := by rw [hUp, upsertBranchRun_map_branch_replace hbr (br' := br') rfl]; exact hInv.branchNamesNodup
      runIdsNodup := nodup_map_runId_upsertBranchRun hbr hInv.branchNamesNodup hInv.runIdsNodup rfl rfl
      nonTerminalChangesNodup := by
        apply nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup (br' := br') rfl (fun _ => hnt)
          (fun _ h => h)
        intro _
        have hmem : br ∈ s.branchRuns.filter fun b => !b.phase.isTerminal :=
          List.mem_filter.mpr ⟨hbr, by simp [hnt]⟩
        exact nodup_of_mem_flatMap (f := fun b => b.changes.map (·.changeId)) hInv.nonTerminalChangesNodup hmem
      changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
      sm1SourcesNodup := hInv.sm1SourcesNodup
      defectIdsNodup := defectIds_nodup_upsertBranchRun_same_defects hbr hInv.branchNamesNodup hInv.defectIdsNodup rfl rfl
      sm1Valid := by
        intro r hr
        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
        refine ⟨r1, r2, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ _ => rw [hst] at r3; exact r3
          | eliminationFalsified _ _ => rw [hst] at r3; exact r3
          | deferredActive _ _ _ =>
            rw [hst] at r3
            exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_sub (hElimSub r.source (some r)) r3.2.2.2⟩
          | eliminatedUpstream _ _ _ => rw [hst] at r3; exact vsa_sub (hElimSub r.source (some r)) r3
          | ownerAcceptedRisk _ _ =>
            rw [hst] at r3
            exact vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) r3
          | reopenedByOwner _ _ _ =>
            rw [hst] at r3
            exact ⟨vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) r3.1,
                   vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) r3.2⟩
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          exact ⟨w1, w2, vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) w3⟩
      ejectedDefectsValid := hInv.ejectedDefectsValid
      branchRunsValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _, _, _⟩ := hBrVal
          exact ⟨b1, b2, b3, b4, b5, b6,
            fun _ _ h => (by cases h), fun h => absurd rfl h, rfl,
            fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
          refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, b9, b10, b11⟩
          · intro p tgt hph
            obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
            exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (hElimSub src _) (p3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨s1, s2, s3⟩ := b8 hne
            refine ⟨s1, s2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := s3 p hp
            exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha)) hauth⟩
      escapesValid := hInv.escapesValid
      pendingAgentSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · intro _ _ h; cases h
        · exact hInv.pendingAgentSafe b hbOld
      prePushSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
        · exact hInv.prePushSafe b hbOld
      recheckWF := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hInv.recheckWF b hbOld
      defectChangesInSeen := by
        intro d hd
        rcases List.mem_append.mp hd with hEj | hBr
        · exact hInv.defectChangesInSeen d (List.mem_append_left _ hEj)
        · obtain ⟨b, hbIn, hdIn⟩ := List.mem_flatMap.mp hBr
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdIn⟩))
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdIn⟩))
      sm1SeenNodup := hInv.sm1SeenNodup
      branchChangesNodup := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInv.branchChangesNodup br hbr
        · exact hInv.branchChangesNodup b hbOld
      settledSeqLe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInv.settledSeqLe br hbr
        · exact hInv.settledSeqLe b hbOld
      pendingMetaValid := by
        intro b hb p tgt hph
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · cases hph
        · exact hInv.pendingMetaValid b hbOld p tgt hph
      custodyValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInv.custodyValid br hbr
        · exact hInv.custodyValid b hbOld
      escapesOccInLedger := hInv.escapesOccInLedger }

theorem coreInv_of_stateOfProposalAcc_with_phase
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {defs : List ChangeDefect} {sm1s : List SM1Record} {sweptHead : CommitSha}
    {phase' : SM2Phase} {staged' : List PersistedClosureProposal}
    (hInvP : CoreInv ownership (stateOfProposalAcc s br defs sm1s sweptHead))
    (hbr : br ∈ s.branchRuns)
    (hTerm : phase'.isTerminal = false)
    (hB7 : ∀ p tgt, phase' = .awaitingEffect p tgt →
      p.idempotencyKey.repo = s.ledger.repo ∧ p.idempotencyKey.runId = br.runId ∧
      ∀ src forms ls cert ca hs rem,
        tgt = .afterVerifyUpstreamCommit src forms ls cert ca hs rem →
        validateSnapshotAuthority s.ledger.ownership cert ca.isSome
          (eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfProposalAcc s br defs sm1s sweptHead)) { s.ledger with sm1 := sm1s } src) true
          "afterVerifyUpstreamCommit.certRec" = .ok ())
    (hB8 : staged' ≠ [] →
      allowStagedClosuresInPhase phase' = true ∧
      (staged'.map (·.defectId)).Nodup ∧
      ∀ p ∈ staged', ∃ d, defs.find? (fun x => x.defectId == p.defectId) = some d ∧
        validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
          (stagedProposalAuthors (stateOfProposalAcc s br defs sm1s sweptHead) br d p) (stagedProposalForElim p)
          "stagedClosures.certifierRecord" = .ok ())
    (hB10 : requiresClosedDefectsForPhase phase' = true →
      staged' = [] ∧ ∀ d ∈ defs, d.isClosed = true ∧ sm1s.any (fun r => r.source == d.source) = true)
    (hB11 : branchRunPhaseConsistency { br with phase := phase', defects := defs, stagedClosures := staged', passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome })
    (hSafe : isSafePhase { br with phase := phase', defects := defs, stagedClosures := staged', passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome })
    (hPre : prePushPhaseInv s.ledger.repo { br with phase := phase', defects := defs, stagedClosures := staged', passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome })
    (hRwf : sweepRecheckWF phase')
    (hPendMeta : ∀ p tgt, phase' = .awaitingEffect p tgt →
      pendingMetaFor (stateOfProposalAcc s br defs sm1s sweptHead)
        { br with phase := phase', defects := defs, stagedClosures := staged', passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome } p tgt) :
    CoreInv ownership
      { s with
        ledger := { s.ledger with sm1 := sm1s }
        branchRuns := upsertBranchRun s.branchRuns
          { br with
            phase := phase'
            defects := defs
            stagedClosures := staged'
            passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome } } := by
  let sP := stateOfProposalAcc s br defs sm1s sweptHead
  let brP : BranchRunState :=
    { br with
      phase := .sweeping .review [] sweptHead
      defects := defs
      stagedClosures := []
      passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
  let br' : BranchRunState :=
    { br with
      phase := phase'
      defects := defs
      stagedClosures := staged'
      passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
  have hBrPIn : brP ∈ sP.branchRuns := self_mem_upsertBranchRun s.branchRuns brP
  have hUpEq : upsertBranchRun s.branchRuns
      { br with
        phase := phase'
        defects := defs
        stagedClosures := staged'
        passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome } =
      upsertBranchRun sP.branchRuns br' := by
    change upsertBranchRun s.branchRuns br' = upsertBranchRun sP.branchRuns br'
    have h1 := upsertBranchRun_replace_map (runs := s.branchRuns) (br := br) (br' := br') hbr rfl
    have h2 := upsertBranchRun_replace_map (runs := s.branchRuns) (br := br) (br' := brP) hbr rfl
    have h3 := upsertBranchRun_replace_map (runs := sP.branchRuns) (br := brP) (br' := br') hBrPIn rfl
    rw [h1, h3]
    change List.map _ s.branchRuns = List.map _ (upsertBranchRun s.branchRuns brP)
    rw [h2, List.map_map]
    apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
    by_cases h : (b.branch.branch == br.branch.branch) = true
    · simp [h, brP, br']
    · simp [h, brP]
  have hElimEq : ∀ src sm1?,
      eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := { s.ledger with sm1 := sm1s }, branchRuns := upsertBranchRun s.branchRuns br' }) sP.ledger src sm1? =
      eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src sm1? := by
    intro src sm1?
    unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
    dsimp only
    rw [show upsertBranchRun s.branchRuns br' = upsertBranchRun sP.branchRuns br' from hUpEq]
    have hMapEq : (upsertBranchRun sP.branchRuns br').filter (fun b => !b.phase.isTerminal) =
        ((sP.branchRuns.filter fun b => !b.phase.isTerminal).map fun b => if b.branch.branch == brP.branch.branch then br' else b) := by
      rw [upsertBranchRun_replace_map hBrPIn (show br'.branch.branch = brP.branch.branch from rfl), List.filter_map]
      have hF : sP.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == brP.branch.branch then br' else b) =
          sP.branchRuns.filter fun b => !b.phase.isTerminal := by
        apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
        by_cases h : (b.branch.branch == brP.branch.branch) = true
        · have heq := mem_eq_of_map_nodup hInvP.branchNamesNodup hb hBrPIn (beq_iff_eq.mp h)
          subst heq; simp [br', brP, hTerm]; rfl
        · simp [h]
      rw [hF]
    have hActEq : ((upsertBranchRun sP.branchRuns br').filter fun b => !b.phase.isTerminal).flatMap
          (fun br => (br.defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors sP.ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
        (sP.branchRuns.filter fun b => !b.phase.isTerminal).flatMap
          (fun br => (br.defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors sP.ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) := by
      rw [hMapEq, List.flatMap_map]
      apply list_flatMap_congr; intro b hb
      by_cases h : (b.branch.branch == brP.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hInvP.branchNamesNodup (List.mem_filter.mp hb).1 hBrPIn (beq_iff_eq.mp h)
        subst heq; simp [br', brP]
      · simp [h]
    rw [hActEq]
  have hDefEq : ∀ src pred,
      defectsAuthorsForSource (takeSnapshot { s with ledger := { s.ledger with sm1 := sm1s }, branchRuns := upsertBranchRun s.branchRuns br' }) sP.ledger src pred =
      defectsAuthorsForSource (takeSnapshot sP) sP.ledger src pred := by
    intro src pred
    unfold defectsAuthorsForSource takeSnapshot; dsimp only
    rw [show upsertBranchRun s.branchRuns br' = upsertBranchRun sP.branchRuns br' from hUpEq,
        upsertBranchRun_replace_map hBrPIn (show br'.branch.branch = brP.branch.branch from rfl), List.flatMap_map]
    have hBrEq : sP.branchRuns.flatMap
          (fun b => ((if b.branch.branch == brP.branch.branch then br' else b).defects.filter fun d => d.source == src && pred d).flatMap
            fun d => lookupLedgerAuthors sP.ledger d.attributedChanges ((if b.branch.branch == brP.branch.branch then br' else b).changes ++ (if b.branch.branch == brP.branch.branch then br' else b).ejectedChanges)) =
        sP.branchRuns.flatMap
          (fun br => (br.defects.filter fun d => d.source == src && pred d).flatMap
            fun d => lookupLedgerAuthors sP.ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) := by
      apply list_flatMap_congr; intro b hb
      by_cases h : (b.branch.branch == brP.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hInvP.branchNamesNodup hb hBrPIn (beq_iff_eq.mp h)
        subst heq; simp [br', brP]
      · simp [h]
    rw [hBrEq]
  exact
    { repoEq := hInvP.repoEq
      ownershipEq := hInvP.ownershipEq
      branchNamesNodup := by
        rw [hUpEq, upsertBranchRun_map_branch_replace hBrPIn (show br'.branch.branch = brP.branch.branch from rfl)]
        exact hInvP.branchNamesNodup
      runIdsNodup := by
        rw [hUpEq]
        exact nodup_map_runId_upsertBranchRun hBrPIn hInvP.branchNamesNodup hInvP.runIdsNodup (br' := br') rfl rfl
      nonTerminalChangesNodup := by
        rw [hUpEq]
        apply nonTerminalChanges_nodup_upsertBranchRun hBrPIn hInvP.branchNamesNodup hInvP.nonTerminalChangesNodup (br' := br') rfl
          (fun _ => rfl) (fun _ h => h)
        intro _
        have hmem : brP ∈ sP.branchRuns.filter fun b => !b.phase.isTerminal := List.mem_filter.mpr ⟨hBrPIn, rfl⟩
        exact nodup_of_mem_flatMap (f := fun b => b.changes.map (·.changeId)) hInvP.nonTerminalChangesNodup hmem
      changeAuthorKeysNodup := hInvP.changeAuthorKeysNodup
      sm1SourcesNodup := hInvP.sm1SourcesNodup
      defectIdsNodup := by
        rw [hUpEq]
        exact defectIds_nodup_upsertBranchRun_same_defects hBrPIn hInvP.branchNamesNodup hInvP.defectIdsNodup (br' := br') rfl rfl
      sm1Valid := by
        intro r hr
        obtain ⟨r1, r2, r3, r4⟩ := hInvP.sm1Valid r hr
        refine ⟨r1, r2, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ _ => rw [hst] at r3; exact r3
          | eliminationFalsified _ _ => rw [hst] at r3; exact r3
          | deferredActive _ _ _ =>
            rw [hst] at r3
            exact ⟨r3.1, r3.2.1, r3.2.2.1,
              vsa_sub (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha) r3.2.2.2⟩
          | eliminatedUpstream _ _ _ =>
            rw [hst] at r3
            exact vsa_sub (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha) r3
          | ownerAcceptedRisk _ _ =>
            rw [hst] at r3
            exact vsa_sub (eraseDups_append_sub
              (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha)
              (fun a ha => by rw [← hDefEq r.source _]; exact ha)) r3
          | reopenedByOwner _ _ _ =>
            rw [hst] at r3
            exact ⟨vsa_sub (eraseDups_append_sub
                    (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha)
                    (fun a ha => by rw [← hDefEq r.source _]; exact ha)) r3.1,
                   vsa_sub (eraseDups_append_sub
                    (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha)
                    (fun a ha => by rw [← hDefEq r.source _]; exact ha)) r3.2⟩
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          exact ⟨w1, w2, vsa_sub (eraseDups_append_sub
            (fun a ha => by rw [← hElimEq r.source (some r)]; exact ha)
            (fun a ha => by rw [← hDefEq r.source _]; exact ha)) w3⟩
      ejectedDefectsValid := hInvP.ejectedDefectsValid
      branchRunsValid := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _, _, _⟩ := hInvP.branchRunsValid brP hBrPIn
          refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, rfl, hB10, hB11⟩
          · intro p tgt hph
            obtain ⟨p1, p2, p3⟩ := hB7 p tgt hph
            exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (fun a ha => by
                have h := hElimEq src (sm1s.find? fun r => r.source == src)
                change a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src (sm1s.find? fun r => r.source == src)
                rw [← h]; exact ha)
                (p3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨s1, s2, s3⟩ := hB8 hne
            refine ⟨s1, s2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := s3 p hp
            exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (s1 := sP) (br1 := br) (d1 := d)
              (fun a ha => by
                have h := hElimEq d.source (sm1s.find? fun r => r.source == d.source)
                change a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (sm1s.find? fun r => r.source == d.source)
                rw [← h]; exact ha)
              (fun _ ha => ha)) hauth⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInvP.branchRunsValid b hbOld
          refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, b9, b10, b11⟩
          · intro p tgt hph
            obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
            exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (fun a ha => by
                have h := hElimEq src (sm1s.find? fun r => r.source == src)
                change a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src (sm1s.find? fun r => r.source == src)
                rw [← h]; exact ha)
                (p3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨s1, s2, s3⟩ := b8 hne
            refine ⟨s1, s2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := s3 p hp
            exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (s1 := sP) (br1 := b) (d1 := d)
              (fun a ha => by
                have h := hElimEq d.source (sm1s.find? fun r => r.source == d.source)
                change a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (sm1s.find? fun r => r.source == d.source)
                rw [← h]; exact ha)
              (fun _ ha => ha)) hauth⟩
      escapesValid := hInvP.escapesValid
      pendingAgentSafe := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hSafe
        · exact hInvP.pendingAgentSafe b hbOld
      prePushSafe := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hPre
        · exact hInvP.prePushSafe b hbOld
      recheckWF := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hRwf
        · exact hInvP.recheckWF b hbOld
      defectChangesInSeen := by
        intro d hd
        rcases List.mem_append.mp hd with hEj | hBr
        · exact hInvP.defectChangesInSeen d (List.mem_append_left _ hEj)
        · obtain ⟨b, hbIn, hdIn⟩ := List.mem_flatMap.mp hBr
          rw [hUpEq] at hbIn
          rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
          · exact hInvP.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨brP, hBrPIn, hdIn⟩))
          · exact hInvP.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdIn⟩))
      sm1SeenNodup := hInvP.sm1SeenNodup
      branchChangesNodup := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInvP.branchChangesNodup brP hBrPIn
        · exact hInvP.branchChangesNodup b hbOld
      settledSeqLe := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInvP.settledSeqLe brP hBrPIn
        · exact hInvP.settledSeqLe b hbOld
      pendingMetaValid := by
        intro b hb p tgt hph
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hPendMeta p tgt hph
        · exact hInvP.pendingMetaValid b hbOld p tgt hph
      custodyValid := by
        intro b hb
        rw [hUpEq] at hb
        rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := br') rfl b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hInvP.custodyValid brP hBrPIn
        · exact hInvP.custodyValid b hbOld
      escapesOccInLedger := hInvP.escapesOccInLedger }

theorem evalInstanceProposal_spec
    {ledger : RepoLedger} {sweptHead : CommitSha} {d : ChangeDefect} {authors : List ActorId}
    {prop : PersistedClosureProposal} {isExplicitOwner : Bool} {instRes : InstanceEvalResult}
    (h : evalInstanceProposal ledger sweptHead d authors prop isExplicitOwner = .ok instRes) :
    (∀ r app rat attr, instRes.instClosure? = some (.scopedShippedException r app rat attr) →
      d.instanceClosure = some (.scopedShippedException r app rat attr) ∨
      (r = ledger.repo ∧ app = prop.certifierRecord ∧ attr = d.attributedChanges ∧
        validatePersistedAuthorityRecord ledger.ownership app true authors false = .ok ())) ∧
    ((match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) = true →
      instRes.needsRepair = false ∧ (instRes.parkReasons = [] → isExplicitOwner = true)) := by
  unfold evalInstanceProposal at h
  cases hia : prop.instanceAction with
  | fixedBeforeLanding =>
    rw [hia] at h; dsimp only at h
    cases hm : matchingShippedException? ledger.repo d with
    | none =>
      rw [hm] at h; injection h with heq; subst heq
      exact ⟨fun _ _ _ _ hc => (by cases hc), fun hc => (by cases hc)⟩
    | some ic =>
      rw [hm] at h; dsimp only at h
      cases isExplicitOwner with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        cases hv : validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true authors false with
        | error e => rw [hv] at h; cases h
        | ok _ =>
          rw [hv] at h; injection h with heq; subst heq
          exact ⟨fun _ _ _ _ hc => (by cases hc), fun hc => (by cases hc)⟩
  | requestScopedShippedException rat =>
    rw [hia] at h; dsimp only at h
    cases isExplicitOwner with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      injection h with heq; subst heq
      exact ⟨fun _ _ _ _ hc => (by cases hc), fun _ => ⟨rfl, fun hp => by cases hp⟩⟩
    | true =>
      simp only [↓reduceIte] at h
      cases hm : matchingShippedException? ledger.repo d with
      | some existingIc =>
        rw [hm] at h; injection h with heq; subst heq
        refine ⟨fun r app rat' attr hc => ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
        injection hc with hicEq; subst hicEq
        unfold matchingShippedException? at hm
        cases hdic : d.instanceClosure with
        | none => rw [hdic] at hm; cases hm
        | some dic =>
          rw [hdic] at hm
          cases dic with
          | fixedBeforeLanding => cases hm
          | scopedShippedException r0 a0 rat0 attr0 =>
            dsimp only at hm
            split at hm
            · injection hm with heq2; rw [heq2]
              exact .inl rfl
            · cases hm
      | none =>
        rw [hm] at h
        cases hv : validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true authors false with
        | error e => rw [hv] at h; cases h
        | ok _ =>
          rw [hv] at h; injection h with heq; subst heq
          refine ⟨fun r app rat' attr hc => ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
          injection hc with heq2; injection heq2 with hr ha _ hat
          subst hr; subst ha; subst hat
          exact .inr ⟨rfl, rfl, rfl, hv⟩

theorem validateOwnerAcceptedRiskCrossBranch_extract
    {allBranchRuns : List BranchRunState} {ledger : RepoLedger} {src : DefectSource}
    {newAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord} {sm : SM1Record}
    (h : validateOwnerAcceptedRiskCrossBranch allBranchRuns ledger src newAuthors ownerRec sm = .ok ()) :
    validatePersistedAuthorityRecord ledger.ownership ownerRec true
      (sourceWideAuthorsInRuns allBranchRuns ledger src sm ++
        defectsAuthorsForSourceInRuns allBranchRuns ledger src fun x =>
          match x.systemicClosure with
          | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
          | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
          | _ => false).eraseDups false = .ok () ∧
    (∀ priorAcc rat, sm.state = .ownerAcceptedRisk priorAcc rat → priorAcc.actor = ownerRec.actor →
      validatePersistedAuthorityRecord ledger.ownership priorAcc true newAuthors false = .ok ()) ∧
    (∀ wm, sm.watermark = some wm → wm.acknowledgedBy.actor = ownerRec.actor →
      validatePersistedAuthorityRecord ledger.ownership wm.acknowledgedBy true newAuthors false = .ok ()) := by
  unfold validateOwnerAcceptedRiskCrossBranch at h
  dsimp only at h
  split at h
  · cases h
  · rename_i h1
    have h1Eq : validatePersistedAuthorityRecord ledger.ownership ownerRec true
        (sourceWideAuthorsInRuns allBranchRuns ledger src sm ++
          defectsAuthorsForSourceInRuns allBranchRuns ledger src fun x =>
            match x.systemicClosure with
            | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
            | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
            | _ => false).eraseDups false = .ok () := by
      have hCongPred : ∀ (p q : ChangeDefect → Bool), (∀ d, p d = q d) →
          defectsAuthorsForSourceInRuns allBranchRuns ledger src p = defectsAuthorsForSourceInRuns allBranchRuns ledger src q := by
        intro p q hpq
        unfold defectsAuthorsForSourceInRuns; dsimp only
        have hE : (ledger.ejectedDefects.filter fun d => d.source == src && p d) =
            (ledger.ejectedDefects.filter fun d => d.source == src && q d) :=
          list_filter_congr (fun d _ => by rw [hpq d])
        have hB : (allBranchRuns.flatMap fun br => (br.defects.filter fun d => d.source == src && p d).flatMap
              fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
            (allBranchRuns.flatMap fun br => (br.defects.filter fun d => d.source == src && q d).flatMap
              fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) :=
          list_flatMap_congr (fun br _ => by
            have hf : (br.defects.filter fun d => d.source == src && p d) =
                (br.defects.filter fun d => d.source == src && q d) :=
              list_filter_congr (fun d _ => by rw [hpq d])
            rw [hf])
        rw [hE, hB]
      refine (congrArg (fun xs => validatePersistedAuthorityRecord ledger.ownership ownerRec true
        (sourceWideAuthorsInRuns allBranchRuns ledger src sm ++ xs).eraseDups false) ?_).trans h1
      apply hCongPred; intro d; cases hsc : d.systemicClosure with | none => rfl | some sc => cases sc <;> rfl
    refine ⟨h1Eq, ?_, ?_⟩
    · intro priorAcc rat hst haeq
      rw [hst] at h; dsimp only at h
      simp only [haeq, beq_self_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i h2
        exact validatePersisted_of_sub h2 (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))
    · intro wm hwm haeq
      split at h
      · cases h
      · rw [hwm] at h; dsimp only at h
        simp only [haeq, beq_self_eq_true, ↓reduceIte] at h
        exact validatePersisted_of_sub h (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))

def validWatermarkIn (s : KernelState) (r : SM1Record) (wm : ChurnWatermark) : Prop :=
  wm.source = r.source ∧
  wm.acknowledgedCount ≤ r.totalDistinctOccurrences ∧
  validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true
    (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) ++
      defectsAuthorsForSource (takeSnapshot s) s.ledger r.source fun d =>
        match d.systemicClosure with
        | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
        | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
        | _ => false).eraseDups false "sm1.watermark.acknowledgedBy" = .ok ()

def sm1ExpStepS (s : KernelState) (sm1s sm1s' : List SM1Record) : Prop :=
  (sm1s'.map (·.source)).Nodup ∧
  (∀ r ∈ sm1s, ∃ r' ∈ sm1s', r'.source = r.source) ∧
  (∀ r' ∈ sm1s',
    r' ∈ sm1s ∨
    (∃ r ∈ sm1s, r'.source = r.source ∧ r'.seenOccurrences = r.seenOccurrences ∧
      r'.repairIntroducedCount = r.repairIntroducedCount ∧
      (r'.watermark = r.watermark ∨ ∀ wm, r'.watermark = some wm → validWatermarkIn s r' wm) ∧
      ((∃ bounds trig, r'.state = .deferredExpired bounds trig ∧ triggerOccInLedger s.ledger trig) ∨
       (∃ forms occ, r'.state = .eliminationFalsified forms occ ∧ occInLedger s.ledger occ))))

theorem sm1ExpStepS_refl (s : KernelState) (sm1s : List SM1Record)
    (hnd : (sm1s.map (·.source)).Nodup) : sm1ExpStepS s sm1s sm1s :=
  ⟨hnd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr => .inl hr⟩

theorem sm1ExpStepS_if {s : KernelState} {a b : List SM1Record} (c : Bool)
    (h1 : sm1ExpStepS s a b) (h2 : sm1ExpStepS s a a) : sm1ExpStepS s a (if c then b else a) := by
  cases c
  · exact h2
  · exact h1

theorem sm1ExpStepS_trans {s : KernelState} {a b c : List SM1Record}
    (h1 : sm1ExpStepS s a b) (h2 : sm1ExpStepS s b c) : sm1ExpStepS s a c := by
  refine ⟨h2.1, ?_, ?_⟩
  · intro r hr
    obtain ⟨r1, hr1, hsr1⟩ := h1.2.1 r hr
    obtain ⟨r2, hr2, hsr2⟩ := h2.2.1 r1 hr1
    exact ⟨r2, hr2, hsr2.trans hsr1⟩
  · intro r2 hr2
    rcases h2.2.2 r2 hr2 with hInB | ⟨r1, hr1, hsr1, hso1, hric1, hwm1, hst1⟩
    · exact h1.2.2 r2 hInB
    · rcases h1.2.2 r1 hr1 with hInA | ⟨r0, hr0, hsr0, hso0, hric0, hwm0, _⟩
      · exact .inr ⟨r1, hInA, hsr1, hso1, hric1, hwm1, hst1⟩
      · refine .inr ⟨r0, hr0, hsr1.trans hsr0, hso1.trans hso0, hric1.trans hric0, ?_, hst1⟩
        rcases hwm1 with hwm1Eq | hwm1V
        · rcases hwm0 with hwm0Eq | hwm0V
          · exact .inl (hwm1Eq.trans hwm0Eq)
          · right; intro wm hwm
            rw [hwm1Eq] at hwm
            obtain ⟨w1, w2, w3⟩ := hwm0V wm hwm
            have hTot : r2.totalDistinctOccurrences = r1.totalDistinctOccurrences := by
              unfold SM1Record.totalDistinctOccurrences; rw [hso1, hric1]
            have hElimEq : eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r2.source (some r2) =
                eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r1.source (some r1) := by
              unfold eliminationAuthorsForSourceInSnapshot; dsimp only; rw [hsr1, hso1]
            exact ⟨w1.trans hsr1.symm, hTot.symm ▸ w2, by rw [hElimEq, hsr1]; exact w3⟩
        · exact .inr hwm1V

theorem sm1StepMono_of_expStepS {s : KernelState} {sm1s sm1s' : List SM1Record}
    (hnd : (sm1s.map (·.source)).Nodup) (hexp : sm1ExpStepS s sm1s sm1s') :
    sm1StepMono sm1s sm1s' := by
  refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
          fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
  · rcases hexp.2.2 r' hr' with hIn | ⟨_, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
    · have := mem_eq_of_map_nodup hnd hIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
  · rcases hexp.2.2 r' hr' with hIn | ⟨_, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
    · have := mem_eq_of_map_nodup hnd hIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
    · rw [he] at hdef; cases hdef

theorem coreInv_of_sm1ExpStepS {ownership : RepoOwnership} {s : KernelState} {sm1s' : List SM1Record}
    (hInv : CoreInv ownership s) (hexp : sm1ExpStepS s s.ledger.sm1 sm1s') :
    CoreInv ownership { s with ledger := { s.ledger with sm1 := sm1s' } } := by
  let l' : RepoLedger := { s.ledger with sm1 := sm1s' }
  let s' : KernelState := { s with ledger := l' }
  have hAnySrc : ∀ src, s.ledger.sm1.any (fun r => r.source == src) = true →
      l'.sm1.any (fun r => r.source == src) = true := by
    intro src h
    obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
    obtain ⟨r', hr', hsr'⟩ := hexp.2.1 r hr
    exact List.any_eq_true.mpr ⟨r', hr', by simpa [hsr'] using hsr⟩
  have hNonDefPres : ∀ src r', l'.sm1.find? (fun x => x.source == src) = some r' →
      (∀ r0, s.ledger.sm1.find? (fun x => x.source == src) = some r0 → r0.state ≠ .defectDetected) →
      r'.state ≠ .defectDetected := by
    intro src r' hfr' hOld
    have hr'Mem := List.mem_of_find?_eq_some hfr'
    have hr'Src : r'.source = src := beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == src) hfr')
    rcases hexp.2.2 r' hr'Mem with hInOld | ⟨_, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
    · exact hOld r' (by rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hInOld)
    · rw [he]; intro hc; cases hc
    · rw [he]; intro hc; cases hc
  have hElimEq : ∀ src a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s') l' src →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src a ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · exact .inl hAct
    · right
      cases hf' : l'.sm1.find? (fun r => r.source == src) with
      | none => simp [hf'] at hSeen
      | some r' =>
        simp only [hf'] at hSeen
        have hr'Mem := List.mem_of_find?_eq_some hf'
        have hr'Src : r'.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf')
        rcases hexp.2.2 r' hr'Mem with hInOld | ⟨r, hrOld, hsr, hso, _, _, _⟩
        · have hfOld : s.ledger.sm1.find? (fun x => x.source == src) = some r' := by
            rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hInOld
          rw [hfOld]; exact hSeen
        · have hfOld : s.ledger.sm1.find? (fun x => x.source == src) = some r := by
            rw [← hr'Src, hsr]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hrOld
          rw [hfOld]; dsimp only; rw [← hso]; exact hSeen
  exact
    { repoEq := hInv.repoEq
      ownershipEq := hInv.ownershipEq
      branchNamesNodup := hInv.branchNamesNodup
      runIdsNodup := hInv.runIdsNodup
      nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
      changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
      sm1SourcesNodup := hexp.1
      defectIdsNodup := hInv.defectIdsNodup
      sm1Valid := by
        intro r' hr'
        rcases hexp.2.2 r' hr' with hInOld | ⟨r, hrOld, hsr, hso, hric, hwmC, hstC⟩
        · exact hInv.sm1Valid r' hInOld
        · obtain ⟨r1, r2, _, r4⟩ := hInv.sm1Valid r hrOld
          have hTot : r'.totalDistinctOccurrences = r.totalDistinctOccurrences := by
            unfold SM1Record.totalDistinctOccurrences; rw [hso, hric]
          refine ⟨(congrArg DefectSource.repo hsr).trans r1, fun occ hocc => r2 occ (hso ▸ hocc), ?_, ?_⟩
          · rcases hstC with ⟨b, trig, he, htrig⟩ | ⟨fm, occ, he, hocc⟩
            · rw [he]; exact htrig
            · rw [he]; exact hocc
          · intro wm hwm
            rcases hwmC with hwmEq | hwmV
            · rw [hwmEq] at hwm
              obtain ⟨w1, w2, w3⟩ := r4 wm hwm
              have hElimR : eliminationAuthorsForSourceInSnapshot (takeSnapshot s') l' r'.source (some r') =
                  eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by
                unfold eliminationAuthorsForSourceInSnapshot; dsimp only; rw [hsr, hso]; rfl
              exact ⟨w1.trans hsr.symm, hTot.symm ▸ w2, by rw [hElimR, hsr]; exact w3⟩
            · exact hwmV wm hwm
      ejectedDefectsValid := fun d hd => by
        obtain ⟨v1, v2, v3, v4, v5⟩ := hInv.ejectedDefectsValid d hd
        exact ⟨v1, hAnySrc d.source v2, v3, v4, fun sc hsc =>
          ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres d.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩⟩
      branchRunsValid := by
        intro b hb
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hb
        refine ⟨b1, b2, b3, b4, fun d hd => by
          obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d hd
          exact ⟨hs1, v1, hAnySrc d.source v2, v3, v4, fun sc hsc =>
            ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres d.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩⟩, b6, ?_, ?_, b9, ?_, b11⟩
        · intro p tgt hph
          obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
          exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
            vsa_sub (hElimEq src) (p3 src forms ls cert ca hs rem ht)⟩
        · intro hne
          obtain ⟨s1, s2, s3⟩ := b8 hne
          refine ⟨s1, s2, fun p hp => ?_⟩
          obtain ⟨d, hfd, hauth⟩ := s3 p hp
          exact ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (hElimEq d.source) (fun _ ha => ha)) hauth⟩
        · intro hreq
          obtain ⟨sn, ha⟩ := b10 hreq
          exact ⟨sn, fun d hd => ⟨(ha d hd).1, hAnySrc d.source (ha d hd).2⟩⟩
      escapesValid := hInv.escapesValid
      pendingAgentSafe := hInv.pendingAgentSafe
      prePushSafe := hInv.prePushSafe
      recheckWF := hInv.recheckWF
      defectChangesInSeen := by
        intro d hd
        obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
        obtain ⟨r', hr', hsr'⟩ := hexp.2.1 r hr
        rcases hexp.2.2 r' hr' with hInOld | ⟨r0, hr0, hsr0, hso0, _, _, _⟩
        · have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hInOld hr hsr'; subst heq
          exact ⟨r', hr', hsr, hcov⟩
        · have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr (hsr0.symm.trans hsr'); subst heq
          exact ⟨r', hr', hsr'.trans hsr, fun cid hcid => by rw [hso0]; exact hcov cid hcid⟩
      sm1SeenNodup := by
        intro r' hr'
        rcases hexp.2.2 r' hr' with hInOld | ⟨r, hrOld, _, hso, _, _, _⟩
        · exact hInv.sm1SeenNodup r' hInOld
        · rw [hso]; exact hInv.sm1SeenNodup r hrOld
      branchChangesNodup := hInv.branchChangesNodup
      settledSeqLe := hInv.settledSeqLe
      pendingMetaValid := by
        intro b hb p tgt hph
        obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
        exact ⟨pm1, pm2, pm3, pm4, fun src forms ls cert ca hs rem ht =>
          ⟨(pm5 src forms ls cert ca hs rem ht).1, hAnySrc src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
      custodyValid := hInv.custodyValid
      escapesOccInLedger := hInv.escapesOccInLedger }

def sm1PastDefer (st : SM1State) : Prop :=
  st ≠ .defectDetected ∧ ∀ b c o, st ≠ .deferredActive b c o

def sm1PastDeferMono (sm1s sm1s' : List SM1Record) : Prop :=
  (∀ r ∈ sm1s, ∃ r' ∈ sm1s', r'.source = r.source) ∧
  (∀ r ∈ sm1s, sm1PastDefer r.state → ∀ r' ∈ sm1s', r'.source = r.source → sm1PastDefer r'.state)

theorem sm1PastDeferMono_refl (sm1s : List SM1Record) (hnd : (sm1s.map (·.source)).Nodup) :
    sm1PastDeferMono sm1s sm1s :=
  ⟨fun r hr => ⟨r, hr, rfl⟩, fun r hr hpd r' hr' hsrc => by
    have heq := mem_eq_of_map_nodup hnd hr' hr hsrc; exact heq ▸ hpd⟩

theorem sm1PastDeferMono_trans {a b c : List SM1Record}
    (h1 : sm1PastDeferMono a b) (h2 : sm1PastDeferMono b c) : sm1PastDeferMono a c :=
  ⟨fun r hr => by
    obtain ⟨r1, hr1, hsr1⟩ := h1.1 r hr
    obtain ⟨r2, hr2, hsr2⟩ := h2.1 r1 hr1
    exact ⟨r2, hr2, hsr2.trans hsr1⟩,
   fun r hr hpd r2 hr2 hsr2 => by
    obtain ⟨r1, hr1, hsr1⟩ := h1.1 r hr
    exact h2.2 r1 hr1 (h1.2 r hr hpd r1 hr1 hsr1) r2 hr2 (hsr2.trans hsr1.symm)⟩

theorem sm1StepMono_of_pastDeferMono {sm1s sm1s' : List SM1Record}
    (h : sm1PastDeferMono sm1s sm1s') : sm1StepMono sm1s sm1s' :=
  ⟨fun r hr _ _ hst r' hr' hsrc b' c' o' hdef =>
    (h.2 r hr ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩ r' hr' hsrc).2 b' c' o' hdef,
   fun r hr _ _ hst r' hr' hsrc b' c' o' hdef =>
    (h.2 r hr ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩ r' hr' hsrc).2 b' c' o' hdef⟩

theorem evaluateSingleProposal_preserves
    {ownership : RepoOwnership} {s sExp : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal} {res : ProposalEvalOutcome}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hInvP : CoreInv ownership (stateOfProposalAcc s br defs sm1s sweptHead))
    (hDefShape : defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hExpOwn : sExp.ledger.ownership = s.ledger.ownership)
    (hExpCA : sExp.ledger.changeAuthors = s.ledger.changeAuthors)
    (hExpElimSub : ∀ src pred a, a ∈ defectsAuthorsForSource (takeSnapshot sExp) sExp.ledger src pred →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src)
    (hExpSourceSub : ∀ src (r : SM1Record) a,
      r.source = src →
      (∃ r0 ∈ s.ledger.sm1, r0.source = src ∧ r.seenOccurrences = r0.seenOccurrences) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sExp) sExp.ledger src (some r) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src)
    (hExpNd : (expSm1s.map (·.source)).Nodup)
    (hExpSrcs : ∀ r0 ∈ s.ledger.sm1, ∃ re ∈ expSm1s, re.source = r0.source)
    (hExpSameSeen : ∀ re ∈ expSm1s, ∃ r0 ∈ s.ledger.sm1, re.source = r0.source ∧ re.seenOccurrences = r0.seenOccurrences ∧ re.repairIntroducedCount = r0.repairIntroducedCount)
    (hSm1SameSeen : ∀ r ∈ sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (hSm1WmS : ∀ r ∈ sm1s, (∀ a1 r1, r.state ≠ .ownerAcceptedRisk a1 r1) → ∀ wm, r.watermark = some wm → validWatermarkIn sExp r wm)
    (hNoNewRisk : ∀ d1 ∈ defs, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ sm1s, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0))
    (heval : evaluateSingleProposal s.branchRuns s.ledger br sweptHead defs sm1s expSm1s prop = .ok res) :
    CoreInv ownership (stateOfProposalAcc s br res.defects res.sm1s sweptHead) ∧
    sm1PastDeferMono sm1s res.sm1s ∧
    sm1ExpStepS sExp expSm1s res.expirySm1s ∧
    res.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
    (∀ r ∈ res.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) ∧
    (∀ r ∈ res.sm1s, (∀ a1 r1, r.state ≠ .ownerAcceptedRisk a1 r1) → ∀ wm, r.watermark = some wm → validWatermarkIn sExp r wm) ∧
    (∀ d1 ∈ res.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ res.sm1s, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0)) ∧
    (∃ d, br.defects.find? (fun x => x.defectId == prop.defectId) = some d ∧
      (res.parkReasons = [] →
        validateSnapshotAuthority s.ledger.ownership prop.certifierRecord (stagedProposalReqOwner prop)
          (stagedProposalAuthors s br d prop) (stagedProposalForElim prop)
          "stagedClosures.certifierRecord" = .ok ())) ∧
    (∀ src forms ls cert ca, res.unverifiedCommit? = some (src, forms, ls, cert, ca) →
      src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
      validateSnapshotAuthority s.ledger.ownership cert ca.isSome
        (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ()) ∧
    (res.isImmediateOwnerOnly = true → isImmediateOwnerOnlyShape prop = true) := by
  let sP := stateOfProposalAcc s br defs sm1s sweptHead
  let brP : BranchRunState :=
    { br with
      phase := .sweeping .review [] sweptHead
      defects := defs
      stagedClosures := []
      passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
  have hBrPIn : brP ∈ sP.branchRuns := self_mem_upsertBranchRun s.branchRuns brP
  have hBrPVal := hInvP.branchRunsValid brP hBrPIn
  have hDefsNd : (defs.map (·.defectId)).Nodup := by
    have hAll := hInvP.defectIdsNodup
    rw [List.map_append] at hAll
    have hBrAll := (List.nodup_append.mp hAll).2.1
    rw [List.map_flatMap] at hBrAll
    exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hBrPIn
  have hBrDefsNd : (br.defects.map (·.defectId)).Nodup := by
    have hEq := congrArg (List.map Prod.fst) hDefShape
    simp only [List.map_map] at hEq
    exact hEq ▸ hDefsNd
  unfold evaluateSingleProposal at heval
  cases hfd : defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rw [hfd] at heval; cases heval
  | some d =>
    rw [hfd] at heval; dsimp only at heval
    have hdIn : d ∈ defs := List.mem_of_find?_eq_some hfd
    have hdId : d.defectId = prop.defectId := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == prop.defectId) hfd)
    have hdVal := hBrPVal.2.2.2.2.1 d hdIn
    have hdInBr : ∃ d0, br.defects.find? (fun x => x.defectId == prop.defectId) = some d0 ∧
        d0.defectId = d.defectId ∧ d0.source = d.source ∧ d0.attributedChanges = d.attributedChanges := by
      have hMemTri : (d.defectId, d.source, d.attributedChanges) ∈ br.defects.map (fun x => (x.defectId, x.source, x.attributedChanges)) := by
        rw [← hDefShape]; exact List.mem_map.mpr ⟨d, hdIn, rfl⟩
      obtain ⟨d0, hd0In, hTri⟩ := List.mem_map.mp hMemTri
      injection hTri with h1 h2; injection h2 with h3 h4
      refine ⟨d0, ?_, h1, h3, h4⟩
      rw [← hdId, ← h1]
      exact find?_eq_some_of_mem_nodup (f := ChangeDefect.defectId) hBrDefsNd hd0In
    let authors := activeAuthorsForOccurrence s.ledger br d.attributedChanges
    let elimAuthors := activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br defs d.source
    let forElim : Bool := proposalIsElimination prop
    let sourceWide : Bool := proposalIsSourceWide prop
    let baseCertAuthors := if sourceWide then (elimAuthors ++ authors).eraseDups else authors
    let certAuthors :=
      match prop.fixerActor with
      | some fx => (fx :: baseCertAuthors).eraseDups
      | none => baseCertAuthors
    let requireOwnerForCert := prop.churnAck.isSome
    split at heval
    · cases heval
    · rename_i hCertOkRaw
      have hCertOk : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord requireOwnerForCert certAuthors forElim = .ok () :=
        hCertOkRaw
      have hBaseSubCert : ∀ a ∈ baseCertAuthors, a ∈ certAuthors := by
        intro a ha
        dsimp only [certAuthors]
        cases prop.fixerActor with
        | none => exact ha
        | some fx => rw [mem_eraseDups_iff]; exact List.mem_cons_of_mem fx ha
      cases hfSm : findSM1? sm1s d.source with
      | none => rw [hfSm] at heval; cases heval
      | some sm =>
        rw [hfSm] at heval; dsimp only at heval
        have hsmIn : sm ∈ sm1s := List.mem_of_find?_eq_some hfSm
        have hsmSrc : sm.source = d.source := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == d.source) hfSm)
        let isExplicitOwner := prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive
        cases hInst : evalInstanceProposal s.ledger sweptHead d authors prop isExplicitOwner with
        | error e => rw [hInst] at heval; cases heval
        | ok instRes =>
          rw [hInst] at heval; dsimp only at heval
          cases hSys : evalSystemicProposal s.branchRuns s.ledger br sweptHead d sm authors elimAuthors sm1s expSm1s prop isExplicitOwner instRes.instClosure? with
          | error e => rw [hSys] at heval; cases heval
          | ok sysRes =>
            rw [hSys] at heval
            injection heval with hResEq; subst hResEq
            obtain ⟨hInstCl, hInstReq⟩ := evalInstanceProposal_spec hInst
            have hForElimEq : forElim = stagedProposalForElim prop := rfl
            have hSourceWideEq : sourceWide = stagedProposalSourceWide prop := rfl
            have hElimSubS : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source,
                a ∈ elimAuthors := by
              intro a ha
              exact eliminationAuthors_sub_activeAuthorsForSourceAcrossRuns hInvS br defs d.source
                (s.ledger.sm1.find? (fun r => r.source == d.source))
                (fun r hr => ⟨List.mem_of_find?_eq_some hr, beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == d.source) hr)⟩) a ha
            have hElimSubSP : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (sm1s.find? (fun r => r.source == d.source)),
                a ∈ elimAuthors := by
              intro a ha
              have hEq : a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source (s.ledger.sm1.find? (fun r => r.source == d.source)) := by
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
                  cases hf1 : sm1s.find? (fun r => r.source == d.source) with
                  | none => rw [hf1] at hSeen; cases hSeen
                  | some r1 =>
                    rw [hf1] at hSeen
                    have hr1In := List.mem_of_find?_eq_some hf1
                    have hr1Src : r1.source = d.source := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == d.source) hf1)
                    obtain ⟨r0, hr0In, hsr0, hso0, _⟩ := hSm1SameSeen r1 hr1In
                    have hf0 : s.ledger.sm1.find? (fun r => r.source == d.source) = some r0 := by
                      rw [← hr1Src, hsr0]; exact find?_eq_some_of_mem_nodup hInvS.sm1SourcesNodup hr0In
                    rw [hf0]; dsimp only; rw [← hso0]; exact hSeen
              exact hElimSubS a hEq
            have hDefShape' : (defs.map fun x => if x.defectId == d.defectId then
                { d with
                  instanceClosure := instRes.instClosure?.orElse (fun _ => d.instanceClosure)
                  systemicClosure := sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) } else x).map
                (fun x => (x.defectId, x.source, x.attributedChanges)) =
                defs.map (fun x => (x.defectId, x.source, x.attributedChanges)) := by
              rw [List.map_map]
              apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
              by_cases h : (x.defectId == d.defectId) = true
              · have heq := mem_eq_of_map_nodup hDefsNd hx hdIn (beq_iff_eq.mp h); subst heq
                simp only [h, ↓reduceIte]
              · simp [h]
            have hCertSnap : ∀ (reqOwner : Bool), (reqOwner = true → isExplicitOwner = true) →
                validateSnapshotAuthority s.ledger.ownership prop.certifierRecord reqOwner
                  (stagedProposalAuthors s br d prop) (stagedProposalForElim prop)
                  "stagedClosures.certifierRecord" = .ok () := by
              intro reqOwner hreq
              have hBaseF : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false certAuthors forElim = .ok () :=
                validatePersisted_of_sub hCertOk (fun h => by cases h) (fun _ ha => ha)
              have hBase : validateSnapshotAuthority s.ledger.ownership prop.certifierRecord false certAuthors forElim
                  "stagedClosures.certifierRecord" = .ok () :=
                (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hBaseF
              have hBaseReq : validateSnapshotAuthority s.ledger.ownership prop.certifierRecord reqOwner certAuthors forElim
                  "stagedClosures.certifierRecord" = .ok () := by
                cases reqOwner with
                | false => exact hBase
                | true =>
                  have he := (Bool.and_eq_true _ _).mp (hreq rfl)
                  exact validateSnapshotAuthority_of_explicitOwner _ _ _ _ _ he.1 hBase
              rw [← hForElimEq]
              apply vsa_sub _ hBaseReq
              intro a ha
              unfold stagedProposalAuthors at ha
              rw [← hSourceWideEq] at ha
              have hBaseSub : ∀ x ∈ (if sourceWide then
                  (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
                    lookupLedgerAuthors s.ledger d.attributedChanges (br.changes ++ br.ejectedChanges)).eraseDups
                  else lookupLedgerAuthors s.ledger d.attributedChanges (br.changes ++ br.ejectedChanges)),
                  x ∈ baseCertAuthors := by
                intro x hx
                dsimp only [baseCertAuthors]
                cases hsw : sourceWide with
                | false => simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hx
                | true =>
                  simp only [hsw, ↓reduceIte, mem_eraseDups_iff, List.mem_append] at hx ⊢
                  rcases hx with hx1 | hx2
                  · exact .inl (hElimSubS x hx1)
                  · exact .inr hx2
              dsimp only [certAuthors]
              cases hfx : prop.fixerActor with
              | none => simp only [hfx] at ha; exact hBaseSub a ha
              | some fx =>
                simp only [hfx, mem_eraseDups_iff, List.mem_cons] at ha ⊢
                rcases ha with rfl | ha'
                · exact .inl rfl
                · exact .inr (hBaseSub a ha')
            have hSysProps :
                (sysRes.sm1s.map (·.source)).Nodup ∧
                sm1StepMono sm1s sysRes.sm1s ∧
                sm1ExpStepS sExp expSm1s sysRes.expirySm1s ∧
                (∀ r ∈ sm1s, ∃ r' ∈ sysRes.sm1s, r'.source = r.source ∧ r'.seenOccurrences = r.seenOccurrences ∧ r'.repairIntroducedCount = r.repairIntroducedCount) ∧
                (∀ r' ∈ sysRes.sm1s, r' ∈ sm1s ∨
                  (r'.source = d.source ∧ r'.seenOccurrences = sm.seenOccurrences ∧ r'.repairIntroducedCount = sm.repairIntroducedCount ∧
                   (∀ a0 r0, sm.state ≠ .ownerAcceptedRisk a0 r0) ∧
                   ((r'.watermark = sm.watermark ∧
                     ((∃ b trig, r'.state = .deferredExpired b trig ∧ triggerOccInLedger s.ledger trig) ∨
                      (∃ fm, r'.state = .eliminationFalsified fm d.attributedChanges) ∨
                      (∃ b, r'.state = .deferredActive b prop.certifierRecord sm.seenOccurrences.head ∧
                        sm.state = .defectDetected ∧
                        r'.seenOccurrences.toList = [sm.seenOccurrences.head] ∧
                        r'.repairIntroducedCount = 0 ∧
                        r'.isChronicChurnActive = false ∧
                        validateSnapshotAuthority s.ledger.ownership prop.certifierRecord false elimAuthors false "sm1.deferredActive.certifiedBy" = .ok ()))) ∨
                    (∃ fm sha, r'.state = .eliminatedUpstream fm prop.certifierRecord sha ∧
                      validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false elimAuthors true = .ok () ∧
                      (r'.watermark = sm.watermark ∨
                       ∃ why, r'.watermark = some { source := sm.source, acknowledgedCount := sm.totalDistinctOccurrences, acknowledgedBy := prop.certifierRecord, rationale := why } ∧
                         isExplicitOwner = true)) ∨
                    (∃ rat, r'.state = .ownerAcceptedRisk prop.certifierRecord rat ∧
                      r'.watermark = some { source := sm.source, acknowledgedCount := sm.totalDistinctOccurrences, acknowledgedBy := prop.certifierRecord, rationale := rat } ∧
                      validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord true authors false = .ok () ∧
                      validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger d.source authors prop.certifierRecord sm = .ok ())))) ∧
                (∀ sc, sysRes.sysClosure? = some sc →
                  sc.source = d.source ∧
                  (∀ r1 ∈ sysRes.sm1s, r1.source = d.source → r1.state ≠ .defectDetected) ∧
                  match sc with
                  | .eliminatedUpstream _ _ cert _ =>
                    validatePersistedAuthorityRecord s.ledger.ownership cert false elimAuthors true = .ok ()
                  | .deferredWithinBounds _ _ cert =>
                    validatePersistedAuthorityRecord s.ledger.ownership cert false authors false = .ok ()
                  | .ownerAcceptedRisk _ acc _ =>
                    validatePersistedAuthorityRecord s.ledger.ownership acc true authors false = .ok () ∧
                    (acc = prop.certifierRecord ∧
                      validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger d.source authors prop.certifierRecord sm = .ok () ∧
                      (∃ sm1 ∈ sysRes.sm1s, sm1.source = d.source ∧ ∃ a1 r1, sm1.state = .ownerAcceptedRisk a1 r1) ∨
                     ∃ r0, sm.state = .ownerAcceptedRisk acc r0 ∧
                       (∀ wm, sm.watermark = some wm → wm.acknowledgedBy.actor = acc.actor →
                         validatePersistedAuthorityRecord s.ledger.ownership wm.acknowledgedBy true authors false = .ok ()))) ∧
                (∀ src forms ls cert ca, sysRes.unverifiedCommit? = some (src, forms, ls, cert, ca) →
                  src = d.source ∧ validatePersistedAuthorityRecord s.ledger.ownership cert ca.isSome elimAuthors true = .ok ()) ∧
                ((match prop.systemicAction with | .requestOwnerAcceptedRisk _ => true | _ => false) = true →
                  sysRes.parkReasons = [] → instRes.parkReasons = [] → isExplicitOwner = true) := by
              unfold evalSystemicProposal at hSys
              by_cases hShort : (instRes.instClosure?.isNone && !isExplicitOwner) = true
              · simp only [hShort, ↓reduceIte] at hSys
                injection hSys with heq; subst heq
                refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                  sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                  fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), ?_⟩
                intro hsa hpr _
                cases hact : prop.systemicAction with
                | requestOwnerAcceptedRisk _ => rw [hact] at hpr; cases hpr
                | _ => rw [hact] at hsa; cases hsa
              · simp only [hShort, Bool.false_eq_true, ↓reduceIte] at hSys
                cases hact : prop.systemicAction with
                | keepStanding =>
                  rw [hact] at hSys; injection hSys with heq; subst heq
                  unfold evalKeepStandingSystemic
                  cases hstSm : sm.state with
                  | ownerAcceptedRisk acc rat =>
                    dsimp only
                    cases hAcc : validatePersistedAuthorityRecord s.ledger.ownership acc true (elimAuthors ++ authors).eraseDups false with
                    | error _ =>
                      dsimp only
                      exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                        sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                        fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                    | ok u =>
                      cases u; dsimp only
                      have hAccA : validatePersistedAuthorityRecord s.ledger.ownership acc true authors false = .ok () :=
                        validatePersisted_of_sub hAcc (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))
                      have hNonDef : ∀ r1 ∈ sm1s, r1.source = d.source → r1.state ≠ .defectDetected := by
                        intro r1 hr1 hsr1
                        have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr1 hsmIn (hsr1.trans hsmSrc.symm)
                        rw [heq, hstSm]; intro hc; cases hc
                      cases hWm : sm.watermark with
                      | none =>
                        dsimp only
                        refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                          sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                          fun _ hr => .inl hr, ?_, fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                        intro sc hsc; injection hsc with heq; subst heq
                        exact ⟨rfl, hNonDef, hAccA, .inr ⟨rat, rfl, fun _ hw => by cases hw⟩⟩
                      | some wm =>
                        dsimp only
                        by_cases hActEq : (wm.acknowledgedBy.actor == acc.actor) = true
                        · simp only [hActEq, ↓reduceIte]
                          cases hWmOk : validatePersistedAuthorityRecord s.ledger.ownership wm.acknowledgedBy true (elimAuthors ++ authors).eraseDups false with
                          | error _ =>
                            dsimp only
                            exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                              sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                              fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                          | ok u =>
                            cases u; dsimp only
                            refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                              sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                              fun _ hr => .inl hr, ?_, fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                            intro sc hsc; injection hsc with heq; subst heq
                            refine ⟨rfl, hNonDef, hAccA, .inr ⟨rat, rfl, fun wm' hwm' _ => ?_⟩⟩
                            injection hwm' with hwEq; subst hwEq
                            exact validatePersisted_of_sub hWmOk (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))
                        · simp only [hActEq, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                            sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                            fun _ hr => .inl hr, ?_, fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                          intro sc hsc; injection hsc with heq; subst heq
                          refine ⟨rfl, hNonDef, hAccA, .inr ⟨rat, rfl, fun wm' hwm' haeq => ?_⟩⟩
                          injection hwm' with hwEq; subst hwEq
                          exact absurd (beq_iff_eq.mpr haeq) hActEq
                  | eliminatedUpstream forms cert sha =>
                    dsimp only
                    cases hCertE : validatePersistedAuthorityRecord s.ledger.ownership cert false elimAuthors true with
                    | error _ =>
                      dsimp only
                      let smF := { sm with state := .eliminationFalsified forms d.attributedChanges }
                      have hExpOne : sm1ExpStepS sExp expSm1s (upsertSM1 expSm1s smF) := by
                        obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen sm hsmIn
                        obtain ⟨re, hre, hsre⟩ := hExpSrcs r0 hr0
                        have hreEq : re.source = sm.source := hsre.trans hsr0.symm
                        have hreFields : re.seenOccurrences = sm.seenOccurrences ∧ re.repairIntroducedCount = sm.repairIntroducedCount := by
                          obtain ⟨r0', hr0', hsr0', hso0', hric0'⟩ := hExpSameSeen re hre
                          have heq := mem_eq_of_map_nodup hInvS.sm1SourcesNodup hr0' hr0 (hsr0'.symm.trans hsre); subst heq
                          exact ⟨hso0'.trans hso0.symm, hric0'.trans hric0.symm⟩
                        refine ⟨upsertSM1_sources_nodup hExpNd, fun r hr => ?_, fun r' hr' => ?_⟩
                        · by_cases hs : r.source = sm.source
                          · exact ⟨smF, self_mem_upsertSM1 _ _, hs.symm⟩
                          · exact ⟨r, upsertSM1_preserves_other hr hs, rfl⟩
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · exact .inr ⟨re, hre, hreEq.symm, hreFields.1.symm, hreFields.2.symm,
                              .inr (fun wm hwm => hSm1WmS sm hsmIn (fun _ _ h => by rw [hstSm] at h; cases h) wm hwm),
                              .inr ⟨forms, d.attributedChanges, rfl, by unfold occInLedger; rw [hExpCA]; exact hdVal.2.2.2.1⟩⟩
                          · exact .inl hOld
                      refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_,
                        sm1ExpStepS_if _ hExpOne (sm1ExpStepS_refl sExp expSm1s hExpNd), ?_, ?_,
                        fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                      · refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
                                fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · cases hdef
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · cases hdef
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                      · intro r hr
                        by_cases hs : r.source = sm.source
                        · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                          exact ⟨smF, self_mem_upsertSM1 _ _, rfl, rfl, rfl⟩
                        · exact ⟨r, upsertSM1_preserves_other hr hs, rfl, rfl, rfl⟩
                      · intro r' hr'
                        rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                        · exact .inr ⟨hsmSrc, rfl, rfl, (fun _ _ h => by cases h), .inl ⟨rfl, .inr (.inl ⟨forms, rfl⟩)⟩⟩
                        · exact .inl hOld
                    | ok u =>
                      cases u; dsimp only
                      split
                      · refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                          sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                          fun _ hr => .inl hr, fun sc hsc => ?_, fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                        injection hsc with heq; subst heq
                        refine ⟨rfl, fun r1 hr1 hsr1 => ?_, hCertE⟩
                        have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr1 hsmIn (hsr1.trans hsmSrc.symm)
                        rw [heq, hstSm]; intro hc; cases hc
                      · split
                        · let smF := { sm with state := .eliminationFalsified forms d.attributedChanges }
                          have hExpOne : sm1ExpStepS sExp expSm1s (upsertSM1 expSm1s smF) := by
                            obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen sm hsmIn
                            obtain ⟨re, hre, hsre⟩ := hExpSrcs r0 hr0
                            have hreEq : re.source = sm.source := hsre.trans hsr0.symm
                            have hreFields : re.seenOccurrences = sm.seenOccurrences ∧ re.repairIntroducedCount = sm.repairIntroducedCount := by
                              obtain ⟨r0', hr0', hsr0', hso0', hric0'⟩ := hExpSameSeen re hre
                              have heq := mem_eq_of_map_nodup hInvS.sm1SourcesNodup hr0' hr0 (hsr0'.symm.trans hsre); subst heq
                              exact ⟨hso0'.trans hso0.symm, hric0'.trans hric0.symm⟩
                            refine ⟨upsertSM1_sources_nodup hExpNd, fun r hr => ?_, fun r' hr' => ?_⟩
                            · by_cases hs : r.source = sm.source
                              · exact ⟨smF, self_mem_upsertSM1 _ _, hs.symm⟩
                              · exact ⟨r, upsertSM1_preserves_other hr hs, rfl⟩
                            · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                              · exact .inr ⟨re, hre, hreEq.symm, hreFields.1.symm, hreFields.2.symm,
                                  .inr (fun wm hwm => hSm1WmS sm hsmIn (fun _ _ h => by rw [hstSm] at h; cases h) wm hwm),
                                  .inr ⟨forms, d.attributedChanges, rfl, by unfold occInLedger; rw [hExpCA]; exact hdVal.2.2.2.1⟩⟩
                              · exact .inl hOld
                          refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_,
                            sm1ExpStepS_if _ hExpOne (sm1ExpStepS_refl sExp expSm1s hExpNd), ?_, ?_,
                            fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                          · refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
                                    fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                            · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                              · cases hdef
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                            · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                              · cases hdef
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                          · intro r hr
                            by_cases hs : r.source = sm.source
                            · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                              exact ⟨smF, self_mem_upsertSM1 _ _, rfl, rfl, rfl⟩
                            · exact ⟨r, upsertSM1_preserves_other hr hs, rfl, rfl, rfl⟩
                          · intro r' hr'
                            rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                            · exact .inr ⟨hsmSrc, rfl, rfl, (fun _ _ h => by cases h), .inl ⟨rfl, .inr (.inl ⟨forms, rfl⟩)⟩⟩
                            · exact .inl hOld
                        · exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                            sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                            fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                  | deferredActive bounds cert originOcc =>
                    dsimp only
                    split
                    · cases hv : validatePersistedAuthorityRecord s.ledger.ownership cert false (elimAuthors ++ authors).eraseDups false with
                      | ok u =>
                        cases u; dsimp only
                        refine ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                          sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                          fun _ hr => .inl hr, fun sc hsc => ?_, fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                        injection hsc with heq; subst heq
                        refine ⟨rfl, fun r1 hr1 hsr1 => ?_,
                          validatePersisted_of_sub hv (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))⟩
                        have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr1 hsmIn (hsr1.trans hsmSrc.symm)
                        rw [heq, hstSm]; intro hc; cases hc
                      | error _ =>
                        dsimp only
                        exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                          sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                          fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                    · let trig : DeferralExpiryTrigger :=
                        if d.repairIntroduced then .repairIntroducedDefect d.attributedChanges
                        else if sm.isChronicChurnActive then .chronicChurnBreach sm.unacknowledgedChurn sm.churnThreshold
                        else .recurrenceOnDistinctChange d.attributedChanges
                      have hTrigS : triggerOccInLedger s.ledger trig := by
                        dsimp only [trig]
                        by_cases h1 : d.repairIntroduced = true
                        · simp only [h1, ↓reduceIte]; exact hdVal.2.2.2.1
                        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                          by_cases h2 : sm.isChronicChurnActive = true
                          · simp only [h2, ↓reduceIte]; trivial
                          · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hdVal.2.2.2.1
                      have hTrigExp : triggerOccInLedger sExp.ledger trig := by
                        dsimp only [trig]
                        by_cases h1 : d.repairIntroduced = true
                        · simp only [h1, ↓reduceIte]; unfold triggerOccInLedger occInLedger; rw [hExpCA]; exact hdVal.2.2.2.1
                        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                          by_cases h2 : sm.isChronicChurnActive = true
                          · simp only [h2, ↓reduceIte]; trivial
                          · simp only [h2, Bool.false_eq_true, ↓reduceIte]; unfold triggerOccInLedger occInLedger; rw [hExpCA]; exact hdVal.2.2.2.1
                      let smE := { sm with state := .deferredExpired bounds trig }
                      have hExpOne : sm1ExpStepS sExp expSm1s (upsertSM1 expSm1s smE) := by
                        obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen sm hsmIn
                        obtain ⟨re, hre, hsre⟩ := hExpSrcs r0 hr0
                        have hreEq : re.source = sm.source := hsre.trans hsr0.symm
                        have hreFields : re.seenOccurrences = sm.seenOccurrences ∧ re.repairIntroducedCount = sm.repairIntroducedCount := by
                          obtain ⟨r0', hr0', hsr0', hso0', hric0'⟩ := hExpSameSeen re hre
                          have heq := mem_eq_of_map_nodup hInvS.sm1SourcesNodup hr0' hr0 (hsr0'.symm.trans hsre); subst heq
                          exact ⟨hso0'.trans hso0.symm, hric0'.trans hric0.symm⟩
                        refine ⟨upsertSM1_sources_nodup hExpNd, fun r hr => ?_, fun r' hr' => ?_⟩
                        · by_cases hs : r.source = sm.source
                          · exact ⟨smE, self_mem_upsertSM1 _ _, hs.symm⟩
                          · exact ⟨r, upsertSM1_preserves_other hr hs, rfl⟩
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · exact .inr ⟨re, hre, hreEq.symm, hreFields.1.symm, hreFields.2.symm,
                              .inr (fun wm hwm => hSm1WmS sm hsmIn (fun _ _ h => by rw [hstSm] at h; cases h) wm hwm),
                              .inl ⟨bounds, trig, rfl, hTrigExp⟩⟩
                          · exact .inl hOld
                      refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_,
                        sm1ExpStepS_if _ hExpOne (sm1ExpStepS_refl sExp expSm1s hExpNd), ?_, ?_,
                        fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                      · refine ⟨fun r hr pb tr hst r' hr' hsrc b' c' o' hdef => ?_,
                                fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · cases hdef
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · cases hdef
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                      · intro r hr
                        by_cases hs : r.source = sm.source
                        · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                          exact ⟨smE, self_mem_upsertSM1 _ _, rfl, rfl, rfl⟩
                        · exact ⟨r, upsertSM1_preserves_other hr hs, rfl, rfl, rfl⟩
                      · intro r' hr'
                        rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                        · exact .inr ⟨hsmSrc, rfl, rfl, (fun _ _ h => by cases h), .inl ⟨rfl, .inl ⟨bounds, trig, rfl, hTrigS⟩⟩⟩
                        · exact .inl hOld
                  | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ | defectDetected =>
                    exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                      sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                      fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                | proposeEliminatedUpstream forms landedSha =>
                  rw [hact] at hSys
                  unfold evalProposeEliminatedSystemic at hSys
                  by_cases hReqO : (sm.requiresOwnerResolution && !isExplicitOwner) = true
                  · simp only [hReqO, ↓reduceIte] at hSys; injection hSys with heq; subst heq
                    exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                      sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                      fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                  · simp only [hReqO, Bool.false_eq_true, ↓reduceIte] at hSys
                    cases hApp : sm1ApplyEliminatedUpstream sm d.attributedChanges d.repairIntroduced forms landedSha prop.certifierRecord prop.churnAck with
                    | error e => rw [hApp] at hSys; cases hSys
                    | ok pair =>
                      rcases pair with ⟨sm', sc⟩
                      rw [hApp] at hSys; dsimp only at hSys
                      split at hSys
                      · cases hSys
                      · rename_i hFinC
                        injection hSys with heq; subst heq
                        have hfeT : forElim = true := by simp [forElim, proposalIsElimination, hact]
                        have hswT : sourceWide = true := by simp [sourceWide, proposalIsSourceWide, proposalIsElimination, hact]
                        have hElimSubCert : ∀ a ∈ elimAuthors, a ∈ certAuthors := fun a ha =>
                          hBaseSubCert a (by simp only [baseCertAuthors, hswT, ↓reduceIte, mem_eraseDups_iff]; exact List.mem_append_left _ ha)
                        have hCertElimCa : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord prop.churnAck.isSome elimAuthors true = .ok () :=
                          validatePersisted_of_sub (hfeT ▸ hCertOk) (fun hr => hr) hElimSubCert
                        have hCertElim : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false elimAuthors true = .ok () :=
                          validatePersisted_of_sub hCertElimCa (fun h => by cases h) (fun _ ha => ha)
                        have hAppSpec : sm'.source = sm.source ∧ sm'.seenOccurrences = sm.seenOccurrences ∧
                            sm'.repairIntroducedCount = sm.repairIntroducedCount ∧
                            (∀ a0 r0, sm.state ≠ .ownerAcceptedRisk a0 r0) ∧
                            sm'.state ≠ .defectDetected ∧
                            (sm' = sm ∧ (∃ fm cert sha, sc = .eliminatedUpstream sm.source fm cert sha ∧
                              validatePersistedAuthorityRecord s.ledger.ownership cert false elimAuthors true = .ok ()) ∨
                             (sc = .eliminatedUpstream sm.source forms prop.certifierRecord landedSha ∧
                              sm'.state = .eliminatedUpstream forms prop.certifierRecord landedSha ∧
                              (sm'.watermark = sm.watermark ∨
                               ∃ why, sm'.watermark = some { source := sm.source, acknowledgedCount := sm.totalDistinctOccurrences, acknowledgedBy := prop.certifierRecord, rationale := why } ∧
                                 isExplicitOwner = true))) := by
                          unfold sm1ApplyEliminatedUpstream at hApp
                          cases hstSm : sm.state with
                          | ownerAcceptedRisk _ _ => rw [hstSm] at hApp; cases hApp
                          | eliminatedUpstream exF exC exS =>
                            rw [hstSm] at hApp; dsimp only at hApp
                            split at hApp
                            · injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                              exact ⟨rfl, rfl, rfl, (fun _ _ h => by cases h), (by rw [hstSm]; intro hc; cases hc), .inl ⟨rfl, exF, exC, exS, rfl, hFinC⟩⟩
                            · split at hApp
                              · injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                                exact ⟨rfl, rfl, rfl, (fun _ _ h => by cases h), (by rw [hstSm]; intro hc; cases hc), .inl ⟨rfl, exF, exC, exS, rfl, hFinC⟩⟩
                              · cases hApp
                          | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                            rw [hstSm] at hApp; dsimp only at hApp
                            split at hApp
                            · cases hApp
                            · split at hApp
                              · cases hApp
                              · rename_i wm' hwm
                                injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                                refine ⟨rfl, rfl, rfl, (fun _ _ h => by cases h), (by intro hc; cases hc), .inr ⟨rfl, rfl, ?_⟩⟩
                                cases ho : (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) with
                                | false => rw [ho] at hwm; injection hwm with hw; exact .inl hw.symm
                                | true =>
                                  cases hca : prop.churnAck with
                                  | none =>
                                    rw [ho, hca] at hwm; dsimp only at hwm
                                    split at hwm
                                    · cases hwm
                                    · injection hwm with hw; exact .inl hw.symm
                                  | some why =>
                                    rw [ho, hca] at hwm; injection hwm with hw
                                    exact .inr ⟨why, hw.symm, ho⟩
                        refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_, sm1ExpStepS_refl sExp expSm1s hExpNd, ?_, ?_, ?_, ?_, fun h => (by cases h)⟩
                        · refine ⟨fun r hr pb tr hst r' hr' hsrc b' c' o' hdef => ?_,
                                  fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                          · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                            · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, hst', _⟩
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                              · rw [hst'] at hdef; cases hdef
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                          · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                            · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, hst', _⟩
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                              · rw [hst'] at hdef; cases hdef
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                        · intro r hr
                          by_cases hs : r.source = sm.source
                          · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                            exact ⟨sm', self_mem_upsertSM1 _ _, hAppSpec.1, hAppSpec.2.1, hAppSpec.2.2.1⟩
                          · exact ⟨r, upsertSM1_preserves_other hr (by rw [hAppSpec.1]; exact hs), rfl, rfl, rfl⟩
                        · intro r' hr'
                          rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, hst', hwm'⟩
                            · exact .inl hsmIn
                            · exact .inr ⟨hAppSpec.1.trans hsmSrc, hAppSpec.2.1, hAppSpec.2.2.1, hAppSpec.2.2.2.1, .inr (.inl ⟨forms, landedSha, hst', hCertElim, hwm'⟩)⟩
                          · exact .inl hOld
                        · intro sc' hsc'; injection hsc' with heq; subst heq
                          have hNonDef : ∀ r1 ∈ upsertSM1 sm1s sm', r1.source = d.source → r1.state ≠ .defectDetected := by
                            intro r1 hr1 hsr1
                            have heq := mem_eq_of_map_nodup (upsertSM1_sources_nodup hInvP.sm1SourcesNodup) hr1 (self_mem_upsertSM1 _ _)
                              (hsr1.trans (hAppSpec.1.trans hsmSrc).symm)
                            rw [heq]; exact hAppSpec.2.2.2.2.1
                          rcases hAppSpec.2.2.2.2.2 with ⟨_, fm, cert, sha, rfl, hcOk⟩ | ⟨rfl, _, _⟩
                          · exact ⟨hsmSrc, hNonDef, hcOk⟩
                          · exact ⟨hsmSrc, hNonDef, hCertElim⟩
                        · intro src forms' ls cert ca hu
                          split at hu
                          · injection hu with hp; injection hp with h1 h2; injection h2 with _ h3; injection h3 with _ h4; injection h4 with h5 h6
                            subst h1; subst h5; subst h6; exact ⟨rfl, hCertElimCa⟩
                          · cases hu
                | proposeDeferredWithinBounds bounds =>
                  rw [hact] at hSys; dsimp only at hSys
                  unfold evalProposeDeferredSystemic at hSys
                  cases hApp : sm1ApplyDeferredWithinBounds sm d.attributedChanges d.repairIntroduced bounds prop.certifierRecord with
                  | error e =>
                    rw [hApp] at hSys
                    cases e <;> try cases hSys
                    all_goals
                      exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                        sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                        fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                  | ok pair =>
                    rcases pair with ⟨sm', sc⟩
                    rw [hApp] at hSys; dsimp only at hSys
                    split at hSys
                    · cases hSys
                    · rename_i hFinC
                      injection hSys with heq; subst heq
                      have hAppSpec : sm'.source = sm.source ∧ sm'.seenOccurrences = sm.seenOccurrences ∧
                          sm'.repairIntroducedCount = sm.repairIntroducedCount ∧ sm'.watermark = sm.watermark ∧
                          sm'.state ≠ .defectDetected ∧
                          ((sm' = sm ∧ ∃ b c, sc = .deferredWithinBounds sm.source b c ∧
                              validatePersistedAuthorityRecord s.ledger.ownership c false authors false = .ok ()) ∨
                           (sm.state = .defectDetected ∧
                            sm' = { sm with state := .deferredActive bounds prop.certifierRecord sm.seenOccurrences.head } ∧
                            sc = .deferredWithinBounds sm.source bounds prop.certifierRecord ∧
                            sm'.seenOccurrences.toList = [sm.seenOccurrences.head] ∧
                            sm'.repairIntroducedCount = 0 ∧
                            sm'.isChronicChurnActive = false ∧
                            validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false authors false = .ok () ∧
                            validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false elimAuthors false = .ok ())) := by
                        unfold sm1ApplyDeferredWithinBounds at hApp
                        cases hstSm : sm.state with
                        | defectDetected =>
                          rw [hstSm] at hApp; dsimp only at hApp
                          by_cases hChr : sm.isChronicChurnActive = true
                          · simp only [hChr, ↓reduceIte] at hApp; cases hApp
                          · simp only [hChr, Bool.false_eq_true, ↓reduceIte] at hApp
                            have hChrF : sm.isChronicChurnActive = false := Bool.eq_false_iff.mpr hChr
                            by_cases hRec : (sm.hasRecurred || !sm.seenOccurrences.tail.isEmpty || !occurrenceCoveredBy sm.seenOccurrences.head d.attributedChanges) = true
                            · simp only [hRec, ↓reduceIte] at hApp; cases hApp
                            · simp only [hRec, Bool.false_eq_true, ↓reduceIte] at hApp
                              injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                              have hRecF : (sm.hasRecurred || !sm.seenOccurrences.tail.isEmpty || !occurrenceCoveredBy sm.seenOccurrences.head d.attributedChanges) = false :=
                                Bool.eq_false_iff.mpr hRec
                              have hOr1 := Bool.or_eq_false_iff.mp hRecF
                              have hOr2 := Bool.or_eq_false_iff.mp hOr1.1
                              have hHasRecF : sm.hasRecurred = false := hOr2.1
                              have hTailEmp : sm.seenOccurrences.tail.isEmpty = true := by
                                cases hte : sm.seenOccurrences.tail.isEmpty
                                · rw [hte] at hOr2; simp at hOr2
                                · rfl
                              have hTailNil : sm.seenOccurrences.tail = [] := List.isEmpty_iff.mp hTailEmp
                              have hSeenList : sm.seenOccurrences.toList = [sm.seenOccurrences.head] := by
                                unfold NonEmptyList.toList; rw [hTailNil]
                              have hRic0 : sm.repairIntroducedCount = 0 := by
                                unfold SM1Record.hasRecurred SM1Record.totalDistinctOccurrences NonEmptyList.length at hHasRecF
                                rw [hTailNil] at hHasRecF
                                simp only [List.length_nil, decide_eq_false_iff_not] at hHasRecF
                                omega
                              have hFinA : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false authors false = .ok () :=
                                validatePersisted_of_sub hFinC (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))
                              have hFinE : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord false elimAuthors false = .ok () :=
                                validatePersisted_of_sub hFinC (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_left _ ha))
                              have hChrF' : ({ sm with state := SM1State.deferredActive bounds prop.certifierRecord sm.seenOccurrences.head }).isChronicChurnActive = false := by
                                unfold SM1Record.isChronicChurnActive SM1Record.unacknowledgedChurn SM1Record.totalDistinctOccurrences at hChrF ⊢
                                rw [hstSm] at hChrF
                                exact hChrF
                              exact ⟨rfl, rfl, rfl, rfl, (by intro hc; cases hc), .inr ⟨rfl, rfl, rfl, hSeenList, hRic0, hChrF', hFinA, hFinE⟩⟩
                        | deferredActive exB exC exO =>
                          rw [hstSm] at hApp; dsimp only at hApp
                          split at hApp
                          · injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                            have hFinA : validatePersistedAuthorityRecord s.ledger.ownership exC false authors false = .ok () :=
                              validatePersisted_of_sub hFinC (fun hr => hr) (fun a ha => (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ ha))
                            exact ⟨rfl, rfl, rfl, rfl, (by rw [hstSm]; intro hc; cases hc), .inl ⟨rfl, exB, exC, rfl, hFinA⟩⟩
                          · cases hApp
                        | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ | eliminatedUpstream _ _ _ | ownerAcceptedRisk _ _ =>
                          rw [hstSm] at hApp; cases hApp
                      refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_, sm1ExpStepS_refl sExp expSm1s hExpNd, ?_, ?_, ?_,
                        fun _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
                      · refine ⟨fun r hr pb tr hst r' hr' hsrc b' c' o' hdef => ?_,
                                fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨hstDef, _, _, _, _, _, _, _⟩
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr (hAppSpec.1.symm.trans hsrc); subst this; rw [hstDef] at hst; cases hst
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                          · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨hstDef, _, _, _, _, _, _, _⟩
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                            · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr (hAppSpec.1.symm.trans hsrc); subst this; rw [hstDef] at hst; cases hst
                          · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                      · intro r hr
                        by_cases hs : r.source = sm.source
                        · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                          exact ⟨sm', self_mem_upsertSM1 _ _, hAppSpec.1, hAppSpec.2.1, hAppSpec.2.2.1⟩
                        · exact ⟨r, upsertSM1_preserves_other hr (by rw [hAppSpec.1]; exact hs), rfl, rfl, rfl⟩
                      · intro r' hr'
                        rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                        · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨hstDef, rfl, _, hSeenL, hRic0, hChrF', _, hcOkE⟩
                          · exact .inl hsmIn
                          · exact .inr ⟨hsmSrc, rfl, rfl, (fun _ _ h => by rw [hstDef] at h; cases h),
                              .inl ⟨rfl, .inr (.inr ⟨bounds, rfl, hstDef, hSeenL, hRic0, hChrF',
                                (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hcOkE⟩)⟩⟩
                        · exact .inl hOld
                      · intro sc' hsc'; injection hsc' with heq; subst heq
                        have hNonDef : ∀ r1 ∈ upsertSM1 sm1s sm', r1.source = d.source → r1.state ≠ .defectDetected := by
                          intro r1 hr1 hsr1
                          have heq := mem_eq_of_map_nodup (upsertSM1_sources_nodup hInvP.sm1SourcesNodup) hr1 (self_mem_upsertSM1 _ _)
                            (hsr1.trans (hAppSpec.1.trans hsmSrc).symm)
                          rw [heq]; exact hAppSpec.2.2.2.2.1
                        rcases hAppSpec.2.2.2.2.2 with ⟨_, b, c, rfl, hcOk⟩ | ⟨_, _, rfl, _, _, _, hcOk, _⟩
                        · exact ⟨hsmSrc, hNonDef, hcOk⟩
                        · exact ⟨hsmSrc, hNonDef, hcOk⟩
                | requestOwnerAcceptedRisk rat =>
                  rw [hact] at hSys
                  cases ho : isExplicitOwner with
                  | false =>
                    rw [ho] at hSys; simp only [Bool.false_eq_true, ↓reduceIte] at hSys
                    injection hSys with heq; subst heq
                    exact ⟨hInvP.sm1SourcesNodup, sm1StepMono_refl sm1s hInvP.sm1SourcesNodup,
                      sm1ExpStepS_refl sExp expSm1s hExpNd, fun r hr => ⟨r, hr, rfl, rfl, rfl⟩,
                      fun _ hr => .inl hr, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ hp _ => by cases hp⟩
                  | true =>
                    rw [ho] at hSys; simp only [↓reduceIte] at hSys
                    cases hV1 : validatePersistedAuthorityRecord s.ledger.ownership prop.certifierRecord true authors false with
                    | error e => rw [hV1] at hSys; cases hSys
                    | ok u =>
                      cases u; rw [hV1] at hSys; dsimp only at hSys
                      cases hVC : validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger d.source authors prop.certifierRecord sm with
                      | error e => rw [hVC] at hSys; cases hSys
                      | ok u2 =>
                        cases u2; rw [hVC] at hSys; dsimp only at hSys
                        cases hApp : sm1ApplyOwnerAcceptedRisk sm prop.certifierRecord rat with
                        | error e => rw [hApp] at hSys; cases hSys
                        | ok pair =>
                          rcases pair with ⟨sm', sc⟩
                          rw [hApp] at hSys; injection hSys with heq; subst heq
                          have hAppSpec : sm'.source = sm.source ∧ sm'.seenOccurrences = sm.seenOccurrences ∧
                              sm'.repairIntroducedCount = sm.repairIntroducedCount ∧
                              sc = .ownerAcceptedRisk sm.source prop.certifierRecord rat ∧
                              sm'.state ≠ .defectDetected ∧
                              ((sm' = sm ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
                               ((∀ a0 r0, sm.state ≠ .ownerAcceptedRisk a0 r0) ∧
                                sm'.state = .ownerAcceptedRisk prop.certifierRecord rat ∧
                                sm'.watermark = some { source := sm.source, acknowledgedCount := sm.totalDistinctOccurrences, acknowledgedBy := prop.certifierRecord, rationale := rat })) := by
                            unfold sm1ApplyOwnerAcceptedRisk at hApp
                            split at hApp
                            · cases hApp
                            · cases hstSm : sm.state with
                              | eliminatedUpstream _ _ _ => rw [hstSm] at hApp; cases hApp
                              | ownerAcceptedRisk a1 r1 =>
                                rw [hstSm] at hApp; injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                                exact ⟨rfl, rfl, rfl, rfl, (by rw [hstSm]; intro hc; cases hc), .inl ⟨rfl, a1, r1, rfl⟩⟩
                              | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                                rw [hstSm] at hApp; injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                                exact ⟨rfl, rfl, rfl, rfl, (by intro hc; cases hc), .inr ⟨(fun _ _ h => by cases h), rfl, rfl⟩⟩
                          refine ⟨upsertSM1_sources_nodup hInvP.sm1SourcesNodup, ?_, sm1ExpStepS_refl sExp expSm1s hExpNd, ?_, ?_, ?_,
                            fun _ _ _ _ _ h => (by cases h), fun _ _ _ => rfl⟩
                          · refine ⟨fun r hr pb tr hst r' hr' hsrc b' c' o' hdef => ?_,
                                    fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
                            · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                              · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, hst', _⟩
                                · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                                · rw [hst'] at hdef; cases hdef
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                            · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                              · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, hst', _⟩
                                · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsmIn hr hsrc; subst this; rw [hst] at hdef; cases hdef
                                · rw [hst'] at hdef; cases hdef
                              · have := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
                          · intro r hr
                            by_cases hs : r.source = sm.source
                            · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn hs; subst heq
                              exact ⟨sm', self_mem_upsertSM1 _ _, hAppSpec.1, hAppSpec.2.1, hAppSpec.2.2.1⟩
                            · exact ⟨r, upsertSM1_preserves_other hr (by rw [hAppSpec.1]; exact hs), rfl, rfl, rfl⟩
                          · intro r' hr'
                            rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                            · rcases hAppSpec.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨hNotR, hst', hwm'⟩
                              · exact .inl hsmIn
                              · exact .inr ⟨hAppSpec.1.trans hsmSrc, hAppSpec.2.1, hAppSpec.2.2.1, hNotR, .inr (.inr ⟨rat, hst', hwm', rfl, rfl⟩)⟩
                            · exact .inl hOld
                          · intro sc' hsc'; injection hsc' with heq; subst heq
                            rw [hAppSpec.2.2.2.1]
                            have hNonDef : ∀ r1 ∈ upsertSM1 sm1s sm', r1.source = d.source → r1.state ≠ .defectDetected := by
                              intro r1 hr1 hsr1
                              have heq := mem_eq_of_map_nodup (upsertSM1_sources_nodup hInvP.sm1SourcesNodup) hr1 (self_mem_upsertSM1 _ _)
                                (hsr1.trans (hAppSpec.1.trans hsmSrc).symm)
                              rw [heq]; exact hAppSpec.2.2.2.2.1
                            refine ⟨hsmSrc, hNonDef, hV1, .inl ⟨rfl, rfl, ?_⟩⟩
                            rcases hAppSpec.2.2.2.2.2 with ⟨rfl, a1, r1, hst1⟩ | ⟨_, hst', _⟩
                            · exact ⟨sm', self_mem_upsertSM1 _ _, hsmSrc, a1, r1, hst1⟩
                            · exact ⟨sm', self_mem_upsertSM1 _ _, hAppSpec.1.trans hsmSrc, prop.certifierRecord, rat, hst'⟩
            obtain ⟨hSm1Nd', _, hExpStep, hSm1Pres, hSm1Cases, hSysCl, hUnvOk, hReqOwnerSys⟩ := hSysProps
            let updatedDef : ChangeDefect :=
              { d with
                instanceClosure := instRes.instClosure?.orElse (fun _ => d.instanceClosure)
                systemicClosure := sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) }
            let defs' := defs.map fun x => if x.defectId == d.defectId then updatedDef else x
            let sNew := stateOfProposalAcc s br defs' sysRes.sm1s sweptHead
            let brNew : BranchRunState :=
              { br with
                phase := .sweeping .review [] sweptHead
                defects := defs'
                stagedClosures := []
                passedWithOverride := hasActiveShippedException defs' || br.ciOverrideRationale.isSome }
            have hUpNew : sNew.branchRuns = upsertBranchRun sP.branchRuns brNew := by
              have h1 := upsertBranchRun_replace_map (runs := s.branchRuns) (br := br) (br' := brNew) hbr rfl
              have h2 := upsertBranchRun_replace_map (runs := s.branchRuns) (br := br) (br' := brP) hbr rfl
              have h3 := upsertBranchRun_replace_map (runs := sP.branchRuns) (br := brP) (br' := brNew) hBrPIn rfl
              change upsertBranchRun s.branchRuns brNew = upsertBranchRun sP.branchRuns brNew
              rw [h1, h3]
              change List.map _ s.branchRuns = List.map _ (upsertBranchRun s.branchRuns brP)
              rw [h2, List.map_map]
              apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
              by_cases h : (b.branch.branch == br.branch.branch) = true
              · simp [h, brP, brNew]
              · simp [h, brP]
            have hElimNewEq : ∀ src a,
                a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger src (sysRes.sm1s.find? (fun r => r.source == src)) →
                a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src (sm1s.find? (fun r => r.source == src)) := by
              intro src a ha
              unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
              rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
              rcases ha with hActEj | hSeen
              · left
                rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
                rcases hActEj with hAct | hEj
                · left
                  obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
                  rw [List.mem_filter] at hbF
                  rw [hUpNew] at hbF
                  rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hbF.1 with rfl | ⟨hbOld, _⟩
                  · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                    rw [List.mem_filter] at hd'F
                    obtain ⟨x, hxIn, rfl⟩ := List.mem_map.mp hd'F.1
                    by_cases hx : (x.defectId == d.defectId) = true
                    · have heq := mem_eq_of_map_nodup hDefsNd hxIn hdIn (beq_iff_eq.mp hx); subst heq
                      simp only [hx, ↓reduceIte] at hd'F haD
                      exact List.mem_flatMap.mpr ⟨brP, List.mem_filter.mpr ⟨hBrPIn, rfl⟩,
                        List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hxIn, hd'F.2⟩, haD⟩⟩
                    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hd'F haD
                      exact List.mem_flatMap.mpr ⟨brP, List.mem_filter.mpr ⟨hBrPIn, rfl⟩,
                        List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hxIn, hd'F.2⟩, haD⟩⟩
                  · exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩, hdB⟩
                · exact .inr hEj
              · right
                cases hf' : sysRes.sm1s.find? (fun r => r.source == src) with
                | none => rw [hf'] at hSeen; cases hSeen
                | some r' =>
                  rw [hf'] at hSeen
                  have hr'In := List.mem_of_find?_eq_some hf'
                  have hr'Src : r'.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf')
                  rcases hSm1Cases r' hr'In with hInOld | ⟨hsrD, hsoEq, _, _, _⟩
                  · have hf0 : sm1s.find? (fun r => r.source == src) = some r' := by
                      rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hInOld
                    rw [hf0]; exact hSeen
                  · have hf0 : sm1s.find? (fun r => r.source == src) = some sm := by
                      rw [← hr'Src, hsrD, ← hsmSrc]; exact find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hsmIn
                    rw [hf0]; dsimp only; rw [← hsoEq]; exact hSeen
            have hDefPSubElim : ∀ pred a,
                a ∈ defectsAuthorsForSource (takeSnapshot sP) sP.ledger d.source pred → a ∈ elimAuthors := by
              intro pred a ha
              have h1 := defectsAuthorsForSource_sub_activeAuthorsForSourceAcrossRuns hInvP br defs d.source pred a ha
              unfold activeAuthorsForSourceAcrossRuns at h1
              unfold elimAuthors activeAuthorsForSourceAcrossRuns
              rw [mem_eraseDups_iff] at h1 ⊢
              rcases List.mem_append.mp h1 with hL | hSeen
              · apply List.mem_append_left
                rcases List.mem_append.mp hL with hLL | hEj
                · apply List.mem_append_left
                  rcases List.mem_append.mp hLL with hCur | hOther
                  · exact List.mem_append_left _ hCur
                  · apply List.mem_append_right
                    obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hOther
                    rw [List.mem_filter] at hbF
                    have hb12 := (Bool.and_eq_true _ _).mp hbF.2
                    rcases (mem_upsertBranchRun_replace_iff hbr hInvS.branchNamesNodup (br' := brP) rfl b).mp hbF.1 with rfl | ⟨hbOld, _⟩
                    · simp [brP] at hb12
                    · exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hbF.2⟩, hdB⟩
                · exact List.mem_append_right _ hEj
              · apply List.mem_append_right
                obtain ⟨r1, hr1F, hocc1⟩ := List.mem_flatMap.mp hSeen
                rw [List.mem_filter] at hr1F
                obtain ⟨r0, hr0In, hsr0, hso0, _⟩ := hSm1SameSeen r1 hr1F.1
                exact List.mem_flatMap.mpr ⟨r0, List.mem_filter.mpr ⟨hr0In, by rw [← hsr0]; exact hr1F.2⟩, by rw [← hso0]; exact hocc1⟩
            have hDefNewBound : ∀ src (pred : ChangeDefect → Bool) a,
                a ∈ defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger src pred →
                a ∈ defectsAuthorsForSource (takeSnapshot sP) sP.ledger src pred ∨
                (src = d.source ∧ pred updatedDef = true ∧ a ∈ authors) := by
              intro src pred a ha
              unfold defectsAuthorsForSource takeSnapshot at ha
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rcases ha with hEj | hBr
              · left; unfold defectsAuthorsForSource takeSnapshot; rw [mem_eraseDups_iff, List.mem_append]; exact .inl hEj
              · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                rw [hUpNew] at hbIn
                rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
                · obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                  rw [List.mem_filter] at hd'F
                  obtain ⟨x, hxIn, rfl⟩ := List.mem_map.mp hd'F.1
                  by_cases hx : (x.defectId == d.defectId) = true
                  · have heq := mem_eq_of_map_nodup hDefsNd hxIn hdIn (beq_iff_eq.mp hx); subst heq
                    simp only [hx, ↓reduceIte] at hd'F haD
                    have h12 := (Bool.and_eq_true _ _).mp hd'F.2
                    exact .inr ⟨(beq_iff_eq.mp h12.1).symm, h12.2, haD⟩
                  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hd'F haD
                    left; unfold defectsAuthorsForSource takeSnapshot; rw [mem_eraseDups_iff, List.mem_append]
                    exact .inr (List.mem_flatMap.mpr ⟨brP, hBrPIn, List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hxIn, hd'F.2⟩, haD⟩⟩)
                · left; unfold defectsAuthorsForSource takeSnapshot; rw [mem_eraseDups_iff, List.mem_append]
                  exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, hdB⟩)
            have hSm1AnyMono : ∀ src, sm1s.any (fun r => r.source == src) = true →
                sysRes.sm1s.any (fun r => r.source == src) = true := by
              intro src h
              obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
              obtain ⟨r', hr', hsr', _, _⟩ := hSm1Pres r hr
              exact List.any_eq_true.mpr ⟨r', hr', by simpa [hsr'] using hsr⟩
            have hNonDefPres : ∀ src r', sysRes.sm1s.find? (fun x => x.source == src) = some r' →
                (∀ r0, sm1s.find? (fun x => x.source == src) = some r0 → r0.state ≠ .defectDetected) →
                r'.state ≠ .defectDetected := by
              intro src r' hfr' hOld
              have hr'Mem := List.mem_of_find?_eq_some hfr'
              have hr'Src : r'.source = src := beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == src) hfr')
              rcases hSm1Cases r' hr'Mem with hInOld | ⟨_, _, _, _, hNewCase⟩
              · exact hOld r' (by rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hInOld)
              · rcases hNewCase with ⟨_, ⟨_, _, hst, _⟩ | ⟨_, hst⟩ | ⟨_, hst, _, _, _, _, _⟩⟩ | ⟨_, _, hst, _, _⟩ | ⟨_, hst, _, _, _⟩ <;>
                  (rw [hst]; intro hc; cases hc)
            have hSrcWideSub : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some sm),
                a ∈ sourceWideAuthorsInRuns s.branchRuns s.ledger d.source sm := by
              intro a ha
              unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
              unfold sourceWideAuthorsInRuns
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rw [mem_eraseDups_iff]
              rcases ha with hActEj | hSeen
              · rw [mem_eraseDups_iff, List.mem_append] at hActEj
                rcases hActEj with hAct | hEj
                · apply List.mem_append_left; apply List.mem_append_left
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
                · exact List.mem_append_left _ (List.mem_append_right _ hEj)
              · exact List.mem_append_right _ hSeen
            have hCoreNew : CoreInv ownership sNew := by
              have hUpdDefValid : defectValid sNew.ledger (brNew.changes ++ brNew.ejectedChanges) updatedDef := by
                obtain ⟨v1, v2, v3, v4, v5⟩ := hdVal.2
                refine ⟨v1, hSm1AnyMono d.source v2, v3, ?_, ?_⟩
                · intro r app rat attr hic
                  change instRes.instClosure?.orElse (fun _ => d.instanceClosure) = _ at hic
                  cases hi : instRes.instClosure? with
                  | none =>
                    rw [hi] at hic; exact v4 r app rat attr hic
                  | some ic =>
                    rw [hi] at hic; injection hic with heq; subst heq
                    rcases hInstCl r app rat attr hi with hdic | ⟨hr, happ, hat, hv⟩
                    · exact v4 r app rat attr hdic
                    · subst hr; subst happ; subst hat
                      refine ⟨rfl, nel_all_iff _ _ |>.mpr fun c hc => (nel_contains_iff_mem _ _).mpr hc, v3, ?_⟩
                      have hvS := (validatePersisted_iff_snapshot _ _ _ _ _ "scopedShippedException.approvedBy").mp hv
                      exact vsa_sub (fun a ha => by
                        rw [mem_eraseDups_iff, List.mem_append] at ha
                        rcases ha with h1 | h2
                        · exact h1
                        · exact h2) hvS
                · intro sc hsc
                  change sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) = _ at hsc
                  cases hs : sysRes.sysClosure? with
                  | none =>
                    rw [hs] at hsc
                    exact ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres d.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩
                  | some sc' =>
                    rw [hs] at hsc; injection hsc with heq; subst heq
                    obtain ⟨hsrc, hNonDef, hscOk⟩ := hSysCl sc' hs
                    refine ⟨hsrc, fun r' hfr' => hNonDef r' (List.mem_of_find?_eq_some hfr')
                      (beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == d.source) hfr')), ?_⟩
                    cases sc' with
                    | eliminatedUpstream _ _ cert _ =>
                      have hSubA : ∀ a ∈ lookupLedgerAuthors s.ledger d.attributedChanges (br.changes ++ br.ejectedChanges), a ∈ elimAuthors := by
                        intro a ha
                        unfold elimAuthors activeAuthorsForSourceAcrossRuns
                        rw [mem_eraseDups_iff]
                        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                        exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, beq_self_eq_true _⟩, ha⟩
                      exact vsa_of_sub ((validatePersisted_iff_snapshot _ _ _ _ _ _).mp hscOk) hSubA
                    | deferredWithinBounds _ _ cert =>
                      exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hscOk
                    | ownerAcceptedRisk _ acc _ =>
                      exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hscOk.1
              have hCheckCompatNewDef : ∀ (rec : PersistedAuthorityRecord) (reqOwner : Bool) (ctx : String) (r0 : SM1Record),
                  r0.source = d.source →
                  r0 ∈ sm1s →
                  r0 ∈ sysRes.sm1s →
                  validateSnapshotAuthority s.ledger.ownership rec reqOwner
                    (eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some r0) ++
                      defectsAuthorsForSource (takeSnapshot sP) sP.ledger d.source fun x =>
                        match x.systemicClosure with
                        | some (.ownerAcceptedRisk _ acc _) => acc.actor == rec.actor
                        | _ => false).eraseDups false ctx = .ok () →
                  (∀ sc, updatedDef.systemicClosure = some sc →
                     (match sc with | .ownerAcceptedRisk _ acc _ => acc.actor == rec.actor | _ => false) = true →
                     validateSnapshotAuthority s.ledger.ownership rec reqOwner authors false ctx = .ok ()) →
                  validateSnapshotAuthority s.ledger.ownership rec reqOwner
                    (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger d.source (some r0) ++
                      defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger d.source fun x =>
                        match x.systemicClosure with
                        | some (.ownerAcceptedRisk _ acc _) => acc.actor == rec.actor
                        | _ => false).eraseDups false ctx = .ok () := by
                intro rec reqOwner ctx r0 hsr0 hr0In hr0New hOld hForall
                have hf' : some r0 = sysRes.sm1s.find? (fun x => x.source == d.source) :=
                  (hsr0 ▸ find?_eq_some_of_mem_nodup hSm1Nd' hr0New).symm
                have hf0 : some r0 = sm1s.find? (fun x => x.source == d.source) :=
                  (hsr0 ▸ find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hr0In).symm
                apply vsa_extend_compat hOld
                intro a ha
                rw [mem_eraseDups_iff, List.mem_append] at ha
                rcases ha with hSrc | hDef
                · left; rw [mem_eraseDups_iff, List.mem_append]; left
                  rw [hf'] at hSrc
                  have h1 := hElimNewEq d.source a hSrc
                  rw [← hf0] at h1; exact h1
                · rcases hDefNewBound d.source _ a hDef with hInP | ⟨_, hPred, hInA⟩
                  · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hInP))
                  · right
                    have hOkA : validateSnapshotAuthority s.ledger.ownership rec reqOwner authors false ctx = .ok () := by
                      cases hsc : updatedDef.systemicClosure with
                      | none => rw [hsc] at hPred; cases hPred
                      | some sc => rw [hsc] at hPred; exact hForall sc hsc (by cases sc <;> exact hPred)
                    have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hOkA
                    unfold authorityConflictsWithAuthor
                    rcases hOk.2 with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _, h6⟩ | ⟨h1, _, _, h4⟩
                    · simp [h1]
                    · simp only [h1, Bool.and_true]
                      cases hbe : (rec.actor == a)
                      · rfl
                      · exfalso; exact h6 ((beq_iff_eq.mp hbe) ▸ hInA)
                    · simp only [h1, Bool.and_true]
                      cases hbe : (rec.actor == a)
                      · rfl
                      · exfalso; exact h4 ((beq_iff_eq.mp hbe) ▸ hInA)
              refine
                { repoEq := hInvP.repoEq
                  ownershipEq := hInvP.ownershipEq
                  branchNamesNodup := by
                    change ((sNew.branchRuns).map (·.branch.branch)).Nodup
                    rw [hUpNew, upsertBranchRun_map_branch_replace hBrPIn (br' := brNew) rfl]; exact hInvP.branchNamesNodup
                  runIdsNodup := by
                    change ((sNew.branchRuns).map (·.runId)).Nodup
                    rw [hUpNew]; exact nodup_map_runId_upsertBranchRun hBrPIn hInvP.branchNamesNodup hInvP.runIdsNodup (br' := brNew) rfl rfl
                  nonTerminalChangesNodup := by
                    change ((sNew.branchRuns.filter (fun b => !b.phase.isTerminal)).flatMap (fun b => b.changes.map (·.changeId))).Nodup
                    rw [hUpNew]
                    apply nonTerminalChanges_nodup_upsertBranchRun hBrPIn hInvP.branchNamesNodup hInvP.nonTerminalChangesNodup (br' := brNew) rfl
                      (fun _ => rfl) (fun _ h => h)
                    intro _
                    have hmem : brP ∈ sP.branchRuns.filter fun b => !b.phase.isTerminal := List.mem_filter.mpr ⟨hBrPIn, rfl⟩
                    exact nodup_of_mem_flatMap (f := fun b => b.changes.map (·.changeId)) hInvP.nonTerminalChangesNodup hmem
                  changeAuthorKeysNodup := hInvP.changeAuthorKeysNodup
                  sm1SourcesNodup := hSm1Nd'
                  defectIdsNodup := by
                    change ((sNew.ledger.ejectedDefects ++ sNew.branchRuns.flatMap (·.defects)).map (·.defectId)).Nodup
                    rw [hUpNew]
                    have hIdsEq : defs'.map (·.defectId) = defs.map (·.defectId) := by
                      have hEq := congrArg (List.map Prod.fst) hDefShape'
                      simp only [List.map_map, Function.comp_def] at hEq
                      dsimp only [defs']
                      rw [List.map_map]; exact hEq
                    exact defectIds_nodup_upsertBranchRun_same_defects hBrPIn hInvP.branchNamesNodup hInvP.defectIdsNodup (br' := brNew) rfl hIdsEq
                  sm1Valid := by
                    intro r hr
                    have hWmCompat : ∀ (wm : ChurnWatermark) (src0 : DefectSource) (rOld : SM1Record),
                        src0 = r.source →
                        rOld ∈ sm1s →
                        rOld.source = src0 →
                        r.seenOccurrences = rOld.seenOccurrences →
                        validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src0 (some rOld) ++
                            defectsAuthorsForSource (takeSnapshot sP) sP.ledger src0 fun x =>
                              match x.systemicClosure with
                              | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                              | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                              | _ => false).eraseDups false "sm1.watermark.acknowledgedBy" = .ok () →
                        (src0 = d.source →
                          ∀ sc, sysRes.sysClosure? = some sc →
                            (match sc with
                             | .ownerAcceptedRisk _ acc _ => acc.actor == wm.acknowledgedBy.actor
                             | .eliminatedUpstream _ _ cert _ => cert.actor == wm.acknowledgedBy.actor
                             | _ => false) = true →
                            validatePersistedAuthorityRecord s.ledger.ownership wm.acknowledgedBy true authors false = .ok ()) →
                        validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger src0 (some r) ++
                            defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger src0 fun x =>
                              match x.systemicClosure with
                              | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                              | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                              | _ => false).eraseDups false "sm1.watermark.acknowledgedBy" = .ok () := by
                      intro wm src0 rOld hsrcEq hrOldIn hrOldSrc _hSeenEq hOld hNewChk
                      have hf' : some r = sysRes.sm1s.find? (fun x => x.source == src0) :=
                        (hsrcEq ▸ find?_eq_some_of_mem_nodup hSm1Nd' hr).symm
                      have hf0 : some rOld = sm1s.find? (fun x => x.source == src0) :=
                        (hrOldSrc ▸ find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hrOldIn).symm
                      apply vsa_extend_compat hOld
                      intro a ha
                      rw [mem_eraseDups_iff, List.mem_append] at ha
                      rcases ha with hSrc | hDef
                      · left; rw [mem_eraseDups_iff, List.mem_append]; left
                        rw [hf'] at hSrc
                        have h1 := hElimNewEq src0 a hSrc
                        rw [← hf0] at h1; exact h1
                      · rcases hDefNewBound src0 _ a hDef with hInP | ⟨rfl, hPred, hInA⟩
                        · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hInP))
                        · cases hs : sysRes.sysClosure? with
                          | none =>
                            left
                            have hEqD : updatedDef.systemicClosure = d.systemicClosure := by
                              dsimp only [updatedDef]; rw [hs]; rfl
                            rw [mem_eraseDups_iff, List.mem_append]; right
                            unfold defectsAuthorsForSource takeSnapshot
                            rw [mem_eraseDups_iff, List.mem_append]; right
                            refine List.mem_flatMap.mpr ⟨brP, hBrPIn, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, ?_⟩, hInA⟩⟩
                            simp only [beq_self_eq_true, Bool.true_and]
                            rw [← hEqD]; exact hPred
                          | some sc =>
                            right
                            have hEqU : updatedDef.systemicClosure = some sc := by dsimp only [updatedDef]; rw [hs]; rfl
                            rw [hEqU] at hPred
                            have hOkA := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp
                              (hNewChk rfl sc hs (by cases sc <;> exact hPred))
                            have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hOkA
                            unfold authorityConflictsWithAuthor
                            rcases hOk.2 with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _, h6⟩ | ⟨h1, _, _, h4⟩
                            · simp [h1]
                            · simp only [h1, Bool.and_true]
                              cases hbe : (wm.acknowledgedBy.actor == a)
                              · rfl
                              · exfalso; exact h6 ((beq_iff_eq.mp hbe) ▸ hInA)
                            · simp only [h1, Bool.and_true]
                              cases hbe : (wm.acknowledgedBy.actor == a)
                              · rfl
                              · exfalso; exact h4 ((beq_iff_eq.mp hbe) ▸ hInA)
                    rcases hSm1Cases r hr with hInOld | ⟨hsrD, hsoEq, hricEq, hSmNotRisk, hNewCase⟩
                    · obtain ⟨r1, r2, r3, r4⟩ := hInvP.sm1Valid r hInOld
                      have hf' : some r = sysRes.sm1s.find? (fun x => x.source == r.source) :=
                        (find?_eq_some_of_mem_nodup hSm1Nd' hr).symm
                      have hf0 : some r = sm1s.find? (fun x => x.source == r.source) :=
                        (find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hInOld).symm
                      have hElimRSub : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r),
                          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger r.source (some r) := by
                        intro a ha
                        rw [hf'] at ha
                        have h1 := hElimNewEq r.source a ha
                        rw [← hf0] at h1; exact h1
                      refine ⟨r1, r2, ?_, ?_⟩
                      · cases hst : r.state with
                        | defectDetected => trivial
                        | deferredExpired _ _ => rw [hst] at r3; exact r3
                        | eliminationFalsified _ _ => rw [hst] at r3; exact r3
                        | deferredActive _ _ _ =>
                          rw [hst] at r3
                          exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_sub hElimRSub r3.2.2.2⟩
                        | eliminatedUpstream _ _ _ =>
                          rw [hst] at r3
                          exact vsa_sub hElimRSub r3
                        | ownerAcceptedRisk acc rat =>
                          rw [hst] at r3
                          by_cases hsrcD : r.source = d.source
                          · rw [hsrcD] at r3 ⊢
                            apply hCheckCompatNewDef acc true "sm1.ownerAcceptedRisk.acceptedBy" r hsrcD hInOld hr r3
                            intro sc hsc hPred
                            cases hs : sysRes.sysClosure? with
                            | none =>
                              have hEqD : updatedDef.systemicClosure = d.systemicClosure := by dsimp only [updatedDef]; rw [hs]; rfl
                              rw [hEqD] at hsc
                              have hSub : ∀ a ∈ authors, a ∈ (eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some r) ++
                                  defectsAuthorsForSource (takeSnapshot sP) sP.ledger d.source
                                    (fun x => match x.systemicClosure with | some (.ownerAcceptedRisk _ a0 _) => a0.actor == acc.actor | _ => false)).eraseDups := by
                                intro a ha
                                rw [mem_eraseDups_iff, List.mem_append]; right
                                unfold defectsAuthorsForSource takeSnapshot; rw [mem_eraseDups_iff, List.mem_append]; right
                                refine List.mem_flatMap.mpr ⟨brP, hBrPIn, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, ?_⟩, ha⟩⟩
                                simp only [beq_self_eq_true, Bool.true_and]; rw [hsc]; cases sc <;> exact hPred
                              exact vsa_of_sub r3 hSub
                            | some sc' =>
                              have hEqU : updatedDef.systemicClosure = some sc' := by dsimp only [updatedDef]; rw [hs]; rfl
                              rw [hEqU] at hsc; injection hsc with heq; subst heq
                              have hEqSm : r = sm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hInOld hsmIn (hsrcD.trans hsmSrc.symm)
                              subst hEqSm
                              obtain ⟨_, _, hscOk⟩ := hSysCl sc' hs
                              cases sc' with
                              | eliminatedUpstream _ _ _ _ => cases hPred
                              | deferredWithinBounds _ _ _ => cases hPred
                              | ownerAcceptedRisk _ a0 _ =>
                                have haEq : a0.actor = acc.actor := beq_iff_eq.mp hPred
                                rcases hscOk.2 with ⟨rfl, hVC, _⟩ | ⟨_, hsmSt, _⟩
                                · exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mp ((validateOwnerAcceptedRiskCrossBranch_extract hVC).2.1 acc rat hst haEq.symm)
                                · rw [hsmSt] at hst; injection hst with hAccEq _; subst hAccEq
                                  exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hscOk.1
                          · exact vsa_sub (eraseDups_append_sub hElimRSub (fun a ha => by
                              rcases hDefNewBound r.source _ a ha with hInP | ⟨heq, _, _⟩
                              · exact hInP
                              · exact absurd heq hsrcD)) r3
                        | reopenedByOwner priorAcc reop rat =>
                          rw [hst] at r3
                          by_cases hsrcD : r.source = d.source
                          · have hEqSm : r = sm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hInOld hsmIn (hsrcD.trans hsmSrc.symm)
                            subst hEqSm
                            have hNotNewRisk : ∀ sc', sysRes.sysClosure? = some sc' → (match sc' with | .ownerAcceptedRisk _ _ _ => true | _ => false) = false := by
                              intro sc' hs'
                              cases sc' with
                              | eliminatedUpstream _ _ _ _ => rfl
                              | deferredWithinBounds _ _ _ => rfl
                              | ownerAcceptedRisk _ a0 _ =>
                                exfalso
                                obtain ⟨_, _, hscOk⟩ := hSysCl _ hs'
                                rcases hscOk.2 with ⟨rfl, _, sm1, hsm1In, hsm1Src, a1, r1, hsm1St⟩ | ⟨_, hsmSt, _⟩
                                · have hEq1 := mem_eq_of_map_nodup hSm1Nd' hr hsm1In (hsrcD.trans hsm1Src.symm)
                                  rw [hEq1, hsm1St] at hst; cases hst
                                · rw [hsmSt] at hst; cases hst
                            have hSubPred : ∀ (pred : ChangeDefect → Bool),
                                (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
                                (∀ sc, (match sc with | .ownerAcceptedRisk _ _ _ => false | _ => true) = true →
                                  ∀ x, x.systemicClosure = some sc → pred x = false) →
                                ∀ a ∈ defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source pred,
                                  a ∈ defectsAuthorsForSource (takeSnapshot sP) sP.ledger r.source pred := by
                              intro pred hPredEq hNotO a ha
                              rcases hDefNewBound r.source pred a ha with hInP | ⟨_, hPred, hInA⟩
                              · exact hInP
                              · cases hs : sysRes.sysClosure? with
                                | none =>
                                  have hEqD : updatedDef.systemicClosure = d.systemicClosure := by dsimp only [updatedDef]; rw [hs]; rfl
                                  unfold defectsAuthorsForSource takeSnapshot; rw [mem_eraseDups_iff, List.mem_append]; right
                                  refine List.mem_flatMap.mpr ⟨brP, hBrPIn, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, ?_⟩, hInA⟩⟩
                                  simp only [hsrcD, beq_self_eq_true, Bool.true_and]; rw [← hPredEq updatedDef d hEqD]; exact hPred
                                | some sc' =>
                                  have hEqU : updatedDef.systemicClosure = some sc' := by dsimp only [updatedDef]; rw [hs]; rfl
                                  have hF := hNotNewRisk sc' hs
                                  rw [hNotO sc' (by cases sc' <;> simp at hF ⊢) updatedDef hEqU] at hPred; cases hPred
                            exact ⟨vsa_sub (eraseDups_append_sub hElimRSub (hSubPred _ (fun _ _ h => by simp [h]) (fun sc h x hx => by rw [hx]; cases sc <;> simp at h ⊢))) r3.1,
                                   vsa_sub (eraseDups_append_sub hElimRSub (hSubPred _ (fun _ _ h => by simp [h]) (fun sc h x hx => by rw [hx]; cases sc <;> simp at h ⊢))) r3.2⟩
                          · exact ⟨vsa_sub (eraseDups_append_sub hElimRSub (fun a ha => by rcases hDefNewBound r.source _ a ha with h | ⟨he, _, _⟩; exact h; exact absurd he hsrcD)) r3.1,
                                   vsa_sub (eraseDups_append_sub hElimRSub (fun a ha => by rcases hDefNewBound r.source _ a ha with h | ⟨he, _, _⟩; exact h; exact absurd he hsrcD)) r3.2⟩
                      · intro wm hwm
                        obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                        refine ⟨w1, w2, hWmCompat wm r.source r rfl hInOld rfl rfl w3 ?_⟩
                        intro hsrcD sc hs hPred
                        have hEqSm : r = sm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hInOld hsmIn (hsrcD.trans hsmSrc.symm)
                        subst hEqSm
                        obtain ⟨_, _, hscOk⟩ := hSysCl sc hs
                        cases sc with
                        | deferredWithinBounds _ _ _ => cases hPred
                        | eliminatedUpstream _ _ cert _ =>
                          have haEq : cert.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                          have hSubA : ∀ a ∈ authors, a ∈ elimAuthors := by
                            intro a ha
                            unfold elimAuthors activeAuthorsForSourceAcrossRuns; rw [mem_eraseDups_iff]
                            apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                            exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, beq_self_eq_true _⟩, ha⟩
                          have hCertSnapA := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hscOk
                          have hCertNoA : cert.actor ∉ authors := by
                            intro hin
                            have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hCertSnapA
                            rcases hOk.2 with ⟨_, _, _, _, h5⟩ | ⟨_, _, _, _, _, h6⟩ | ⟨_, _, _, h4⟩
                            · exact h5 rfl (hSubA _ hin)
                            · exact h6 (hSubA _ hin)
                            · exact h4 (hSubA _ hin)
                          have hWmSnap : validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true authors false "sm1.watermark.acknowledgedBy" = .ok () := by
                            apply vsa_extend_compat w3
                            intro a ha
                            right
                            unfold authorityConflictsWithAuthor
                            cases hbe : (wm.acknowledgedBy.actor == a)
                            · simp
                            · exfalso; exact hCertNoA ((haEq.trans (beq_iff_eq.mp hbe)) ▸ ha)
                          exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mpr hWmSnap
                        | ownerAcceptedRisk _ a0 _ =>
                          have haEq : a0.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                          rcases hscOk.2 with ⟨rfl, hVC, _⟩ | ⟨_, _, hWmOk⟩
                          · exact (validateOwnerAcceptedRiskCrossBranch_extract hVC).2.2 wm hwm haEq.symm
                          · exact hWmOk wm hwm haEq.symm
                    · obtain ⟨_, sm2, _, sm4⟩ := hInvP.sm1Valid sm hsmIn
                      have hTotEq : r.totalDistinctOccurrences = sm.totalDistinctOccurrences := by
                        unfold SM1Record.totalDistinctOccurrences; rw [hsoEq, hricEq]
                      have hf' : some r = sysRes.sm1s.find? (fun x => x.source == d.source) :=
                        (hsrD ▸ find?_eq_some_of_mem_nodup hSm1Nd' hr).symm
                      have hf0 : some sm = sm1s.find? (fun x => x.source == d.source) :=
                        (hsmSrc ▸ find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hsmIn).symm
                      have hElimNewToSP : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger d.source (some r),
                          a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some sm) := by
                        intro a ha
                        rw [hf'] at ha
                        have h1 := hElimNewEq d.source a ha
                        rw [← hf0] at h1; exact h1
                      refine ⟨hsrD.symm ▸ hdVal.2.1, fun occ hocc => sm2 occ (hsoEq ▸ hocc), ?_, ?_⟩
                      · rcases hNewCase with ⟨_, ⟨b, trig, hst, htrig⟩ | ⟨fm, hst⟩ | ⟨b, hst, _, hSeenL, hRic0, hChrF, hCertD⟩⟩ | ⟨fm, sha, hst, hCertE, _⟩ | ⟨rat, hst, _, hV1, hVC⟩
                        · rw [hst]; exact htrig
                        · rw [hst]; exact hdVal.2.2.2.1
                        · rw [hst]; refine ⟨hSeenL, hRic0, hChrF, ?_⟩
                          rw [hsrD]
                          exact vsa_sub (fun a ha => hElimSubSP a (hf0 ▸ hElimNewToSP a ha)) hCertD
                        · rw [hst, hsrD]
                          apply vsa_sub (fun a ha => hElimSubSP a (hf0 ▸ hElimNewToSP a ha))
                          exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mp hCertE
                        · rw [hst, hsrD]
                          have hV1Snap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.ownerAcceptedRisk.acceptedBy").mp hV1
                          have hVCSnap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.ownerAcceptedRisk.acceptedBy").mp (validateOwnerAcceptedRiskCrossBranch_extract hVC).1
                          apply vsa_extend_compat hVCSnap
                          intro a ha
                          rw [mem_eraseDups_iff, List.mem_append] at ha
                          rcases ha with hSrc | hDef
                          · left
                            rw [mem_eraseDups_iff, List.mem_append]; left
                            exact hSrcWideSub a (hElimNewToSP a hSrc)
                          · rcases hDefNewBound d.source _ a hDef with hInP | ⟨_, _, hInA⟩
                            · left; rw [mem_eraseDups_iff, List.mem_append]; right
                              unfold defectsAuthorsForSource takeSnapshot at hInP
                              rw [mem_eraseDups_iff, List.mem_append] at hInP
                              rcases hInP with hEj | hBr
                              · unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; left
                                obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hEj
                                rw [List.mem_filter] at hd1F
                                refine List.mem_flatMap.mpr ⟨d1, List.mem_filter.mpr ⟨hd1F.1, ?_⟩, ha1⟩
                                have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                dsimp only at h12
                                simp only [h12.1, Bool.true_and]
                                cases hc : d1.systemicClosure with
                                | none => rw [hc] at h12; cases h12.2
                                | some sc =>
                                  rw [hc] at h12
                                  cases sc with
                                  | ownerAcceptedRisk _ a0 _ => exact h12.2
                                  | _ => cases h12.2
                              · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                                rcases (mem_upsertBranchRun_replace_iff hbr hInvS.branchNamesNodup (br' := brP) rfl b).mp hbIn with rfl | ⟨hbS, _⟩
                                · obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hdB
                                  rw [List.mem_filter] at hd1F
                                  have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                  dsimp only at h12
                                  cases hsc1 : d1.systemicClosure with
                                  | none => rw [hsc1] at h12; cases h12.2
                                  | some sc1 =>
                                    rw [hsc1] at h12
                                    cases sc1 with
                                    | ownerAcceptedRisk s0 a0 r0 =>
                                      rcases hNoNewRisk d1 hd1F.1 s0 a0 r0 hsc1 with ⟨sm0, hsm0In, hsm0Src, a1, r1, hsm0St⟩ | ⟨d0, hd0In, _, hd0Src, hd0Attr, hd0Sc⟩
                                      · exfalso
                                        have hEqSm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsm0In hsmIn (hsm0Src.trans ((beq_iff_eq.mp h12.1).trans hsmSrc.symm))
                                        rw [hEqSm] at hsm0St; exact hSmNotRisk a1 r1 hsm0St
                                      · unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; right
                                        refine List.mem_flatMap.mpr ⟨br, hbr, List.mem_flatMap.mpr ⟨d0, List.mem_filter.mpr ⟨hd0In, ?_⟩, ?_⟩⟩
                                        · simp only [hd0Src, h12.1, hd0Sc, Bool.true_and]; exact h12.2
                                        · rw [hd0Attr]; exact ha1
                                    | _ => cases h12.2
                                · unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; right
                                  obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hdB
                                  rw [List.mem_filter] at hd1F
                                  have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                  dsimp only at h12
                                  refine List.mem_flatMap.mpr ⟨b, hbS, List.mem_flatMap.mpr ⟨d1, List.mem_filter.mpr ⟨hd1F.1, ?_⟩, ha1⟩⟩
                                  simp only [h12.1, Bool.true_and]
                                  cases hc : d1.systemicClosure with
                                  | none => rw [hc] at h12; cases h12.2
                                  | some sc =>
                                    rw [hc] at h12
                                    cases sc with
                                    | ownerAcceptedRisk _ a0 _ => exact h12.2
                                    | _ => cases h12.2
                            · right
                              have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hV1Snap
                              unfold authorityConflictsWithAuthor
                              rcases hOk.2 with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _, h6⟩ | ⟨_, _, h3, _⟩
                              · simp [h1]
                              · simp only [h1, Bool.and_true]
                                cases hbe : (prop.certifierRecord.actor == a)
                                · rfl
                                · exfalso; exact h6 ((beq_iff_eq.mp hbe) ▸ hInA)
                              · cases h3
                      · intro wm hwm
                        rcases hNewCase with ⟨hwmEq, _⟩ | ⟨_, _, _, hCertE, hwmEq | ⟨why, hwmNew, hExpO⟩⟩ | ⟨rat, _, hwmNew, hV1, hVC⟩
                        · rw [hwmEq] at hwm
                          obtain ⟨w1, w2, w3⟩ := sm4 wm hwm
                          refine ⟨w1.trans (hsmSrc.trans hsrD.symm), hTotEq.symm ▸ w2, ?_⟩
                          rw [hsrD]
                          have w3' : validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true
                              (eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some sm) ++
                                defectsAuthorsForSource (takeSnapshot sP) sP.ledger d.source fun x =>
                                  match x.systemicClosure with
                                  | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                                  | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                                  | _ => false).eraseDups false "sm1.watermark.acknowledgedBy" = .ok () := hsmSrc ▸ w3
                          exact hWmCompat wm d.source sm hsrD.symm hsmIn hsmSrc hsoEq w3' (fun _ sc hs hPred => by
                            obtain ⟨_, _, hscOk⟩ := hSysCl sc hs
                            cases sc with
                            | deferredWithinBounds _ _ _ => cases hPred
                            | ownerAcceptedRisk _ a0 _ =>
                              have haEq : a0.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                              rcases hscOk.2 with ⟨rfl, hVC, _⟩ | ⟨_, _, hWmOk⟩
                              · exact (validateOwnerAcceptedRiskCrossBranch_extract hVC).2.2 wm hwm haEq.symm
                              · exact hWmOk wm hwm haEq.symm
                            | eliminatedUpstream _ _ cert _ =>
                              have haEq : cert.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                              have hSubA : ∀ a ∈ authors, a ∈ elimAuthors := by
                                intro a ha; unfold elimAuthors activeAuthorsForSourceAcrossRuns; rw [mem_eraseDups_iff]
                                apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                                exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, beq_self_eq_true _⟩, ha⟩
                              have hCertSnapA := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hscOk
                              have hCertNoA : cert.actor ∉ authors := by
                                intro hin
                                have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hCertSnapA
                                rcases hOk.2 with ⟨_, _, _, _, h5⟩ | ⟨_, _, _, _, _, h6⟩ | ⟨_, _, _, h4⟩
                                · exact h5 rfl (hSubA _ hin)
                                · exact h6 (hSubA _ hin)
                                · exact h4 (hSubA _ hin)
                              have hWmSnap : validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true authors false "sm1.watermark.acknowledgedBy" = .ok () := by
                                apply vsa_extend_compat w3'; intro a ha; right; unfold authorityConflictsWithAuthor
                                cases hbe : (wm.acknowledgedBy.actor == a)
                                · simp
                                · exfalso; exact hCertNoA ((haEq.trans (beq_iff_eq.mp hbe)) ▸ ha)
                              exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mpr hWmSnap)
                        · rw [hwmEq] at hwm
                          obtain ⟨w1, w2, w3⟩ := sm4 wm hwm
                          refine ⟨w1.trans (hsmSrc.trans hsrD.symm), hTotEq.symm ▸ w2, ?_⟩
                          rw [hsrD]
                          have w3' : validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true
                              (eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger d.source (some sm) ++
                                defectsAuthorsForSource (takeSnapshot sP) sP.ledger d.source fun x =>
                                  match x.systemicClosure with
                                  | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                                  | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                                  | _ => false).eraseDups false "sm1.watermark.acknowledgedBy" = .ok () := hsmSrc ▸ w3
                          exact hWmCompat wm d.source sm hsrD.symm hsmIn hsmSrc hsoEq w3' (fun _ sc hs hPred => by
                            obtain ⟨_, _, hscOk⟩ := hSysCl sc hs
                            cases sc with
                            | deferredWithinBounds _ _ _ => cases hPred
                            | ownerAcceptedRisk _ a0 _ =>
                              have haEq : a0.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                              rcases hscOk.2 with ⟨rfl, hVC, _⟩ | ⟨_, _, hWmOk⟩
                              · exact (validateOwnerAcceptedRiskCrossBranch_extract hVC).2.2 wm hwm haEq.symm
                              · exact hWmOk wm hwm haEq.symm
                            | eliminatedUpstream _ _ cert _ =>
                              have haEq : cert.actor = wm.acknowledgedBy.actor := beq_iff_eq.mp hPred
                              have hSubA : ∀ a ∈ authors, a ∈ elimAuthors := by
                                intro a ha; unfold elimAuthors activeAuthorsForSourceAcrossRuns; rw [mem_eraseDups_iff]
                                apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                                exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, beq_self_eq_true _⟩, ha⟩
                              have hCertSnapA := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hscOk
                              have hCertNoA : cert.actor ∉ authors := by
                                intro hin
                                have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hCertSnapA
                                rcases hOk.2 with ⟨_, _, _, _, h5⟩ | ⟨_, _, _, _, _, h6⟩ | ⟨_, _, _, h4⟩
                                · exact h5 rfl (hSubA _ hin)
                                · exact h6 (hSubA _ hin)
                                · exact h4 (hSubA _ hin)
                              have hWmSnap : validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true authors false "sm1.watermark.acknowledgedBy" = .ok () := by
                                apply vsa_extend_compat w3'; intro a ha; right; unfold authorityConflictsWithAuthor
                                cases hbe : (wm.acknowledgedBy.actor == a)
                                · simp
                                · exfalso; exact hCertNoA ((haEq.trans (beq_iff_eq.mp hbe)) ▸ ha)
                              exact (validatePersisted_iff_snapshot _ _ _ _ _ _).mpr hWmSnap)
                        · rw [hwmNew] at hwm; injection hwm with heq; subst heq
                          refine ⟨hsmSrc.trans hsrD.symm, Nat.le_of_eq hTotEq.symm, ?_⟩
                          have hCertSnap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hCertE
                          have he := (Bool.and_eq_true _ _).mp hExpO
                          have hCertOwn := validateSnapshotAuthority_of_explicitOwner _ _ _ _ _ he.1 hCertSnap
                          have hCertF := validateSnapshotAuthority_forElim_mono _ _ _ _ _ hCertOwn
                          rw [hsrD]
                          apply vsa_of_sub hCertF
                          intro a ha
                          rw [mem_eraseDups_iff, List.mem_append] at ha
                          rcases ha with hSrc | hDef
                          · exact hElimSubSP a (hf0 ▸ hElimNewToSP a hSrc)
                          · rcases hDefNewBound d.source _ a hDef with hInP | ⟨_, _, hInA⟩
                            · exact hDefPSubElim _ a hInP
                            · unfold elimAuthors activeAuthorsForSourceAcrossRuns; rw [mem_eraseDups_iff]
                              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
                              exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, beq_self_eq_true _⟩, hInA⟩
                        · rw [hwmNew] at hwm; injection hwm with heq; subst heq
                          refine ⟨hsmSrc.trans hsrD.symm, Nat.le_of_eq hTotEq.symm, ?_⟩
                          have hV1Snap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hV1
                          have hVCSnap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp (validateOwnerAcceptedRiskCrossBranch_extract hVC).1
                          rw [hsrD]
                          apply vsa_extend_compat hVCSnap
                          intro a ha
                          have hOk := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hV1Snap
                          rcases hOk.2 with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _, h6⟩ | ⟨_, _, h3, _⟩
                          · right; unfold authorityConflictsWithAuthor; simp [h1]
                          · rw [mem_eraseDups_iff, List.mem_append] at ha
                            rcases ha with hSrc | hDef
                            · left; rw [mem_eraseDups_iff, List.mem_append]; left
                              exact hSrcWideSub a (hElimNewToSP a hSrc)
                            · rcases hDefNewBound d.source _ a hDef with hInP | ⟨_, _, hInA⟩
                              · unfold defectsAuthorsForSource takeSnapshot at hInP
                                rw [mem_eraseDups_iff, List.mem_append] at hInP
                                rcases hInP with hEj | hBr
                                · left; rw [mem_eraseDups_iff, List.mem_append]; right
                                  unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; left
                                  obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hEj
                                  rw [List.mem_filter] at hd1F
                                  have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                  dsimp only at h12
                                  refine List.mem_flatMap.mpr ⟨d1, List.mem_filter.mpr ⟨hd1F.1, ?_⟩, ha1⟩
                                  simp only [h12.1, Bool.true_and]
                                  cases hc : d1.systemicClosure with
                                  | none => rw [hc] at h12; cases h12.2
                                  | some sc => rw [hc] at h12; cases sc <;> exact h12.2
                                · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                                  rcases (mem_upsertBranchRun_replace_iff hbr hInvS.branchNamesNodup (br' := brP) rfl b).mp hbIn with rfl | ⟨hbS, _⟩
                                  · obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hdB
                                    rw [List.mem_filter] at hd1F
                                    have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                    dsimp only at h12
                                    cases hsc1 : d1.systemicClosure with
                                    | none => rw [hsc1] at h12; cases h12.2
                                    | some sc1 =>
                                      rw [hsc1] at h12
                                      cases sc1 with
                                      | deferredWithinBounds _ _ _ => cases h12.2
                                      | eliminatedUpstream _ _ cert1 _ =>
                                        have hAuth1 := ((hBrPVal.2.2.2.2.1 d1 hd1F.1).2.2.2.2.2 _ hsc1).2.2
                                        have hOk1 := (validateSnapshotAuthority_ok_iff _ _ _ _ _ _).mp hAuth1
                                        right; unfold authorityConflictsWithAuthor; simp only [h1, Bool.and_true]
                                        cases hbe : (prop.certifierRecord.actor == a)
                                        · rfl
                                        · exfalso
                                          have haEq : cert1.actor = a := (beq_iff_eq.mp h12.2).trans (beq_iff_eq.mp hbe)
                                          rcases hOk1.2 with ⟨_, _, _, _, h5'⟩ | ⟨_, _, _, _, _, h6'⟩ | ⟨_, _, _, h4'⟩
                                          · exact h5' rfl (haEq ▸ ha1)
                                          · exact h6' (haEq ▸ ha1)
                                          · exact h4' (haEq ▸ ha1)
                                      | ownerAcceptedRisk s0 a1 r0 =>
                                        rcases hNoNewRisk d1 hd1F.1 s0 a1 r0 hsc1 with ⟨sm0, hsm0In, hsm0Src, a2, r2, hsm0St⟩ | ⟨d0, hd0In, _, hd0Src, hd0Attr, hd0Sc⟩
                                        · exfalso
                                          have hEqSm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsm0In hsmIn (hsm0Src.trans ((beq_iff_eq.mp h12.1).trans hsmSrc.symm))
                                          rw [hEqSm] at hsm0St; exact hSmNotRisk a2 r2 hsm0St
                                        · left; rw [mem_eraseDups_iff, List.mem_append]; right
                                          unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; right
                                          refine List.mem_flatMap.mpr ⟨br, hbr, List.mem_flatMap.mpr ⟨d0, List.mem_filter.mpr ⟨hd0In, ?_⟩, ?_⟩⟩
                                          · simp only [hd0Src, h12.1, hd0Sc, Bool.true_and]; exact h12.2
                                          · rw [hd0Attr]; exact ha1
                                  · left; rw [mem_eraseDups_iff, List.mem_append]; right
                                    unfold defectsAuthorsForSourceInRuns; rw [mem_eraseDups_iff, List.mem_append]; right
                                    obtain ⟨d1, hd1F, ha1⟩ := List.mem_flatMap.mp hdB
                                    rw [List.mem_filter] at hd1F
                                    have h12 := (Bool.and_eq_true _ _).mp hd1F.2
                                    dsimp only at h12
                                    refine List.mem_flatMap.mpr ⟨b, hbS, List.mem_flatMap.mpr ⟨d1, List.mem_filter.mpr ⟨hd1F.1, ?_⟩, ha1⟩⟩
                                    simp only [h12.1, Bool.true_and]
                                    cases hc : d1.systemicClosure with
                                    | none => rw [hc] at h12; cases h12.2
                                    | some sc => rw [hc] at h12; cases sc <;> exact h12.2
                              · right; unfold authorityConflictsWithAuthor; simp only [h1, Bool.and_true]
                                cases hbe : (prop.certifierRecord.actor == a)
                                · rfl
                                · exfalso; exact h6 ((beq_iff_eq.mp hbe) ▸ hInA)
                          · cases h3
                  ejectedDefectsValid := fun d0 hd0 => by
                    obtain ⟨v1, v2, v3, v4, v5⟩ := hInvP.ejectedDefectsValid d0 hd0
                    exact ⟨v1, hSm1AnyMono d0.source v2, v3, v4, fun sc hsc =>
                      ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres d0.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩⟩
                  branchRunsValid := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _, _, _⟩ := hBrPVal
                      refine ⟨b1, b2, b3, b4, ?_, b6, fun _ _ h => (by cases h), fun h => absurd rfl h, rfl,
                        fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
                      intro d' hd'
                      obtain ⟨x, hxIn, rfl⟩ := List.mem_map.mp hd'
                      by_cases hx : (x.defectId == d.defectId) = true
                      · have heq := mem_eq_of_map_nodup hDefsNd hxIn hdIn (beq_iff_eq.mp hx); subst heq
                        simp only [hx, ↓reduceIte]; exact ⟨hdVal.1, hUpdDefValid⟩
                      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 x hxIn
                        exact ⟨hs1, v1, hSm1AnyMono x.source v2, v3, v4, fun sc hsc =>
                          ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres x.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩⟩
                    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInvP.branchRunsValid b hbOld
                      refine ⟨b1, b2, b3, b4, fun d0 hd0 => by
                        obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d0 hd0
                        exact ⟨hs1, v1, hSm1AnyMono d0.source v2, v3, v4, fun sc hsc =>
                          ⟨(v5 sc hsc).1, fun r' hfr' => hNonDefPres d0.source r' hfr' (v5 sc hsc).2.1, (v5 sc hsc).2.2⟩⟩, b6, ?_, ?_, b9, ?_, b11⟩
                      · intro p tgt hph
                        obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                        exact ⟨p1, p2, fun src forms ls cert ca hs rem ht =>
                          vsa_sub (hElimNewEq src) (p3 src forms ls cert ca hs rem ht)⟩
                      · intro hne
                        obtain ⟨s1, s2, s3⟩ := b8 hne
                        refine ⟨s1, s2, fun p hp => ?_⟩
                        obtain ⟨d0, hfd0, hauth0⟩ := s3 p hp
                        exact ⟨d0, hfd0, vsa_sub (stagedProposalAuthors_sub (hElimNewEq d0.source) (fun _ ha => ha)) hauth0⟩
                      · intro hreq
                        obtain ⟨sn, ha⟩ := b10 hreq
                        exact ⟨sn, fun d0 hd0 => ⟨(ha d0 hd0).1, hSm1AnyMono d0.source (ha d0 hd0).2⟩⟩
                  escapesValid := hInvP.escapesValid
                  pendingAgentSafe := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · intro _ _ h; cases h
                    · exact hInvP.pendingAgentSafe b hbOld
                  prePushSafe := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
                    · exact hInvP.prePushSafe b hbOld
                  recheckWF := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                    · exact hInvP.recheckWF b hbOld
                  defectChangesInSeen := by
                    intro d' hd'
                    rcases List.mem_append.mp hd' with hEj | hBr
                    · obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInvP.defectChangesInSeen d' (List.mem_append_left _ hEj)
                      obtain ⟨r', hr', hsr', hso', _⟩ := hSm1Pres r0 hr0
                      exact ⟨r', hr', hsr'.trans hsr0, fun cid hcid => by rw [hso']; exact hcov0 cid hcid⟩
                    · obtain ⟨b, hbIn, hdIn'⟩ := List.mem_flatMap.mp hBr
                      rw [hUpNew] at hbIn
                      rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
                      · obtain ⟨x, hxIn, rfl⟩ := List.mem_map.mp hdIn'
                        have hxEq : (if x.defectId == d.defectId then updatedDef else x).source = x.source ∧
                            (if x.defectId == d.defectId then updatedDef else x).attributedChanges = x.attributedChanges := by
                          by_cases hx : (x.defectId == d.defectId) = true
                          · have heq := mem_eq_of_map_nodup hDefsNd hxIn hdIn (beq_iff_eq.mp hx); subst heq; simp [updatedDef]
                          · simp [hx]
                        obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInvP.defectChangesInSeen x
                          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨brP, hBrPIn, hxIn⟩))
                        obtain ⟨r', hr', hsr', hso', _⟩ := hSm1Pres r0 hr0
                        exact ⟨r', hr', hsr'.trans (hsr0.trans hxEq.1.symm), fun cid hcid => by
                          rw [hso']; exact hcov0 cid (hxEq.2 ▸ hcid)⟩
                      · obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInvP.defectChangesInSeen d'
                          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdIn'⟩))
                        obtain ⟨r', hr', hsr', hso', _⟩ := hSm1Pres r0 hr0
                        exact ⟨r', hr', hsr'.trans hsr0, fun cid hcid => by rw [hso']; exact hcov0 cid hcid⟩
                  sm1SeenNodup := by
                    intro r' hr'
                    rcases hSm1Cases r' hr' with hInOld | ⟨_, hsoEq, _, _, _⟩
                    · exact hInvP.sm1SeenNodup r' hInOld
                    · rw [hsoEq]; exact hInvP.sm1SeenNodup sm hsmIn
                  branchChangesNodup := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · exact hInvP.branchChangesNodup brP hBrPIn
                    · exact hInvP.branchChangesNodup b hbOld
                  settledSeqLe := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · exact hInvP.settledSeqLe brP hBrPIn
                    · exact hInvP.settledSeqLe b hbOld
                  pendingMetaValid := by
                    intro b hb p tgt hph
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · cases hph
                    · obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInvP.pendingMetaValid b hbOld p tgt hph
                      exact ⟨pm1, pm2, pm3, pm4, fun src forms ls cert ca hs rem ht =>
                        ⟨(pm5 src forms ls cert ca hs rem ht).1, hSm1AnyMono src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
                  custodyValid := by
                    intro b hb
                    rw [hUpNew] at hb
                    rcases (mem_upsertBranchRun_replace_iff hBrPIn hInvP.branchNamesNodup (br' := brNew) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                    · exact hInvP.custodyValid brP hBrPIn
                    · exact hInvP.custodyValid b hbOld
                  escapesOccInLedger := hInvP.escapesOccInLedger }
            have hPastDefer : sm1PastDeferMono sm1s sysRes.sm1s := by
              refine ⟨fun r hr => by obtain ⟨r', hr', hsr', _, _⟩ := hSm1Pres r hr; exact ⟨r', hr', hsr'⟩,
                      fun r hr hpd r' hr' hsrc => ?_⟩
              rcases hSm1Cases r' hr' with hInOld | ⟨hsrD, _, _, _, hNewCase⟩
              · have heq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hInOld hr hsrc; exact heq ▸ hpd
              · have hEqSm : r = sm := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hr hsmIn (hsrc.symm.trans (hsrD.trans hsmSrc.symm))
                subst hEqSm
                rcases hNewCase with ⟨_, ⟨_, _, hst, _⟩ | ⟨_, hst⟩ | ⟨_, _, hSmDef, _, _, _, _⟩⟩ | ⟨_, _, hst, _, _⟩ | ⟨_, hst, _, _, _⟩
                · exact ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩
                · exact ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩
                · exact absurd hSmDef hpd.1
                · exact ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩
                · exact ⟨(by rw [hst]; intro hc; cases hc), (fun _ _ _ hc => by rw [hst] at hc; cases hc)⟩
            have hImmShapeT : (isExplicitOwner && !instRes.needsRepair &&
                instRes.parkReasons.isEmpty &&
                sysRes.parkReasons.isEmpty &&
                sysRes.unverifiedCommit?.isNone &&
                instRes.instClosure?.isSome &&
                sysRes.sysClosure?.isSome &&
                (match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) &&
                (match prop.systemicAction with | .requestOwnerAcceptedRisk _ | .keepStanding => true | _ => false)) = true →
                isImmediateOwnerOnlyShape prop = true := by
              intro hT
              unfold isImmediateOwnerOnlyShape
              have h1 := (Bool.and_eq_true _ _).mp hT
              have h2 := (Bool.and_eq_true _ _).mp h1.1
              have h3 := (Bool.and_eq_true _ _).mp h2.1
              have h4 := (Bool.and_eq_true _ _).mp h3.1
              have h5 := (Bool.and_eq_true _ _).mp h4.1
              have h6 := (Bool.and_eq_true _ _).mp h5.1
              have h7 := (Bool.and_eq_true _ _).mp h6.1
              have h8 := (Bool.and_eq_true _ _).mp h7.1
              dsimp only [isExplicitOwner] at h8
              rw [h8.1]
              cases hia : prop.instanceAction with
              | fixedBeforeLanding => rw [hia] at h2; cases h2.2
              | requestScopedShippedException _ =>
                cases hsa : prop.systemicAction with
                | requestOwnerAcceptedRisk _ | keepStanding => rfl
                | proposeDeferredWithinBounds _ | proposeEliminatedUpstream _ _ => rw [hsa] at h1; cases h1.2
            refine ⟨hCoreNew, hPastDefer, hExpStep, hDefShape', ?_, ?_, ?_, ?_, ?_, hImmShapeT⟩
            · intro r' hr'
              rcases hSm1Cases r' hr' with hInOld | ⟨hsrD, hsoEq, hricEq, _, _⟩
              · exact hSm1SameSeen r' hInOld
              · obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen sm hsmIn
                exact ⟨r0, hr0, (hsrD.trans hsmSrc.symm).trans hsr0, hsoEq.trans hso0, hricEq.trans hric0⟩
            · intro r' hr' hNotRisk wm hwm
              rcases hSm1Cases r' hr' with hInOld | ⟨hsrD, hsoEq, hricEq, hNotRiskSm, hNewCase⟩
              · exact hSm1WmS r' hInOld hNotRisk wm hwm
              · have hTotEq : r'.totalDistinctOccurrences = sm.totalDistinctOccurrences := by
                  unfold SM1Record.totalDistinctOccurrences; rw [hsoEq, hricEq]
                have hElimExpEq : eliminationAuthorsForSourceInSnapshot (takeSnapshot sExp) sExp.ledger r'.source (some r') =
                    eliminationAuthorsForSourceInSnapshot (takeSnapshot sExp) sExp.ledger sm.source (some sm) := by
                  unfold eliminationAuthorsForSourceInSnapshot; dsimp only; rw [hsrD, hsmSrc, hsoEq]
                rcases hNewCase with ⟨hwmEq, _⟩ | ⟨_, _, _, hCertE, hwmEq | ⟨why, hwmNew, hExpO⟩⟩ | ⟨rat, hstR, _, _, _⟩
                · obtain ⟨w1, w2, w3⟩ := hSm1WmS sm hsmIn hNotRiskSm wm (hwmEq ▸ hwm)
                  exact ⟨w1.trans (hsmSrc.trans hsrD.symm), hTotEq.symm ▸ w2, by rw [hElimExpEq, hsrD, ← hsmSrc]; exact w3⟩
                · obtain ⟨w1, w2, w3⟩ := hSm1WmS sm hsmIn hNotRiskSm wm (hwmEq ▸ hwm)
                  exact ⟨w1.trans (hsmSrc.trans hsrD.symm), hTotEq.symm ▸ w2, by rw [hElimExpEq, hsrD, ← hsmSrc]; exact w3⟩
                · rw [hwmNew] at hwm; injection hwm with heq; subst heq
                  refine ⟨hsmSrc.trans hsrD.symm, Nat.le_of_eq hTotEq.symm, ?_⟩
                  have hCertSnap := (validatePersisted_iff_snapshot _ _ _ _ _ "sm1.watermark.acknowledgedBy").mp hCertE
                  have he := (Bool.and_eq_true _ _).mp hExpO
                  have hCertOwn := validateSnapshotAuthority_of_explicitOwner _ _ _ _ _ he.1 hCertSnap
                  have hCertF := validateSnapshotAuthority_forElim_mono _ _ _ _ _ hCertOwn
                  rw [hExpOwn, hsrD]
                  apply vsa_of_sub hCertF
                  intro a ha
                  rw [mem_eraseDups_iff, List.mem_append] at ha
                  rcases ha with hSrc | hDef
                  · apply hElimSubS
                    apply hExpSourceSub d.source r' a hsrD _ hSrc
                    obtain ⟨r0, hr0, hsr0, hso0, _⟩ := hSm1SameSeen sm hsmIn
                    exact ⟨r0, hr0, hsr0.symm.trans hsmSrc, hsoEq.trans hso0⟩
                  · exact hElimSubS a (hExpElimSub d.source _ a hDef)
                · exact absurd hstR (hNotRisk prop.certifierRecord rat)
            · have hRiskStay : ∀ sm0 ∈ sm1s, (∃ a1 r1, sm0.state = .ownerAcceptedRisk a1 r1) → sm0 ∈ sysRes.sm1s := by
                intro sm0 hsm0In ⟨a1, r1, hsm0St⟩
                obtain ⟨r', hr'In, hr'Src, _, _⟩ := hSm1Pres sm0 hsm0In
                rcases hSm1Cases r' hr'In with hInOld | ⟨hsrD, _, _, hNotR, _⟩
                · have hEq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hInOld hsm0In hr'Src; exact hEq ▸ hr'In
                · exfalso
                  have hEq := mem_eq_of_map_nodup hInvP.sm1SourcesNodup hsm0In hsmIn (hr'Src.symm.trans (hsrD.trans hsmSrc.symm))
                  rw [hEq] at hsm0St; exact hNotR a1 r1 hsm0St
              intro d1 hd1In s0 a0 r0 hsc1
              obtain ⟨x, hxIn, rfl⟩ := List.mem_map.mp hd1In
              by_cases hx : (x.defectId == d.defectId) = true
              · have heq := mem_eq_of_map_nodup hDefsNd hxIn hdIn (beq_iff_eq.mp hx); subst heq
                simp only [hx, ↓reduceIte] at hsc1 ⊢
                change sysRes.sysClosure?.orElse (fun _ => x.systemicClosure) = _ at hsc1
                cases hs : sysRes.sysClosure? with
                | none =>
                  rw [hs] at hsc1
                  rcases hNoNewRisk x hdIn s0 a0 r0 hsc1 with ⟨sm0, hsm0In, hsm0Src, a1, r1, hsm0St⟩ | hInBr0
                  · exact .inl ⟨sm0, hRiskStay sm0 hsm0In ⟨a1, r1, hsm0St⟩, hsm0Src, a1, r1, hsm0St⟩
                  · exact .inr hInBr0
                | some sc' =>
                  rw [hs] at hsc1; injection hsc1 with heq; subst heq
                  obtain ⟨_, _, hscOk⟩ := hSysCl _ hs
                  rcases hscOk.2 with ⟨_, _, hEx⟩ | ⟨r1, hsmSt, _⟩
                  · exact .inl hEx
                  · exact .inl ⟨sm, hRiskStay sm hsmIn ⟨a0, r1, hsmSt⟩, hsmSrc, a0, r1, hsmSt⟩
              · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hsc1 ⊢
                rcases hNoNewRisk x hxIn s0 a0 r0 hsc1 with ⟨sm0, hsm0In, hsm0Src, a1, r1, hsm0St⟩ | hInBr0
                · exact .inl ⟨sm0, hRiskStay sm0 hsm0In ⟨a1, r1, hsm0St⟩, hsm0Src, a1, r1, hsm0St⟩
                · exact .inr hInBr0
            · obtain ⟨d0, hfd0, _, hd0Src, hd0Attr⟩ := hdInBr
              refine ⟨d0, hfd0, fun hPrNil => ?_⟩
              have hPrSplit : instRes.parkReasons = [] ∧ sysRes.parkReasons = [] := List.append_eq_nil_iff.mp hPrNil
              have hReqO : stagedProposalReqOwner prop = true → isExplicitOwner = true := by
                intro hreq
                unfold stagedProposalReqOwner at hreq
                rcases (Bool.or_eq_true _ _).mp hreq with hInstOrSys | hChurn
                · rcases (Bool.or_eq_true _ _).mp hInstOrSys with hInstR | hSysR
                  · have hInstR' : (match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) = true := by
                      cases hia : prop.instanceAction <;> simp [hia] at hInstR ⊢
                    exact (hInstReq hInstR').2 hPrSplit.1
                  · have hSysR' : (match prop.systemicAction with | .requestOwnerAcceptedRisk _ => true | _ => false) = true := by
                      cases hsa : prop.systemicAction <;> simp [hsa] at hSysR ⊢
                    exact hReqOwnerSys hSysR' hPrSplit.2 hPrSplit.1
                · have hReqCert : requireOwnerForCert = true := hChurn
                  exact validatePersisted_isExplicitOwner (hReqCert ▸ hCertOk)
              have hStgEq : stagedProposalAuthors s br d0 prop = stagedProposalAuthors s br d prop := by
                unfold stagedProposalAuthors; rw [hd0Src, hd0Attr]
              rw [hStgEq]
              exact hCertSnap (stagedProposalReqOwner prop) hReqO
            · intro src forms ls cert ca hu
              obtain ⟨rfl, hcOk⟩ := hUnvOk src forms ls cert ca hu
              obtain ⟨r0, hr0, hsr0, _, _⟩ := hSm1SameSeen sm hsmIn
              refine ⟨hdVal.2.1, List.any_eq_true.mpr ⟨r0, hr0, beq_iff_eq.mpr (hsr0.symm.trans hsmSrc)⟩, ?_⟩
              exact vsa_of_sub ((validatePersisted_iff_snapshot _ _ _ _ _ _).mp hcOk) hElimSubS

theorem foldStagedProposals_preserves
    {ownership : RepoOwnership} {s sExp : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {allowStale : Bool} {newPropIds : List DefectId}
    {ps : List PersistedClosureProposal} {acc acc' : StagedFoldAcc}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hInvP : CoreInv ownership (stateOfProposalAcc s br acc.defs acc.sm1s sweptHead))
    (hDefShape : acc.defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hExpOwn : sExp.ledger.ownership = s.ledger.ownership)
    (hExpCA : sExp.ledger.changeAuthors = s.ledger.changeAuthors)
    (hExpElimSub : ∀ src pred a, a ∈ defectsAuthorsForSource (takeSnapshot sExp) sExp.ledger src pred →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src)
    (hExpSourceSub : ∀ src (r : SM1Record) a,
      r.source = src →
      (∃ r0 ∈ s.ledger.sm1, r0.source = src ∧ r.seenOccurrences = r0.seenOccurrences) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sExp) sExp.ledger src (some r) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src)
    (hExpNd : (acc.expSm1s.map (·.source)).Nodup)
    (hExpSrcs : ∀ r0 ∈ s.ledger.sm1, ∃ re ∈ acc.expSm1s, re.source = r0.source)
    (hExpSameSeen : ∀ re ∈ acc.expSm1s, ∃ r0 ∈ s.ledger.sm1, re.source = r0.source ∧ re.seenOccurrences = r0.seenOccurrences ∧ re.repairIntroducedCount = r0.repairIntroducedCount)
    (hSm1SameSeen : ∀ r ∈ acc.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (hSm1WmS : ∀ r ∈ acc.sm1s, (∀ a1 r1, r.state ≠ .ownerAcceptedRisk a1 r1) → ∀ wm, r.watermark = some wm → validWatermarkIn sExp r wm)
    (hNoNewRisk : ∀ d1 ∈ acc.defs, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ acc.sm1s, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0))
    (hUnvAcc : ∀ src forms ls cert ca, acc.firstUnverified? = some (src, forms, ls, cert, ca) →
      src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
      validateSnapshotAuthority s.ledger.ownership cert ca.isSome
        (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ())
    (hStagedNd : ((acc.stagedProps ++ ps).map (·.defectId)).Nodup)
    (hStagedAcc : ∀ p ∈ acc.stagedProps,
      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        (acc.parkReasons = [] →
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ()))
    (hImmAcc : ∀ p ∈ acc.immediateOwnerProps, isImmediateOwnerOnlyShape p = true)
    (hFold : foldStagedProposals s.branchRuns s.ledger br sweptHead allowStale newPropIds acc ps = .ok acc') :
    CoreInv ownership (stateOfProposalAcc s br acc'.defs acc'.sm1s sweptHead) ∧
    sm1PastDeferMono acc.sm1s acc'.sm1s ∧
    sm1ExpStepS sExp acc.expSm1s acc'.expSm1s ∧
    acc'.defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
    (∀ r ∈ acc'.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) ∧
    (∀ r ∈ acc'.sm1s, (∀ a1 r1, r.state ≠ .ownerAcceptedRisk a1 r1) → ∀ wm, r.watermark = some wm → validWatermarkIn sExp r wm) ∧
    (∀ src forms ls cert ca, acc'.firstUnverified? = some (src, forms, ls, cert, ca) →
      src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
      validateSnapshotAuthority s.ledger.ownership cert ca.isSome
        (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ()) ∧
    (acc'.stagedProps.map (·.defectId)).Nodup ∧
    (∀ p ∈ acc'.stagedProps,
      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        (acc'.parkReasons = [] →
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ())) ∧
    (acc'.parkReasons = [] → acc.parkReasons = []) ∧
    (∀ p ∈ acc'.immediateOwnerProps, isImmediateOwnerOnlyShape p = true) := by
  induction ps generalizing acc with
  | nil =>
    unfold foldStagedProposals at hFold
    injection hFold with heq; subst heq
    rw [List.append_nil] at hStagedNd
    exact ⟨hInvP, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, sm1ExpStepS_refl _ _ hExpNd,
      hDefShape, hSm1SameSeen, hSm1WmS, hUnvAcc, hStagedNd, hStagedAcc, fun h => h, hImmAcc⟩
  | cons prop rest ih =>
    unfold foldStagedProposals at hFold
    cases heval : evaluateSingleProposal s.branchRuns s.ledger br sweptHead acc.defs acc.sm1s acc.expSm1s prop with
    | ok res =>
      rw [heval] at hFold; dsimp only at hFold
      obtain ⟨hInv1, hMono1, hExp1, hShape1, hSeen1, hWm1, hNoRisk1, hCert1, hUnv1, hImm1T⟩ :=
        evaluateSingleProposal_preserves hInvS hbr hnt hInvP hDefShape hExpOwn hExpCA hExpElimSub hExpSourceSub hExpNd hExpSrcs hExpSameSeen hSm1SameSeen hSm1WmS hNoNewRisk heval
      have hExpSrcs1 : ∀ r0 ∈ s.ledger.sm1, ∃ re ∈ res.expirySm1s, re.source = r0.source := by
        intro r0 hr0
        obtain ⟨re0, hre0, hsre0⟩ := hExpSrcs r0 hr0
        obtain ⟨re1, hre1, hsre1⟩ := hExp1.2.1 re0 hre0
        exact ⟨re1, hre1, hsre1.trans hsre0⟩
      have hExpSeen1 : ∀ re ∈ res.expirySm1s, ∃ r0 ∈ s.ledger.sm1, re.source = r0.source ∧ re.seenOccurrences = r0.seenOccurrences ∧ re.repairIntroducedCount = r0.repairIntroducedCount := by
        intro re hre
        rcases hExp1.2.2 re hre with hOld | ⟨r1, hr1, hsr1, hso1, hric1, _, _⟩
        · exact hExpSameSeen re hOld
        · obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hExpSameSeen r1 hr1
          exact ⟨r0, hr0, hsr1.trans hsr0, hso1.trans hso0, hric1.trans hric0⟩
      let canApplyImmediate : Bool :=
        res.isImmediateOwnerOnly &&
        match prop.systemicAction with
        | .keepStanding =>
          match acc.defs.find? (fun x => x.defectId == prop.defectId) with
          | none => false
          | some d =>
            !stagedMutatesSource acc.defs acc.stagedProps d.source &&
            match evaluateSingleProposal s.branchRuns { s.ledger with sm1 := acc.immediateSm1s } br sweptHead
              acc.defs acc.immediateSm1s acc.immediateSm1s prop with
            | .ok immRes =>
              immRes.parkReasons.isEmpty && !immRes.needsRepairCommit &&
              immRes.unverifiedCommit?.isNone && immRes.isImmediateOwnerOnly
            | .error _ => false
        | _ => true
      have hImmNext : ∀ p ∈ (if canApplyImmediate then acc.immediateOwnerProps ++ [prop] else acc.immediateOwnerProps),
          isImmediateOwnerOnlyShape p = true := by
        intro p hp
        cases hcan : canApplyImmediate with
        | false => simp only [hcan, Bool.false_eq_true, ↓reduceIte] at hp; exact hImmAcc p hp
        | true =>
          simp only [hcan, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
          rcases hp with hpOld | rfl
          · exact hImmAcc p hpOld
          · exact hImm1T ((Bool.and_eq_true _ _).mp hcan).1
      have hNd1 : (((if canApplyImmediate then acc.stagedProps else acc.stagedProps ++ [prop]) ++ rest).map (·.defectId)).Nodup := by
        cases hcan : canApplyImmediate with
        | false =>
          simpa [hcan, List.append_assoc] using hStagedNd
        | true =>
          simp only [↓reduceIte, List.map_append] at hStagedNd ⊢
          have h12 := List.nodup_append.mp (by simpa [List.map_append] using hStagedNd)
          have hCons := List.nodup_cons.mp h12.2.1
          exact List.nodup_append.mpr ⟨h12.1, hCons.2, fun x hx y hy => h12.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
      have hUnvNext : ∀ src forms ls cert ca,
          (if acc.firstUnverified?.isNone && res.unverifiedCommit?.isSome then res.unverifiedCommit? else acc.firstUnverified?) = some (src, forms, ls, cert, ca) →
          src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
          validateSnapshotAuthority s.ledger.ownership cert ca.isSome
            (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
            "afterVerifyUpstreamCommit.certRec" = .ok () := by
        intro src forms ls cert ca hu
        split at hu
        · exact hUnv1 src forms ls cert ca hu
        · exact hUnvAcc src forms ls cert ca hu
      have hStagedNext : ∀ p ∈ (if canApplyImmediate then acc.stagedProps else acc.stagedProps ++ [prop]),
          ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
            (acc.parkReasons ++ res.parkReasons = [] →
              validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
                (stagedProposalAuthors s br d p) (stagedProposalForElim p)
                "stagedClosures.certifierRecord" = .ok ()) := by
        intro p hp
        cases hcan : canApplyImmediate with
        | true =>
          simp only [hcan, ↓reduceIte] at hp
          obtain ⟨d, hfd, ha⟩ := hStagedAcc p hp
          exact ⟨d, hfd, fun hnil => ha (List.append_eq_nil_iff.mp hnil).1⟩
        | false =>
          simp only [hcan, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
          rcases hp with hpOld | rfl
          · obtain ⟨d, hfd, ha⟩ := hStagedAcc p hpOld
            exact ⟨d, hfd, fun hnil => ha (List.append_eq_nil_iff.mp hnil).1⟩
          · obtain ⟨d, hfd, ha⟩ := hCert1
            exact ⟨d, hfd, fun hnil => ha (List.append_eq_nil_iff.mp hnil).2⟩
      obtain ⟨hInvF, hMonoF, hExpF, hShapeF, hSeenF, hWmF, hUnvF, hNdF, hStagedF, hPrF, hImmF⟩ :=
        ih hInv1 (hShape1.trans hDefShape) hExp1.1 hExpSrcs1 hExpSeen1 hSeen1 hWm1 hNoRisk1 hUnvNext hNd1 hStagedNext hImmNext hFold
      exact ⟨hInvF, sm1PastDeferMono_trans hMono1 hMonoF, sm1ExpStepS_trans hExp1 hExpF,
        hShapeF, hSeenF, hWmF, hUnvF, hNdF, hStagedF,
        fun hnil => (List.append_eq_nil_iff.mp (hPrF hnil)).1, hImmF⟩
    | error e =>
      rw [heval] at hFold; dsimp only at hFold
      cases allowStale with
      | false => simp at hFold
      | true =>
        simp only [↓reduceIte] at hFold
        cases hsr : stagedEvalStaleReason? e with
        | none => rw [hsr] at hFold; cases hFold
        | some pr =>
          rw [hsr] at hFold; dsimp only at hFold
          have hNd1 : ((acc.stagedProps ++ rest).map (·.defectId)).Nodup := by
            rw [List.map_append] at hStagedNd ⊢
            have h12 := List.nodup_append.mp hStagedNd
            have hCons := List.nodup_cons.mp h12.2.1
            exact List.nodup_append.mpr ⟨h12.1, hCons.2, fun x hx y hy => h12.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
          have hStagedNext : ∀ p ∈ acc.stagedProps,
              ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
                (acc.parkReasons ++ [pr] = [] →
                  validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
                    (stagedProposalAuthors s br d p) (stagedProposalForElim p)
                    "stagedClosures.certifierRecord" = .ok ()) := by
            intro p hp
            obtain ⟨d, hfd, _⟩ := hStagedAcc p hp
            exact ⟨d, hfd, fun hnil => by cases (List.append_eq_nil_iff.mp hnil).2⟩
          obtain ⟨hInvF, hMonoF, hExpF, hShapeF, hSeenF, hWmF, hUnvF, hNdF, hStagedF, hPrF, hImmF⟩ :=
            ih (acc := { acc with parkReasons := acc.parkReasons ++ [pr], conflictingIds := acc.conflictingIds ++ [prop.defectId] })
              hInvP hDefShape hExpNd hExpSrcs hExpSameSeen hSm1SameSeen hSm1WmS hNoNewRisk hUnvAcc hNd1 hStagedNext hImmAcc hFold
          exact ⟨hInvF, hMonoF, hExpF, hShapeF, hSeenF, hWmF, hUnvF, hNdF, hStagedF,
            fun hnil => (List.append_eq_nil_iff.mp (hPrF hnil)).1, hImmF⟩

theorem defectsAuthorsForSource_sub_elim
    {ownership : RepoOwnership} {s : KernelState} (hInv : CoreInv ownership s)
    (src : DefectSource) (pred : ChangeDefect → Bool) (a : ActorId)
    (ha : a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred) :
    a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
  unfold defectsAuthorsForSource takeSnapshot at ha
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
  rcases ha with hEj | hBr
  · obtain ⟨d, hdF, ha1⟩ := List.mem_flatMap.mp hEj
    rw [List.mem_filter] at hdF
    have h12 := (Bool.and_eq_true _ _).mp hdF.2
    left; rw [mem_eraseDups_iff, List.mem_append]; right
    exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, h12.1⟩, ha1⟩
  · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
    obtain ⟨d, hdF, ha1⟩ := List.mem_flatMap.mp hdB
    rw [List.mem_filter] at hdF
    have h12 := (Bool.and_eq_true _ _).mp hdF.2
    obtain ⟨r, hrIn, hrSrc, hcov⟩ :=
      hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbIn, hdF.1⟩))
    right
    have hsrcEq : d.source = src := beq_iff_eq.mp h12.1
    have hfdR : s.ledger.sm1.find? (fun x => x.source == src) = some r := by
      rw [← hsrcEq, ← hrSrc]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hrIn
    rw [hfdR]; dsimp only
    have haEmpty : a ∈ lookupLedgerAuthors s.ledger d.attributedChanges [] :=
      lookupLedgerAuthors_extra_sub_empty hInv hbIn a ha1
    unfold lookupLedgerAuthors at haEmpty
    simp only [List.filter_nil, List.flatMap_nil, List.append_nil, mem_eraseDups_iff] at haEmpty
    obtain ⟨p, hpF, haP⟩ := List.mem_flatMap.mp haEmpty
    rw [List.mem_filter] at hpF
    have hcidIn : p.1 ∈ d.attributedChanges.changes.toList := (nel_contains_iff_mem _ _).mp hpF.2
    obtain ⟨occ, hocc, hhas⟩ := hcov p.1 hcidIn
    refine List.mem_flatMap.mpr ⟨occ, hocc, ?_⟩
    unfold lookupLedgerAuthors
    simp only [List.filter_nil, List.flatMap_nil, List.append_nil, mem_eraseDups_iff]
    exact List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hpF.1, hhas⟩, haP⟩

theorem foldStagedProposals_init_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {allowStale : Bool} {newPropIds : List DefectId}
    {ps : List PersistedClosureProposal} {acc' : StagedFoldAcc}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNd : (ps.map (·.defectId)).Nodup)
    (hFold : foldStagedProposals s.branchRuns s.ledger br sweptHead allowStale newPropIds (initStagedFoldAcc s.ledger br) ps = .ok acc') :
    CoreInv ownership (stateOfProposalAcc s br acc'.defs acc'.sm1s sweptHead) ∧
    sm1StepMono s.ledger.sm1 acc'.sm1s ∧
    sm1ExpStepS s s.ledger.sm1 acc'.expSm1s ∧
    acc'.defs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
    (∀ r ∈ acc'.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) ∧
    (∀ src forms ls cert ca, acc'.firstUnverified? = some (src, forms, ls, cert, ca) →
      src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
      validateSnapshotAuthority s.ledger.ownership cert ca.isSome
        (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ()) ∧
    (acc'.stagedProps.map (·.defectId)).Nodup ∧
    (∀ p ∈ acc'.stagedProps,
      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        (acc'.parkReasons = [] →
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ())) ∧
    (∀ p ∈ acc'.immediateOwnerProps, isImmediateOwnerOnlyShape p = true) := by
  have hExpSrcSelf : ∀ src (r : SM1Record) a,
      r.source = src →
      (∃ r0 ∈ s.ledger.sm1, r0.source = src ∧ r.seenOccurrences = r0.seenOccurrences) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some r) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src r a _ ⟨r0, hr0, hsr0, hso0⟩ ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · exact .inl hAct
    · right
      have hf0 : s.ledger.sm1.find? (fun x => x.source == src) = some r0 := by
        rw [← hsr0]; exact find?_eq_some_of_mem_nodup hInvS.sm1SourcesNodup hr0
      rw [hf0]; dsimp only; rw [← hso0]; exact hSeen
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, _, h11⟩ :=
    foldStagedProposals_preserves (sExp := s) (acc := initStagedFoldAcc s.ledger br) hInvS hbr hnt
      (coreInv_stateOfProposalAcc_init hInvS hbr hnt) rfl rfl rfl
      (defectsAuthorsForSource_sub_elim hInvS)
      hExpSrcSelf
      hInvS.sm1SourcesNodup
      (fun r hr => ⟨r, hr, rfl⟩)
      (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
      (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
      (fun r hr _ wm hwm => (hInvS.sm1Valid r hr).2.2.2 wm hwm)
      (fun d1 hd1 _ _ _ hsc => .inr ⟨d1, hd1, rfl, rfl, rfl, hsc⟩)
      (fun _ _ _ _ _ h => by cases h)
      hNd
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      hFold
  exact ⟨h1, sm1StepMono_of_pastDeferMono h2, h3, h4, h5, h7, h8, h9, h11⟩

theorem commitStagedClosures_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {out : StagedCommitOutcome}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hcom : commitStagedClosures s.branchRuns s.ledger br sweptHead = .ok out) :
    match out with
    | .needsRepair _ => True
    | .needsVerifyUpstream src _ _ cert ca =>
      src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true ∧
      validateSnapshotAuthority s.ledger.ownership cert ca.isSome
        (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ()
    | .committed ledC brC stagedPrs =>
      ledC = { s.ledger with sm1 := ledC.sm1 } ∧
      brC = { br with defects := brC.defects, stagedClosures := [], passedWithOverride := hasActiveShippedException brC.defects || br.ciOverrideRationale.isSome } ∧
      CoreInv ownership (stateOfProposalAcc s br brC.defects ledC.sm1 sweptHead) ∧
      sm1StepMono s.ledger.sm1 ledC.sm1 ∧
      (stagedPrs = [] → collectUnresolvedParkingReasons ledC.sm1 brC.defects = [] ∨ br.stagedClosures = []) := by
  unfold commitStagedClosures at hcom
  cases hEmp : br.stagedClosures.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte] at hcom
    injection hcom with heq; subst heq
    have hNil : br.stagedClosures = [] := List.isEmpty_iff.mp hEmp
    have hPow := (hInvS.branchRunsValid br hbr).2.2.2.2.2.2.2.2.1
    unfold hasBranchRunOverride at hPow
    refine ⟨rfl, ?_, coreInv_stateOfProposalAcc_init hInvS hbr hnt, sm1StepMono_refl _ hInvS.sm1SourcesNodup, fun _ => .inr hNil⟩
    cases br; dsimp only at hNil hPow ⊢; rw [hNil, hPow]
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hcom
    have hNe : br.stagedClosures ≠ [] := fun h => by rw [h] at hEmp; cases hEmp
    have hNdStaged : (br.stagedClosures.map (·.defectId)).Nodup :=
      ((hInvS.branchRunsValid br hbr).2.2.2.2.2.2.2.1 hNe).2.1
    have hNdOrd : ((orderProposalsForEval br.stagedClosures).map (·.defectId)).Nodup :=
      orderProposalsForEval_nodup hNdStaged
    cases hFold : foldStagedProposals s.branchRuns s.ledger br sweptHead true [] (initStagedFoldAcc s.ledger br) (orderProposalsForEval br.stagedClosures) with
    | error e => rw [hFold] at hcom; cases hcom
    | ok acc =>
      rw [hFold] at hcom; dsimp only at hcom
      obtain ⟨hInvA, hMonoA, hExpA, _, _, hUnvA, _, _, _⟩ :=
        foldStagedProposals_init_preserves hInvS hbr hnt hNdOrd hFold
      have hPow := (hInvS.branchRunsValid br hbr).2.2.2.2.2.2.2.2.1
      unfold hasBranchRunOverride at hPow
      have hExpCore : CoreInv ownership (stateOfProposalAcc s br br.defects acc.expSm1s sweptHead) :=
        coreInv_stateOfProposalAcc_init (coreInv_of_sm1ExpStepS hInvS hExpA) hbr hnt
      have hExpMono : sm1StepMono s.ledger.sm1 acc.expSm1s :=
        sm1StepMono_of_expStepS hInvS.sm1SourcesNodup hExpA
      by_cases hPr : (!acc.parkReasons.isEmpty) = true
      · simp only [hPr, ↓reduceIte] at hcom
        injection hcom with heq; subst heq
        refine ⟨rfl, ?_, hExpCore, hExpMono, fun hNil => ?_⟩
        · cases br; dsimp only at hPow ⊢; rw [hPow]
        · exfalso
          cases hprL : acc.parkReasons with
          | nil => rw [hprL] at hPr; cases hPr
          | cons r rs =>
            have hIn : r ∈ (acc.repairDefectIds.map ParkingReason.missingTwoPartClosure ++ acc.parkReasons).eraseDups := by
              rw [mem_eraseDups_iff, List.mem_append]; exact .inr (by rw [hprL]; exact List.mem_cons_self)
            rw [hNil] at hIn; cases hIn
      · simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hcom
        cases hRep : NonEmptyList.ofList? (acc.repairDefectIds.map ParkingReason.missingTwoPartClosure).eraseDups with
        | some rs =>
          rw [hRep] at hcom; injection hcom with heq; subst heq; trivial
        | none =>
          rw [hRep] at hcom; dsimp only at hcom
          cases hUnv : acc.firstUnverified? with
          | some u =>
            rcases u with ⟨src, forms, ls, cert, ca⟩
            rw [hUnv] at hcom; injection hcom with heq; subst heq
            exact hUnvA src forms ls cert ca hUnv
          | none =>
            rw [hUnv] at hcom; dsimp only at hcom
            by_cases hPost : (!(collectUnresolvedParkingReasons acc.sm1s acc.defs).isEmpty) = true
            · simp only [hPost, ↓reduceIte] at hcom
              injection hcom with heq; subst heq
              refine ⟨rfl, ?_, hExpCore, hExpMono, fun hNil => ?_⟩
              · cases br; dsimp only at hPow ⊢; rw [hPow]
              · rw [hNil] at hPost; cases hPost
            · simp only [hPost, Bool.false_eq_true, ↓reduceIte] at hcom
              injection hcom with heq; subst heq
              have hPostNil : collectUnresolvedParkingReasons acc.sm1s acc.defs = [] := by
                cases hL : collectUnresolvedParkingReasons acc.sm1s acc.defs with
                | nil => rfl
                | cons _ _ => rw [hL] at hPost; simp at hPost
              exact ⟨rfl, rfl, hInvA, hMonoA, fun _ => .inl hPostNil⟩

theorem evaluateSingleProposal_stateOfProposalAcc_eq
    {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal}
    (hbr : br ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hNdRun : (s.branchRuns.map (·.runId)).Nodup)
    (brCur : BranchRunState)
    (hSameBranch : brCur.branch.branch = br.branch.branch)
    (hSameRunId : brCur.runId = br.runId)
    (hNonTerm : brCur.phase.isTerminal = false)
    (hSameChanges : brCur.changes = br.changes)
    (hSameEjected : brCur.ejectedChanges = br.ejectedChanges)
    (hSameVerified : brCur.verifiedUpstreamCommits = br.verifiedUpstreamCommits)
    (hSameDefs : brCur.defects = defs) :
    evaluateSingleProposal (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } brCur sweptHead defs sm1s expSm1s prop =
    evaluateSingleProposal (stateOfProposalAcc s br defs sm1s sweptHead).branchRuns { s.ledger with sm1 := sm1s }
      { br with phase := .sweeping .review [] sweptHead, defects := defs, stagedClosures := [], passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
      sweptHead defs sm1s expSm1s prop := by
  let brP : BranchRunState :=
    { br with
      phase := .sweeping .review [] sweptHead
      defects := defs
      stagedClosures := []
      passedWithOverride := hasActiveShippedException defs || br.ciOverrideRationale.isSome }
  change evaluateSingleProposal (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } brCur sweptHead defs sm1s expSm1s prop =
    evaluateSingleProposal (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP sweptHead defs sm1s expSm1s prop
  have hActEq : ∀ occ, activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brCur occ =
      activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP occ := by
    intro occ; unfold activeAuthorsForOccurrence; rw [hSameChanges, hSameEjected]
  have hElimEq : ∀ src,
      activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } brCur defs src =
      activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP defs src := by
    intro src
    unfold activeAuthorsForSourceAcrossRuns; dsimp only
    have hCurEq : ((defs.filter fun d => d.source == src).flatMap fun d => activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brCur d.attributedChanges) =
        ((defs.filter fun d => d.source == src).flatMap fun d => activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges) :=
      list_flatMap_congr (fun d _ => hActEq d.attributedChanges)
    have hOthEq : ((upsertBranchRun s.branchRuns brCur).filter fun b => !b.phase.isTerminal && b.runId != brCur.runId) =
        ((upsertBranchRun s.branchRuns brP).filter fun b => !b.phase.isTerminal && b.runId != brP.runId) := by
      rw [hSameRunId, upsertBranchRun_replace_map hbr hSameBranch, upsertBranchRun_replace_map hbr (show brP.branch.branch = br.branch.branch from rfl),
          List.filter_map, List.filter_map]
      have hF1 : s.branchRuns.filter ((fun b => !b.phase.isTerminal && b.runId != br.runId) ∘
            fun b => if b.branch.branch == br.branch.branch then brCur else b) =
          s.branchRuns.filter fun b => !b.phase.isTerminal && b.runId != br.runId := by
        apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
        by_cases h : (b.branch.branch == br.branch.branch) = true
        · have heq := mem_eq_of_map_nodup hNd hb hbr (beq_iff_eq.mp h); subst heq
          simp [hSameRunId]
        · simp [h]
      have hF2 : s.branchRuns.filter ((fun b => !b.phase.isTerminal && b.runId != brP.runId) ∘
            fun b => if b.branch.branch == br.branch.branch then brP else b) =
          s.branchRuns.filter fun b => !b.phase.isTerminal && b.runId != br.runId := by
        apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
        by_cases h : (b.branch.branch == br.branch.branch) = true
        · have heq := mem_eq_of_map_nodup hNd hb hbr (beq_iff_eq.mp h); subst heq
          simp [brP]
        · simp [h, brP]
      rw [hF1, hF2]
      apply List.map_congr_left; intro b hb
      by_cases heq : (b.branch.branch == br.branch.branch) = true
      · exfalso
        have hEqB := mem_eq_of_map_nodup hNd (List.mem_filter.mp hb).1 hbr (beq_iff_eq.mp heq)
        have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2
        subst hEqB; simp [bne] at h12
      · simp [heq]
    have _ := hNdRun
    rw [hCurEq, hOthEq]
  have hDefRunsEq : ∀ src pred,
      defectsAuthorsForSourceInRuns (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } src pred =
      defectsAuthorsForSourceInRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } src pred := by
    intro src pred
    unfold defectsAuthorsForSourceInRuns; dsimp only
    rw [upsertBranchRun_replace_map hbr hSameBranch, upsertBranchRun_replace_map hbr (show brP.branch.branch = br.branch.branch from rfl),
        List.flatMap_map, List.flatMap_map]
    have hFm : (s.branchRuns.flatMap fun b =>
          ((if b.branch.branch == br.branch.branch then brCur else b).defects.filter fun d => d.source == src && pred d).flatMap
            fun d => lookupLedgerAuthors { s.ledger with sm1 := sm1s } d.attributedChanges
              ((if b.branch.branch == br.branch.branch then brCur else b).changes ++
               (if b.branch.branch == br.branch.branch then brCur else b).ejectedChanges)) =
        (s.branchRuns.flatMap fun b =>
          ((if b.branch.branch == br.branch.branch then brP else b).defects.filter fun d => d.source == src && pred d).flatMap
            fun d => lookupLedgerAuthors { s.ledger with sm1 := sm1s } d.attributedChanges
              ((if b.branch.branch == br.branch.branch then brP else b).changes ++
               (if b.branch.branch == br.branch.branch then brP else b).ejectedChanges)) := by
      apply list_flatMap_congr; intro b _
      by_cases h : (b.branch.branch == br.branch.branch) = true
      · simp only [h, ↓reduceIte, brP, hSameDefs, hSameChanges, hSameEjected]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  have hSrcWideEq : ∀ src sm,
      sourceWideAuthorsInRuns (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } src sm =
      sourceWideAuthorsInRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } src sm := by
    intro src sm
    unfold sourceWideAuthorsInRuns; dsimp only
    rw [upsertBranchRun_replace_map hbr hSameBranch, upsertBranchRun_replace_map hbr (show brP.branch.branch = br.branch.branch from rfl),
        List.filter_map, List.filter_map, List.flatMap_map, List.flatMap_map]
    have hF : s.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br.branch.branch then brCur else b) =
        s.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br.branch.branch then brP else b) := by
      apply list_filter_congr; intro b _; dsimp only [Function.comp_def]
      by_cases h : (b.branch.branch == br.branch.branch) = true
      · simp only [h, ↓reduceIte, brP, hNonTerm]; rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hF]
    have hFm : ((s.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br.branch.branch then brP else b)).flatMap
          fun b => ((if b.branch.branch == br.branch.branch then brCur else b).defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors { s.ledger with sm1 := sm1s } d.attributedChanges
              ((if b.branch.branch == br.branch.branch then brCur else b).changes ++
               (if b.branch.branch == br.branch.branch then brCur else b).ejectedChanges)) =
        ((s.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br.branch.branch then brP else b)).flatMap
          fun b => ((if b.branch.branch == br.branch.branch then brP else b).defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors { s.ledger with sm1 := sm1s } d.attributedChanges
              ((if b.branch.branch == br.branch.branch then brP else b).changes ++
               (if b.branch.branch == br.branch.branch then brP else b).ejectedChanges)) := by
      apply list_flatMap_congr; intro b _
      by_cases h : (b.branch.branch == br.branch.branch) = true
      · simp only [h, ↓reduceIte, brP, hSameDefs, hSameChanges, hSameEjected]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  unfold evaluateSingleProposal
  cases hfd : defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rfl
  | some d =>
    dsimp only
    rw [hActEq d.attributedChanges, hElimEq d.source]
    have hSysEq : ∀ sm instCl,
        evalSystemicProposal (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } brCur sweptHead d sm
          (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges)
          (activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP defs d.source)
          sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) instCl =
        evalSystemicProposal (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP sweptHead d sm
          (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges)
          (activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP defs d.source)
          sm1s expSm1s prop (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) instCl := by
      intro sm instCl; unfold evalSystemicProposal
      split
      · rfl
      · cases prop.systemicAction with
        | keepStanding => rfl
        | proposeDeferredWithinBounds _ => rfl
        | proposeEliminatedUpstream _ _ =>
          unfold evalProposeEliminatedSystemic; dsimp only; rw [hSameVerified]
        | requestOwnerAcceptedRisk _ =>
          dsimp only
          split
          · cases validatePersistedAuthorityRecord { s.ledger with sm1 := sm1s }.ownership prop.certifierRecord true
                (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges) false with
            | error _ => rfl
            | ok u2 =>
              cases u2; dsimp only
              unfold validateOwnerAcceptedRiskCrossBranch; dsimp only; rw [hSrcWideEq, hDefRunsEq]
          · rfl
    have hTail : ∀ (reqO bElim : Bool) (cAuth : List ActorId),
        (match validatePersistedAuthorityRecord { s.ledger with sm1 := sm1s }.ownership prop.certifierRecord reqO cAuth bElim with
          | Except.error err => Except.error err
          | Except.ok () =>
            match findSM1? sm1s d.source with
            | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
            | some sm =>
              match evalInstanceProposal { s.ledger with sm1 := sm1s } sweptHead d
                  (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges) prop
                  (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
              | Except.error err => Except.error err
              | Except.ok instRes =>
                match evalSystemicProposal (upsertBranchRun s.branchRuns brCur) { s.ledger with sm1 := sm1s } brCur sweptHead d sm
                    (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges)
                    (activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP defs d.source)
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
        (match validatePersistedAuthorityRecord { s.ledger with sm1 := sm1s }.ownership prop.certifierRecord reqO cAuth bElim with
          | Except.error err => Except.error err
          | Except.ok () =>
            match findSM1? sm1s d.source with
            | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
            | some sm =>
              match evalInstanceProposal { s.ledger with sm1 := sm1s } sweptHead d
                  (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges) prop
                  (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
              | Except.error err => Except.error err
              | Except.ok instRes =>
                match evalSystemicProposal (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP sweptHead d sm
                    (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges)
                    (activeAuthorsForSourceAcrossRuns (upsertBranchRun s.branchRuns brP) { s.ledger with sm1 := sm1s } brP defs d.source)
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
      cases validatePersistedAuthorityRecord { s.ledger with sm1 := sm1s }.ownership prop.certifierRecord reqO cAuth bElim with
      | error _ => rfl
      | ok u =>
        cases u; dsimp only
        cases findSM1? sm1s d.source with
        | none => rfl
        | some sm =>
          dsimp only
          cases evalInstanceProposal { s.ledger with sm1 := sm1s } sweptHead d
              (activeAuthorsForOccurrence { s.ledger with sm1 := sm1s } brP d.attributedChanges) prop
              (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
          | error _ => rfl
          | ok instRes =>
            dsimp only; rw [hSysEq sm instRes.instClosure?]
    exact hTail _ _ _

end

end VandVCore.Proofs
