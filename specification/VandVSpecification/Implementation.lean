module

public import LeanIntent.Execution
public import VandVCore
public import VandVSpecification.Deliverables

@[expose] public section

namespace VandVSpecification.Implementation

open LeanIntent
open VandVCore
open VandVCore.Obligations
open VandVCore.Proofs
open VandVSpecification.Records
open VandVSpecification.Deliverables

theorem stepReachable_iff_reachable {ownership : RepoOwnership} {s : KernelState} :
    StepReachable VandVCore.step ownership s ↔ Reachable ownership s := by
  constructor
  · intro h
    induction h with
    | init => exact Reachable.init
    | step _ hstep ih => exact Reachable.step ih hstep
  · intro h
    induction h with
    | init => exact StepReachable.init
    | step _ hstep ih => exact StepReachable.step ih hstep

theorem stepNonOwnerReachable_iff_nonOwnerReachable {ownership : RepoOwnership} {s : KernelState} :
    StepNonOwnerReachable VandVCore.step ownership s ↔ NonOwnerReachable ownership s := by
  constructor
  · intro h
    induction h with
    | init => exact NonOwnerReachable.init
    | step _ hno hstep ih => exact NonOwnerReachable.step ih hno hstep
  · intro h
    induction h with
    | init => exact StepNonOwnerReachable.init
    | step _ hno hstep ih => exact StepNonOwnerReachable.step ih hno hstep

theorem impl_o1_replaySnapshotEquivalence : ReplaySnapshotEquivalence :=
  o1_replaySnapshotEquivalence

theorem impl_o2_noUnattendedOwnerAuthority : NoUnattendedOwnerAuthority :=
  o2_noUnattendedOwnerAuthority

theorem impl_o3_authorFixerSeparation : AuthorFixerSeparation :=
  o3_authorFixerSeparation

theorem impl_o4_irreversibleDeferralExpiry : IrreversibleDeferralExpiry :=
  o4_irreversibleDeferralExpiry

theorem impl_o5_falsifiedEliminationNoDefer : FalsifiedEliminationNoDefer :=
  o5_falsifiedEliminationNoDefer

theorem impl_o6_sameChangeSiblingDeadlockFreedom : SameChangeSiblingDeadlockFreedom :=
  o6_sameChangeSiblingDeadlockFreedom

theorem impl_o7_verifyNoGoZeroFindingSM1Isolation : VerifyNoGoZeroFindingSM1Isolation :=
  o7_verifyNoGoZeroFindingSM1Isolation

theorem impl_o8_cleanNoSurfaceApprovalClearsVerifyRecheck :
    CleanNoSurfaceApprovalClearsVerifyRecheck :=
  o8_cleanNoSurfaceApprovalClearsVerifyRecheck

theorem impl_o9_idempotentEffectSettlement : IdempotentEffectSettlement :=
  o9_idempotentEffectSettlement

theorem impl_o10_neutralizationFailClosed : NeutralizationFailClosed :=
  o10_neutralizationFailClosed

theorem impl_o11_cleanSetImmunity : CleanSetImmunity :=
  o11_cleanSetImmunity

theorem impl_o12_nonOwnerProgressWitness : NonOwnerProgressWitness :=
  o12_nonOwnerProgressWitness

theorem impl_o13_closedDefectLandingInvariant : ClosedDefectLandingInvariant :=
  o13_closedDefectLandingInvariant

theorem impl_o14_custodyAndPrePushAttestationSafety : CustodyAndPrePushAttestationSafety :=
  o14_custodyAndPrePushAttestationSafety

theorem impl_o15_noPrematureSM1Mutation : NoPrematureSM1Mutation :=
  o15_noPrematureSM1Mutation

theorem impl_o16_multiChangeBatchRecurrence : MultiChangeBatchRecurrence :=
  o16_multiChangeBatchRecurrence

theorem impl_o17_authorResweepFailClosed : AuthorResweepFailClosed :=
  o17_authorResweepFailClosed

theorem impl_o18_orphanReapFailClosed : OrphanReapFailClosed :=
  o18_orphanReapFailClosed

theorem kernelStep_meets : kernelStepRecord.Meets VandVCore.step := by
  refine ⟨IntentRecord.dom_of_nil rfl _, ?_⟩
  intro c hc
  simp only [kernelStepRecord, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, _, _, ownership, s, s', nowMs, rid?, dec, cmds, hR, hOrig, hSt⟩ :=
      o2_noUnattendedOwnerAuthority
    exact ⟨h1, ownership, s, s', nowMs, rid?, dec, cmds, stepReachable_iff_reachable.mpr hR, hOrig, hSt⟩
  · obtain ⟨_, _, _, h4, ownership, s, s', nowMs, key, newHead, fixer, mods, cmds, hR, hSt⟩ :=
      o3_authorFixerSeparation
    refine ⟨fun o s s' t k nh fx md cs hR' hSt' => h4 o s s' t k nh fx md cs (stepReachable_iff_reachable.mp hR') hSt',
      ownership, s, s', nowMs, key, newHead, fixer, mods, cmds, stepReachable_iff_reachable.mpr hR, hSt⟩
  · obtain ⟨_, h2, ownership, s, r, pb, tr, hR, hIn, hSt⟩ := o4_irreversibleDeferralExpiry
    refine ⟨fun o s s' t ev cs r pb tr hR' => h2 o s s' t ev cs r pb tr (stepReachable_iff_reachable.mp hR'),
      ownership, s, r, pb, tr, stepReachable_iff_reachable.mpr hR, hIn, hSt⟩
  · obtain ⟨_, h2, ownership, s, r, pf, fa, hR, hIn, hSt⟩ := o5_falsifiedEliminationNoDefer
    refine ⟨fun o s s' t ev cs r pf fa hR' => h2 o s s' t ev cs r pf fa (stepReachable_iff_reachable.mp hR'),
      ownership, s, r, pf, fa, stepReachable_iff_reachable.mpr hR, hIn, hSt⟩
  · obtain ⟨_, _, h3, ownership, s, s', nowMs, runId, br, report, cf, r0, bounds, cert, orig, cmds,
        hR, hF, hIn, hSrc, hSt, hRep, hAttr, hSeen, hFinds, hStep⟩ :=
      o6_sameChangeSiblingDeadlockFreedom
    refine ⟨fun o s s' t rid br rep cf r0 b c orig cs hR' =>
        h3 o s s' t rid br rep cf r0 b c orig cs (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, runId, br, report, cf, r0, bounds, cert, orig, cmds,
      stepReachable_iff_reachable.mpr hR, hF, hIn, hSrc, hSt, hRep, hAttr, hSeen, hFinds, hStep⟩
  · obtain ⟨h1, ownership, s, s', nowMs, runId, report, claims, hR, hV, hNf, hSt⟩ :=
      o7_verifyNoGoZeroFindingSM1Isolation
    exact ⟨h1, ownership, s, s', nowMs, runId, report, claims, stepReachable_iff_reachable.mpr hR, hV, hNf, hSt⟩
  · obtain ⟨h1, ownership, s, s', nowMs, runId, cmds, br, rs, headSha, rem, owner, hR, hF, hPh, hSt⟩ :=
      o8_cleanNoSurfaceApprovalClearsVerifyRecheck
    refine ⟨fun o s s' t rid cs br rs h r ow hR' => h1 o s s' t rid cs br rs h r ow (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, runId, cmds, br, rs, headSha, rem, owner,
      stepReachable_iff_reachable.mpr hR, hF, hPh, hSt⟩
  · obtain ⟨h1, ownership, s, br, key, outcome, observed, hR, hF, hSet, hE1, hE2⟩ :=
      o9_idempotentEffectSettlement
    exact ⟨h1, ownership, s, br, key, outcome, observed, stepReachable_iff_reachable.mpr hR, hF, hSet, hE1, hE2⟩
  · obtain ⟨_, h2, ownership, s, s', nowMs, ev, cmds, br, pol, spec, hR, hSt, hIn, hPol, hDis, hCmd, hRid⟩ :=
      o10_neutralizationFailClosed
    refine ⟨fun o s s' t ev cs br pol hR' => h2 o s s' t ev cs br pol (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, ev, cmds, br, pol, spec,
      stepReachable_iff_reachable.mpr hR, hSt, hIn, hPol, hDis, hCmd, hRid⟩
  · obtain ⟨h1, ownership, s, br, pol, headSha, nowMs, rDebt, hR, hDebtIn, hDebtSt, hBrIn, hPol, hDef, hStg, hPh, hTs⟩ :=
      o11_cleanSetImmunity
    refine ⟨fun o s br pol h t hR' => h1 o s br pol h t (stepReachable_iff_reachable.mp hR'),
      ownership, s, br, pol, headSha, nowMs, rDebt,
      stepReachable_iff_reachable.mpr hR, hDebtIn, hDebtSt, hBrIn, hPol, hDef, hStg, hPh, hTs⟩
  · obtain ⟨ownership, s, br, headSha, prRef, hR, hIn, hPh⟩ := o12_nonOwnerProgressWitness
    exact ⟨ownership, s, br, headSha, prRef, stepNonOwnerReachable_iff_nonOwnerReachable.mpr hR, hIn, hPh⟩
  · obtain ⟨h1, h2, ownership, s, s', nowMs, ev, cmds, rid, br', d, r,
        hR, hSt, hPub, hF, hDIn, hCl, hRIn, hSrc, hStand, hCh⟩ :=
      o13_closedDefectLandingInvariant
    refine ⟨fun o s br hR' => h1 o s br (stepReachable_iff_reachable.mp hR'),
      fun o s s' t ev cs rid hR' => h2 o s s' t ev cs rid (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, ev, cmds, rid, br', d, r,
      stepReachable_iff_reachable.mpr hR, hSt, hPub, hF, hDIn, hCl, hRIn, hSrc, hStand, hCh⟩
  · obtain ⟨h1, h2, ownership, s, s1, s2, t1, t2, k1, k2, plan, pr, cmds1, cmds2, w,
        hR, hSt1, hNe1, hSt2, hPush, hEx, hAtt⟩ :=
      o14_custodyAndPrePushAttestationSafety
    refine ⟨fun o s s' t ev cs rid w hR' => h1 o s s' t ev cs rid w (stepReachable_iff_reachable.mp hR'),
      fun o s s' t k pl pr cs hR' => h2 o s s' t k pl pr cs (stepReachable_iff_reachable.mp hR'),
      ownership, s, s1, s2, t1, t2, k1, k2, plan, pr, cmds1, cmds2, w,
      stepReachable_iff_reachable.mpr hR, hSt1, hNe1, hSt2, hPush, hEx, hAtt⟩
  · obtain ⟨h1, ownership, s, s', nowMs, runId, br, props, cmds, ids, rem, headSha, r,
        hR, hF, hPh, hNo, hIn, hSt, hStep⟩ :=
      o15_noPrematureSM1Mutation
    refine ⟨fun o s s' t rid br ps cs rem hs hR' => h1 o s s' t rid br ps cs rem hs (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, runId, br, props, cmds, ids, rem, headSha, r,
      stepReachable_iff_reachable.mpr hR, hF, hPh, hNo, hIn, hSt, hStep⟩
  · obtain ⟨_, _, h3, ownership, s, s', nowMs, runId, br, report, f1, f2, src, c1, c2, cmds,
        hR, hF, hNe, hS1, hS2, hA1, hA2, hR1, hR2, hAll, hRep, hStep⟩ :=
      o16_multiChangeBatchRecurrence
    refine ⟨fun o s s' t rid br rep f1 f2 src c1 c2 cs hR' =>
        h3 o s s' t rid br rep f1 f2 src c1 c2 cs (stepReachable_iff_reachable.mp hR'),
      ownership, s, s', nowMs, runId, br, report, f1, f2, src, c1, c2, cmds,
      stepReachable_iff_reachable.mpr hR, hF, hNe, hS1, hS2, hA1, hA2, hR1, hR2, hAll, hRep, hStep⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ownership, s, s1, s2, t1, t2, runId, br, br1,
        parkedHead, newHead, rem, rem', repairStep, actors, pend, cmds1, cmds2,
        hR, hF, hPh, hNe, hStep1, hF1, hPh1, hStep2, hRew⟩ :=
      o17_authorResweepFailClosed
    refine ⟨h1, h2, h3, h4, h5, h6,
      fun o s t rid br nh ac disp hR' =>
        h7 o s t rid br nh ac disp (stepReachable_iff_reachable.mp hR'),
      fun o s s' t k br pend ph th oh rem rs cl pok md cs hR' hF' hPh' hUn' hSt' => ?_,
      fun o s s' t rid br rs ph th rem rstep ow rsn cs hR' =>
        h9 o s s' t rid br rs ph th rem rstep ow rsn cs (stepReachable_iff_reachable.mp hR'),
      fun o s s' t k br pend ph th rem rstep det cs hR' =>
        h10 o s s' t k br pend ph th rem rstep det cs (stepReachable_iff_reachable.mp hR'),
      fun o s s' t k br pend ph th oh rem rstep cl md cs hR' =>
        h11 o s s' t k br pend ph th oh rem rstep cl md cs (stepReachable_iff_reachable.mp hR'),
      ownership, s, s1, s2, t1, t2, runId, br, br1, parkedHead, newHead, rem, rem',
      repairStep, actors, pend, cmds1, cmds2,
      stepNonOwnerReachable_iff_nonOwnerReachable.mpr hR, hF, hPh, hNe, hStep1, hF1, hPh1, hStep2, hRew⟩
    obtain ⟨hBad, hGood⟩ := h8 o s s' t k br pend ph th oh rem rs cl pok md cs
      (stepReachable_iff_reachable.mp hR') hF' hPh' hUn' hSt'
    refine ⟨hBad, fun hOk => ?_⟩
    obtain ⟨hOh, hSm1, hCA, hRew', br', hF2, hCh, hSub, hRec, _⟩ := hGood hOk
    exact ⟨hOh, hSm1, hCA, hRew', br', hF2, hCh, hSub, hRec⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7,
        o1, o2, s1, s1', s2, s2', t1, t2, req1, req2, br1, br1', br2, br2', arch1,
        hGov1, hR1, hF1, hK1, hB1, hW1, hA1, hSt1, hL1, hF1', hP1', hC1',
        hR2, hF2, hK2, hB2, hGe2, hAge2, hSt2, hL2, hF2', hP2'⟩ :=
      o18_orphanReapFailClosed
    exact ⟨h1, h2, h3, h4, h5, h6,
      fun o s t req br disp hR' =>
        h7 o s t req br disp (stepReachable_iff_reachable.mp hR'),
      o1, o2, s1, s1', s2, s2', t1, t2, req1, req2, br1, br1', br2, br2', arch1,
      hGov1, stepNonOwnerReachable_iff_nonOwnerReachable.mpr hR1,
      hF1, hK1, hB1, hW1, hA1, hSt1, hL1, hF1', hP1', hC1',
      stepNonOwnerReachable_iff_nonOwnerReachable.mpr hR2,
      hF2, hK2, hB2, hGe2, hAge2, hSt2, hL2, hF2', hP2'⟩

theorem kernelStep_fulfilled : kernelStepRecord.Fulfilled VandVCore.step :=
  fun _ => kernelStep_meets.2

theorem kernelStep_refines : Refines kernelStepRecord (fun f => f) (fun f => f = VandVCore.step) :=
  fun _ h _ => h ▸ kernelStep_meets.2

private theorem replayEntries_seq_repo
    {ownership : RepoOwnership} {s s' : KernelState} {tail : List JournalEntry}
    (hInv : CoreInv ownership s)
    (hRep : replayEntries s tail = .ok s') :
    s'.seqNo = s.seqNo + tail.length ∧ s'.ledger.repo = ownership.repo := by
  induction tail generalizing s with
  | nil =>
    unfold replayEntries at hRep
    cases hRep
    exact ⟨by simp, hInv.repoEq⟩
  | cons entry rest ih =>
    unfold replayEntries at hRep
    cases ha : applyJournalEntry s entry with
    | error _ => rw [ha] at hRep; cases hRep
    | ok s1 =>
      rw [ha] at hRep
      have hSeq1 := applyJournalEntry_seqNo ha
      have hInv1 := applyJournalEntry_preserves_coreInv hInv ha
      obtain ⟨hSeq2, hRepo2⟩ := ih hInv1 hRep
      exact ⟨by simp [hSeq2, hSeq1]; omega, hRepo2⟩

theorem replaySnapshot_meets : replaySnapshotRecord.Meets VandVCore.replaySnapshot := by
  refine ⟨IntentRecord.dom_of_nil rfl _, ?_⟩
  intro c hc
  simp only [replaySnapshotRecord, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · intro ownership
    have hVal : validatePersistedSnapshot ownership (specTakeSnapshot (specInit ownership)) =
        .ok (specTakeSnapshot (specInit ownership)) :=
      validatePersistedSnapshot_of_coreInv (coreInv_init ownership)
    unfold replaySnapshot
    rw [hVal]
    rfl
  · intro ownership snap tail hBad
    unfold replaySnapshot validatePersistedSnapshot
    rcases hBad with hVer | hRepo | hLRepo | hOwn | hSeq
    · have hB : (snap.schemaVersion != currentSchemaVersion) = true := bne_iff_ne.mpr hVer
      simp [hB]
    · by_cases h1 : (snap.schemaVersion != currentSchemaVersion) = true
      · simp [h1]
      · have h2 : (snap.repo != ownership.repo) = true := bne_iff_ne.mpr hRepo
        simp [h1, h2]
    · by_cases h1 : (snap.schemaVersion != currentSchemaVersion) = true
      · simp [h1]
      · by_cases h2 : (snap.repo != ownership.repo) = true
        · simp [h1, h2]
        · have h3 : (snap.state.ledger.repo != ownership.repo) = true := bne_iff_ne.mpr hLRepo
          simp [h1, h2, h3]
    · by_cases h1 : (snap.schemaVersion != currentSchemaVersion) = true
      · simp [h1]
      · by_cases h2 : (snap.repo != ownership.repo) = true
        · simp [h1, h2]
        · by_cases h3 : (snap.state.ledger.repo != ownership.repo) = true
          · simp [h1, h2, h3]
          · have h4 : (snap.state.ledger.ownership != ownership) = true := bne_iff_ne.mpr hOwn
            simp [h1, h2, h3, h4]
    · by_cases h1 : (snap.schemaVersion != currentSchemaVersion) = true
      · simp [h1]
      · by_cases h2 : (snap.repo != ownership.repo) = true
        · simp [h1, h2]
        · by_cases h3 : (snap.state.ledger.repo != ownership.repo) = true
          · simp [h1, h2, h3]
          · by_cases h4 : (snap.state.ledger.ownership != ownership) = true
            · simp [h1, h2, h3, h4]
            · have h5 : (snap.state.seqNo != snap.snapshotSeq) = true := bne_iff_ne.mpr hSeq
              simp [h1, h2, h3, h4, h5]
  · intro ownership entry rest hBad
    have hVal : validatePersistedSnapshot ownership (specTakeSnapshot (specInit ownership)) =
        .ok (specTakeSnapshot (specInit ownership)) :=
      validatePersistedSnapshot_of_coreInv (coreInv_init ownership)
    unfold replaySnapshot
    rw [hVal]
    unfold replayEntries applyJournalEntry
    rcases hBad with hRepo | hSeq
    · simp [specTakeSnapshot, specInit, hRepo]
    · by_cases hR : entry.repo = ownership.repo
      · simp [specTakeSnapshot, specInit, hR, hSeq]
      · simp [specTakeSnapshot, specInit, hR]
  · intro ownership tail s' hRep
    have hVal : validatePersistedSnapshot ownership (specTakeSnapshot (specInit ownership)) =
        .ok (specTakeSnapshot (specInit ownership)) :=
      validatePersistedSnapshot_of_coreInv (coreInv_init ownership)
    unfold replaySnapshot at hRep
    rw [hVal] at hRep
    obtain ⟨hSeq, hRepo⟩ := replayEntries_seq_repo (coreInv_init ownership) hRep
    exact ⟨by simpa [init] using hSeq, hRepo⟩
  · obtain ⟨ownership, prefixLog, tailLog, midState, finalState, hpNe, htNe, hPref, hSnap, hFull⟩ :=
      o1_replaySnapshotEquivalence.2.2
    refine ⟨ownership, prefixLog, tailLog, midState, finalState, hpNe, htNe, ?_, hSnap, ?_⟩
    · exact (o1_replaySnapshotEquivalence.1 ownership [] prefixLog (init ownership) rfl).trans hPref
    · exact (o1_replaySnapshotEquivalence.1 ownership [] (prefixLog ++ tailLog) (init ownership) rfl).trans hFull

theorem replaySnapshot_fulfilled : replaySnapshotRecord.Fulfilled VandVCore.replaySnapshot :=
  fun _ => replaySnapshot_meets.2

theorem replaySnapshot_refines :
    Refines replaySnapshotRecord (fun f => f) (fun f => f = VandVCore.replaySnapshot) :=
  fun _ h _ => h ▸ replaySnapshot_meets.2

def kernelStepImplementation : LeanIntent.Implementation kernelStepDeliverable where
  subject := VandVCore.step
  meets := kernelStep_meets

def replaySnapshotImplementation : LeanIntent.Implementation replaySnapshotDeliverable where
  subject := VandVCore.replaySnapshot
  meets := replaySnapshot_meets

def kernelStepRuns : Runs kernelStepDeliverable where
  executable := `«vandv-core-smoke»

def replaySnapshotRuns : Runs replaySnapshotDeliverable where
  executable := `«vandv-core-smoke»

def kernelStepRunsVandv : Runs kernelStepDeliverable where
  executable := `vandv

def replaySnapshotRunsVandv : Runs replaySnapshotDeliverable where
  executable := `vandv

end VandVSpecification.Implementation
