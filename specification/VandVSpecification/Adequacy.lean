module

public import VandVSpecification.Implementation

@[expose] public section

namespace VandVSpecification.Adequacy

open LeanIntent
open VandVCore
open VandVCore.Obligations
open VandVCore.Proofs
open VandVSpecification.Records
open VandVSpecification.Implementation

def rejectAllStep : KernelStepFn :=
  fun _ _ _ => .error .policyNotLoaded

def idempAllStep : KernelStepFn :=
  fun s _ _ => .ok (.idempotentNoOp s)

def noopStep : KernelStepFn :=
  fun s _ _ => .ok (.appended s [])

def rejectAllReplay : ReplaySnapshotFn :=
  fun _ _ _ => .error (.invalidSnapshotState "always-reject")

def acceptAllReplay : ReplaySnapshotFn :=
  fun ownership _ _ => .ok (specInit ownership)

private theorem rejectAllStep_reachable_init {ownership : RepoOwnership} {s : KernelState}
    (h : StepReachable rejectAllStep ownership s) : s = specInit ownership := by
  induction h with
  | init => rfl
  | step _ hstep _ => cases hstep

private theorem rejectAllStep_nonOwner_init {ownership : RepoOwnership} {s : KernelState}
    (h : StepNonOwnerReachable rejectAllStep ownership s) : s = specInit ownership := by
  induction h with
  | init => rfl
  | step _ _ hstep _ => cases hstep

theorem kernelStep_o2 : O2 kernelStepRecord := by
  rw [o2_correct]
  obtain ⟨ownership, _, br, headSha, _, _, _, _⟩ := o12_nonOwnerProgressWitness
  refine ⟨⟨rejectAllStep, IntentRecord.dom_of_nil rfl _⟩, ?_⟩
  intro p hp
  simp only [kernelStepRecord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨(ownership, specInit ownership), rfl⟩
  · exact ⟨.cleanPass headSha none, trivial⟩
  · exact ⟨.cleanStepCompleted br.runId .lint headSha, trivial⟩

theorem kernelStep_o2Run : O2Run kernelStepRecord :=
  (o2Run_correct _).mpr ⟨VandVCore.step, kernelStep_meets⟩

theorem kernelStep_o3 : O3 kernelStepRecord := by
  rw [o3_correct]
  intro p hp
  simp only [kernelStepRecord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, r, _, _, hR, hIn, _⟩ := h
    rw [rejectAllStep_reachable_init hR] at hIn
    simp [specInit] at hIn
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, r, _, _, hR, hIn, _⟩ := h
    rw [rejectAllStep_reachable_init hR] at hIn
    simp [specInit] at hIn
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, hR, hIn, _⟩ := h
    rw [rejectAllStep_reachable_init hR] at hIn
    simp [specInit] at hIn
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, hR, hIn, _⟩ := h
    rw [rejectAllStep_nonOwner_init hR] at hIn
    simp [specInit] at hIn
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩ := h
    cases hstep
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep1, _⟩ := h.2.2.2.2.2.2.2.2.2.2.2
    cases hstep1
  · refine ⟨rejectAllStep, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep1, _⟩ := h.2.2.2.2.2.2.2
    cases hstep1

theorem kernelStep_o4 : O4 kernelStepRecord :=
  o4_function kernelStepRecord rfl

def KernelStepFreedom : Freedom KernelStepFn :=
  .rel fun u v => kernelStepRecord.Meets u ∧ kernelStepRecord.Meets v

theorem kernelStep_o5 : O5 kernelStepRecord KernelStepFreedom :=
  (o5_correct _ _).mpr fun _ _ hu hv => ⟨hu, hv⟩

def altKernelStep : KernelStepFn :=
  fun s nowMs ev =>
    if s.seqNo == 0 && !s.branchRuns.isEmpty then
      match ev with
      | .effectCompleted _ _ | .reconcilePendingEffect _ _ | .verifyStepReported _ _ =>
        VandVCore.step s nowMs ev
      | _ => .error (.internalInvariantViolation "alt-unreachable")
    else
      VandVCore.step s nowMs ev

private theorem step_reachable_seq_zero_branchRuns_nil {ownership : RepoOwnership} {s : KernelState}
    (h : StepReachable VandVCore.step ownership s) :
    s.seqNo = 0 → s.branchRuns = [] := by
  induction h with
  | init => intro _; rfl
  | @step s0 s1 nowMs ev cmds _ hstep _ =>
    intro h0
    have hPers : stepPersisted s0 nowMs (eraseToPersistedEvent ev) = .ok (.appended s1 cmds) := by
      unfold VandVCore.step at hstep
      dsimp only at hstep
      split at hstep
      · cases hstep
      · exact hstep
    have hInc := stepPersisted_seqNo hPers
    omega

private theorem altKernelStep_eq_of_seq_zero_nil {s : KernelState}
    (h : s.seqNo = 0 → s.branchRuns = []) (nowMs : Nat) (ev : InputEvent) :
    altKernelStep s nowMs ev = VandVCore.step s nowMs ev := by
  unfold altKernelStep
  by_cases h0 : s.seqNo = 0
  · simp [h0, h h0]
  · simp [h0]

private theorem altKernelStep_reachable_iff {ownership : RepoOwnership} {s : KernelState} :
    StepReachable altKernelStep ownership s ↔ StepReachable VandVCore.step ownership s := by
  constructor
  · intro h
    induction h with
    | init => exact StepReachable.init
    | step _ hstep ih =>
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil ih)] at hstep
      exact StepReachable.step ih hstep
  · intro h
    induction h with
    | init => exact StepReachable.init
    | step hprev hstep ih =>
      rename_i s0 s1 nowMs ev cmds
      have hEq := altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hprev) nowMs ev
      exact StepReachable.step ih (hEq.trans hstep)

private theorem altKernelStep_nonOwner_reachable_iff {ownership : RepoOwnership} {s : KernelState} :
    StepNonOwnerReachable altKernelStep ownership s ↔
      StepNonOwnerReachable VandVCore.step ownership s := by
  have toReach : ∀ {f o s}, StepNonOwnerReachable f o s → StepReachable f o s := by
    intro f o s h
    induction h with
    | init => exact StepReachable.init
    | step _ _ hst ih => exact StepReachable.step ih hst
  constructor
  · intro h
    induction h with
    | init => exact StepNonOwnerReachable.init
    | step _ hno hstep ih =>
      rw [altKernelStep_eq_of_seq_zero_nil
        (step_reachable_seq_zero_branchRuns_nil (toReach ih))] at hstep
      exact StepNonOwnerReachable.step ih hno hstep
  · intro h
    induction h with
    | init => exact StepNonOwnerReachable.init
    | step hprev hno hstep ih =>
      rename_i s0 s1 nowMs ev cmds
      have hEq := altKernelStep_eq_of_seq_zero_nil
        (step_reachable_seq_zero_branchRuns_nil (toReach hprev)) nowMs ev
      exact StepNonOwnerReachable.step ih hno (hEq.trans hstep)

private theorem altKernelStep_meets : kernelStepRecord.Meets altKernelStep := by
  refine ⟨IntentRecord.dom_of_nil rfl _, ?_⟩
  have hM := kernelStep_meets.2
  intro c hc
  have hS := hM c hc
  simp only [kernelStepRecord, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, o, s, s', t, rid?, dec, cs, hR, hOrig, hSt⟩ := hS
    refine ⟨h1, o, s, s', t, rid?, dec, cs, altKernelStep_reachable_iff.mpr hR, hOrig, ?_⟩
    rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
    exact hSt
  · obtain ⟨h1, o, s, s', t, k, nh, fx, md, cs, hR, hSt⟩ := hS
    refine ⟨fun o s s' t k nh fx md cs hR' hSt' => ?_,
      o, s, s', t, k, nh, fx, md, cs, altKernelStep_reachable_iff.mpr hR, ?_⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hSt'
      exact h1 o s s' t k nh fx md cs hRv hSt'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hSt
  · obtain ⟨h1, o, s, r, pb, tr, hR, hIn, hSt⟩ := hS
    refine ⟨fun o s s' t ev cs r pb tr hR' hIn' hSt' hStep' => ?_,
      o, s, r, pb, tr, altKernelStep_reachable_iff.mpr hR, hIn, hSt⟩
    have hRv := altKernelStep_reachable_iff.mp hR'
    rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
    exact h1 o s s' t ev cs r pb tr hRv hIn' hSt' hStep'
  · obtain ⟨h1, o, s, r, pf, fa, hR, hIn, hSt⟩ := hS
    refine ⟨fun o s s' t ev cs r pf fa hR' hIn' hSt' hStep' => ?_,
      o, s, r, pf, fa, altKernelStep_reachable_iff.mpr hR, hIn, hSt⟩
    have hRv := altKernelStep_reachable_iff.mp hR'
    rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
    exact h1 o s s' t ev cs r pf fa hRv hIn' hSt' hStep'
  · obtain ⟨h1, o, s, s', t, rid, br, rep, cf, r0, b, cert, orig, cs,
        hR, hF, hIn, hSrc, hSt, hRep, hAt, hSn, hFi, hStep⟩ := hS
    refine ⟨fun o s s' t rid br rep cf r0 b cert orig cs hR' hF' hIn' hSrc' hSt' hRep' hFi' hStep' => ?_,
      o, s, s', t, rid, br, rep, cf, r0, b, cert, orig, cs,
      altKernelStep_reachable_iff.mpr hR, hF, hIn, hSrc, hSt, hRep, hAt, hSn, hFi, ?_⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t rid br rep cf r0 b cert orig cs hRv hF' hIn' hSrc' hSt' hRep' hFi' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, o, s, s', t, rid, rep, cls, hR, hV, hNf, hStep⟩ := hS
    have hVerEq : ∀ s t rid rep, altKernelStep s t (.verifyStepReported rid rep) =
        VandVCore.step s t (.verifyStepReported rid rep) := by
      intro s t rid rep; unfold altKernelStep; split <;> rfl
    refine ⟨fun s s' t rid cs rep cls hV' hNf' hStep' => ?_,
      o, s, s', t, rid, rep, cls, altKernelStep_reachable_iff.mpr hR, hV, hNf, ?_⟩
    · rw [hVerEq] at hStep'
      exact h1 s s' t rid cs rep cls hV' hNf' hStep'
    · rw [hVerEq]; exact hStep
  · obtain ⟨h1, o, s, s', t, rid, cs, br, rs, hs, rem, ow, hR, hF, hPh, hStep⟩ := hS
    refine ⟨fun o s s' t rid cs br rs hs rem ow hR' hF' hPh' hStep' => ?_,
      o, s, s', t, rid, cs, br, rs, hs, rem, ow, altKernelStep_reachable_iff.mpr hR, hF, hPh, ?_⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t rid cs br rs hs rem ow hRv hF' hPh' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, o, s, br, k, out, obs, hR, hF, hSet, hE1, hE2⟩ := hS
    have hEffEq : ∀ s t k out, altKernelStep s t (.effectCompleted k out) =
        VandVCore.step s t (.effectCompleted k out) := by
      intro s t k out; unfold altKernelStep; split <;> rfl
    have hRecEq : ∀ s t k obs, altKernelStep s t (.reconcilePendingEffect k obs) =
        VandVCore.step s t (.reconcilePendingEffect k obs) := by
      intro s t k obs; unfold altKernelStep; split <;> rfl
    refine ⟨fun s t br k out obs hF' hSet' => by rw [hEffEq, hRecEq]; exact h1 s t br k out obs hF' hSet',
      o, s, br, k, out, obs, altKernelStep_reachable_iff.mpr hR, hF, hSet,
      by rw [hEffEq]; exact hE1, by rw [hRecEq]; exact hE2⟩
  · obtain ⟨h1, o, s, s', t, ev, cs, br, pol, spec, hR, hStep, hIn, hPol, hDis, hCmd, hRid⟩ := hS
    refine ⟨fun o s s' t ev cs br pol hR' hStep' => ?_,
      o, s, s', t, ev, cs, br, pol, spec, altKernelStep_reachable_iff.mpr hR, ?_, hIn, hPol, hDis, hCmd, hRid⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t ev cs br pol hRv hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, o, s, br, pol, hs, t, rD, hR, hDIn, hDSt, hBIn, hPol, hDef, hStg, hPh, hTs⟩ := hS
    refine ⟨fun o s br pol hs t hR' hBIn' hPol' hDef' hStg' hPh' hTs' => ?_,
      o, s, br, pol, hs, t, rD, altKernelStep_reachable_iff.mpr hR, hDIn, hDSt, hBIn, hPol, hDef, hStg, hPh, hTs⟩
    have hRv := altKernelStep_reachable_iff.mp hR'
    obtain ⟨s', cs, br', pend, hStep, hF, hPh'⟩ := h1 o s br pol hs t hRv hBIn' hPol' hDef' hStg' hPh' hTs'
    refine ⟨s', cs, br', pend, ?_, hF, hPh'⟩
    rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)]
    exact hStep
  · obtain ⟨o, s, br, hs, pr, hR, hIn, hPh⟩ := hS
    exact ⟨o, s, br, hs, pr, altKernelStep_nonOwner_reachable_iff.mpr hR, hIn, hPh⟩
  · obtain ⟨h1, h2, o, s, s', t, ev, cs, rid, br', d, r, hR, hStep, hPub, hF, hDIn, hCl, hRIn, hSrc, hSt, hCh⟩ := hS
    refine ⟨fun o s br hR' => h1 o s br (altKernelStep_reachable_iff.mp hR'),
      fun o s s' t ev cs rid hR' hStep' => ?_,
      o, s, s', t, ev, cs, rid, br', d, r, altKernelStep_reachable_iff.mpr hR, ?_, hPub, hF, hDIn, hCl, hRIn, hSrc, hSt, hCh⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h2 o s s' t ev cs rid hRv hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, h2, o, s, s1, s2, t1, t2, k1, k2, pl, pr, c1, c2, w, hR, hSt1, hNe1, hSt2, hPush, hEx, hAt⟩ := hS
    refine ⟨fun o s s' t ev cs rid w hR' hStep' => ?_,
      fun o s s' t k pl pr cs hR' hStep' => ?_,
      o, s, s1, s2, t1, t2, k1, k2, pl, pr, c1, c2, w, altKernelStep_reachable_iff.mpr hR, ?_, hNe1, ?_, hPush, hEx, hAt⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t ev cs rid w hRv hStep'
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h2 o s s' t k pl pr cs hRv hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hSt1
    · have hR1 : StepReachable VandVCore.step o s1 := StepReachable.step hR hSt1
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR1)]
      exact hSt2
  · obtain ⟨h1, o, s, s', t, rid, br, ps, cs, ids, rem, hs, r, hR, hF, hPh, hNo, hIn, hSt, hStep⟩ := hS
    refine ⟨fun o s s' t rid br ps cs rem hs hR' hF' hPh' hNo' hStep' => ?_,
      o, s, s', t, rid, br, ps, cs, ids, rem, hs, r, altKernelStep_reachable_iff.mpr hR, hF, hPh, hNo, hIn, hSt, ?_⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t rid br ps cs rem hs hRv hF' hPh' hNo' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, o, s, s', t, rid, br, rep, f1, f2, src, c1, c2, cs,
        hR, hF, hNe, hS1, hS2, hA1, hA2, hR1, hR2, hAll, hRep, hStep⟩ := hS
    refine ⟨fun o s s' t rid br rep f1 f2 src c1 c2 cs hR' hF' hNe' hS1' hS2' hA1' hA2' hR1' hR2' hCov' hAll' hRep' hStep' => ?_,
      o, s, s', t, rid, br, rep, f1, f2, src, c1, c2, cs,
      altKernelStep_reachable_iff.mpr hR, hF, hNe, hS1, hS2, hA1, hA2, hR1, hR2, hAll, hRep, ?_⟩
    · have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h1 o s s' t rid br rep f1 f2 src c1 c2 cs hRv hF' hNe' hS1' hS2' hA1' hA2' hR1' hR2' hCov' hAll' hRep' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR)]
      exact hStep
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, o, s, s1, s2, t1, t2, rid, br, br1,
        ph, nh, rem, rem', rst, ac, pend, c1, c2, hR, hF, hPh, hNe, hStep1, hF1, hPh1, hStep2, hRew⟩ := hS
    have hNonOwnToReach : ∀ {f o s}, StepNonOwnerReachable f o s → StepReachable f o s := by
      intro f o s h
      induction h with
      | init => exact StepReachable.init
      | step _ _ hst ih => exact StepReachable.step ih hst
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o, s, s1, s2, t1, t2, rid, br, br1,
      ph, nh, rem, rem', rst, ac, pend, c1, c2,
      altKernelStep_nonOwner_reachable_iff.mpr hR, hF, hPh, hNe, ?_, hF1, hPh1, ?_, hRew⟩
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hBad
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h1 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hBad
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hSame
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h2 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hSame
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hRes
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h3 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hRes
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hWaiv
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h4 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hWaiv
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hUnf
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h5 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hUnf
    · intro s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hCust
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h6 s0 t0 rid0 br0 rs0 ph0 nh0 rem0 ac0 hF0 hPh0 hCust
    · intro o0 s0 t0 rid0 br0 nh0 ac0 disp0 hR' hF' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h7 o0 s0 t0 rid0 br0 nh0 ac0 disp0 hRv hF' hStep'
    · intro o0 s0 s1' t0 k0 br0 pend0 ph0 th0 oh0 rem0 rst0 cl0 pok0 md0 cs0 hR' hF' hPh' hNs' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h8 o0 s0 s1' t0 k0 br0 pend0 ph0 th0 oh0 rem0 rst0 cl0 pok0 md0 cs0 hRv hF' hPh' hNs' hStep'
    · intro o0 s0 s1' t0 rid0 br0 rs0 ph0 th0 rem0 rst0 ow0 rsn0 cs0 hR' hF' hPh' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h9 o0 s0 s1' t0 rid0 br0 rs0 ph0 th0 rem0 rst0 ow0 rsn0 cs0 hRv hF' hPh' hStep'
    · intro o0 s0 s1' t0 k0 br0 pend0 ph0 th0 rem0 rst0 det0 cs0 hR' hF' hPh' hNs' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h10 o0 s0 s1' t0 k0 br0 pend0 ph0 th0 rem0 rst0 det0 cs0 hRv hF' hPh' hNs' hStep'
    · intro o0 s0 s1' t0 k0 br0 pend0 ph0 th0 oh0 rem0 rst0 cl0 md0 cs0 hR' hF' hPh' hNs' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h11 o0 s0 s1' t0 k0 br0 pend0 ph0 th0 oh0 rem0 rst0 cl0 md0 cs0 hRv hF' hPh' hNs' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil (hNonOwnToReach hR))]
      exact hStep1
    · have hR1 : StepReachable VandVCore.step o s1 := StepReachable.step (hNonOwnToReach hR) hStep1
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hR1)]
      exact hStep2
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7,
        o1, o2, s1, s1', s2, s2', t1, t2, req1, req2, br1, br1', br2, br2', arch1,
        hGov1, hR1, hF1, hK1, hB1, hW1, hA1, hSt1, hL1, hF1', hP1', hC1',
        hR2, hF2, hK2, hB2, hGe2, hAge2, hSt2, hL2, hF2', hP2'⟩ := hS
    have hNonOwnToReach : ∀ {f o s}, StepNonOwnerReachable f o s → StepReachable f o s := by
      intro f o s h
      induction h with
      | init => exact StepReachable.init
      | step _ _ hst ih => exact StepReachable.step ih hst
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      o1, o2, s1, s1', s2, s2', t1, t2, req1, req2, br1, br1', br2, br2', arch1,
      hGov1, altKernelStep_nonOwner_reachable_iff.mpr hR1, hF1, hK1, hB1, hW1, hA1, ?_, hL1, hF1', hP1', hC1',
      altKernelStep_nonOwner_reachable_iff.mpr hR2, hF2, hK2, hB2, hGe2, hAge2, ?_, hL2, hF2', hP2'⟩
    · intro s0 t0 req0 hHeld
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h1 s0 t0 req0 hHeld
    · intro s0 t0 req0 br0 hF0 hNone
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h2 s0 t0 req0 br0 hF0 hNone
    · intro s0 t0 req0 br0 hF0 hBad
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h3 s0 t0 req0 br0 hF0 hBad
    · intro s0 t0 req0 br0 hF0 hBadWt
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h4 s0 t0 req0 br0 hF0 hBadWt
    · intro s0 t0 req0 br0 hF0 hP hNotAb
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h5 s0 t0 req0 br0 hF0 hP hNotAb
    · intro s0 t0 req0 br0 hF0 hD hNotAb hY
      unfold altKernelStep
      split
      · exact ⟨_, rfl⟩
      · exact h6 s0 t0 req0 br0 hF0 hD hNotAb hY
    · intro o0 s0 t0 req0 br0 disp0 hR' hF' hStep'
      have hRv := altKernelStep_reachable_iff.mp hR'
      rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil hRv)] at hStep'
      exact h7 o0 s0 t0 req0 br0 disp0 hRv hF' hStep'
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil (hNonOwnToReach hR1))]
      exact hSt1
    · rw [altKernelStep_eq_of_seq_zero_nil (step_reachable_seq_zero_branchRuns_nil (hNonOwnToReach hR2))]
      exact hSt2

theorem kernelStep_not_o5_eq : ¬ O5 kernelStepRecord .eq := by
  refine LeanIntent.not_o5_eq kernelStep_meets altKernelStep_meets ?_
  intro hEq
  obtain ⟨ownership, _, br, headSha, prRef, _, _, hPh⟩ := o12_nonOwnerProgressWitness
  let badState : KernelState := { specInit ownership with seqNo := 0, branchRuns := [br] }
  have hAt := congrArg (fun f => f badState 0 (.cleanStepCompleted br.runId .lint headSha)) hEq
  have hAlt : altKernelStep badState 0 (.cleanStepCompleted br.runId .lint headSha) =
      .error (.internalInvariantViolation "alt-unreachable") := by
    unfold altKernelStep
    simp [badState]
  have hStep : VandVCore.step badState 0 (.cleanStepCompleted br.runId .lint headSha) =
      .error (.invalidPhase "sweeping" (reprStr (SM2Phase.cleanPass headSha prRef))) := by
    unfold VandVCore.step stepPersisted handleCleanStepCompleted requireBranchRun findBranchRunByRunId?
    simp [eraseToPersistedEvent, badState, specInit, hPh]
  rw [hStep, hAlt] at hAt
  cases hAt

theorem kernelStep_rejectAll_fails : ¬ kernelStepRecord.Meets rejectAllStep := by
  intro h
  have h2 := h.2 _ List.mem_cons_self
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hstep⟩ := h2
  cases hstep

theorem kernelStep_idempAll_fails : ¬ kernelStepRecord.Meets idempAllStep := by
  intro h
  have h2 := h.2 _ List.mem_cons_self
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hstep⟩ := h2
  cases hstep

theorem kernelStep_noop_fails : ¬ kernelStepRecord.Meets noopStep := by
  intro h
  have h12 := h.2 ⟨"o12_non_owner_progress_witness", SpecNonOwnerProgressWitness⟩
    (by simp [kernelStepRecord])
  obtain ⟨o, s, br, _, _, hR, hIn, _⟩ := h12
  have hEq : ∀ s0, StepNonOwnerReachable noopStep o s0 → s0 = specInit o := by
    intro s0 h0
    induction h0 with
    | init => rfl
    | step _ _ hstep ih => cases hstep; exact ih
  rw [hEq s hR] at hIn
  simp [specInit] at hIn

theorem replaySnapshot_o2 : O2 replaySnapshotRecord := by
  rw [o2_correct]
  obtain ⟨ownership, _, _, _, _, _, _, _, _, _⟩ := o1_replaySnapshotEquivalence.2.2
  refine ⟨⟨rejectAllReplay, IntentRecord.dom_of_nil rfl _⟩, ?_⟩
  intro p hp
  simp only [replaySnapshotRecord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨(ownership, specTakeSnapshot (specInit ownership)), rfl⟩
  · exact ⟨{ specTakeSnapshot (specInit ownership) with schemaVersion := 0 }, by simp [currentSchemaVersion]⟩

theorem replaySnapshot_o2Run : O2Run replaySnapshotRecord :=
  (o2Run_correct _).mpr ⟨VandVCore.replaySnapshot, replaySnapshot_meets⟩

theorem replaySnapshot_o3 : O3 replaySnapshotRecord := by
  rw [o3_correct]
  obtain ⟨ownership, prefixLog, _, _, _, hpNe, _, _, _, _⟩ := o1_replaySnapshotEquivalence.2.2
  cases prefixLog with
  | nil => exact absurd rfl hpNe
  | cons e1 _ =>
    intro p hp
    simp only [replaySnapshotRecord, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨rejectAllReplay, fun h => ?_⟩
      have h0 := h ownership
      cases h0
    · refine ⟨acceptAllReplay, fun h => ?_⟩
      obtain ⟨err, herr⟩ := h ownership { specTakeSnapshot (specInit ownership) with schemaVersion := 0 } []
        (Or.inl (by simp [currentSchemaVersion]))
      cases herr
    · refine ⟨acceptAllReplay, fun h => ?_⟩
      obtain ⟨err, herr⟩ := h ownership { e1 with seqNo := 99 } []
        (Or.inr (by simp))
      cases herr
    · refine ⟨acceptAllReplay, fun h => ?_⟩
      have h1 := (h ownership [e1] (specInit ownership) rfl).1
      cases h1
    · refine ⟨rejectAllReplay, fun h => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := h
      cases h1

theorem replaySnapshot_o4 : O4 replaySnapshotRecord :=
  o4_function replaySnapshotRecord rfl

def ReplaySnapshotFreedom : Freedom ReplaySnapshotFn :=
  .rel fun u v => replaySnapshotRecord.Meets u ∧ replaySnapshotRecord.Meets v

theorem replaySnapshot_o5 : O5 replaySnapshotRecord ReplaySnapshotFreedom :=
  (o5_correct _ _).mpr fun _ _ hu hv => ⟨hu, hv⟩

def altReplaySnapshot : ReplaySnapshotFn :=
  fun ownership snap tail =>
    if snap.schemaVersion != currentSchemaVersion then
      .error (.invalidSnapshotState "alt-schema-mismatch")
    else
      VandVCore.replaySnapshot ownership snap tail

private theorem altReplaySnapshot_meets : replaySnapshotRecord.Meets altReplaySnapshot := by
  refine ⟨IntentRecord.dom_of_nil rfl _, ?_⟩
  have hM := replaySnapshot_meets.2
  intro c hc
  have hS := hM c hc
  simp only [replaySnapshotRecord, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · intro o
    unfold altReplaySnapshot
    simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hS o
  · intro o snap tail hBad
    unfold altReplaySnapshot
    by_cases hVer : (snap.schemaVersion != currentSchemaVersion) = true
    · exact ⟨.invalidSnapshotState "alt-schema-mismatch", by simp [hVer]⟩
    · simp only [hVer]
      exact hS o snap tail hBad
  · intro o entry rest hBad
    unfold altReplaySnapshot
    simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hS o entry rest hBad
  · intro o tail s' hOk
    unfold altReplaySnapshot at hOk
    simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hOk
    exact hS o tail s' hOk
  · obtain ⟨o, pref, tl, mid, fin, hpNe, htNe, h1, h2, h3⟩ := hS
    refine ⟨o, pref, tl, mid, fin, hpNe, htNe, ?_, ?_, ?_⟩
    · unfold altReplaySnapshot
      simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact h1
    · unfold altReplaySnapshot
      simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact h2
    · unfold altReplaySnapshot
      simp only [specTakeSnapshot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact h3

theorem replaySnapshot_not_o5_eq : ¬ O5 replaySnapshotRecord .eq := by
  refine LeanIntent.not_o5_eq replaySnapshot_meets altReplaySnapshot_meets ?_
  intro hEq
  obtain ⟨ownership, _, _, _, _, _, _, _, _, _⟩ := o1_replaySnapshotEquivalence.2.2
  let badSnap := { specTakeSnapshot (specInit ownership) with schemaVersion := 0 }
  have hAt := congrArg (fun f => f ownership badSnap []) hEq
  unfold VandVCore.replaySnapshot validatePersistedSnapshot altReplaySnapshot at hAt
  simp [badSnap, currentSchemaVersion] at hAt
  have hStrNe : s!"unsupported schema version {0}, expected {2}" ≠ "alt-schema-mismatch" := by
    decide
  exact hStrNe hAt

theorem replaySnapshot_rejectAll_fails : ¬ replaySnapshotRecord.Meets rejectAllReplay := by
  intro h
  obtain ⟨ownership, _, _, _, _, _, _, _, _, _⟩ := o1_replaySnapshotEquivalence.2.2
  have h1 := h.2 _ List.mem_cons_self ownership
  cases h1

theorem replaySnapshot_acceptAll_fails : ¬ replaySnapshotRecord.Meets acceptAllReplay := by
  intro h
  obtain ⟨ownership, _, _, _, _, _, _, _, _, _⟩ := o1_replaySnapshotEquivalence.2.2
  have h2 := h.2 ⟨"o1_rejects_corrupt_snapshot_header", SpecRejectsCorruptSnapshotHeader⟩
    (by simp [replaySnapshotRecord])
  obtain ⟨err, herr⟩ := h2 ownership { specTakeSnapshot (specInit ownership) with schemaVersion := 0 } []
    (Or.inl (by simp [currentSchemaVersion]))
  cases herr

end VandVSpecification.Adequacy
